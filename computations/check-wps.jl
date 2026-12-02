using Oscar, TOML

function check_wps(path)
    intercepts = get(TOML.parsefile(path), "intercepts", nothing)
    intercepts isa AbstractVector && length(intercepts) >= 2 &&
        all(a -> a isa Integer && !(a isa Bool) && a > 0, intercepts) ||
        error("Expected an intercepts array with at least two positive integers in $path")

    n = length(intercepts)
    degree = lcm(big.(intercepts)...)
    a = degree .÷ intercepts
    W = matrix(ZZ, n, 1, a)

    # Move the primitive weight column to the first coordinate axis.
    H, U = hnf_with_transform(W)
    @assert U * W == H
    @assert H[1, 1] == 1 && all(iszero(H[i, 1]) for i in 2:n)

    # Drop the first coordinate to work in the dual lattice Z^n / Z*a.
    # Divide each facet normal by its content to make it primitive.
    normals = zero_matrix(ZZ, n - 1, n)
    contents = Vector{BigInt}(undef, n)
    for j in 1:n
        g = foldl(gcd, (BigInt(U[i, j]) for i in 2:n); init=big(0))
        contents[j] = g
        for i in 2:n
            normals[i - 1, j] = divexact(U[i, j], ZZ(g))
        end
    end

    S = snf(normals)
    invariants = [BigInt(S[i, i]) for i in 1:n-1]
    @assert all(>(0), invariants)

    weights = a .* contents
    weights = weights .÷ gcd(weights...)
    @assert iszero(normals * matrix(ZZ, n, 1, weights))

    println(path)
    println("  Weights: ", join(weights, ", "))
    println("  Smith invariants: ", join(invariants, ", "))
    println("  Ray lattice index: ", prod(invariants))
    println(all(==(1), invariants) ? "  GENUINE weighted projective space" :
                                     "  FAKE weighted projective space")
end

isempty(ARGS) && error("Usage: julia --project=./oscar-env check-wps.jl SIMPLEX.toml [...]")
for path in ARGS
    check_wps(path)
end
