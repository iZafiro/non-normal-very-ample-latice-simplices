using TOML

length(ARGS) == 1 || error("Usage: julia check-simplex.jl DATA.toml")
data = TOML.parsefile(only(ARGS))
intercepts = Int.(data["intercepts"])
n = length(intercepts)
n >= 2 && all(>(0), intercepts) || error("Expected at least two positive intercepts")
degree = lcm(big.(intercepts)...)
weights = degree .÷ intercepts
println("Simplex dimension: ", n - 1)

function check_hole(h, weights, degree)
    length(h) == length(weights) || error("Hole must have one coordinate per intercept")
    all(>=(0), h) || error("Hole coordinates must be nonnegative")
    sum(weights .* h) == 2degree || error("Candidate is outside 2P")

    # Balance the search by assigning the largest ranges first.
    left, right = Int[], Int[]
    left_size, right_size = big(1), big(1)
    for i in sortperm(h; rev=true)
        if left_size <= right_size
            push!(left, i)
            left_size *= big(h[i]) + 1
        else
            push!(right, i)
            right_size *= big(h[i]) + 1
        end
    end
    if left_size < right_size
        left, right = right, left
        left_size, right_size = right_size, left_size
    end

    println("Checking hole ($left_size scanned, $right_size stored at most) ...")
    flush(stdout)
    partial_weight(indices, values) =
        sum((weights[i] * x for (i, x) in zip(indices, values)); init=big(0))
    sums = Set{BigInt}()
    for values in Iterators.product((0:h[i] for i in right)...)
        push!(sums, partial_weight(right, values))
    end
    for values in Iterators.product((0:h[i] for i in left)...)
        if degree - partial_weight(left, values) in sums
            println("The supplied point decomposes. Normality remains undetermined.")
            return
        end
    end
    println("NON-NORMAL: the supplied lattice point in 2P does not decompose.")
end

if haskey(data, "hole")
    check_hole(Int.(data["hole"]), weights, degree)
else
    println("Normality not checked. Supply a candidate degree-two hole to test.")
end

println("Loading OSCAR for polymake's VERY_AMPLE check ...")
flush(stdout)
using Oscar

vertices = zeros(Int, n, n)
for i in eachindex(intercepts)
    vertices[i, i] = intercepts[i]
end
P = convex_hull(vertices)
@assert dim(P) == n - 1
println("Asking polymake for VERY_AMPLE ...")
flush(stdout)
println("VERY_AMPLE = ", P.pm_polytope.VERY_AMPLE)
