# Weighted projective simplex computations

These scripts reproduce two 11-dimensional examples of very ample simplices that fail the integer decomposition property (IDP) and have genuine weighted projective fans.

## Run the checks

Use Julia 1.13.4, the version recorded in the supplied manifest. From this directory run

```bash
julia --project=. -e 'using Pkg; Pkg.instantiate()'
for example in data/*.toml; do
  julia --project=. check-simplex.jl "$example" || break
done
julia --project=. check-wps.jl data/simplex-11d.toml data/simplex-theorem-9-1.toml
```

| Input | Example | Expected result |
| --- | --- | --- |
| `data/simplex-11d.toml` | First member of the family in the short draft | Very ample, fails IDP, ray lattice index 1 |
| `data/simplex-theorem-9-1.toml` | Theorem 9.1 of the earlier rectangular simplices draft | Very ample, fails IDP, ray lattice index 1 |

The simplex checker tests the supplied degree-two hole by an exact bounded search and calls polymake's `VERY_AMPLE` property through OSCAR. The very-ampleness check may take time. The fan checker computes the primitive facet normals and their Smith invariants.

Each `intercepts` array specifies vertices `intercepts[i] * e_i`, with the full integral lattice in their affine span. The optional `hole` gives coordinates in that same order for a candidate lattice point of the second dilate.
