module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Scale

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- At most exponential growth with exponent bounded by
the scale times a polynomial in the relative size. -/
def ScaledModerate {I : Type*} (v T x : I → ℝ) : Prop :=
  Poly v (fun i => ell (x i) / scale (T i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
