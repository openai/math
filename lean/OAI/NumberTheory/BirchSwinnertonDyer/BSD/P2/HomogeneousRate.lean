module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reference
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous.End


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

variable {ι : Type} [Finite ι] {P : ι → Pencil} [∀ i, (P i).IsArith]
  {a : ι → ℚ}

/-- Two factorial ultrafilters, with rescaling. -/
theorem reference_scale (u v : Factorial) (ha : ∀ i, 0 < a i) (w : ℝ)
    (e : Term (Marker P)) (t : ℝ) (q : ℚ) (hq : 0 < q) :
    reference u P (q • a) (q * w)
      (e.bind fun m ↦ .scale (.atom m) (q : ℝ)⁻¹) t =
      q * reference v P a w e t := by
  exact Homogeneous.rescale u v ha w e t q hq

theorem reference_independent_arith (u v : Factorial) (ha : ∀ i, 0 < a i) :
    reference u P a = reference v P a := by
  funext w e t
  have h := (reference_scale u u ha w e t 1 zero_lt_one).symm.trans
    (reference_scale u v ha w e t 1 zero_lt_one)
  simpa only [Rat.cast_one,one_mul] using h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
