module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Colength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Domain fees for alternate lengths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {A B C : R.Bundle} {f : Mor A.gen B.gen}

theorem Bundle.Rat.torsion_fee (hf : A.Rat B f) : IsTorsion (A.domain B f).quot :=
  (A.fiber_eq_top _).mp hf.fiber_domain

namespace TorsionLength

variable (ℓ : TorsionLength R)

/-- The finite version of pole, for rational arrows. -/
def debit (A B : R.Bundle) (f : Mor A.gen B.gen) : ℝ :=
  ℓ (A.domain B f).quot

theorem debit_nonneg (hf : A.Rat B f) : 0 ≤ ℓ.debit A B f := by
  have := hf.torsion_fee
  exact ℓ.nonneg _

theorem debit_zero (hf : A.Integral B f) : ℓ.debit A B f = 0 := by
  rw [debit, hf.domain_eq_top, ℓ.quot_top]

theorem debit_add (hf : A.Rat B f) {g : Mor A.gen B.gen} (hg : A.Rat B g) :
    ℓ.debit A B (f + g) ≤ ℓ.debit A B f + ℓ.debit A B g := by
  have := hf.torsion_fee
  have := hg.torsion_fee
  have := (hf.add hg).torsion_fee
  exact ℓ.quot_le_add _ _ _ (hf.inf_le_domain_add hg)

theorem debit_neg (hf : A.Rat B f) :
    ℓ.debit A B (-f) = ℓ.debit A B f := by
  rw [debit, debit, hf.domain_neg]

theorem debit_seq (hf : A.Rat B f) {g : Mor B.gen C.gen} (hg : B.Rat C g) :
    ℓ.debit A C (f ≫ₐ g) ≤ ℓ.debit A B f + ℓ.debit B C g := by
  have := hf.torsion_fee
  have := hg.torsion_fee
  have := (hf.seq hg).torsion_fee
  rw [debit, ℓ.quot_pull_add (A.src B f) _, A.range_src, hf.pull_domain_seq hg hf.roof, add_comm]
  exact add_le_add (ℓ.quot_le le_sup_right) (ℓ.quot_pull_le ..)

theorem debit_pre (hf : A.Rat B f) {i : Mor C.gen A.gen} (hi : C.Integral A i) :
    ℓ.debit C B (i ≫ₐ f) ≤ ℓ.debit A B f := by
  apply (ℓ.debit_seq hi.rat hf).trans
  rw [ℓ.debit_zero hi, zero_add]

theorem debit_post (hf : A.Rat B f) {p : Mor B.gen C.gen} (hp : B.Integral C p) :
    ℓ.debit A C (f ≫ₐ p) ≤ ℓ.debit A B f := by
  apply (ℓ.debit_seq hf hp.rat).trans
  rw [ℓ.debit_zero hp, add_zero]

theorem debit_comp (hf : A.Rat B f)
    {D : R.Bundle} {i : Mor C.gen A.gen} {p : Mor B.gen D.gen}
    (hi : C.Integral A i) (hp : B.Integral D p) :
    ℓ.debit C D (i ≫ₐ f ≫ₐ p) ≤ ℓ.debit A B f :=
  (ℓ.debit_pre (hf.seq hp.rat) hi).trans (ℓ.debit_post hf hp)

end TorsionLength
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
