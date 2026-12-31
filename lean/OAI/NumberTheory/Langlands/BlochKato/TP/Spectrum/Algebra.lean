module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Trunc
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Resonance

/-!
# Packet substitutions with scalars
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum

open ED

variable {R : Type} [CommRing R] [Algebra K0 R]
variable (A : Spectrum R) (E : Point) [Module E.R R] [A.Resonates E]

include A in
lemma commutes_of_scalar (h : ∀ (m : E.M) (x : K0), m • algebraMap K0 R x = algebraMap K0 R x) :
    SMulCommClass K0 E.R R := by
  constructor
  intro x z a
  induction z using Point.R.induction with
  | gen m =>
    rw [Point.of_smul, Point.of_smul, Algebra.smul_def, Algebra.smul_def, A.smul_mul E, h]
  | zero => simp
  | add _ _ hx hy => rw [add_smul, smul_add, hx, hy, add_smul]
  | neg _ hx => rw [neg_smul, smul_neg, hx, neg_smul]

variable [SMulCommClass K0 E.R R]

include A

lemma act_scalar (m : E.M) (x : K0) : m • algebraMap K0 R x = algebraMap K0 R x := by
  simpa only [Point.of_smul, A.smul_one E, Algebra.smul_def, mul_one] using
    (smul_comm x (E.of m) (1 : R)).symm

/-- Substitution preserving the coefficients. -/
def actAlg (m : E.M) : R →ₐ[K0] R :=
  { A.act E m with commutes' := A.act_scalar E m }

@[simp] lemma actAlg_apply (m : E.M) (x : R) : A.actAlg E m x = m • x := rfl

instance : SMulCommClass K0 E.R A.Trunc := by
  apply A.onTrunc.commutes_of_scalar E
  intro m x
  rw [← A.truncate_scalar, ← A.equiv_truncate E, A.act_scalar E]

end OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum
