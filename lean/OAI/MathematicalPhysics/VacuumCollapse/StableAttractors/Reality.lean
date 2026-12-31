module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralDefs

/-!
# Real spaces inside complex ones
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Reality

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The real vector space of fixed points of conjugation. -/
def real (R : Reality E) : Submodule ℝ E where
  carrier := {x | R.conj x = x}
  add_mem' {x y} hx hy := show R.conj (x + y) = _ by rw [map_add, hx, hy]
  zero_mem' := map_zero _
  smul_mem' c x hx := by
    change R.conj ((c : ℂ) • x) = (c : ℂ) • x
    rw [map_smulₛₗ, hx, Complex.conj_ofReal]

variable (R : Reality E)

theorem mem_real {x : E} : x ∈ R.real ↔ R.conj x = x := Iff.rfl

theorem isClosed_real : IsClosed (R.real : Set E) :=
  isClosed_eq R.conj.continuous continuous_id

instance [CompleteSpace E] : CompleteSpace R.real :=
  R.isClosed_real.completeSpace_coe

/-- Conjugation as a real-linear map. -/
def conjR : E →L[ℝ] E where
  toFun := R.conj
  map_add' := map_add _
  map_smul' c x := by
    change R.conj ((c : ℂ) • x) = (c : ℂ) • _
    rw [map_smulₛₗ, Complex.conj_ofReal]
  cont := R.conj.continuous

def reEnd : E →L[ℝ] E :=
  (2 : ℝ)⁻¹ • (1 + R.conjR)

/-- Real part. -/
def re : E →L[ℝ] R.real :=
  R.reEnd.codRestrict R.real fun x => by
    refine R.real.smul_mem (2 : ℝ)⁻¹ (show x + R.conj x ∈ R.real from ?_)
    change R.conj (x + R.conj x) = _
    rw [map_add, R.invol]
    exact add_comm ..

theorem coe_re (x : E) : (R.re x : E) = (2 : ℝ)⁻¹ • (x + R.conj x) := rfl

@[simp] theorem re_coe (x : R.real) : R.re x = x := by
  apply Subtype.ext
  rw [coe_re, R.mem_real.mp x.property, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Imaginary part. -/
def im : E →L[ℝ] R.real :=
  R.re.comp (-Complex.I • (1 : E →L[ℝ] E))

theorem re_add_I_im (x : E) : (R.re x : E) + Complex.I • (R.im x : E) = x := by
  change (R.re x : E) + Complex.I • (R.re (-Complex.I • x) : E) = x
  rw [coe_re, coe_re, map_smulₛₗ, map_neg, Complex.conj_I, neg_neg, smul_comm Complex.I,
    ← smul_add, smul_add Complex.I, smul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
    one_smul, neg_smul, one_smul, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℝ,
    inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

variable (S : Reality F)

/-- Restrict a map respecting conjugation to real spaces. -/
def restrict (L : E →L[ℂ] F) (h : ∀ x, L (R.conj x) = S.conj (L x)) :
    R.real →L[ℝ] S.real :=
  (L.restrictScalars ℝ).restrict fun x hx => by
    change S.conj (L x) = L x
    rw [← h, R.mem_real.mp hx]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Reality
