module

public import Mathlib.Analysis.Quaternion
public import OAI.NumberTheory.Langlands.ED.Physical

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

open scoped Quaternion RealInnerProductSpace


def quat : Label ≃ ℍ where
  toFun q := ⟨q.z.re,q.z.im,-q.w.re,-q.w.im⟩
  invFun q := ⟨⟨q.re,q.imI⟩,⟨-q.imJ,-q.imK⟩⟩
  left_inv q := by dsimp; rw [neg_neg,neg_neg]
  right_inv q := by ext <;> simp

lemma quat_star (q : Label) : quat (star q) = star (quat q) := by
  change quat ⟨conj q.z,-q.w⟩ = _
  ext <;> simp [quat]

lemma quat_mul (x y) : quat (x * y) = quat x * quat y := by
  change quat ⟨x.z*y.z - x.w*conj y.w,x.z*y.w + x.w*conj y.z⟩ = _
  ext <;> simp [quat] <;> ring

lemma halo_quat (q : Label) : q.halo = -2 * (quat q).re := rfl

lemma quat_norm (q) : ‖quat q‖ ^ 2 = ‖q.z‖ ^ 2 + ‖q.w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,Quaternion.inner_def]
  simp [quat,Complex.sq_norm,Complex.normSq_apply]
  ring

lemma unit_iff (q : Label) : q.Unit ↔ ‖quat q‖ = 1 := by
  rw [Label.Unit,← quat_norm]
  constructor
  · intro h
    nlinarith [norm_nonneg (quat q)]
  · intro h
    rw [h,one_pow]

def labelOf (q : ℍ) (h : ‖q‖ = 1) : Labels :=
  ⟨quat.symm q,(unit_iff _).mpr (by rwa [quat.apply_symm_apply])⟩

lemma norm_label (x : Labels) : ‖quat x.val‖ = 1 := (unit_iff _).mp x.property

lemma normalize (q : ℍ) :
    ∃ x : Labels, ‖q‖ • quat x.val = q := by
  by_cases h : q = 0
  · exact ⟨labelOf 1 norm_one, by simp [h]⟩
  refine ⟨labelOf (‖q‖⁻¹ • q) (by simp [norm_smul,h]),?_⟩
  simp [labelOf, smul_smul,h]

end OAI.NumberTheory.Langlands.ED.Physical
