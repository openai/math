module

public import OAI.Analysis.AsymptoticField.Implicit

/-!
# Fiberwise chart costs

A convenience criterion for repeated descents through a three-dimensional
chart (changing spatial coordinates while recording parameters). We do
not need a global chart or even a prescribed open set. Just certify
the positive-order jet bounds and determinant cost at the point; then
one can descend jet control through the chart, losing a fixed power on
the radius but no amplitude.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

public section

namespace AsymptoticField

open Set Function
open scoped Matrix Matrix.Norms.Elementwise FastCol

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]

local notation "box(" r ")" => Set.ofPred (fun v => ‖v‖ ≤ (r))

theorem RegularAt.bijective_fderiv_fiber_of_det {d : ℕ}
    {f : X × AsymptoticVector d → AsymptoticVector d} {p}
    (h : RegularAt f p)
    (hd : (AsymptoticField.jacobianWithin univ (fun x => f (p.1, x)) p.2).det ≠ 0) :
    Bijective (fderiv 𝓡 (fun q => (q.1, f q)) p) :=
  bijective_fderiv_fiber (p := curry f) h.diff (bijective_fderiv_of_det hd)

theorem RegularAt.dirDerivWithin_fiber {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {f : X × Y → Y} {p} (h : RegularAt f p) (v) :
    AsymptoticField.dirDerivWithin univ v (fun q => (q.1, f q)) p =
      (v.1, AsymptoticField.dirDerivWithin univ v f p) := by
  rw [RegularAt.id.fst.cdr.dirDerivWithin_prod h.cdr,
    RegularAt.id.cdr.dirDerivWithin_fst, dirDerivWithin_id_univ]

/-- Chart criterion for jet descent. -/
structure FiberJet (A : ℝ) (f : X × AsymptoticVector3 → AsymptoticVector3)
    (p : X × AsymptoticVector3) : Prop where
  large : 1 ≤ A
  jetNorm : PositiveOrderJetBound box(A⁻¹) f p box(A)
  thick : A⁻¹ ≤ ‖(jacobianWithin univ (fun x => f (p.1, x)) p.2).det‖

namespace FiberJet

variable {A : ℝ} {f : X × AsymptoticVector3 → AsymptoticVector3}
  {p : X × AsymptoticVector3} (h : FiberJet A f p)
include h

theorem pos : 0 < A := zero_lt_one.trans_le h.large

theorem det_ne : (jacobianWithin univ (fun x => f (p.1, x)) p.2).det ≠ 0 :=
  norm_pos_iff.mp ((inv_pos.mpr h.pos).trans_le h.thick)

theorem bij : Bijective (fderiv 𝓡 (fun q => (q.1, f q)) p) :=
  h.jetNorm.reg.bijective_fderiv_fiber_of_det h.det_ne

theorem upper (v) : ‖dirDerivWithin univ v f p‖ ≤ A ^ 2 * ‖v‖ := by
  rw [mul_comm, sq, ← div_inv_eq_mul A]
  exact (h.jetNorm.dirDerivWithin_ball (inv_pos.mpr h.pos) v).norm

theorem norm_jacobianWithin : ‖jacobianWithin univ (fun x => f (p.1, x)) p.2‖ ≤ A ^ 2 := by
  refine (Matrix.norm_le_iff (sq_nonneg A)).mpr (fun i j => ?_)
  rcases p with ⟨p, x⟩
  rw [jacobianWithin_apply, h.jetNorm.reg.dirDerivWithin_right]
  refine (norm_le_pi_norm _ i).trans ((h.upper _).trans ?_)
  simp [Prod.norm_def, norm_asymptoticUnitVec]

theorem norm_inv : ‖(jacobianWithin univ (fun x => f (p.1, x)) p.2)⁻¹‖ ≤ A ^ 5 :=
  (norm_inv_matrix_bound' h.pos h.thick h.norm_jacobianWithin).trans_eq (by ring)

theorem lower_fiber (v : AsymptoticVector3) : ‖v‖ ≤ A ^ 5 * ‖dirDerivWithin univ (0, v) f p‖ := by
  rcases p with ⟨p, x⟩
  rw [← h.jetNorm.reg.dirDerivWithin_right]
  exact norm_le_mul_norm_dirDerivWithin h.det_ne h.norm_inv v

theorem lower (v) : ‖v‖ ≤ A ^ 7 * ‖dirDerivWithin univ v (fun q => (q.1, f q)) p‖ := by
  have ha := h.pos
  rw [h.jetNorm.reg.dirDerivWithin_fiber, Prod.norm_def]
  let r := ‖(v.1, dirDerivWithin univ v f p)‖
  have hr : 0 ≤ r := norm_nonneg _
  have h1 : ‖v.1‖ ≤ r := le_max_left ..
  have h2 : ‖dirDerivWithin univ v f p‖ ≤ r := le_max_right ..
  have hi (n : ℕ) : r ≤ A ^ n * r :=
    le_mul_of_one_le_left hr (one_le_pow₀ h.large)
  refine max_le (h1.trans (hi 7)) ((h.lower_fiber _).trans ?_)
  rw [show A ^ 7 = A ^ 5 * A ^ 2 from pow_add _ 5 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha.le _)
  rw [show ((0 : X), v.2) = v - (v.1, 0) by ext <;> simp, dirDerivWithin, map_sub]
  exact um_sub (h2.trans (hi 2)) ((h.upper _).trans
    (mul_le_mul_of_nonneg_left (by simp [Prod.norm_def]) (sq_nonneg _)))

theorem joint : PositiveOrderJetBound box(A⁻¹) (fun q => (q.1, f q)) p box(A) := by
  have ha : A⁻¹ ≤ A := (inv_le_one_of_one_le₀ h.large).trans h.large
  have hf : PositiveOrderJetBound box(A⁻¹) Prod.fst p box(A) :=
    positiveOrderJetBound_fst (norm_zero.trans_le h.pos.le)
      (fun v hv => (norm_fst_le v).trans (le_trans hv ha))
  exact (hf.prod h.jetNorm).mono (fun v hv =>
    max_le (show ‖v.1‖ ≤ A from hv.1) (show ‖v.2‖ ≤ A from hv.2))

variable [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

/-- Return from chart to physical space. -/
theorem descend {B : ℝ} {g : X × AsymptoticVector3 → E}
    (hg : JetBound box(A⁻¹) (fun q => g (q.1, f q)) p B) :
    JetBound box((A ^ 17)⁻¹) g (p.1, f p) B := by
  have := h.pos
  rw [show (A ^ 17)⁻¹ = (A ^ 9)⁻¹ ^ 2 * A by field_simp]
  refine JetBound.descend_ball
    (f := fun q : X × AsymptoticVector3 => (q.1, f q)) hg h.joint h.bij h.lower this.le
    (by positivity) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ h.large)) ?_
  exact le_of_eq (by field_simp)

end FiberJet
end AsymptoticField

end

end OAI.Analysis
