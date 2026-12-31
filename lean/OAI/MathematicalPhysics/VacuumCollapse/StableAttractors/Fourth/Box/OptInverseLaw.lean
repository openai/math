module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.OptTable
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcAxes

/-!
# Metric from optical null frame

Read off the principal coefficients, in particular in a straight frame (D = ∂t).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Box

set_option autoImplicit false

open Mat Axial

lemma eta_mv (x) : η.mv x = ![-x 1, -x 0, x 2, x 3] := by
  funext i; fin_cases i <;> simp [mv, η]

lemma eta_inv : η.inv = η := by
  apply Mat.inv_eq_left_inv
  apply Mat.ext_mv
  intro x
  rw [mm_mv, eta_mv, eta_mv, one_mv]
  funext i; fin_cases i <;> simp

lemma eta_bil (x y) :
    η.bil x y = -(x 0 * y 1) - x 1 * y 0 + x 2 * y 2 + x 3 * y 3 := by
  rw [bil_eq_dot, eta_mv]
  simp [dotProduct, Fin.sum_univ_four, sub_eq_add_neg]

lemma box_frame {B : Box} (h : B.Valid) {x} (hx : x ∈ B.dom) :
    (B.metric x).pull (B.frame x).tp = η := by
  have e (i) : (B.frame x).tp.mv (axis (X 4) i) = B.fr i x :=
    funext fun _ => mv_axis_apply _ _ _
  funext i j
  rw [← bil_axis_axis ((B.metric x).pull _), pull_bil, e, e, h.norm_fr _ _ _ hx]

variable {B : Box} {x : X 4}

lemma raised (h : B.Valid) (hx : x ∈ B.dom) :
    (B.metric x).inv = η.pull (B.frame x) := by
  have f := box_frame h hx
  have d : (B.frame x).tp.det ≠ 0 := by simpa using h.det_fr _ hx
  rw [← pull_inv_cancel (B.metric x) d, f, inv_pull, eta_inv, Mat.inv_inv d, tp_tp]

lemma frame_entry (h : B.Valid) (hx : x ∈ B.dom) (i j : Fin 4) :
    (B.metric x).inv i j =
      -(B.D x i * B.L x j) - B.L x i * B.D x j +
      B.E 0 x i * B.E 0 x j + B.E 1 x i * B.E 1 x j := by
  rw [raised h hx, ← bil_axis_axis (pull _ _), pull_bil, eta_bil]
  simp only [mv_axis_apply]; rfl

/-- Component formulas in a straight frame. -/
structure InverseLaw (B : Box) (x : X 4) (v : Mat 4) (s : ℝ) : Prop where
  symm : v.Symm
  row (j : Fin 4) : v 0 j = if j = 1 then s * (-(B.lapse x)⁻¹) else 0
  tt : v 1 1 = 2 * (s * (-(B.lapse x)⁻¹)) * B.v x
  ty (i : Fin 2) : v 1 i.succ.succ = s * (-(B.lapse x)⁻¹) * B.shift i x
  yy (i j : Fin 2) : v i.succ.succ j.succ.succ = s * B.gamma i j x

lemma inverse_law (h : B.Valid) (hx : x ∈ B.dom)
    (st : B.D x = axis (X 4) 1) (s : ℝ) :
    InverseLaw B x (s • (B.metric x).inv) s := by
  have ys (i : Fin 2) : B.D x i.succ.succ = 0 := by
    rw [st, axis_apply, ite_eq_right]
    fin_cases i <;> decide
  have nz := (h.L_U x hx).ne'
  have se (i : Fin 2) : screen i = i.succ.succ := by fin_cases i <;> rfl
  constructor <;> simp only [Mat.Symm, Pi.smul_apply, smul_eq_mul, frame_entry h hx]
  · intro i j
    ring
  · intro j
    rw [h.D_U x hx, h.E_U _ x hx, h.E_U _ x hx, st, axis_apply]
    split <;> simp [Box.lapse]
  · rw [h.D_t x hx, h.E_t _ x hx, h.E_t _ x hx]
    unfold Box.v Box.lapse
    field_simp; ring
  · intro i
    rw [h.D_t x hx, h.E_t _ x hx, h.E_t _ x hx, ys, Box.shift, Box.beta, se, ys]
    unfold Box.lapse
    field_simp; ring
  · simp [ys, gamma, Fin.sum_univ_two, se]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Box
