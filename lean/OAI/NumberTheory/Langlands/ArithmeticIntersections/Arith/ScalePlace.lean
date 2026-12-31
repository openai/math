module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-! # Scaling places -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {P Q : R.G}

private theorem form_deg (A : R.Bundle) : A.form.deg = A.deg :=
  R.deg_iso (A.integral_ofRep.liftIso (e := IsoA.refl _) A.integral_toRep)

variable (c : {x : ℝ // 0 < x})

@[simp] theorem Form.scale_deg (L : Form P) :
    (L.scale c).deg = c * L.deg := by
  induction L using Form.induction with
  | _ A => exact (form_deg (A.scale c)).trans (congrArg ((c : ℝ) * ·) (form_deg A).symm)

theorem Form.scale_reframe (L : Form P) (e : IsoA P Q) :
    (L.reframe e).scale c = (L.scale c).reframe e := by
  induction L using Form.induction with
  | _ A =>
    rw [Bundle.reframe_form, ← Bundle.form_scale, ← Bundle.form_scale]
    exact ((A.scale c).reframe_form e).symm

theorem Form.scale_tensor (L : Form P) (M : Form Q) :
    (L.tensor M).scale c = (L.scale c).tensor (M.scale c) := by
  induction L using Form.induction with
  | _ A =>
    induction M using Form.induction with
    | _ B =>
      rw [Bundle.tensor_form]
      exact ((A.scale c).tensor_form (B.scale c)).symm

/-- Place on scaled arithmetic using the *same endpoints*: scales weight by c. -/
def Place.scaleRaw (v : R.Place) (c : {x : ℝ // 0 < x}) : (R.scale c).Place where
  path a := (v.path a).scale c
  weight := c * v.weight
  weight_pos := mul_pos c.2 v.weight_pos
  path_mono := fun _ _ h => (Form.scale_le_scale c _ _).mpr (v.path_mono h)
  path_zero := by rw [v.path_zero]; rfl
  path_add _ _ := by rw [v.path_add, Form.scale_reframe, Form.scale_tensor]; rfl
  path_deg a := (Form.scale_deg c (v.path a)).trans (by rw [v.path_deg, mul_assoc])

/-- Place on scaled arithmetic, preserving weight; scales path time. -/
def Place.scale (v : R.Place) (c : {x : ℝ // 0 < x}) : (R.scale c).Place where
  path a := (v.scaleRaw c).path (a / c)
  weight := v.weight
  weight_pos := v.weight_pos
  path_mono := fun _ _ h => (v.scaleRaw c).path_mono (div_le_div_of_nonneg_right h c.2.le)
  path_zero := by rw [zero_div, (v.scaleRaw c).path_zero]
  path_add _ _ := by rw [add_div, (v.scaleRaw c).path_add]
  path_deg _ := by
    rw [(v.scaleRaw c).path_deg]
    change ↑c * v.weight * _ = _
    rw [mul_comm (c : ℝ), mul_assoc, mul_div_cancel₀ _ c.2.ne']

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
