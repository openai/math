module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-! # Rotating from u to v on the sphere

Spatial bisector trick: reflect first through the plane perpendicular
to u, then through the one perpendicular to u+v. When |u|=|v|, sends u
to v. Orthogonal; smooth and orientation-preserving off the exceptional
set (u=0 or v=−u). We use it for steering frames.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat

set_option autoImplicit false

open scoped Entries

variable {x u v : X 3}

-- begin internal

private def mirror (x : X 3) : Mat 3 :=
  one 3 - fun i j => (2 / (x ⬝ᵥ x)) * x i * x j

private lemma dd (hx : x ≠ 0) : x ⬝ᵥ x ≠ 0 := by
  rw [← len_sq_dot]
  exact pow_ne_zero _ (len_ne_zero.mpr hx)

private lemma mirror_zero : mirror 0 = one 3 := by funext i j; simp [mirror]

private lemma mirror_orth (x) : (mirror x).mm (mirror x).tp = one 3 := by
  by_cases h : x = 0
  · simp [h, mirror_zero]
  entries (defs := [mirror]) [dd h]

private lemma mirror_det (hx : x ≠ 0) : (mirror x).det = -1 := by
  entries (defs := [mirror]) [dd hx]

private lemma mirror_smooth (hx : x ≠ 0) : CAt ⊤ mirror x := by
  unfold CAt mirror
  fun_prop (disch := exact dd hx)

private lemma mirror_mv (x) : (mirror x).mv x = -x := by
  by_cases h : x = 0
  · simp [h]
  entries (defs := [mirror]) [dd h]

-- end internal

/-- Orthogonal map sending u to v if they have the same length. -/
def bisector (u v : X 3) : Mat 3 := /-impl-/ (mirror (u + v)).mm (mirror u)

lemma bisector_orth (u v) :
    (bisector u v).mm (bisector u v).tp = one 3 := /-impl-/ by
  rw [bisector, tp_mm, mm_assoc, ← mm_assoc (mirror u), mirror_orth, one_mm, mirror_orth]

lemma bisector_dot (u v x y) :
    (bisector u v).mv x ⬝ᵥ (bisector u v).mv y = x ⬝ᵥ y := /-impl-/ by
  rw [dotProduct_comm, ← dot_tp_mv, ← mm_mv, mm_eq_one_swap (bisector_orth ..), one_mv]

lemma bisector_mv (huv : len u = len v) :
    (bisector u v).mv u = v := /-impl-/ by
  rw [bisector, mm_mv, mirror_mv]
  by_cases h : u + v = 0
  · rw [h, mirror_zero, one_mv]
    exact neg_eq_of_add_eq_zero_right h
  have e : u ⬝ᵥ u = v ⬝ᵥ v := by rw [← len_sq_dot, ← len_sq_dot, huv]
  entries (defs := [mirror]) (gb := 1) [e, dd h]

lemma bisector_self (u) : bisector u u = one 3 := /-impl-/ by
  by_cases h : u = 0
  · simp [h, bisector, mirror_zero]
  entries (defs := [bisector, mirror]) [dd h]

lemma bisector_det (hu : u ≠ 0) (huv : u + v ≠ 0) :
    (bisector u v).det = 1 := /-impl-/ by
  rw [bisector, det_mm, mirror_det hu, mirror_det huv]; norm_num

lemma bisector_smooth (hu : u ≠ 0) (huv : u + v ≠ 0) :
    CAt ⊤ (fun p => bisector p.1 p.2) (u, v) := /-impl-/ by
  unfold bisector
  refine CAt.mm ?_ ?_
  · exact ContDiffAt.comp (g := mirror) (u, v) (mirror_smooth huv)
      (contDiffAt_fst.add contDiffAt_snd)
  · exact ContDiffAt.comp (g := mirror) (u, v) (mirror_smooth hu) contDiffAt_fst

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat
