module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveFrame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Packing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.GasLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

/-!
# Scaling of frame operators

Exact dilation symmetry (`Frame.err_scale`, `derr_scale`,
`response_scale`). Gear scaling on physical fields just scales the
argument; the variables have been normalized for precisely this purpose.
No regularity assumed (even in differentiating, since composing with
an invertible dilation is an equivalence on differentiability).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open Gear (scale)
variable {t : ℝ}

namespace Red
variable {g h : Met} {x : X 4}

public theorem christ_scale : christ (scale t g) = t • (fun x => christ g (t • x)) :=
  funext fun _ => chr_scale g t

public theorem ric_scale : ric (scale t g) x = t^2 • ric g (t • x) := by
  suffices hc : curvature (christ (scale t g)) x = t^2 • curvature (christ g) (t • x) by
    ext i j
    simp [ric, hc, Finset.mul_sum]
  ext a b i j
  rw [christ_scale]
  unfold curvature pd
  simp only [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intros; ring

public theorem ein_scale : ein (scale t g) x = t^2 • ein g (t • x) := by
  have hsc : scal (scale t g) x = t^2 * scal g (t • x) := by
    unfold scal Mat.trace
    rw [ric_scale, Finset.mul_sum]
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum, mul_left_comm (t^2)]
    rfl
  unfold ein
  rw [hsc, ric_scale, smul_sub, smul_smul, mul_div_assoc]
  rfl

public theorem E_scale (ht : 0 < t) : E (scale t g) = scale t (E g) := by
  funext x
  change _ = E g (t • x)
  unfold E dens
  rw [ein_scale, len_smul, abs_of_pos ht, Mat.smul_pull, smul_smul]
  rw [mul_pow, mul_assoc (t^2), mul_comm (t^2)]
  rfl

public theorem dE_scale (ht : 0 < t) :
    dE (scale t g) (scale t h) = scale t (dE g h) := by
  have e (c : ℝ) : E (scale t g + c • scale t h) = scale t (E (g+c•h)) := by
    change E (scale t (g+c•h)) = _
    exact E_scale ht
  unfold dE; simp_rw [e]; rfl

public theorem initial_scale {b : Br} : initial (scale t b) = scale t (initial b) := by
  funext x
  change b (t • X.cons 0 x) = b (X.cons 0 (t • x))
  rw [← X.cons_smul, mul_zero]

public theorem pack_scale_dir (ht : 0 < t) (f : GasDir) :
    pack (scale t f) = scale t (pack f) := pack_scale t ht

end Red

namespace Frame
open Red

variable {u v : Frame}

private theorem g_scale : (scale t u).g = scale t u.g := rfl
private theorem a_scale : (scale t u).a = scale t u.a := rfl
private theorem β_scale : (scale t u).β = scale t u.β := rfl
private theorem S_scale : (scale t u).S = scale t u.S := rfl
private theorem b_scale : (scale t u).b = scale t u.b := rfl

public theorem err_scale (ht : 0 < t) :
    (scale t u).err = scale t u.err := by
  simp only [err, g_scale, a_scale, β_scale, S_scale, b_scale]
  rw [E_scale ht, mom_scale, C_scale ht, D_scale ht, tr_scale ht, initial_scale]
  rw [show pack (scale t (initial u.b) - scale t u.β * scale t u.β) =
    scale t (pack (initial u.b - u.β * u.β)) by rw [← pack_scale_dir ht]; rfl]
  rfl

public theorem derr_scale (ht : 0 < t) :
    (scale t u).derr (scale t v) = scale t (u.derr v) := by
  simp only [derr, g_scale, a_scale, β_scale, S_scale, b_scale]
  rw [dE_scale ht, dmom_scale, mom_scale, C_scale ht, dD_scale ht, D_scale ht,
    dtr_scale ht, tr_scale ht, initial_scale]
  rw [show pack (scale t (initial v.b) - 2 * scale t u.β * scale t v.β) =
    scale t (pack (initial v.b - 2 * u.β * v.β)) by rw [← pack_scale_dir ht]; rfl]
  rfl

public theorem response_scale {g₀ : Met} (ht : 0 < t) :
    (scale t u).response (scale t g₀) (scale t v) = scale t (u.response g₀ v) := by
  simp only [response, derr_scale ht]
  have e : Z (scale t g₀) (scale t (u.derr v)).2.1 = scale t (Z g₀ (u.derr v).2.1) := by
    rw [← Z_scale ht]; rfl
  rw [e]; rfl

end Frame

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
