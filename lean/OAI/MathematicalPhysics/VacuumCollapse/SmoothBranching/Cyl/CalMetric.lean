module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalMirror
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# Chamber metrics

See Za3.1. The physical components in Cartesian coordinates and rescaled
metrics on each of the chamber charts (i shrinking, e expanding annulus, d
expanding disk). This file contains basic definitions and scaling relations;
further modules develop regularity and temporality.

Here we include one more chart: a full expanding chamber, obtained from
the shrinking one by mirror reversal (see `Cal.Mirror`). Like d, it
reaches the second pole; like e, it can be used directly in the overlap.

We keep actual spatial coordinates in a chart, not their stereographic
reparametrizations. The Log is -τ or t, and Frame is the normalized Jacobian
from chart to cylinder (`X`). Future orientation is the positive-q one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Real
open scoped ContDiff Matrix Matrix.Norms.Elementwise

abbrev Fabric := V 4 → EAlg.Ten ℝ

def met (g : Fabric) (x : V 4) : Mat 4 4 := EAlg.mat (g x)

/-- Chamber label. The expanding entry covers both the annular chart
(`.e`) and the full-chamber one. They have the same scaling sign, even
definitionally with an unknown `full`.

The same label type is also used just as a sign parameter. In such
interfaces we use `.e` as standard tag for expansion; this does not
commit to a particular expanding chart. -/
inductive Ch
  | i | expanding (full : Bool) | d

abbrev Ch.e := Ch.expanding false

@[simp] abbrev place : Ch → V 4 → V 4
  | .i => ofI
  | .expanding false => ofE
  | .expanding true => ofBall
  | .d => ofD

def coords : Ch → V 4 → V 4
  | .i => toI
  | .expanding false => toE
  | .expanding true => toBall
  | .d => toD

def dom : Ch → Set (V 4)
  | .i | .expanding false => domI
  | .expanding true | .d => domD

@[simp] def Ch.sgn : Ch → ℝ
  | .i => -1
  | .expanding _ | .d => 1

def scaleLog (c : Ch) (u : V 4) : ℝ := c.sgn * u 0

def frame (c : Ch) (u : V 4) : Mat 4 4 :=
  exp (-(scaleLog c u)) • jacmat (place c) u

def back (c : Ch) (g : Fabric) (u : V 4) : Mat 4 4 :=
  pull (met g (place c u)) (frame c u)

abbrev gi := back .i
abbrev ge := back .e
abbrev gd := back .d

/-- Orientation together with normalized chamber metric. -/
def ori (c : Ch) (g : Fabric) (u : V 4) : Cone 4 :=
  (Cone.ofSlice (met g (place c u))).pull (frame c u)

/-- Cartesian time q temporal. -/
def Good (g : Fabric) : Prop := ∀ x ∈ X, Sliced (met g x)

/-- In addition τ and t temporal in I, E respectively, with ample overlap;
and levels near the stop and cap edges strictly spacelike, future outflow.
In `rear` the covector used is a positive multiple of d(spatial radius). -/
structure Base (g : Fabric) : Prop where
  good : Good g
  tau (u) : rad (sp u) ≤ 0.14 →
    (ori .i g u).temporal (Pi.single 0 1)
  t (u) : rad (sp u) ∈ Icc 0.112 0.14 →
    (ori .e g u).temporal (Pi.single 0 1)
  rear (u) : rad (sp u) ∈ Icc 0.182 0.203 →
    (ori .e g u).temporal (tx 0 (sp u))

/-! ## Chart relations -/

variable {g h : Fabric} {x : V 4}

theorem place_mem (c : Ch) (u : V 4) : place c u ∈ dom c := by
  rcases c with _ | (_ | _) | _
  · exact ofI_mem _
  · exact ofE_mem _
  · exact ofBall_mem _
  · exact ofD_mem _

theorem coords_place (c : Ch) (u : V 4) : coords c (place c u) = u := by
  rcases c with _ | (_ | _) | _
  · exact toI_ofI _
  · exact toE_ofE _
  · exact toBall_ofBall _
  · exact toD_ofD _

theorem place_coords {c : Ch} (hx : x ∈ dom c) : place c (coords c x) = x := by
  rcases c with _ | (_ | _) | _
  · exact ofI_toI hx
  · exact ofE_toE hx
  · exact ofBall_toBall hx
  · exact ofD_toD hx

theorem dom_open (c : Ch) : IsOpen (dom c) := by
  rcases c with _ | (_ | _) | _
  · exact isOpen_domI
  · exact isOpen_domI
  · exact isOpen_domD
  · exact isOpen_domD

theorem dom_subset (c : Ch) : dom c ⊆ X := by
  rcases c with _ | (_ | _) | _
  · exact domI_subset_X
  · exact domI_subset_X
  · exact domD_subset_X
  · exact domD_subset_X

theorem place_ne (c : Ch) (u : V 4) : place c u ≠ 0 := dom_subset c (place_mem _ _)

theorem contDiff_place (c : Ch) : ContDiff ℝ ∞ (place c) := by
  rcases c with _ | (_ | _) | _
  · exact contDiff_ofI
  · exact contDiff_ofE
  · exact contDiff_ofBall
  · exact contDiff_ofD

theorem contDiffAt_coords {c : Ch} (hx : x ∈ dom c) : ContDiffAt ℝ ∞ (coords c) x := by
  rcases c with _ | (_ | _) | _
  · exact contDiffAt_toI hx
  · exact contDiffAt_toE hx
  · exact contDiffAt_toBall hx
  · exact contDiffAt_toD hx

theorem jac_place_det (c : Ch) (u : V 4) : (jacmat (place c) u).det ≠ 0 := by
  have h := jacmat_comp ((contDiffAt_coords (place_mem c u)).differentiableAt (by simp))
    ((contDiff_place c).differentiable (by simp) u)
  rw [show coords c ∘ place c = id from funext (coords_place c), jacmat_id] at h
  intro e
  apply one_ne_zero (α := ℝ)
  rw [← Matrix.det_one (n := Fin 4), h, Matrix.det_mul, e, mul_zero]

theorem scaleLog_shift (c : Ch) (u : V 4) (a : ℝ) :
    scaleLog c (u + tx a 0) = scaleLog c u + c.sgn * a := by
  simp [scaleLog, mul_add]

theorem place_shift (c : Ch) (u : V 4) (a : ℝ) :
    place c (u + tx a 0) = exp (c.sgn * a) • place c u := by
  rw [← tx_sp u, ← tx_add, add_zero]
  rcases c with _ | (_ | _) | _ <;> simp only [place, Ch.sgn, neg_mul, one_mul]
  · exact sub_neg_eq_add (u 0) a ▸ ofI_shift (u 0) (-a) (sp u)
  · exact ofE_shift ..
  · exact ofBall_shift ..
  · exact ofD_shift ..

theorem jac_place_shift (c : Ch) (u : V 4) (a : ℝ) :
    jacmat (place c) (u + tx a 0) = exp (c.sgn * a) • jacmat (place c) u := by
  ext i j
  have h : pd j (place c) (u + tx a 0) = exp (c.sgn * a) • pd j (place c) u := by
    rw [← pd_const_smul, show exp (c.sgn * a) • place c = (fun v => place c (v + tx a 0))
          from funext fun v => (place_shift _ _ _).symm]
    rw [pd, pd, fderiv_comp_add_right]
  exact congrFun h i

theorem frame_shift (c : Ch) (u : V 4) (a : ℝ) :
    frame c (u + tx a 0) = frame c u := by
  rw [frame, scaleLog_shift, jac_place_shift, smul_smul, ← exp_add]
  rw [neg_add, add_assoc, neg_add_cancel, add_zero]
  rfl

theorem frame_det (c : Ch) (u : V 4) : (frame c u).det ≠ 0 := by
  rw [frame, Matrix.det_smul]
  exact mul_ne_zero (by positivity) (jac_place_det _ _)

theorem back_shift (c : Ch) (g : Fabric) (u : V 4) (a : ℝ) :
    back c g (u + tx a 0) = back c (fun x => g (exp (c.sgn * a) • x)) u := by
  rw [back, place_shift, frame_shift]
  rfl

theorem exp_back (c : Ch) (g : Fabric) (u : V 4) :
    exp (2 * scaleLog c u) • back c g u = Coord.pullback (place c) (met g) u := by
  rw [back, frame, pull_smul, smul_smul, sq, ← exp_add, ← exp_add]
  rw [show 2 * scaleLog c u + (-scaleLog c u + -scaleLog c u) = 0 by ring, exp_zero, one_smul]
  rfl

private theorem exp_echo {p : ℕ} (h : Echo p g) (c : Ch) (x : V 4) :
    g (exp (c.sgn * shift p) • x) = g x := by
  cases c <;> simp only [Ch.sgn, neg_mul, one_mul, ← shift_neg, exp_shift]
  · exact h.neg _
  · exact h _
  · exact h _

theorem Echo.back {p : ℕ} (h : Echo p g) (c : Ch) (u : V 4) :
    back c g (u + tx (shift p) 0) = back c g u := by
  rw [back_shift, funext (exp_echo h c)]

theorem Echo.ori {p : ℕ} (h : Echo p g) (c : Ch) (u : V 4) :
    ori c g (u + tx (shift p) 0) = ori c g u := by
  rw [Cyl.ori, place_shift, frame_shift, met, exp_echo h]
  rfl

theorem met_symm (g : Fabric) (x : V 4) : (met g x).IsSymm :=
  EAlg.isSymm_mat _

theorem back_symm (c : Ch) (g : Fabric) (u : V 4) : (back c g u).IsSymm := by
  rw [back, Matrix.IsSymm, ← pull_transpose_metric, met_symm]

/-! ## Linearity -/

theorem back_add (c : Ch) (g h : Fabric) : back c (g + h) = back c g + back c h := by
  funext u
  rw [back, met, Pi.add_apply, map_add, add_pull]
  rfl

theorem back_sub (c : Ch) (g h : Fabric) : back c (g - h) = back c g - back c h := by
  funext u
  rw [back, met, Pi.sub_apply, map_sub, sub_pull]
  rfl

theorem back_smul (c : Ch) (a : ℝ) (g : Fabric) : back c (a • g) = a • back c g := by
  funext u
  rw [back, met, Pi.smul_apply, map_smul, smul_pull]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl
