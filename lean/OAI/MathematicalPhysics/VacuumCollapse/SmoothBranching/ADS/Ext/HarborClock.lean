module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllShift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Compact chamber clocks

Exteriors, ADS rattach on clock conventions. Three core-size charts:

* Outside, physical clock, BL-type (horizontal) coordinates. We'll call
  this chart U here.
* Chamber C. Time fast oscillations can use a simple arithmetic in this
  chart. The transition U to C is a screw - a constant dilation of time,
  with an axial rotation at constant speed. We can thus fit a macro
  screw-period (in the compact belt) and a full period.
* EF-type coordinates at the interface with the past construction;
  logarithmic shift. Time here points toward the past, unlike C or U.
  `cap` maps from these coordinates to C; used for radii at least 2.4
  in the chamber.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ax
open scoped ContDiff FastInstances

/-- Time ratio C/U, screw speed per unit of C time, exterior mass used in logarithm. -/
structure HarborClock where
  a : ℝ
  b : ℝ
  mass : ℝ

namespace HarborClock
open SmoothBranching.Extensions
open scoped RealArith

variable (f : HarborClock)

/-- Price limits on the change of clocks. -/
structure Good [Request] [Design] [Moment] : Prop where
  ratio : |f.a - 1| ≤ d ^ (S 510 : ℝ)
  speed : |f.b| ≤ d ^ (S 510 : ℝ)
  mass : |f.mass - 1| ≤ h ^ 2 * d ^ (-(S 330 : ℝ))

def screw (p : V 4) : V 4 :=
  let t := f.a * p 0
  rot (f.b * t) (tx t (sp p))

def unscrew (p : V 4) : V 4 :=
  tx (p 0 / f.a) (sp (rot (-(f.b * p 0)) p))

/-- The past/log part of the clock change (EF→U). -/
def past (p : V 4) : V 4 :=
  tx (-p 0 - efLog f.mass (srad p)) (sp p)

/-- Chamber transition EF→C. -/
def cap (p : V 4) : V 4 := f.screw (f.past p)

def uncap (p : V 4) : V 4 := f.past (f.unscrew p)

lemma Good.a_pos [Request] [Design] [Moment] {f : HarborClock} (hf : f.Good) :
    0 < f.a := by
  have hp : 0 < (S 510 : ℝ) := Nat.cast_pos.mpr (S_pos (by decide))
  rarith [(abs_lt.mp (hf.ratio.trans_lt
    (Real.rpow_lt_one d_pos.le d_lt_one hp))).1]

lemma srad_tx (t : ℝ) (p : V 4) : srad (tx t (sp p)) = srad p := by
  rw [srad, sp_tx]

variable (p : V 4)

lemma rot_time (z : ℝ) (p : V 4) : rot z p 0 = p 0 := rfl

@[simp] lemma screw_time : f.screw p 0 = f.a * p 0 := rfl

@[simp] lemma unscrew_time : f.unscrew p 0 = p 0 / f.a := rfl

lemma cap_time :
    f.cap p 0 = f.a * (-p 0 - efLog f.mass (srad p)) := rfl

@[simp] lemma srad_screw : srad (f.screw p) = srad p := by
  simp only [screw, srad_rot, srad_tx]

@[simp] lemma srad_unscrew : srad (f.unscrew p) = srad p := by
  rw [unscrew, srad_tx, srad_rot]

@[simp] lemma srad_past : srad (f.past p) = srad p :=
  srad_tx _ _

@[simp] lemma srad_cap : srad (f.cap p) = srad p := by
  rw [cap, srad_screw, srad_past]

@[simp] lemma srad_uncap : srad (f.uncap p) = srad p := by
  rw [uncap, srad_past, srad_unscrew]

lemma past_past : f.past (f.past p) = p := by
  rw [past, srad_past, past, tx_zero, sp_tx, neg_sub', neg_neg,
    sub_neg_eq_add, add_sub_cancel_right, tx_sp]

variable {f}

lemma unscrew_screw (ha : f.a ≠ 0) : f.unscrew (f.screw p) = p := by
  rw [unscrew, screw_time, mul_div_cancel_left₀ _ ha]
  simp only [screw, rot_neg_rot, sp_tx, tx_sp]

lemma screw_unscrew (ha : f.a ≠ 0) : f.screw (f.unscrew p) = p := by
  simp only [screw, unscrew, tx_zero, mul_div_cancel₀ _ ha, sp_tx]
  have e : tx (p 0) (sp (rot (-(f.b * p 0)) p)) = rot (-(f.b * p 0)) p :=
    tx_sp (rot (-(f.b * p 0)) p)
  rw [e, rot_rot_neg]

lemma uncap_cap (ha : f.a ≠ 0) : f.uncap (f.cap p) = p := by
  rw [uncap, cap, unscrew_screw _ ha, past_past]

lemma cap_uncap (ha : f.a ≠ 0) : f.cap (f.uncap p) = p := by
  rw [uncap, cap, past_past, screw_unscrew _ ha]

variable (f) {p}

lemma screw_cd : ContDiff ℝ ∞ f.screw :=
  let ht : ContDiff ℝ ∞ (fun p : V 4 => f.a * p 0) :=
    contDiff_const.mul (contDiff_apply ℝ ℝ _)
  contDiff_rot (contDiff_const.mul ht) (ht.tx contDiff_sp)

lemma unscrew_cd : ContDiff ℝ ∞ f.unscrew :=
  let ht : ContDiff ℝ ∞ (fun p : V 4 => p 0) := contDiff_apply ℝ ℝ _
  (ht.div_const _).tx (contDiff_sp.comp
    (contDiff_rot (contDiff_const.mul ht).neg contDiff_id))

lemma past_cd (h : 2 * f.mass < srad p) (hp : 0 < srad p) :
    ContDiffAt ℝ ∞ f.past p :=
  ((contDiff_apply ℝ ℝ _).contDiffAt.neg.sub
    ((efLog_cd h).comp p (contDiffAt_const.prodMk (contDiffAt_srad hp)))).tx
      contDiff_sp.contDiffAt

lemma cap_cd (h : 2 * f.mass < srad p) (hp : 0 < srad p) :
    ContDiffAt ℝ ∞ f.cap p :=
  f.screw_cd.contDiffAt.comp p (f.past_cd h hp)

lemma uncap_cd (h : 2 * f.mass < srad p) (hp : 0 < srad p) :
    ContDiffAt ℝ ∞ f.uncap p :=
  (f.past_cd (by simpa only [srad_unscrew]) (by simpa only [srad_unscrew])).comp p
    f.unscrew_cd.contDiffAt

variable {f}

private lemma det_ne {F G : V 4 → V 4} (h : ∀ x, G (F x) = x)
    (d : ContDiffAt ℝ ∞ F p) (d' : ContDiffAt ℝ ∞ G (F p)) :
    (jacmat F p).det ≠ 0 := by
  intro e
  have k := congrArg Matrix.det (jacmat_comp (d'.differentiableAt (by simp))
    (d.differentiableAt (by simp)))
  rw [show G ∘ F = id from funext h, jacmat_id, Matrix.det_one,
    Matrix.det_mul, e, mul_zero] at k
  exact one_ne_zero k

lemma det_screw (p : V 4) (ha : f.a ≠ 0) : (jacmat f.screw p).det ≠ 0 :=
  det_ne (fun x => unscrew_screw x ha) f.screw_cd.contDiffAt f.unscrew_cd.contDiffAt

lemma det_unscrew (p : V 4) (ha : f.a ≠ 0) : (jacmat f.unscrew p).det ≠ 0 :=
  det_ne (fun x => screw_unscrew x ha) f.unscrew_cd.contDiffAt f.screw_cd.contDiffAt

lemma det_past (h : 2 * f.mass < srad p) (hp : 0 < srad p) :
    (jacmat f.past p).det ≠ 0 :=
  det_ne f.past_past (f.past_cd h hp) (f.past_cd (by rwa [srad_past]) (by rwa [srad_past]))

lemma det_cap (ha : f.a ≠ 0) (h : 2 * f.mass < srad p) (hp : 0 < srad p) :
    (jacmat f.cap p).det ≠ 0 :=
  det_ne (fun x => uncap_cap x ha) (f.cap_cd h hp)
    (f.uncap_cd (by rwa [srad_cap]) (by rwa [srad_cap]))

lemma det_uncap (ha : f.a ≠ 0) (h : 2 * f.mass < srad p) (hp : 0 < srad p) :
    (jacmat f.uncap p).det ≠ 0 :=
  det_ne (fun x => cap_uncap x ha) (f.uncap_cd h hp)
    (f.cap_cd (by rwa [srad_uncap]) (by rwa [srad_uncap]))

lemma screw_polar (f : HarborClock) (p : V 4) :
    f.screw (polar p) =
      polar (vec4 (f.a * p 0) (p 1 + f.b * (f.a * p 0)) (p 2) (p 3)) := by
  rw [screw, polar_zero]
  have ep : tx (f.a * p 0) (sp (polar p)) =
      polar (vec4 (f.a * p 0) (p 1) (p 2) (p 3)) := ext4 rfl rfl rfl rfl
  simp only [ep, ← polar_shiftZ]
  rfl

lemma cap_polar (f : HarborClock) (hp : p ∈ polarDom) :
    f.cap (polar p) =
      let t := f.a * (-p 0 - efLog f.mass (p 2))
      polar (vec4 t (p 1 + f.b * t) (p 2) (p 3)) := by
  have ep : f.past (polar p) =
      polar (vec4 (-p 0 - efLog f.mass (p 2)) (p 1) (p 2) (p 3)) := by
    rw [past, srad_polar hp]
    exact ext4 rfl rfl rfl rfl
  rw [cap, ep, screw_polar]
  rfl

end HarborClock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
