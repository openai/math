module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Register
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserExteriorCarouselWarp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeSector
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Slot
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

/-!
# The moving exterior and its testing geometry

Geometry of the board for the laser exterior WKB profiles:

* `Board.Axle` packages hypotheses at the fixed scale (see `Mount.API.axle`).
* For a fitted motion, `now` is the exterior restricted to the wedge in the
  new tag. This uses that the chip is away from the holes and solidly
  inside the large cap. On the sector we have exact aligned-coordinate
  identities.
* The fixed and moving test charts satisfy `Warp`: see
  `Axle.warp_cam`, `Axle.warp_rest` and `Axle.warp`.
  Thus for smooth fields expressed in moving coordinates we can run the
  ordinary Eulerian differential operators, with estimates in fixed lenses;
  the same applies at first variation. See the imported Warp file e.g.
  `Warp.ride_iff`, `Warp.j2`, `Warp.raw_linear`.

This file also gives convenient corollaries on unscaled estimates, and
specifies the interpolation API for sound profiles.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped SmoothBranching.Ultra.Grow

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Set Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {θ : Turf}

structure Board.Axle (B : Board θ) : Prop extends B.Porch where
  ref : ∃ g h R, B.M.Built (a := θ.a) ⟨g, h, B.P, R, B.τ.rates, B.frame⟩

theorem Mount.API.axle [Requested] [Keys] [Album.Base] [Port.Control.Base]
    [Ray.Layout] [Plan] [Plan.API] [Mount] [Mount.API] {e}
    (he : Requested.valid e) : (board e).Axle where
  toPorch := Mount.API.porch he
  ref := ⟨_, _, _, (Plan.good he).built⟩

namespace Board

variable {B : Board θ} {l dl : Lilt θ} {x z : Sp}

/-! ## Reference geometry -/

namespace Axle

variable (h : B.Axle)
include h

lemma fleet_core : B.fleet.Core B.D := h.core.geometry

lemma P_pos : 0 < B.P := h.period ▸ h.fleet_core.P_pos

lemma isOpen_D : IsOpen B.D := h.fleet_core.openD

lemma isOpen_E : IsOpen B.E := h.isOpen_D.inter h.fleet_core.exterior_open

lemma step_one : B.fleet.step 1 = tx B.P 0 := by simp [Ray.Fleet.step, h.period]

private lemma per_step (T : Set Sp) (ht : ∀ y ∈ T, ∀ k, y + B.fleet.step k ∈ T) :
    x + tx B.P 0 ∈ T ↔ x ∈ T := by
  rw [← h.step_one]
  exact ⟨fun hx => by simpa only [Ray.Fleet.step_neg, add_neg_cancel_right] using ht _ hx (-1),
    fun hx => ht _ hx 1⟩

lemma D_per (x) : x + tx B.P 0 ∈ B.D ↔ x ∈ B.D :=
  h.per_step _ fun _ => h.fleet_core.perD

lemma E_per (x) : x + tx B.P 0 ∈ B.E ↔ x ∈ B.E :=
  and_congr (h.D_per _) (h.per_step _ fun _ => B.fleet.add_mem_exterior)

/-! ### Charts -/

end Axle

lemma X_time (B : Board θ) (z) : B.X z 0 = z 0 := rfl
lemma unX_time (B : Board θ) (x) : B.unX x 0 = x 0 := rfl

lemma sp_unX (B : Board θ) (x) : sp (B.unX x) = B.tag.coord x := sp_tx ..

namespace Axle

variable (h : B.Axle)
include h

lemma X_cd : ContDiff ℝ ∞ B.X :=
  contDiff_iff_contDiffAt.mpr fun _ => Frame.cd_chart h.frame_cd.contDiffAt

lemma unX_cd : ContDiff ℝ ∞ B.unX :=
  contDiff_iff_contDiffAt.mpr fun _ => Frame.cd_unchart h.frame_cd.contDiffAt (h.frame_ok _)

lemma unX_X (z) : B.unX (B.X z) = z := Frame.unchart_chart (h.frame_ok _)
lemma X_unX (x) : B.X (B.unX x) = x := Frame.chart_unchart (h.frame_ok _)

lemma X_injective : Function.Injective B.X := Function.LeftInverse.injective h.unX_X

lemma tag_X (z) : B.tag.coord (B.X z) = sp z := by rw [← sp_unX, h.unX_X]

lemma X_add (z) : B.X (z + tx B.P 0) = B.X z + tx B.P 0 := by
  simp only [X, Frame.chart, Pi.add_apply, sp_add, tx_zero, sp_tx, h.frame_per _, ← tx_add, add_zero]

lemma unX_add (x) : B.unX (x + tx B.P 0) = B.unX x + tx B.P 0 := by
  apply h.X_injective
  rw [h.X_unX, h.X_add, h.X_unX]

lemma tag_per : Function.Periodic B.tag.coord (tx B.P 0) := fun x => by
  rw [← sp_unX, ← sp_unX, h.unX_add, sp_add, sp_tx, add_zero]

private lemma mem_X_image (U : Set Sp) :
    x ∈ B.X '' U ↔ B.unX x ∈ U :=
  ⟨by rintro ⟨_, hx, rfl⟩; rwa [h.unX_X], fun hx => ⟨_, hx, h.X_unX _⟩⟩

lemma mem_sector : x ∈ B.sector ↔ B.unX x ∈ B.S.domain := h.mem_X_image _
lemma mem_band : x ∈ B.band ↔ B.unX x ∈ B.S.band := h.mem_X_image _

lemma isOpen_sector : IsOpen B.sector := by
  rw [show B.sector = B.unX ⁻¹' B.S.domain from Set.ext fun _ => h.mem_sector]
  exact h.sector_valid.isOpen_domain.preimage h.unX_cd.continuous

private lemma plus_iff (T : Set (V 3)) :
    ((B.unX (x + tx B.P 0)) 0 ∈ B.S.time ∧ sp (B.unX (x + tx B.P 0)) ∈ T) ↔
    ((B.unX x) 0 ∈ B.S.time ∧ sp (B.unX x) ∈ T) := by
  simp only [show B.S.time = Set.univ from rfl, mem_univ, true_and, sp_unX, h.tag_per _]

lemma sector_per (x) : x + tx B.P 0 ∈ B.sector ↔ x ∈ B.sector := by
  rw [h.mem_sector, h.mem_sector]
  exact h.plus_iff _

lemma band_per (x) : x + tx B.P 0 ∈ B.band ↔ x ∈ B.band := by
  rw [h.mem_band, h.mem_band]
  exact and_congr (h.plus_iff _) (not_congr (h.plus_iff _))

lemma flat_per (x) : x + tx B.P 0 ∈ B.flat ↔ x ∈ B.flat :=
  and_congr (h.E_per x) (not_congr (h.band_per x))

omit h in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.band_subset (B : Board θ) : B.band ⊆ B.sector :=
  image_mono sdiff_subset

lemma band_sub : B.band ⊆ B.E := B.band_subset.trans h.sector_sub

/-! ### Space restrictions and small neighborhoods -/

lemma sp_bound (hx : B.M.f x ≤ 2) : ‖sp x‖ ≤ 0.25 := by
  obtain ⟨_, _, _, b⟩ := h.ref
  exact (norm_le_rad _).trans ((b.inside x hx).trans b.ok.small).le

lemma E_sp (hx : x ∈ B.E) : ‖sp x‖ ≤ 0.25 :=
  h.sp_bound ((show B.M.f x < 1 from hx.1.1).le.trans (by norm_num))

lemma chip_sp (hx : x ∈ B.chip) : ‖sp x‖ ≤ 0.25 :=
  h.sp_bound ((show B.M.f x < -2 from (h.chip_sub hx).1).le.trans (by norm_num))

lemma rad_pos : 0 < B.M.rad := by obtain ⟨_, _, _, b⟩ := h.ref; exact b.rad_pos

lemma sector_box : B.S.space ⊆ B.M.box B.tag := by
  intro z hz
  refine ⟨abs_le.mpr ⟨hz.2.1.le, (h.sector_valid.v_lt hz).le.trans ?_⟩, hz.1.le⟩
  have hlo : B.M.lo < 0 := h.sector_valid.lo_neg
  have hz' : B.S.hi ≤ B.M.Z := by
    change B.M.hi + 1 ≤ B.M.hi - B.M.lo + 10
    linarith only [hlo]
  exact mul_le_mul hz.1.le hz' h.sector_valid.hi_pos.le h.sector_valid.R_pos.le

lemma zero_box : 0 ∈ B.M.box B.tag := by
  refine ⟨?_, ?_⟩
  · simpa only [Pi.zero_apply, abs_zero] using
      (neg_neg_iff_pos.mp h.sector_valid.bot_neg).le
  · rw [sp_zero, Frame.Rates.rho_zero]
    exact h.sector_valid.R_pos.le

lemma coord_ne (hx : x ∈ B.D) : B.tag.coord x ≠ 0 := by
  intro he
  have hv := ((B.M.mem_D ..).mp hx).2 (by rw [he, norm_zero]; exact h.rad_pos.le)
  rw [View.v, View.ρ, he, sp_zero, Frame.Rates.rho_zero, zero_mul, Pi.zero_apply] at hv
  exact lt_irrefl _ hv

lemma tiny_sector {x : Hy Sp} (hx : Ev (x ∈ B.D)) (hc : ‖B.tag.coord x‖ ≺ 1) :
    Ev (B.unX x ∈ B.S.domain) := by
  have ht := (show Near (𝓝 0) (B.tag.coord x) from
    near_nhds_iff.mpr (by simpa only [dist_zero_right] using hc)).tendsto
  have hr : B.S.ρ 0 < B.S.R := by
    rw [Sector.ρ, sp_zero, Frame.Rates.rho_zero]; exact h.sector_valid.R_pos
  filter_upwards [hx, ht.eventually ((continuous_apply 0).continuousAt.eventually
      (lt_mem_nhds h.sector_valid.bot_neg)),
    (h.sector_valid.continuous_ρ.continuousAt.tendsto.comp ht).eventually (gt_mem_nhds hr),
    ht.norm.eventually (ge_mem_nhds (by simpa using h.rad_pos))] with _ hx hb hr hc
  refine ⟨trivial, ?_⟩
  rw [B.sp_unX]
  exact ⟨hr, hb, ((B.M.mem_D ..).mp hx).2 hc⟩

lemma tiny_lower {x : Hy Sp} (hx : Ev (x ∈ B.flat)) (hc : ‖B.tag.coord x‖ ≺ 1) :
    Ev (B.unX x ∈ B.S.lower) := by
  filter_upwards [hx, h.tiny_sector (hx.mono fun hx => hx.1.1) hc] with _ hx he
  by_contra hn
  exact hx.2 (h.mem_band.mpr ⟨he, hn⟩)

lemma lamp_chip (hx : B.lamp x = 1) : x ∈ B.chip := by
  by_contra hno
  rw [h.lamp_off hno] at hx
  exact zero_ne_one hx

lemma sector_chip : B.sector ⊆ B.chip :=
  fun _ hx => h.lamp_chip (h.lamp_on (subset_closure hx)).self_of_nhds

lemma X_box_lamp (hz : sp z ∈ B.M.box B.tag) : B.lamp (B.X z) = 1 :=
  (h.lamp_box (by rwa [h.tag_X])).self_of_nhds

lemma X_box_chip (hz : sp z ∈ B.M.box B.tag) : B.X z ∈ B.chip :=
  h.lamp_chip (h.X_box_lamp hz)

end Axle

/-! ## Motion coefficient -/

section Move

variable (B)

def moveL (x : Sp) : Frame.Slot θ.a →L[ℝ] Sp :=
  Frame.linCL (f := fun b => B.lamp x • tx 0 (b.X (B.tag.coord x))) {
    map_add := fun b c => by rw [(Frame.Slot.lin_X _).map_add b c, ← smul_add, ← tx_add, add_zero]
    map_smul := fun s b => by
      rw [(Frame.Slot.lin_X _).map_smul s b]
      symm
      rw [smul_comm, ← tx_smul, mul_zero] }

lemma moveL_apply (x) (b) : B.moveL x b = B.lamp x • tx 0 (b.X (B.tag.coord x)) := rfl

lemma move_eq (s) (x) : B.move s x = B.moveL x (s (x 0)) := by
  rw [move, Frame.chart, moveL_apply, unX_time, sp_unX, sp_tx]

lemma move_time (s) (x) : B.move s x 0 = 0 := by
  simp only [move, Pi.smul_apply, tx_zero, smul_zero]

lemma linear_move : IsLinearMap ℝ B.move where
  map_add _ _ := funext fun _ => by simp only [move_eq, Pi.add_apply, map_add]
  map_smul _ _ := funext fun _ => by simp only [move_eq, Pi.smul_apply, map_smul]

variable {B}

namespace Axle
open SmoothBranching.Extensions

variable (h : B.Axle)
include h

lemma coord_cd : ContDiff ℝ ∞ B.tag.coord := by
  rw [← funext B.sp_unX]
  exact h.unX_cd.sp

lemma moveL_per : Function.Periodic B.moveL (tx B.P 0) := by
  intro x
  exact ContinuousLinearMap.ext fun _ => by
    rw [moveL_apply, h.lamp_per, h.tag_per, moveL_apply]

lemma moveL_off (hx : x ∉ B.chip) : B.moveL x = 0 :=
  ContinuousLinearMap.ext fun _ => by rw [moveL_apply, h.lamp_off hx, zero_smul]; rfl

lemma move_off (s) (hx : x ∉ B.chip) : B.move s x = 0 := by
  rw [move_eq, h.moveL_off hx]
  rfl

lemma moveL_cd : ContDiff ℝ ∞ B.moveL :=
  contDiff_clm_apply_iff.mpr fun b =>
    h.lamp_cd.smul (contDiff_const.tx (b.contDiff_X.comp h.coord_cd))

lemma move_cd {s : ℝ → Frame.Slot θ.a} (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ (B.move s) := by
  rw [funext (B.move_eq s)]
  exact h.moveL_cd.clm_apply (hs.comp (contDiff_apply ℝ ℝ 0))

lemma move_per {s : ℝ → Frame.Slot θ.a} (hs : Function.Periodic s B.P) :
    Function.Periodic (B.move s) (tx B.P 0) := fun x => by
  rw [move_eq, Pi.add_apply, tx_zero, hs, h.moveL_per, move_eq]

end Axle
end Move

/-! ## Fitted motion -/

namespace Fitted

variable (hf : B.Fitted l)
include hf

lemma frame_cd : ContDiff ℝ ∞ l.frame := hf.slots_cd.fst

lemma Z_cd : ContDiff ℝ ∞ l.Z := contDiff_id.add hf.ζ_cd

lemma ξ_time (x) : l.ξ x 0 = 0 := by rw [hf.coord, move_time]

lemma Y_time (x) : l.Y x 0 = x 0 := by
  change x 0 + l.ξ x 0 = _
  rw [hf.ξ_time, add_zero]

lemma Z_time (x) : l.Z x 0 = x 0 := by rw [← hf.Y_time (l.Z x), hf.right]

lemma coord_Y (x) : (B.tagNow l).coord (l.Y x) = B.tag.coord x := by
  change B.tag.coord (l.Z (l.Y x)) = _
  rw [hf.left]

lemma mem_now : x ∈ B.now l ↔ l.Z x ∈ B.E :=
  ⟨by rintro ⟨_, hx, rfl⟩; rwa [hf.left], fun hx => ⟨_, hx, hf.right _⟩⟩

lemma Y_mem_now : l.Y x ∈ B.now l ↔ x ∈ B.E := by rw [hf.mem_now, hf.left]

end Fitted

namespace FitVar

variable (hv : B.FitVar l dl)
include hv

lemma frame_cd : ContDiff ℝ ∞ dl.frame := hv.slots_cd.fst

lemma ξ_time (x) : dl.ξ x 0 = 0 := by rw [hv.coord, move_time]

lemma inv' (hf : B.Fitted l) (x) : dl.ζ x = -fderiv ℝ l.Z x (dl.ξ (l.Z x)) := by
  simpa only [hf.right _] using hv.inv (l.Z x)

end FitVar

namespace LiltProper

variable (hp : B.LiltProper l)
include hp

lemma slots_per : Function.Periodic l.slots B.P :=
  fun t => turns_one.mp (hp.echo.slots t trivial) false

lemma Y_add (x) : l.Y (x + tx B.P 0) = l.Y x + tx B.P 0 := by
  have he : l.ξ (x + tx B.P 0) = _ := turns_one.mp (hp.echo.ξ x trivial) false
  change x + tx B.P 0 + l.ξ _ = _
  rw [he, add_right_comm]; rfl

lemma Z_add (x) : l.Z (x + tx B.P 0) = l.Z x + tx B.P 0 := by
  have he : l.ζ (x + tx B.P 0) = _ := turns_one.mp (hp.echo.ζ x trivial) false
  change x + tx B.P 0 + l.ζ _ = _
  rw [he, add_right_comm]; rfl

end LiltProper

namespace Axle

variable (h : B.Axle)
include h

lemma now_per (hp : B.LiltProper l) (x) : x + tx B.P 0 ∈ B.now l ↔ x ∈ B.now l := by
  rw [hp.fit.mem_now, hp.fit.mem_now, hp.Z_add, h.E_per]

lemma dξ_cd (hv : B.FitVar l dl) : ContDiff ℝ ∞ dl.ξ := by
  rw [hv.coord]
  exact h.move_cd hv.frame_cd

lemma dξ_off (hv : B.FitVar l dl) (hx : x ∉ B.chip) : dl.ξ x = 0 := by
  rw [hv.coord, h.move_off _ hx]

variable (hf : B.Fitted l)
include hf

lemma dζ_cd (hv : B.FitVar l dl) : ContDiff ℝ ∞ dl.ζ := by
  rw [funext (hv.inv' hf)]
  exact ((hf.Z_cd.fderiv_right (by simp)).clm_apply ((h.dξ_cd hv).comp hf.Z_cd)).neg

lemma ξ_cd : ContDiff ℝ ∞ l.ξ := by
  rw [hf.coord]
  exact h.move_cd (hf.frame_cd.sub h.frame_cd)

lemma Y_cd : ContDiff ℝ ∞ l.Y := contDiff_id.add (h.ξ_cd hf)

lemma isOpen_now : IsOpen (B.now l) := by
  rw [show B.now l = l.Z ⁻¹' B.E from Set.ext fun _ => hf.mem_now]
  exact h.isOpen_E.preimage hf.Z_cd.continuous

lemma ξ_per (hs : Function.Periodic l.slots B.P) :
    Function.Periodic l.ξ (tx B.P 0) := by
  rw [hf.coord]
  have he : Function.Periodic l.frame B.P := fun t => congrArg Cusp.Slots.frame (hs t)
  exact h.move_per (he.sub h.frame_per)

lemma Y_add (hs : Function.Periodic l.slots B.P) (x) :
    l.Y (x + tx B.P 0) = l.Y x + tx B.P 0 := by
  change x + tx B.P 0 + l.ξ _ = _
  rw [h.ξ_per hf hs, add_right_comm]; rfl

lemma Z_add (hs : Function.Periodic l.slots B.P) (x) :
    l.Z (x + tx B.P 0) = l.Z x + tx B.P 0 := by
  apply hf.left.injective
  rw [hf.right, h.Y_add hf hs, hf.right]

lemma ξ_off (hx : x ∉ B.chip) : l.ξ x = 0 := by rw [hf.coord, h.move_off _ hx]

lemma Y_off (hx : x ∉ B.chip) : l.Y x = x := by
  change x + _ = _
  rw [h.ξ_off hf hx, add_zero]

lemma Z_off (hx : x ∉ B.chip) : l.Z x = x := by
  apply hf.left.injective
  rw [hf.right, h.Y_off hf hx]

lemma ζ_off (hx : x ∉ B.chip) : l.ζ x = 0 :=
  add_eq_left.mp (show x + l.ζ x = x from h.Z_off hf hx)

lemma dζ_off (hv : B.FitVar l dl) (hx : x ∉ B.chip) : dl.ζ x = 0 := by
  rw [hv.inv' hf, h.Z_off hf hx, h.dξ_off hv hx, map_zero, neg_zero]

lemma Y_chip : l.Y x ∈ B.chip ↔ x ∈ B.chip := by
  apply not_iff_not.mp
  constructor
  · intro hx
    rwa [← hf.left x, h.Z_off hf hx]
  · intro hx
    rwa [h.Y_off hf hx]

lemma Y_iff_of_chip_subset {T : Set Sp} (hT : B.chip ⊆ T) :
    l.Y x ∈ T ↔ x ∈ T := by
  by_cases hx : x ∈ B.chip
  · exact iff_of_true (hT ((h.Y_chip hf).mpr hx)) (hT hx)
  · rw [h.Y_off hf hx]

lemma Y_exterior : l.Y x ∈ B.fleet.exterior ↔ x ∈ B.fleet.exterior :=
  h.Y_iff_of_chip_subset hf fun _ hx => (h.chip_sub hx).2

lemma Y_cap {u : ℝ} (hu : -2 ≤ u) : l.Y x ∈ B.M.cap u ↔ x ∈ B.M.cap u :=
  h.Y_iff_of_chip_subset hf fun y hy =>
    (show B.M.f y < -2 from (h.chip_sub hy).1).trans_le hu

lemma Y_region {u w lo n d} (hu : -2 ≤ u) :
    l.Y x ∈ B.M.region (B.tagNow l) u w lo n d ↔ x ∈ B.M.region B.tag u w lo n d := by
  simp only [Mold.region, mem_ofPred, View.v, View.ρ, hf.coord_Y, hf.Y_time, h.Y_cap hf hu]
  rfl

lemma Y_D {u w} (hu : -2 ≤ u) :
    l.Y x ∈ B.M.D (B.tagNow l) u w ↔ x ∈ B.M.D B.tag u w := by
  unfold Mold.D Mold.dip
  exact h.Y_region hf hu

lemma now_eq : B.now l = B.M.D (B.tagNow l) 1 1 ∩ B.fleet.exterior := by
  ext x
  obtain ⟨y, rfl⟩ := hf.right.surjective x
  rw [hf.Y_mem_now, mem_inter_iff, h.Y_D hf (by norm_num), h.Y_exterior hf]
  rfl

lemma now_sp (hx : x ∈ B.now l) : ‖sp x‖ ≤ 0.25 := by
  rw [h.now_eq hf] at hx
  exact h.sp_bound ((show B.M.f x < 1 from hx.1.1).le.trans (by norm_num))

lemma Y_lamp (hx : B.lamp x = 1) : l.Y x = Frame.chart l.frame (B.unX x) := by
  have he := h.X_unX x
  rw [X, Frame.chart, sp_unX, unX_time] at he
  change x + l.ξ x = _
  rw [hf.coord, move_eq, moveL_apply, hx, one_smul, Pi.sub_apply,
    (Frame.Slot.lin_X _).map_sub (l.frame _) (B.frame _), Frame.chart, sp_unX, unX_time]
  conv => lhs; lhs; rw [← he]
  rw [← tx_add, add_zero, add_sub_cancel]

lemma Y_box (hz : sp z ∈ B.M.box B.tag) :
    l.Y (B.X z) = Frame.chart l.frame z := by
  rw [h.Y_lamp hf (h.X_box_lamp hz), h.unX_X]

lemma Y_sector (hz : z ∈ B.S.domain) :
    l.Y (B.X z) = Frame.chart l.frame z :=
  h.Y_box hf (h.sector_box hz.2)

omit hf in
lemma dξ_box (hv : B.FitVar l dl) (hz : sp z ∈ B.M.box B.tag) :
    dl.ξ (B.X z) = tx 0 (sp (Frame.chart dl.frame z)) := by
  rw [hv.coord, move, h.X_box_lamp hz, h.unX_X, one_smul]

lemma top_sp (hz : z ∈ B.top) : ‖sp (Frame.chart l.frame z)‖ ≤ 0.25 := by
  rw [← h.Y_box hf hz.1]
  exact h.chip_sp ((h.Y_chip hf).mpr (h.X_box_chip hz.1))

lemma now_ne (hx : x ∈ B.now l) : sp x ≠ (l.frame (x 0)).X 0 := by
  intro he
  have hb : sp (tx (x 0) 0) ∈ B.M.box B.tag := by rw [sp_tx]; exact h.zero_box
  have hy : l.Y (B.X (tx (x 0) 0)) ∈ B.now l := by
    rwa [h.Y_box hf hb, Frame.chart_tx, ← he, tx_sp]
  exact h.coord_ne (hf.Y_mem_now.mp hy).1 (by rw [h.tag_X, sp_tx])

end Axle

end Board

/-! ## Jets of fixed changes -/

attribute [local irreducible] AllJetAt

variable {P R : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
variable {β : Budget} {w : Hy ℝ} {B : Board θ} {x z : Hy Sp} {C : ℝ}

lemma periodic_jet (β : Budget) {f : Sp → R} (hc : ContDiff ℝ ∞ f) {T : ℝ}
    (hp : Function.Periodic f (tx T 0)) (hT : 0 < T) (hx : Ev (‖sp x‖ ≤ C)) :
    AllJetAt β 1 f x := by
  choose k hk using fun t => (existsUnique_add_zsmul_mem_Ico hT t 0).exists
  let a : Hy Sp := k (x 0) • tx T 0
  have hu : Ev (‖a + x‖ ≤ max T C) := by
    filter_upwards [hx] with i hx
    rw [add_comm, ← tx_sp (x + a), norm_tx]
    apply max_le_max
    · change ‖x 0 + k (x 0) • T‖ ≤ T
      rw [Real.norm_of_nonneg (hk (x 0)).1]
      simpa using (hk (x 0)).2.le
    · have ha : sp a = 0 := show k (x 0) • sp (tx T 0) = 0 from by rw [sp_tx, smul_zero]
      rwa [sp_add, ha, add_zero]
  obtain ⟨y, hy⟩ := exists_near_of_norm_le hu
  refine (AllJetAt.comp_add_left a (.of_near hc.contDiffAt hy)).congr ?_
  exact .of_forall (.of_forall fun y => by
    change f y = f (a + y); rw [add_comm]; exact (hp.zsmul _ _).symm)

lemma periodic_shift_jet (β : Budget) {F : Sp → Sp} (hc : ContDiff ℝ ∞ F) {T : ℝ}
    (hp : ∀ y, F (y + tx T 0) = F y + tx T 0) (hT : 0 < T) (hx : Ev (‖sp x‖ ≤ C)) :
    AllJetAt β 1 (fun y => F y - F x) x := by
  have h : AllJetAt β 1 (fun y => F y - y) x :=
    periodic_jet β (hc.sub contDiff_id) (fun y => by simp only [hp, add_sub_add_right_eq_sub]) hT hx
  refine ((h.sub (.const h.val)).add Ride.centered_id).congr ?_
  exact .of_forall (.of_forall fun y => by
    change F y - F x = (F y - y) - (F x - x) + (y - x)
    abel)

namespace Board.Axle

variable (h : B.Axle)
include h

lemma X_jet (β : Budget) (hz : Ev (‖sp z‖ ≤ C)) :
    AllJetAt β 1 (fun y => B.X y - B.X z) z :=
  periodic_shift_jet β h.X_cd h.X_add h.P_pos hz

lemma unX_jet (β : Budget) (hx : Ev (‖sp x‖ ≤ C)) :
    AllJetAt β 1 (fun y => B.unX y - B.unX x) x :=
  periodic_shift_jet β h.unX_cd h.unX_add h.P_pos hx

lemma coord_jet (β : Budget) (hx : Ev (‖sp x‖ ≤ C)) : AllJetAt β 1 B.tag.coord x :=
  periodic_jet β h.coord_cd h.tag_per h.P_pos hx

private lemma chip_jet {f : Sp → R} (hc : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (tx B.P 0)) (ho : ∀ x ∉ B.chip, f x = 0) :
    AllJetAt β 1 f x := by
  by_cases hx : Ev (x ∈ B.chip)
  · exact periodic_jet β hc hp h.P_pos (hx.mono fun hx => h.chip_sp hx)
  refine AllJetAt.zero.congr ?_
  filter_upwards [ev_not.mpr hx] with i hx
  exact Filter.mem_of_superset (h.closed.isOpen_compl.mem_nhds hx) (fun y => ho y)

lemma moveL_jet (β : Budget) (x : Hy Sp) : AllJetAt β 1 B.moveL x :=
  h.chip_jet h.moveL_cd h.moveL_per fun _ => h.moveL_off

lemma lamp_jet (β : Budget) (x : Hy Sp) : AllJetAt β 1 B.lamp x :=
  h.chip_jet h.lamp_cd h.lamp_per fun _ => h.lamp_off

lemma X_ride (hz : Ev (z ∈ B.S.domain)) : Ride β w 1 (fun _ => B.X) z :=
  Ride.of_inverse (.stationary (h.X_jet _ (hz.mono fun hz => (h.sector_valid.norm_lt hz.2).le)))
    (h.unX_jet _ (hz.mono fun hz => h.E_sp (h.sector_sub ⟨_, hz, rfl⟩)))
    (.of_forall (.of_forall h.unX_X))

/-! ## Lens geometry -/

lemma r_pos {ℓ : Lens} (he : B.Uses ℓ) : 0 < ℓ.r := by
  rcases he with (⟨_, _, rfl⟩|⟨_, hz, rfl⟩)
  · exact zero_lt_one
  · exact h.sector_valid.ρ_pos hz

lemma r_le {ℓ : Lens} (he : B.Uses ℓ) : ℓ.r ≤ 1 := by
  rcases he with (⟨_, _, rfl⟩|⟨_, hz, rfl⟩)
  · exact le_rfl
  · exact (h.sector_valid.ρ_lt_one_band hz).le

lemma cam_cd {ℓ : Lens} (he : B.Uses ℓ) : ContDiff ℝ ∞ ℓ.cam := by
  rcases he with (⟨_, _, rfl⟩|⟨z, _, rfl⟩)
  · exact contDiff_id
  · exact h.X_cd.comp (B.S.contDiff_zoom z)

variable {ℓ : Hy Lens}

lemma r_bound (he : Ev (B.Uses ℓ)) : ℓ.r ≲ 1 :=
  .of_le (he.mono fun e => (h.r_pos e).le) (he.mono fun e => h.r_le e)

lemma r_tiny (he : Ev (B.Uses ℓ)) (hr : ℓ.r ≺ 1) : ‖B.tag.coord ℓ.x‖ ≺ 1 := by
  have ht := (near_zero_iff.mpr hr).tendsto
  have hc : Near (𝓝 0) (B.tag.coord ℓ.x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hw := (h.sector_valid.weights.weight i).1
    have hg := (ht.rpow_const (.inr hw.le)).mul_const (max B.S.hi (-B.S.lo))
    rw [Real.zero_rpow hw.ne', zero_mul] at hg
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [he, ht.eventually (gt_mem_nhds zero_lt_one)] with j hj hr
    rcases hj with (⟨_, _, hj⟩|⟨z, hz, hj⟩)
    · change ℓ.r < 1 at hr
      rw [hj] at hr; exact (lt_irrefl (1:ℝ) hr).elim
    rw [hj, focus_x, h.tag_X, Real.norm_eq_abs, ← Frame.Rates.scale_apply]
    exact h.sector_valid.abs_band hz i
  simpa only [dist_zero_right] using near_nhds_iff.mp hc

lemma r_lower (he : Ev (B.Uses ℓ)) (hc : 1 ≲ ‖B.tag.coord ℓ.x‖) : 1 ≲ ℓ.r := by
  by_contra hr
  exact h.r_tiny he hr hc

lemma zoom_ride (hz : Ev (z ∈ B.S.band)) :
    Ride β w (B.S.ρ (sp z))⁻¹ (fun _ => B.S.zoom z) 0 := by
  have hi : Ev (1 ≤ (B.S.ρ (sp z))⁻¹) := hz.mono fun hz =>
    (one_le_inv₀ (h.sector_valid.ρ_pos hz)).mpr (h.sector_valid.ρ_lt_one_band hz).le
  refine Ride.affine (L := B.S.r.scaleL (B.S.ρ (sp z))) (M := B.S.r.scaleL (B.S.ρ (sp z))⁻¹)
    z (β.of_bound (.of_le (.of_forall (norm_nonneg _)) ?_))
    (β.of_bound (.of_le (.of_forall (norm_nonneg _)) ?_)) ?_
    (β.of_bound (.of_le (.of_forall zero_le_one) hi))
  · exact hz.mono fun hz => (h.sector_valid.weights.norm_scaleL (h.sector_valid.ρ_pos hz)).trans
      (max_le (h.sector_valid.ρ_lt_one_band hz).le le_rfl)
  · exact hi.mono fun hi => (h.sector_valid.weights.norm_scaleL (zero_lt_one.trans_le hi)).trans
      (max_le le_rfl hi)
  · exact hz.mono fun hz =>
      ContinuousLinearMap.ext (B.S.r.scaleL_scaleL_inv (h.sector_valid.ρ_pos hz))

lemma focus_ride (hz : Ev (z ∈ B.S.band)) :
    Ride β w (B.S.ρ (sp z))⁻¹ (fun _ => B.cam z) 0 := by
  simpa only [mul_one] using!
    (h.X_ride (z := B.S.zoom z 0) (by simpa using hz.left)).comp (h.zoom_ride hz (β := β) (w := w))

omit h in
private lemma ride_shift {ℓ' : Hy Lens}
    (h : Ride β w ℓ.r⁻¹ (fun _ => ℓ.cam) ℓ.dot)
    (he : Ev (ℓ' = ℓ)) : Ride β w ℓ'.r⁻¹ (fun _ => ℓ'.cam) ℓ'.dot := by
  have hx : Ev (ℓ.dot = ℓ'.dot) := he.mono fun e => congrArg _ e.symm
  have hr : ℓ.r⁻¹ ≲[β] ℓ'.r⁻¹ :=
    β.of_bound (.of_abs_le (he.mono fun e => by rw [e]))
  have hg := (h.congr_point hx).mono hr
  obtain ⟨L, hL, hL'⟩ := hg.inverse
  refine ⟨hg.one, hg.centered.congr ?_, L, hL, ?_⟩
  · filter_upwards [he] with i e; rw [e]
  · filter_upwards [he, hL'] with i e g; rwa [e] at g ⊢

lemma cam_ride (he : Ev (B.Uses ℓ)) : Ride β w ℓ.r⁻¹ (fun _ => ℓ.cam) ℓ.dot := by
  rcases split_uses he with (⟨x, -, he⟩|⟨_, hz, he⟩) <;> refine ride_shift ?_ he
  · simp only [Lens.flat, inv_one]
    exact Ride.of_inverse (.stationary Ride.centered_id) (Z := id)
      Ride.centered_id (.of_forall (.of_forall fun _ => rfl))
  exact h.focus_ride hz

lemma warp_cam (β : Budget) (w : Hy ℝ) (p : Hy P) (he : Ev (B.Uses ℓ)) :
    Warp β w ℓ.r⁻¹ (fun _ _ => ℓ.cam) p ℓ.dot :=
  .of_ride (h.cam_ride he)

variable [FiniteDimensional ℝ P] {p : Hy P} {U : Set P} {l dl : Hy (P → Lilt θ)}

lemma warp_rest (w : Hy ℝ) (hm : B.Motion β U l) (hp : Ev (p ∈ U)) (he : Ev (B.Uses ℓ)) :
    Warp β w ℓ.r⁻¹ (fun _ q => (l q).Y ∘ ℓ.cam) p ℓ.dot := by
  simpa only [mul_one] using (hm.warp_stationary hp _).comp (h.warp_cam β w p he)

lemma warp (hm : B.Motion β U l) (hp : Ev (p ∈ U)) (he : Ev (B.Uses ℓ))
    (hv : AllJetAt β w (fun u => (dl u.1).ξ u.2) (p, ℓ.x)) :
    Warp β w ℓ.r⁻¹ (ℓ.ride l dl) p ℓ.dot := by
  simpa only [mul_one] using!
    (hm.warp_tangent hp (v := fun q => (dl q).ξ) hv).comp (h.warp_cam β w p he)

end Board.Axle

/-! ## Exponential fee -/

private lemma near_of_bounded {x : Hy ℝ} (hx : x ≲ 1) : ∃ a, Near (𝓝 a) x := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp hx
  exact exists_near_of_norm_le hC

lemma rate_bound (P : ℝ) {z : Hy ℂ} (hz : ‖z‖ ≐ 1) : rate P z ≲ 1 := by
  obtain ⟨a, ha⟩ := near_of_bounded hz.1
  have hn : a ≠ 0 := fun h => near_zero_iff.mp (h ▸ ha) hz.2
  exact .of_big (((ha.tendsto.log hn).div_const P).isBigO_one _)

lemma fare_comparable_of_rate {P : ℝ} {z : Hy ℂ} (hz : rate P z ≲ 1)
    {t u : Hy ℝ} (ht : t - u ≲ 1) : fare P z t ≐ fare P z u := by
  obtain ⟨a, ha⟩ := near_of_bounded (x := rate P z * (t-u)) (by ugrow [hz, ht])
  have hf := (ha.map (Real.continuous_exp.tendsto _)).tendsto
  have hd : fare P z (t-u) ≐ 1 := by
    refine ⟨.of_big (hf.isBigO_one _), ?_⟩
    by_contra hn
    exact Real.exp_ne_zero _ (tendsto_nhds_unique hf (near_zero_iff.mpr hn).tendsto)
  have he : Ev (fare P z t = fare P z u * fare P z (t-u)) :=
    .of_forall (by intro; rw [← fare_add, add_sub_cancel])
  ugrow [hd, he]

lemma fare_comparable (P : ℝ) {z : Hy ℂ} (hz : ‖z‖ ≐ 1)
    {t u : Hy ℝ} (ht : t - u ≲ 1) : fare P z t ≐ fare P z u :=
  fare_comparable_of_rate (rate_bound P hz) ht

lemma Board.fee_comparable (B : Board θ) {z : Hy ℂ} (hz : ‖z‖ ≐ 1)
    {x y : Hy Sp} (ht : ‖x - y‖ ≲ 1) : B.fee z x ≐ B.fee z y :=
  fare_comparable _ hz ((Bound.of_abs_le (.of_forall
    (fun [UIdx] => (norm_le_pi_norm (x-y) 0).trans (le_abs_self _)))).trans ht)

end

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior
open Filter Topology SmoothBranching.Ultra Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Function
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Unscaled jets

For example, to estimate a field in current spacetime:

1. Unscale its aligned estimates (`Axle.sound_jet`, etc.). These are estimates on
the field composed with the moving chart.
2. Compose with the inverse chart (`Motion.euler`).

`Motion.euler_d` similarly works for variations; allow one extra derivative of
the base field, so as to pass back from the followed variation.
-/

namespace Board

variable {P R : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
variable {θ : Turf} {B : Board θ} {β : Budget} {U : Set P} {p : Hy P} {x : Hy Sp}
  {t a a' w : Hy ℝ} {k : ℕ} {z : Hy ℂ} {d : ℝ} {f u : Hy (P → Sp → R)}

lemma SoftOn.sound_sub (hf : B.SoftOn β a z U d f u) (hu : B.All β a z U u) :
    B.Sound β a z U d (f - u) :=
  ⟨fun p hp x hx => (hf.flat p hp x hx).sub (hu p hp x), hf.band⟩

lemma exists_lens (hx : Ev (x ∈ B.E)) :
    ∃ ℓ : Hy Lens, Ev (B.Uses ℓ) ∧ Ev (ℓ.x = x) := by
  simpa only [ev_exists, ev_and] using hx.mono fun hx => exists_uses hx

namespace Axle

variable (h : B.Axle)
include h

private lemma unscale {ℓ : Hy Lens} (he : Ev (B.Uses ℓ)) (hx : Ev (ℓ.x = x))
    (hc : 1 ≲ ‖B.tag.coord x‖ ∨ (k:ℝ) ≤ d) :
    a * (B.fee z ℓ.x * ℓ.r ^ d) * ℓ.r⁻¹ ^ k ≲[β] a * B.fee z x := by
  apply β.of_bound
  have hr := h.r_bound he
  have hp := he.mono fun e => h.r_pos e
  have hf : Ev (B.fee z ℓ.x = B.fee z x) := hx.mono (congrArg _)
  have heq : Ev (a * (B.fee z ℓ.x * ℓ.r ^ d) * ℓ.r⁻¹ ^ k =
      a * B.fee z x * (ℓ.r ^ (d-k))) := by
    filter_upwards [hp, hf] with i hp hf
    rw [hf, Real.rpow_sub hp, Real.rpow_natCast, div_eq_mul_inv, inv_pow]; ring
  suffices hh : ℓ.r ^ (d-k) ≲ 1 by ugrow [heq, hh]
  rcases hc with hc|hc
  · have hl := h.r_lower he (hc.trans (.of_abs_le (hx.mono fun e => by rw [e])))
    obtain ⟨r, g⟩ := near_of_bounded hr
    have hn : r ≠ 0 := fun e => near_zero_iff.mp (e ▸ g) hl
    exact .of_big ((g.tendsto.rpow_const (.inl hn)).isBigO_one _)
  · refine Bound.of_abs_le ?_
    filter_upwards [he] with i e
    rw [abs_of_nonneg (Real.rpow_nonneg (h.r_pos e).le _), abs_one]
    exact Real.rpow_le_one (h.r_pos e).le (h.r_le e) (sub_nonneg.mpr hc)

variable [FiniteDimensional ℝ P]

lemma sound_jet (hf : B.Sound β a z U d f) (hp : Ev (p ∈ U)) (hx : Ev (x ∈ B.E))
    (k : ℕ) (hc : 1 ≲ ‖B.tag.coord x‖ ∨ (k:ℝ) ≤ d) :
    JetAt β k (a * B.fee z x) (uncurry f) (p, x) := by
  obtain ⟨ℓ, he, hx⟩ := exists_lens hx
  exact (((h.warp_cam β 1 p he).raw_base (hf.uses hp he) k).mono
    (h.unscale he hx hc)).congr_point (hx.mono (congrArg _))

lemma soundA_jet {f : Hy (P → Pad → R)} (hf : B.SoundA β a z U d f)
    (hp : Ev (p ∈ U)) (hx : Ev (x ∈ B.E)) (t : Hy ℝ)
    (k : ℕ) (hc : 1 ≲ ‖B.tag.coord x‖ ∨ (k:ℝ) ≤ d) :
    JetAt β k (a * B.fee z x) (uncurry f) (p, x, t) := by
  obtain ⟨ℓ, he, hx⟩ := exists_lens hx
  exact ((((h.warp_cam β 1 p he).pad t).raw_base (g := f) (hf.uses hp he t) k).mono
    (h.unscale he hx hc)).congr_point (hx.mono (congrArg (fun y => (p, y, t))))

lemma soft_jet (hf : B.SoftOn β a z U d f u) (hu : B.All β a z U u)
    (hp : Ev (p ∈ U)) (hx : Ev (x ∈ B.E))
    (k : ℕ) (hc : 1 ≲ ‖B.tag.coord x‖ ∨ (k:ℝ) ≤ d) :
    JetAt β k (a * B.fee z x) (uncurry f) (p, x) := by
  refine ((h.sound_jet (hf.sound_sub hu) hp hx k hc).add (hu p hp x k)).congr ?_
  exact .of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm)

end Axle

namespace Motion

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y Z v : Hy (P → X → X)} {F G : Hy (P → X → R)} {y x : Hy X}

private structure Back (β : Budget) (Y Z : Hy (P → X → X)) (p : Hy P) (x y : Hy X) : Prop where
  eq : Ev (Z p y = x)
  inv : Ev (∀ᶠ u in 𝓝 (p, y), Y u.1 (Z u.1 u.2) = u.2)
  jet : AllJetAt β 1 (fun u => (u.1, Z u.1 u.2) - (p, Z p y)) (p, y)

private lemma Back.pull (h : Back β Y Z p x y) (hf : JetAt β k a (uncurry F) (p, x)) :
    JetAt β k a (fun u => F u.1 (Z u.1 u.2)) (p, y) :=
  (hf.congr_point (h.eq.mono fun he => congrArg (Prod.mk p) he.symm)).comp_centered (g := uncurry F)
    (f := fun u : P × X => (u.1, Z u.1 u.2)) (h.jet k) (.const k)

private lemma Back.euler (h : Back β Y Z p x y)
    (hf : JetAt β k a (fun u => F u.1 (Y u.1 u.2)) (p, x)) :
    JetAt β k a (uncurry F) (p, y) :=
  (h.pull (F := fun q => F q ∘ Y q) hf).congr
    (h.inv.mono fun hi => hi.mono fun u hu => congrArg (F u.1) hu.symm)

private lemma Back.tangent (h : Back β Y Z p x y)
    (hf : JetAt β (k+1) a (fun u => F u.1 (Y u.1 u.2)) (p, x))
    (hg : JetAt β k a' (fun u => along (Y u.1) (v u.1) (F u.1) (G u.1) u.2) (p, x))
    (hv : JetAt β k w (uncurry v) (p, x))
    (ha : a * w ≲[β] a') :
    JetAt β k a' (uncurry G) (p, y) := by
  have hf' := h.euler hf
  have hv' := (h.pull hv).map (.inr ℝ P X)
  refine ((h.pull (F := fun q => along (Y q) (v q) (F q) (G q)) hg).sub
    ((hf'.fderiv.clm_apply hv' (.const k)).mono ha)).congr ?_
  filter_upwards [hf'.cd, h.inv] with i hc hi
  filter_upwards [hc.eventually (by simp), hi] with u hd hu
  have he : HasFDerivAt (F u.1) _ u.2 := (hd.differentiableAt (by simp)).hasFDerivAt.comp
    (g := uncurry F) (f := fun z => (u.1, z)) u.2
    ((hasFDerivAt_const u.1 u.2).prodMk (hasFDerivAt_id _))
  simp only [along, hu, he.fderiv]
  exact (add_sub_cancel_right ..).symm

end

variable {l dl : Hy (P → Lilt θ)} (hm : B.Motion β U l) (hp : Ev (p ∈ U))
include hm hp

private lemma back (x : Hy Sp) :
    Back β (fun q => (l q).Y) (fun q => (l q).Z) p x ((l p).Y x) where
  eq := (hm.fit.and hp).mono fun ⟨h, hp⟩ => (h p hp).left x
  inv := (hm.fit.and hp).mono fun ⟨h, hp⟩ =>
    (continuousAt_fst.eventually (hm.isOpen.mem_nhds hp)).mono fun _ hq => (h _ hq).right _
  jet := centered_Y (f := fun q => (l q).ζ) (hm.jet_ζ hp _)

lemma euler (hf : JetAt β k a (fun u => f u.1 ((l u.1).Y u.2)) (p, x)) :
    JetAt β k a (uncurry f) (p, (l p).Y x) :=
  (hm.back hp x).euler hf

lemma euler_d {g : Hy (P → Sp → R)}
    (hf : JetAt β (k+1) a (fun u => f u.1 ((l u.1).Y u.2)) (p, x))
    (hg : JetAt β k a' (fun u => (l u.1).follow (dl u.1) (f u.1) (g u.1) u.2) (p, x))
    (hv : JetAt β k w (fun u => (dl u.1).ξ u.2) (p, x))
    (ha : a * w ≲[β] a') :
    JetAt β k a' (uncurry g) (p, (l p).Y x) :=
  (hm.back hp x).tangent (v := fun q => (dl q).ξ) hf hg hv ha

omit hm hp in
private lemma lift_angle {g : Hy (P × Sp → R)}
    (h : JetAt β k a g (p, x)) (t : Hy ℝ) :
    JetAt β k a (fun u => g (u.1, u.2.1)) (p, x, t) := by
  have hz := Ride.centered_id (β := β) (x := (p, x, t)) k
  exact h.comp_centered (f := fun u : P × Pad => (u.1, u.2.1))
    (hz.fst.prodMk hz.snd.fst) (.const k)

private lemma backA (x : Hy Sp) (t : Hy ℝ) :
    Back β (fun q => (l q).YA) (fun q => Prod.map (l q).Z id) p (x, t) ((l p).Y x, t) where
  eq := (hm.back hp x).eq.mono fun h => Prod.ext h rfl
  inv := (hm.fit.and hp).mono fun ⟨h, hp⟩ =>
    (continuousAt_fst.eventually (hm.isOpen.mem_nhds hp)).mono
      fun _ hq => Prod.ext ((h _ hq).right _) rfl
  jet k := by
    have hz := lift_angle ((hm.back hp x).jet k) t
    exact hz.fst.prodMk (hz.snd.prodMk
      (Ride.centered_id (β := β) (x := (p, (l p).Y x, t)) k).snd.snd)

lemma eulerA {f : Hy (P → Pad → R)}
    (hf : JetAt β k a (fun u => f u.1 ((l u.1).YA u.2)) (p, x, t)) :
    JetAt β k a (uncurry f) (p, (l p).Y x, t) :=
  (hm.backA hp x t).euler hf

lemma eulerA_d {f g : Hy (P → Pad → R)}
    (hf : JetAt β (k+1) a (fun u => f u.1 ((l u.1).YA u.2)) (p, x, t))
    (hg : JetAt β k a' (fun u => (l u.1).followA (dl u.1) (f u.1) (g u.1) u.2) (p, x, t))
    (hv : JetAt β k w (fun u => (dl u.1).ξ u.2) (p, x))
    (ha : a * w ≲[β] a') :
    JetAt β k a' (uncurry g) (p, (l p).Y x, t) :=
  (hm.backA hp x t).tangent (v := fun q => (dl q).ξA) hf hg
    ((lift_angle hv t).map (.inl ℝ Sp ℝ)) ha

end Motion
end Board

/-! ## Interpolation -/

open Metric

/-- Interpolation at all used lenses (and with the extra angle).
An improvement by a negligible factor in values yields such an improvement
in the full estimates. -/
class CarouselAPI : Prop where
  sound_interp
    {P R : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    {θ : Turf} {B : Board θ} {β : Budget} {z : Hy ℂ} {r d : ℝ}
    {f : Hy (P → Sp → R)}
    (h : B.Axle) (hz : ‖z‖ ≐ 1) (hr : 0 < r)
    (hf : B.Sound β 1 z (ball 0 r) d f)
    (hv : ∀ p : Hy P, Ev (p ∈ ball 0 r) → ∀ ℓ : Hy Lens, Ev (B.Uses ℓ) →
      ‖f p ℓ.x‖ ≺[β] B.fee z ℓ.x * ℓ.r ^ d) :
    ∃ A : Hy ℝ, Ev (0 < A) ∧ A ≺[β] 1 ∧ B.Sound β A z (ball 0 r) d f

  soundA_interp
    {P R : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    {θ : Turf} {B : Board θ} {β : Budget} {z : Hy ℂ} {r d : ℝ}
    {f : Hy (P → Pad → R)}
    (h : B.Axle) (hz : ‖z‖ ≐ 1) (hr : 0 < r)
    (hf : B.SoundA β 1 z (ball 0 r) d f)
    (hv : ∀ p : Hy P, Ev (p ∈ ball 0 r) → ∀ ℓ : Hy Lens, Ev (B.Uses ℓ) → ∀ t : Hy ℝ,
      ‖f p (ℓ.x, t)‖ ≺[β] B.fee z ℓ.x * ℓ.r ^ d) :
    ∃ A : Hy ℝ, Ev (0 < A) ∧ A ≺[β] 1 ∧ B.SoundA β A z (ball 0 r) d f

namespace Board.Axle

export CarouselAPI (sound_interp soundA_interp)
end Board.Axle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
