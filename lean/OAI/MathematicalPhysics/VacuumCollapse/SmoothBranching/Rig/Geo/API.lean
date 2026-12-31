module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVRigGeometryChange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sector.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMFlightResize

/-!
# Through flights in Cartesian coordinates

Translating the course geometry (paired shrinking chambers) into the
physical flights needed in rig placement and probing. Rays from protected
tracks have no focus, even across charts and in limiting tail labels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Real
open Cyl hiding face
open Bichar PRS
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open Stab.Port PRS.Flight Geometry

/-! ## Coordinates for launches and tail readouts -/

/-- Send a sky into physical coordinates. -/
def toCart (g : Fabric) (b : Bool) (u : Sky) : Sky :=
  (into b u.1, (send b).push (shrink b g) u.1 u.2)

/-- Phase of physical flight read at inner slice, defined in chamber
coordinates of side b there. -/
def entry (g : Fabric) (v : Sky) (b : Bool) (s : ℝ) : Phase :=
  unswing b (resize (-s) (ray (met g) v.t v.phase (slice b s)))

/-- Vertical kernel of differential of label at tail entry. -/
def tailRank (g : Fabric) (v : Sky) (b : Bool) (s : ℝ) : Prop :=
  ∀ w, v.2 ⬝ᵥ w = 0 →
    fderiv ℝ ((sheet g b).label (shrink b g) s) (entry g v b s)
      (fderiv ℝ (fun p => entry g (v.1,p) b s) v.2 w) = 0 → w = 0

/-! ## All-time Cartesian flight facts -/

/-- Physical sky at query time. -/
abbrev atQ (g : Fabric) (v : Sky) (q : ℝ) :=
  v.atTime (met g) q

abbrev through (g : Fabric) (v : Sky) (q : ℝ) :=
  Through (met g) X v.t v.phase q

abbrev Emits (g : Fabric) (b : Bool) (u : Sky) (s : ℝ) :=
  Through (shrink b g) (shell 0 Sector.R) u.t u.phase s

abbrev Earlier (g : Fabric) (b : Bool) :=
  (Lor.ofSlice (shrink b g)).Chron (shell 0 Sector.R)

/-- Launch hypothesis: track through emission. -/
structure Cast (n k : ℕ) (g : Fabric) (b : Bool) (u : Sky) : Prop
    extends Course.Basic n k g where
  track : Track g b (sp u.1)
  ne : u.2 ≠ 0

/-- Readout in Cartesian coordinates. Split at q=0. -/
structure Picture (g : Fabric) (b : Bool) (u v : Sky) : Prop where
  through : ∀ q, Geo.through g v q
  home : ∀ q, (send b).σ * q ≤ 0 → ∃ s, Emits g b u s ∧
    toCart g b (PRS.Flight.home g b u s) = atQ g v q
  away : ∀ q, 0 ≤ (send b).σ * q → ∃ s ≤ (seat g b u).t,
    0 < (sheet g (!b)).gap (PRS.Flight.away g b u s).1 ∧
    rad (sp (PRS.Flight.away g b u s).1) ≤ 0.125 ∧
    toCart g (!b) (PRS.Flight.away g b u s) = atQ g v q

  lens (q) : q ≠ v.t → Lens (met g) v.t v.phase q
  tail (c) {a d : ℝ} : a < d → (∀ t x, (sheet g c).r t x < a) →
    ∀ᶠ s in atBot, rad (entry g v c s).1 < d ∧
      (sheet g c).Approaches (shrink c g) s (entry g v c s) ∧ tailRank g v c s

/-! ## No clashes; sector consequence -/

class API : Prop where
  picture {n k g b u} : Cast n k g b u → Picture g b u (toCart g b u)
  unique {n k g b u u' d q} :
    Cast n k g b u → Cast n k g b u' →
    (u.1 = u'.1 ∨ Earlier g b u.1 u'.1) → |d| = 1 →
    let v := toCart g b u; let v' := toCart g b u'
    0 < d * (q - v.t) → 0 < d * (q - v'.t) →
    (atQ g v q).1 = (atQ g v' q).1 → v.1 = v'.1 ∧ dir v.2 = dir v'.2
  cone {n k g rho cap} :
    Course.Basic n k g → (∀ x, rad x ≤ rho → Track g false x) →
    (∀ s x, (sheet g true).r s x < 0.104) →
    rho < 0.001 → cap ∈ Icc 0.193 0.202 →
    Sector.Cone rho (fun _ _ => 1) ∅ cap g

namespace Cast
export API (picture unique)
end Cast

/-! ## Coordinates around the ends -/

variable {g : Fabric} {b : Bool} {u v : Sky} {s : ℝ}

theorem time_inside (g b) (hu : u.1 ∈ inside) :
    (toCart g b u).t = slice b u.t := by
  change turn b (ofI u.1) 0 = _
  rw [mirror_time, inside_place hu, tx_zero]; rfl

theorem phase_cart [ChangeAPI] (hg : Live g) (hb : Live (face b g)) (hu : u.1 ∈ inside) :
    (toCart g b u).phase = resize u.t (swing b u.phase) := by
  have he : tx u.t u.phase.1 = u.1 := tx_sp _
  have h := phase_inside (s := u.t) (e := u.phase) hg hb (by rw [he]; exact hu)
  rw [Change.phase, he] at h
  exact h

theorem cart_false [ChangeAPI] (hg : Live g) (hu : u.1 ∈ inside) :
    toCart g false u = (ofI u.1, exp u.t • u.2) := by
  have h := phase_cart (b := false) hg hg hu
  have h' := unswing_swing false u.phase
  rw [unswing_false, id_eq] at h'
  rw [h'] at h
  have he := congrArg Prod.snd h
  exact Prod.ext rfl he

theorem ray_slice (g v b s) :
    ray (met g) v.t v.phase (slice b s) = resize s (swing b (entry g v b s)) := by
  rw [entry, swing_unswing, resize_cancel_neg]

theorem entry_eq [ChangeAPI] (hg : Live g) (hb : Live (face b g)) (hu : u.1 ∈ inside)
    (he : atQ g v (toCart g b u).t = toCart g b u) :
    entry g v b u.t = u.phase := by
  rw [time_inside _ _ hu] at he
  have hp := (congrArg Sky.phase he).trans (phase_cart hg hb hu)
  unfold atQ Sky.atTime Sky.ofPhase Sky.phase at hp
  rw [sp_tx, Prod.mk.eta] at hp
  rw [entry]; unfold Sky.phase; rw [hp, resize_neg_cancel, unswing_swing]

theorem diff_entry (hl : through g v (slice b s)) :
    DifferentiableAt ℝ (fun p => entry g (v.1,p) b s) v.2 := by
  have h : DifferentiableAt ℝ (fun p => (v.t, (sp v.1,p), slice b s)) v.2 :=
    (differentiableAt_const _).prodMk
      (((differentiableAt_const _).prodMk differentiableAt_id).prodMk (differentiableAt_const _))
  have hr := (hl.lives.cd1.differentiableAt one_ne_zero).comp v.2
    (f := fun p => (v.t, (sp v.1,p), slice b s)) h
  exact ((cd_unswing b).differentiable (by decide) _).comp _
    ((resizeL (-s)).differentiableAt.comp _ hr)

theorem course_live {n k} (H : Course.Basic n k g) (b) : Live (face b g) :=
  (H.base b).good.live fun _ hx =>
    (contDiffAt_face (by decide) hx
      ((H.cd.contDiffAt (turn_mem.mpr hx)).of_le (by decide))).contDiffWithinAt

/-- Tube launch written as chamber launch on side I. -/
theorem tube_cast [ChangeAPI] {n k} (H : Course.Basic n k g)
    {rho : ℝ} (ht : ∀ x, rad x ≤ rho → Track g false x) (hr : rho < 0.001)
    (hv : v.1 ∈ Sector.tube rho) (hn : v.2 ≠ 0) :
    ∃ u, Cast n k g false u ∧ u.1 = toI v.1 ∧ toCart g false u = v := by
  have ha := at_inside (g := g) (course_live H false) (course_live H false)
    (inside_117 (hv.2.trans (hr.le.trans (by norm_num))))
  exact ⟨(toI v.1, _), ⟨H, ht _ hv.2, ha.back_ne hn⟩, rfl, Prod.ext (ofI_toI hv.1) (ha.push_back _)⟩

theorem slice_true : Tendsto (slice true) atBot atTop := by
  rw [show slice true = fun s => exp (-s) from funext fun _ =>
    show -1 * -_ = _ by rw [neg_mul_neg, one_mul]]
  exact tendsto_exp_atTop.comp tendsto_neg_atBot_atTop

/-- Any required cap level (through .211) eventually exceeded
on the second tail, if that sheet is small enough. -/
theorem Picture.spill (P : Picture g b u v) (hr : ∀ t x, (sheet g true).r t x < 0.104)
    {d : ℝ} (hd : d ∈ Ioc 0 0.211) :
    ∀ᶠ s in atBot, cut d < lat (atQ g v (slice true s)).1 := by
  filter_upwards [P.tail true (lt_min Mirror.dual_rear (show _ < 0.117 by norm_num)) hr]
    with s hs
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hs.1
  let y := tx s (entry g v true s).1
  have hm : y ∈ inside := inside_117 (by unfold y; rw [sp_tx]; exact hb.le)
  have he : (atQ g v (slice true s)).1 = into true y := by
    unfold y
    change tx _ (ray _ _ _ _).1 = _
    rw [ray_slice, into_inside _ hm]
    rfl
  rw [he]
  have hp : (0 : ℝ) < 0.211 := by norm_num
  refine (cut_strictMonoOn.monotoneOn hd.1 hp hd.2).trans_lt (lt_of_not_ge fun h => ?_)
  have hu := mem_domI_of_lat (into_ne _ _) (h.trans_lt (cut_lt_one hp))
  rw [← ofI_toI hu, lat_ofI_le (radiusAt_half.le.trans (by norm_num))] at h
  have hle := (other_le_dual hp true y).mp ⟨hu,h⟩
  exact ha.not_ge (by simpa [y] using hle)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Geo
