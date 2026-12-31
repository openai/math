module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Host
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock.Host -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PulseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.CropBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LabUniv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FrameMark -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkGap

-- internal

/-!
# Host theorem and tiling

The whole augmented theory applies on the interior tube: each good
station furnishes a host. In particular:

* `Out`: radial barrier, strict even on nearby timelike cones;
* `Damped`: the background damping/transport estimate in lab coordinates,
  applied to staying rays and transferred to aligned coordinates (compact
  Jacobian family thanks to periodicity);
* `Settings`: interior channels supported below horizon radius, so
  in the tube interior and clear of the source ray.

Also tiling preserves the station class: repeat channels and profile;
the subtracted cusp is unchanged.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good

set_option autoImplicit false
public section

open scoped Source.Config

open Cyl

variable {c : Source.Config} {S : Station c} (h : S.Good)
include h

/-! ### Basic properties -/

theorem geometry : S.Geometry c := h.bg.geometry

theorem geo : StationGeo c.M c.α S.L S.G S.H S.mark :=
  h.bg.geometry.geo

theorem pos : 0 < S.L := h.geo.pos

theorem inside_tube {x} (hx : gap (S.H .inner) x ≤ 0) : x ∈ tube 1 := /-impl-/
  (h.geo.horizon .inner).tube_of_gap hx

variable [c.Ready]

-- Common hypotheses for station APIs

set_option linter.unusedSectionVars false

theorem source : Source.Good c S.v := /-impl-/ by
  refine ⟨h.geo.rates, ?_, ?_, ?_⟩
  · budget c []
  · budget c []
  · have hs : 1000 * (c.W : ℝ) ≤ c.r := by budget c []
    linarith only [hs, (abs_lt.mp h.geometry.rates).1]

theorem frame_valid (t : ℝ) : (S.frame t).Valid := /-impl-/
  h.solves.sol.ok.pose t trivial

theorem frame_periodic : Function.Periodic S.frame S.L := /-impl-/
  fun t => congrArg Prod.fst (h.solves.periodic.slots t)

theorem frame_ode (t : ℝ) :
    HasDerivAt S.frame (Source.frameVel (S.G .inner) S.v t (S.frame t)) t := /-impl-/
  Stock.frame_ode h.solves t

theorem mark_ray (t : ℝ) : S.mark.x t = S.orbit.ray t := /-impl-/
  h.tracks.x t

theorem gap_ray (t : ℝ) : gap (S.H .inner) (S.orbit.ray t) = 0 := /-impl-/ by
  rw [← h.mark_ray, h.geo.mark_gap]

theorem ray_tube (t : ℝ) : S.orbit.ray t ∈ tube 1 := /-impl-/
  h.inside_tube (h.gap_ray t).le

theorem domain : S.orbit.domain = tube 1 := /-impl-/
  Stock.domain h.solves.charts rfl

theorem lab (I : Set ℝ) : S.orbit.lab I = S.stage.slab I := /-impl-/ by
  ext x
  rw [Aug.Play.Charts.lab, h.domain]
  rfl

theorem lab_univ : S.orbit.lab Set.univ = tube 1 := /-impl-/
  S.orbit.lab_univ.trans h.domain

theorem temporal_inner {x} (hx : x ∈ tube 1) : Temporal (ER.tensor S.orbit.g x) := /-impl-/
  h.solves.sol.ok.temporal x (h.lab_univ.ge hx)

theorem inner : COn (Aug.mid c) (S.g .inner) (tube 1) := /-impl-/
  h.lab_univ ▸ h.solves.reg.g

theorem slots : COn (Aug.mid c) S.slots Set.univ := /-impl-/
  h.solves.reg.slots

/-! ### The augmented problem -/

open Set Filter Topology Aug

section Domain

variable {D : Set (X 4)} (hin : ∀ x, gap (S.H .inner) x ≤ 0 → S.orbit.psi x ∈ D)
include hin

-- begin internal

private theorem room_inside : room 0 S.L (S.H .inner) ⊆ (S.orbit.crop D).inside := by
  rintro x ⟨ht, hg, -⟩
  constructor
  · refine mem_interior_iff_mem_nhds.mpr ?_
    rw [zero_add] at ht
    filter_upwards [(h.geo.horizon .inner).open_gap_neg.mem_nhds hg,
        (continuous_apply (0 : Fin 4)).continuousAt.eventually (isOpen_Ioo.mem_nhds ht)]
      with y hy hty
    exact ⟨_, ⟨hin y (le_of_lt hy), Ioo_subset_Icc_self hty⟩, h.solves.charts.phi_psi y⟩
  · rintro ⟨t, -, rfl⟩
    exact hg.ne (h.gap_ray t)

private theorem settings : (S.orbit.crop D).Settings := by
  have hs := h.bg.setup.inner
  obtain ⟨d, hd, channels⟩ := hs.channels
  refine ⟨hs.periodic, h.smooth .inner, fun x _ => ?_, hs.scale, d, hd,
    channels.weaken le_rfl (room_inside h hin) le_rfl⟩
  change (S.par .inner).ell x = _
  rw [h.bg.setup.ell]
  rfl

-- end internal

/-- Any valid outflow stage containing the inside of the horizon (including
its boundary, in aligned coordinates) also supports this host. -/
theorem host_on :
    let q : Play c := { S.orbit with D }
    q.Valid → q.Out false → q.Host := /-impl-/ by
  intro q hv hout
  have hsub : D ⊆ S.orbit.D := hv.small
  have hc := Play.Crop.candidate hsub ⟨h.solves, h.data.lower (by unfold work; omega)⟩
  refine ⟨hv, settings h hin, ?_, hc.solves, hc.data, hout, ?_⟩
  · exact ⟨⟨h.profile, 0, CBd.zero⟩, h.source, h.geometry.rates⟩
  · exact Stock.damped_of_red hv.small (hc.solves.charts.lower (by budget c [])) h.bg.red

end Domain

-- begin internal

private theorem out (move : Bool) : S.orbit.Out move := by
  have hi := h.geo
  refine Stock.tube_out rfl hi.pos h.solves.charts (hi.periodic .inner) ?_ move
  intro x hx
  have good := hi.good.good .inner x hx.le
  exact ⟨good.smooth.continuousAt, good.temporal, hi.good.both x hx.le (by rw [hx]; norm_num)⟩

-- end internal

/-- Ready for the F5 theorem. -/
theorem host : S.orbit.Host := /-impl-/ by
  refine h.host_on ?_ (Stock.tube_stage rfl h.pos) (out h false)
  exact fun x hx => (h.solves.charts.psi_tube (by norm_num)).mpr (h.inside_tube hx)

theorem tune : S.orbit.CanTune := /-impl-/
  out h true

/-! ### Tiling -/

-- begin internal

private theorem tile_cusp {n : ℕ} (hn : 0 < n) :
    (S.tile n).orbit.cusp = S.orbit.cusp := by
  funext x
  rw [Play.cusp, Source.cusp, Play.cusp, Source.cusp]
  refine congrArg (_ • ·) (congrArg (Source.singular _ _) (funext fun w => ?_))
  exact Source.message_copies (source h) h.pos hn h.profile

-- end internal

/-- Time repetition preserves the station class. -/
theorem tile {n : ℕ} (hn : 0 < n) : (S.tile n).Good := /-impl-/ by
  have bg := h.bg.tile hn
  refine ⟨bg, h.post, h.smooth.tile n, h.tracks, h.profile.copies .., ?_, ?_⟩
  · obtain ⟨per, sol, r⟩ := h.solves
    refine ⟨?_, ⟨⟨sol.reg.slots, sol.reg.g⟩, ⟨sol.ok.pose, sol.ok.temporal⟩, ?_, sol.slots⟩,
      ⟨r.slots, r.g⟩⟩
    · refine ⟨?_, bg.periodic .inner, fun _ => rfl⟩
      change Function.Periodic S.orbit.slots (n * S.orbit.L)
      rw [← nsmul_eq_mul]
      exact per.slots.nsmul n
    · intro x hx
      change x ∈ S.orbit.lab _ at hx
      exact bg.solved .inner x (h.lab_univ.le hx)
  · rw [Play.HasData, Play.snap, Play.tail, tile_cusp h hn]
    exact h.data

theorem tile_enhanced {n : ℕ} (hn : 0 < n) (he : S.Enhanced) : (S.tile n).Enhanced := /-impl-/
  h.bg.tile_enhanced he hn

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good
