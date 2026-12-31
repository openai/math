module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Calibration
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.SphereRaw
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Station
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Advert
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.ReplayScreening
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.BulkProvider
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.CoreBoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalProgramFast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Mill

/-!
# Calibration: from station to core

We boot the calibration from crossings in the strict regime (with the
angular objective) instead of crossings with a pin device. Otherwise the
same calibration pipeline up through working stations; see also the
frozen calendar and chamber replay. There's no need here to expose
firmware choices.

The final step is to read the station properties in ordinary terms
and collect everything at a single index.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false

section
open SmoothBranching

open SmoothBranching.Ultra SmoothBranching.Param SmoothBranching.Cal SmoothBranching.Cal.EOrbit SmoothBranching.Stab SmoothBranching.Merger

section

variable [Target] [Candidate]

/-- The request governing selection of the initial seed. -/
@[expose, instance_reducible] public def criterion : Criterion :=
  ⟨fun farm => farm.pinned = false ∧ farm.zone.objective = Etude Candidate.Q Candidate.task⟩

attribute [local instance] criterion

public theorem criterionOK [Fork] [ClosedCase] [SiteCore] [CoreSphereAPI] :
    CriterionOK where
  raw := by
    rw [ClosedCase.eq]
    filter_upwards [CoreSphereAPI.raw Candidate.Q Candidate.task] with _ h
    obtain ⟨φ, t, c, b, obj, crossing, anchored⟩ := h
    exact ⟨φ, t, c, ⟨b, obj⟩, crossing, anchored⟩

end

lemma price_bounds {z : Tune} {T cost : ℝ}
    (ha : 1000000 < z.χ * T)
    (hc : cost ∈ Set.Ioo (0.9 * (z.χ * T)) (1.1 * (z.χ * T))) :
    cost ∈ Set.Icc 1 (T / (4 * z.j)) := by
  have h : T / (4 * z.j) = 50 * (z.χ * T) := by
    simp only [Tune.χ, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [h]
  exact ⟨by linarith [hc.1], by linarith [hc.2]⟩

attribute [local instance] anchor criterion

public theorem collect
    [Target] [Candidate] [Fork]
    [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Stab.Stage] [Gear.Climate]
    [Bench] [Scope] [Venue] [Display]
    [CoreSeed] [Stock] [Channel] [Program]
    [CoreSeedOK] [CoreAccepted] [CoreAnchored]
    [LatchAPI] [TransmissionChannel] [Snapshot] [Advert] [Screening]
    [BulkProviderAPI] [HeaderWorld] [Geometry.EdgeFacts] [Geometry.EdgeTransfer]
    [SiteBridge]
    -- Inputs to the roll
    [Ground.RegAPI] [MotionAPI] [StateAPI] [LawAPI]
    [Ha.ClipAPI] [Ha.PanelAPI] [Ha.Entry] [Ha.Reactor.API]
    [EAlg.Reduced.ReducedAPI] [PDE.Ein.Reduction] [PDE.Ein.Evolution]
    [Ha.BarrierAPI] [EAlg.GeometryAPI] [Ha.CounterAPI]
    [Ha.WardAPI] [Ha.SiegeAPI] [EAlg.CovarianceAPI]
    [EAlg.Weak.API] [Coord.KillingAPI] [Gear.ZephyrAPI] [PaletteAPI]
    (P : Prop) (k : Calibrated P) : P := by
  apply ev_const.mp
  filter_upwards [TransmissionChannel.later, Snapshot.fix, Advert.ev, Screening.ev,
      CoreSeed.adapt_turf, CoreAccepted.ev, CoreAnchored.anchored,
      (Std.const (reserve Target.r)).lt_giant (show 0 < 15 by decide),
      (Std.const (100 * Target.r + 1000000)).lt_giant (show 0 < 10 by decide)] with
    _ tr fix ad replay eq accepted anchored hg hw

  change labEnv = _ at eq
  rw [← eq] at accepted anchored
  obtain ⟨unpin, request⟩ := accepted
  have header := fix.center.header
  have round := (header.farm.unpinned unpin).2
  have raw := (header.world.unpinned unpin).strict

  let := base working
  let := gauge working
  have : BaseOK := fix.station_ok
  obtain ⟨obj, core, eb, closed, lev, graph, off⟩ := level fix unpin round hg.le
  have clear : 0 < 3 * ECore.clearance :=
    mul_pos (by norm_num) eb.clearance_pos

  have obj : Etude Candidate.Q Candidate.task BaseStation.e BaseStation.P := request ▸ obj
  obtain ⟨z,d,b,T,⟨chase,lower⟩,⟨n,hn,mul⟩,listen⟩ := obj
  let : Plus := ⟨z.j⟩
  have plays : PlaysEtude := ⟨z, d, b, T, chase, rfl, ⟨n,hn,mul⟩, listen⟩
  have ht : T ≤ BaseStation.P := by
    rw [mul]
    exact le_mul_of_one_le_left listen.pos.le (by exact_mod_cast show 1 ≤ n from hn)
  have bulk : BulkReady :=
    BulkProviderAPI.ready tr.base.duet rfl rfl Level.edge Level.strict.toEdge
      (fun x hx => off x hx.1 (hx.2.trans clear.le)) lower ⟨listen.pos, ht⟩
      (fun n x hx => price_bounds (listen.hit n).price.1 ((listen.hit n).price.2 x hx).1)

  let : Attach.Setup := ⟨labEnv.zone, (Venue.site working).p, (Venue.site working).g,
    labEnv.farm.anchor⟩
  have walk := fix.good.heart.access.walk unpin
  have setup : Attach.SetupBasic :=
    ⟨header.farm.proper, hw.le, walk.left.floor, walk.right.floor,
      fun _ => raw.toHasEdge, anchored, header.release, header.wards⟩
  have place : Attach.PlacementBasic := by
    refine ⟨rfl, fun _ t x hx => ?_⟩
    rw [graph]
    exact Geometry.Sheet.ext_radius hx
  have support : Attach.RollSupport :=
    Attach.Roll.Mill.support tr.bare.deck tr.base.stable tr.base.ready
      rfl rfl rfl header.wards clear off

  obtain ⟨_, _, _, _, loc, cont, splice⟩ := replay
  exact @k _ _ _ _ _ _ _ _ _
    _ fix.IBase' eb (compatible fix.center) closed
    lev plays bulk ad setup place support ⟨round⟩ ⟨_, rfl, walk⟩
    loc cont splice

/-! ## Program

Any allowed fast script will do.
-/

noncomputable def pick (f : Firmware) : Script :=
  Classical.epsilon fun s => f.Allows s ∧ FastSeq s.a ∧ FastSeq s.b

variable [Device]

@[instance_reducible] public noncomputable def program : Program :=
  ⟨pick Device.fw⟩

attribute [local instance] program

variable [DeviceOK]

lemma runs :
    Ev (Device.fw.Allows Program.script ∧ FastSeq Program.script.a ∧ FastSeq Program.script.b) :=
  DeviceOK.valid.mono (fun h => Classical.epsilon_spec h.exists_script)

public theorem programOK : ProgramOK :=
  ⟨DeviceOK.std_fw.map pick, runs.left⟩

public theorem programFast : ProgramFast :=
  ⟨runs.right.left, runs.right.right⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.criterion BlackHoleFormation.Core.criterionOK
  BlackHoleFormation.Core.program BlackHoleFormation.Core.programOK BlackHoleFormation.Core.programFast

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
