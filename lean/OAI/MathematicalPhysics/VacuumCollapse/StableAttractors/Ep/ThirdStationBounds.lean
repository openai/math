module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBoundsDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationCommit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowCap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTapeDom

-- internal

/-!
# Verification of StationBounds

Pass from local convergence to uniform estimates using periodicity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

open scoped Accelerate FastAdditive

noncomputable section
set_option autoImplicit false

open Set Cyl Station

-- begin internal

namespace SB
open scoped Epoch

open Gauge

epoch_bundle Desk where
  ready' := ready
  flat := flatStation_good
  good := station_good
  cvg := station_cvg
  slots := station_slots

attribute [local instance] Desk.ready'

variable [Epoch] [Desk]

lemma g_cv (s : Side) : TubeCv (stationLevel s) (station.g s) (flatStation.g s) := by
  cases s
  · exact Desk.cvg.inner
  · exact Desk.cvg.outer

lemma G_cv (s : Side) : TubeCv (stationLevel s) (station.G s) (flatStation.G s) :=
  fun x y hc hx => (g_cv s x y hc hx).clm ER.unpackCLM

lemma g_sym (s : Side) (x : ℋ (X 4)) (hx : Ev (x ∈ tube 1)) :
    ordinary.Sym (stationLevel s) (station.g s) x (fun _ => 1) 1 := by
  have hp : Ev (Periodic (station.g s) flatStation.L) := by
    evt [Desk.good, Desk.cvg.period] with hg he
    rw [← he]
    exact hg.geometry.periodic s
  obtain ⟨y, _, h⟩ := (PeriodCompact.tube Desk.flat.pos 1).jet_limit hp
    (fun x hx y _ hc => g_cv s x y hc hx) hx
  exact h.sym

lemma G_sym (s : Side) (x : ℋ (X 4)) (hx : Ev (x ∈ tube 1)) :
    ordinary.Sym (stationLevel s) (station.G s) x (fun _ => 1) 1 :=
  (g_sym s x hx).clm ER.unpackCLM

omit [Epoch] [Desk] in
lemma upgrade {k j : ℕ∞} {g : Pair} (h : Cyl.Good j g) (hc : ∀ s, COn k (g s) (tube 1)) :
    Cyl.Good k g :=
  ⟨fun s x hx => { h.good s x hx with smooth := hc s x hx }, h.agree, h.both⟩

omit [Desk] in
lemma level (s : Side) : (farLevel cfg : ℕ∞) ≤ stationLevel s := by
  norm_cast
  cases s
  · simp only [farLevel, stationLevel, nearLevel]
    omega
  · exact le_rfl

lemma flat : Cyl.Good (farLevel cfg) flatStation.G :=
  upgrade Desk.flat.geo.good fun s x hx =>
    (G_cv s x x cv_const (Ev.all hx)).reg.lower (level s)

lemma good : Ev (Cyl.Good (farLevel cfg) station.G) := by
  have h (s : Side) : Ev (COn (farLevel cfg) (station.G s) (tube 1)) :=
    Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => (G_sym s x hx).uc _ (level s)
  evt [Desk.good, h .inner, h .outer] with hg hi ho
  apply upgrade hg.geo.good
  intro s
  cases s <;> assumption

lemma wide_api (s : Side) : (∀ (x : ℋ (X 4)) (y : X 4), Cv x y →
      CvJet (farLevel cfg) (station.wide s) x (flatStation.wide s) y) ∧
    ∃ C : ℝ, Ev (∀ x, ‖tape (farLevel cfg) (station.wide s) x‖ +
        temporalSize (station.wide s x) ≤ C) ∧
      (2 ≤ farLevel cfg → Ev (Ray.Regular (station.wide s) C)) := by
  refine CoreModel.wide_cv flat Desk.flat.pos Desk.flat.geo.periodic station.toCoreModel
    ?_ Desk.cvg.met s
  evt [good, Desk.good, Desk.cvg.period] with h hg he
  exact ⟨h, he, he ▸ hg.geo.periodic⟩

lemma wide (s : Side) (x : ℋ (X 4)) :
    ordinary.Sym (farLevel cfg) (station.wide s) x (fun _ => 1) 1 ∧
    ordinary.Safe {g | Temporal g} (station.wide s x) := by
  obtain ⟨C, hc, _⟩ := (wide_api s).2
  have ht : Ev (TemporalAt (farLevel cfg) (station.wide s) x) := by
    evt [good, Desk.good] with h hg
    exact CoreModel.wide_temporal h hg.pos hg.geo.periodic s x
  refine ⟨.of_tape_dom (ht.mono fun ht => ht.smooth) ?_,
    (Safe.of_compact (isCompact_temporal 3 C) ?_).mono (fun _ h => h.1)⟩
  · refine (Dom.const C).mono_left ?_
    evt [hc] with hc
    exact (le_add_of_nonneg_right (by unfold temporalSize Mat.lapse; positivity)).trans
      ((hc x).trans (le_abs_self _))
  · evt [ht, hc] with ht hc
    exact ⟨ht.eventually_temporal.self_of_nhds,
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hc x)⟩

lemma frame (t : ℋ ℝ) :
    ordinary.Sym (nearLevel cfg) station.slots t (fun _ => 1) 1 ∧
    ordinary.Safe {z : Source.Pose cfg | z.Valid} (station.frame t).1 := by
  have hper : Function.Periodic flatStation.slots flatStation.L :=
    Desk.flat.solves.periodic.slots
  constructor
  · have hp : Ev (Function.Periodic station.slots flatStation.L) :=
      Desk.slots.mono fun he => he.symm ▸ hper
    obtain ⟨u, h⟩ := time_jet_limit Desk.flat.pos hp Desk.cvg.slots t
    exact h.sym
  · let f := fun t => (flatStation.frame t).1
    have cf : Continuous f :=
      continuous_iff_continuousAt.mpr fun t => (Desk.flat.slots t trivial).continuousAt.fst.fst
    have per : Function.Periodic f flatStation.L :=
      hper.comp (fun z => z.1.1)
    refine (Safe.of_compact (per.compact_of_continuous Desk.flat.pos.ne' cf) ?_).mono ?_
    · evt [Desk.slots] with he
      exact ⟨t, by simp [f, Station.frame, he]⟩
    · rintro _ ⟨t, rfl⟩
      exact Desk.flat.frame_valid t

lemma perio (s : Side) : (flatStation.par s).Periodic flatStation.L := by
  cases s
  · exact Desk.flat.bg.setup.inner.periodic
  · exact Desk.flat.bg.setup.cap.periodic

theorem bounds : StationBounds where
  flat_good := flat
  good := good
  G := G_sym
  g := g_sym
  safe s x hx := (wide s x).2.congr (by
    evt [good, Desk.good, hx] with h hg hx
    exact CoreModel.wide_eq h hg.pos hg.geo.periodic s hx)
  wide_cv s := (wide_api s).1
  wide s x := (wide s x).1
  wide_safe s x := (wide s x).2
  wide_regular s := by
    obtain ⟨C, _, h⟩ := (wide_api s).2
    refine ⟨C, h ?_⟩
    cases Desk.ready'
    unfold farLevel
    omega
  slots t := (frame t).1
  pose t := (frame t).1.fst.fst
  pose_safe t := (frame t).2
  aux s x hx := (Periodic.sym_tube (congrFun (perio s).base_a) Desk.flat.pos
    (Desk.flat.smooth s).cOn_a hx).congr (Desk.cvg.par.mono fun he => by rw [he])
  source s x hx := (Periodic.sym_tube (congrFun (perio s).f) Desk.flat.pos
    (Desk.flat.smooth s).f hx).congr (Desk.cvg.par.mono fun he => by rw [he])

end SB

-- end internal

public theorem station_bounds : Usually StationBounds := /-impl-/ by
  exact Usually.mono SB.Desk.usually fun _ => SB.bounds

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
