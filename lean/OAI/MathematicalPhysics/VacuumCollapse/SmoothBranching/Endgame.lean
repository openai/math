module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Programmed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.WinStrong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KillingReady.WorldKilling
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.FutureSupport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Kit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.FermiAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.WinModel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.LiftProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Strong
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalProgramFast

/-!
# End of the run

Given results in a workspace, get the required statements for a maximal
development. These are the hypotheses to feed back through the launch theorem,
so that we can lift to the conclusions about open sets.

Also, project the expanded results onto the principal and measurement results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Endgame

set_option autoImplicit false
public section

open Filter Set World EngineConfig

private lemma downgrade {w : Workspace} {p : Emitter.Profile} {M : Set w.N} {i : Bool}
    {a : ℝ} {γ : ℝ → Tangent w.N} (chip : w.Chip p M true i a γ) :
    w.Chip p M false i a γ :=
  ⟨{ chip.emitter with winds := fun h => by contradiction }, chip.tip, chip.samples⟩

open scoped ContDiff in
private lemma padding [Lor.SupportAPI] [Lor.GeoAPI] [ObserverAPI]
    {N : Mfd 4} {g : Lor N} {M P H : Set N} {σ : V 3 → N}
    (mg : g.MG M σ) (pass : g.Passage ∞ M σ P H)
    (nonflat : ∃ x ∈ M, g.kretsch x ≠ 0) :
    Last.Padding g M σ P H := by
  intro l T cross p
  obtain ⟨M', H', op, conn, sub, into, hx, hs, panels⟩ :=
    Lor.SupportAPI.support pass mg.isOpen mg.connected cross.atH
  have slice : g.InitialSlice σ :=
    ⟨fun x => mg.cd.of_le (by decide) x trivial, mg.spacelike⟩
  have ctx : g.ObserverCtx P M σ :=
    ⟨slice, pass.vacuum.toRegular.two, mg.isOpen, mg.cauchy.subset, pass.subset⟩
  have good : (Last.scene g M' P H').Good := by
    refine ⟨⟨op, into, hs, panels, pass.vacuum.einstein⟩, conn, pass.strong, ?_⟩
    obtain ⟨x, hm, hx⟩ := nonflat
    refine ⟨x, sub hm, ?_⟩
    change g.kretsch x ≠ 8 * 0 ^ 2 / 3
    simpa using hx
  refine ⟨M', H', sub, good, ⟨ctx.unit l, cross.pos, cross.lives,
    fun t ht => sub (cross.before t ht), hx⟩, ?_⟩
  intro t ht
  have live := (cross.lives_iff ctx ht.1).mpr ht.2
  exact ⟨live, live.flow_mono (ctx.regular.mono op into) sub⟩

/-! ## In a run

Work late enough that all required achievements hold. Choose the emitters
for the observable conclusions, then use those choices in the passage and
causal results (also for the effective ray: the Jacobi achievement identifies
the ray). We thus get the same witnesses in all assertions.
-/

section Run
open Cau.Plus

variable [Run] [LaunchMode] [Chambers] [Worlds] [Skies]
variable [WinStrong] [WinModel] [PlacementAPI] [KillingReady]
variable [EndsAPI] [Tip.Ready] [FutureTheorem]

theorem programmed [EngineConfig] [Obs.Control]
    [Closed.Passage] [Strips] [EmitterStart] [WinA] [Obs.Wins]
    [PlusA] [WidthA] [Ana.FermiGO] :
    ∀ᶠ n in atTop, Past.Complete (Run.d n) →
      HasDev (Last.Terminal
        (Programmed Run.r fw EngineConfig.script Obs.Control.dials LaunchMode.strong))
        (Run.d n) := by
  filter_upwards [WinA.success, Obs.Wins.success, PlusA.success, WidthA.success,
    Ana.FermiGO.success, eventually_imp_distrib_left.mpr WinStrong.success,
    WinModel.success, KillingReady.ready, Tip.Ready.ready]
    with n win obs plus width fermi strong model kill tip
  intro past
  obtain ⟨a, γ, chips, track, readings⟩ := obs
  have mg := win.mg
  have data := win.sol.data
  have good := win.sol.toGood
  have complete := past _ _ _ _ mg data
  have ends := EndsAPI.ends win.pre win.sol.toReady tip
  obtain ⟨_, _, cylinder, nullEnd, visible, noTrap⟩ := win.conclusion a γ chips
  -- Use as smooth passage the one with the width guarantee.
  obtain ⟨S, t, causal, width⟩ := width a γ chips
  have further := plus win a γ chips complete ends
  have hr : 2 ≤ Run.r := le_trans (by decide) Run.hr
  have placement := PlacementAPI.place (by exact_mod_cast hr) mg causal further.finite
  refine ⟨_, _, _, _, mg, data, ?_, complete, causal.full.observers.finite⟩
  exact ⟨_, _, S, _, _, _, _, a, γ, {
    complete, causal, ends, cylinder, nullEnd, visible, noTrap, further, readings
    future := FutureTheorem.futures mg.toDev causal.smooth causal.panels causal.nonflat
    noKilling := kill _ good.toFrame win.sol.i_match _ (win.pre.i_M good)
      mg.isOpen mg.connected.isPreconnected mg.toRegular.two
    enhanced := fun h => h.elim strong fun ha => model (data ▸ ha)
    placement
    width := ⟨t, width⟩
    seated := placement.seated causal.sky cylinder nullEnd
    effective := fermi _ good win.sol.i_match data _ mg inter_subset_right
      _ _ _ _ _ (chips false) (track.tracker false) readings.jacobi
  }⟩

theorem creased [EngineConfig] [EmitterStart] [WinC] [Obs.WinsC]
    [PlusC] [Ana.FermiGO] [Lor.SupportAPI] [Lor.GeoAPI] [ObserverAPI] :
    ∀ᶠ n in atTop, Past.Complete (Run.d n) →
      HasDev (Last.Terminal (Creased fw EngineConfig.script LaunchMode.strong)) (Run.d n) := by
  filter_upwards [WinC.success, Obs.WinsC.ok, PlusC.success,
    Ana.FermiGO.success, eventually_imp_distrib_left.mpr WinStrong.success,
    WinModel.success, KillingReady.ready, Tip.Ready.ready]
    with n win obs plus fermi strong model kill tip
  intro past
  obtain ⟨B, H, win, historical⟩ := win
  have mg := win.mg
  have data := win.ready.data
  have good := win.ready.toGood
  have complete := past _ _ _ _ mg data
  have ends := EndsAPI.ends win.pre win.ready tip
  obtain ⟨a, γ, chips, track, obs⟩ := obs B win.pre
  have conclusion := win.conclusion a γ (fun i => downgrade (chips i))
  have further := plus win.ready B win.pre mg ⟨_, _, _, conclusion⟩ complete ends
  obtain ⟨S, J, causal, crease, visible, black, almost, panels⟩ := conclusion
  have readings := obs _ _ _ causal
  refine ⟨_, _, _, _, mg, data, ?_, complete, causal.full.observers.finite⟩
  exact ⟨_, H, S, J, _, B, _, _, a, γ, {
    complete, causal, ends, crease, visible, black, almost, further, historical, readings
    future := FutureTheorem.futures mg.toDev causal.smooth causal.panels causal.nonflat
    noKilling := kill _ good.toFrame win.ready.i_match _ (win.pre.i_M good)
      mg.isOpen mg.connected.isPreconnected mg.toRegular.two
    enhanced := fun h => h.elim strong fun ha => model (data ▸ ha)
    placement := PlacementAPI.place (by decide) mg causal further.finite
    effective := fermi _ good win.ready.i_match data _ mg inter_subset_right
      _ _ _ _ _ (chips false) (track.tracker false) readings.jacobi
    all_panels := panels
    padding := padding mg causal.full causal.nonflat
  }⟩

end Run

/-! ## For open sets of data -/

section
open Launch Interior

variable [Target] [BaseStation] [BiGauge] [BiSeries] [Scene]
  [LaunchBase] [RestMass]

/-- To prove sweep results, it suffices to work in an arbitrary run as in
`programmed` or `creased`. -/
@[expose]
def Always (c : Bool → DevPred) : Prop :=
  ∀ d : ℕ → Data,
    letI : Run := Target.run d
    ∀ [FlatRun] [LaunchMode] [LaunchConvergence] [StrongConvergence]
      [WaveRequest] [WaveLaunch], ∀ᶠ n in atTop,
      Past.Complete (d n) → HasDev (Last.Terminal (c LaunchMode.strong)) (d n)

variable [WideAPI] [StrongLift] [RestTail]
  [Past.Stability] [CentersQuiet] [Ana.AnalyticDatumAPI]
  [Static.API] [SecondAPI] [CurvatureAPI]
  [NewsPlusAPI] [News.Power.CubeAPI] [ObserverAPI]
  [Constraint.KID_API] [Reseed.Theory] [PositiveAPI] [Reseed.HarmonicAPI]

theorem capture {c} (ok : Always c)
    (d) (hd : Premises d) : ∀ᶠ n in atTop, Last.Captured c (d n) := by
  filter_upwards [Launch.success_quiet (conclusion := fun b => Last.Terminal (c b)) ok d hd]
    with n h
  exact Last.sweep (fun _ _ hv _ _ _ hs hd => Strong.boosts_all hs hv hd) h

theorem success [ReadyToSplice] [Matches] {c} (ok : Always c) : Last.Sweeps c := by
  obtain ⟨d, hd⟩ := ReadyToSplice.centers
  obtain ⟨_, h⟩ := (capture ok d hd).exists
  exact ⟨_, h⟩

end

/-! ## Projection and applications -/

lemma principalAB (h : ProgrammableVisibility) : PrincipalAB := by
  intro r hr
  obtain ⟨f, hf, all⟩ := (h r hr).exists_of
  obtain ⟨s, hs, ha, hb⟩ := hf.exists_script
  obtain ⟨_, sweep⟩ := all s hs ha hb
  exact sweep.principal (fun _ _ _ _ _ => Programmed.visibility)

lemma principalC (h : CreasedPassage) : PrincipalC := by
  obtain ⟨_, hf, all⟩ := h.exists_of
  obtain ⟨s, hs, ha, hb⟩ := hf.exists_script
  exact (all s hs ha hb).principal (fun _ _ _ _ _ => Creased.throughCreases)

lemma prescription [Computation.Randomness.Prescription] (h : ProgrammableVisibility) :
    SimultaneousPrescription := by
  intro r hr
  refine (h r hr).mono ?_
  rintro f ⟨hf, all⟩
  refine ⟨hf, fun _ _ _ targets => ?_⟩
  obtain ⟨s, hs, ha, hb, hJ, hlo, hhi⟩ := Computation.Randomness.Prescription.prescribe hf targets
  exact ⟨s, hs, ha, hb, hJ, hlo, hhi, all s hs ha hb⟩

lemma randomness [Computation.Randomness.Prescription] (h : ProgrammableVisibility) : TwoRandomExponents := by
  intro r hr
  refine (h r hr).mono ?_
  rintro f ⟨hf, all⟩
  obtain ⟨c₁, _, c₂, _, h₁, h₂, cfg⟩ := Computation.Randomness.Prescription.random hf
  refine ⟨hf, c₁, _, c₂, _, h₁, h₂, ?_⟩
  -- Constants supplied before the omega settings.
  intro X Y
  obtain ⟨s, hs, ha, hb, rnd⟩ := cfg X Y
  exact ⟨s, hs, ha, hb, rnd, all s hs ha hb⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Endgame
