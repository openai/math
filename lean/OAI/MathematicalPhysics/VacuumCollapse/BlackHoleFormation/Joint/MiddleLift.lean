module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.FinalSeed
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.NoTrap.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.LiftProof

/-!
# Lift a successful SB run to an open visible seed

Final use of the launch construction for this paper. The future development
and the recut test are certified in *sequences* converging through the
SB engine. In particular the hot-label test in the recut argument has
already been chosen **before** the sequence, using the fixed reference.

Amend success with the past completeness fact as in
`Launch.success_quiet`; this time we need neither radiation universality
nor the other extras. Also, no topological upgrade is needed: the Series
topology for this theorem restricts to rest-frame data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint

set_option autoImplicit false

open SmoothBranching

open SmoothBranching.Launch SmoothBranching.Interior SmoothBranching.RestMass Set Filter
open scoped Topology

open SmoothBranching.World Recut Recut.Runway Recut.Runway.TestPlan
variable [TestPlan]

public def Tagged (L : ℝ) (d : Data) : Prop :=
  ∃ X : Mission, X.Valid ∧ X.data = d ∧ Prospects X (test L) L ∧
    X.Formation ∧ ∃ D, Prototype X.toRegion D ∧ (test L).hot X ⊆ D

/-- Conclusion *during* a run: every sufficiently late datum will work;
the price level L may be chosen before launch. -/
public theorem tags
    [Run] [Chambers] [Worlds] [Skies] [EmitterStart] [PrincipalRun]
    [Preserve.API] [VisibleWin] [NoTrap.Win] [Runway.Win] (L : ℝ) :
    ∀ᶠ n in atTop, Past.Complete (Run.d n) → Tagged L (Run.d n) := by
  filter_upwards [PrincipalRun.film, Runway.Win.ok L, VisibleWin.ok, VisibleWin.ok_full,
    NoTrap.Win.result] with n film h p ⟨a, ha, vis⟩ nt quiet
  refine ⟨_, film.valid, film.data, h.2, ⟨a, ha, ?_, ?_⟩, _,
    ⟨p, quiet _ _ _ _ film.valid film.data, nt⟩, h.1⟩
  · obtain ⟨_, _, chips⟩ := film.complete.chips
    obtain ⟨_, _, _, _, slice, _⟩ := film.complete.conclusion _ _ chips
    rintro x ⟨y, hy, k⟩
    exact ha.past k (vis.symm ▸ ⟨k.right_mem, slice y hy⟩)
  · obtain ⟨_, B, τ, _, sub, _, _, hot, _⟩ := h.2
    have e := h.1 (hot (sub (B.disk_sub B.center_mem)))
    rw [vis]
    exact ⟨τ B.c, e.1.1, e.2⟩

variable [AF.API]
variable [Target] [BaseStation] [BiGauge] [BiSeries] [Scene]
  [LaunchBase] [RestMass]
variable [WideAPI] [StrongLift] [RestTail]
  [Past.Stability] [CentersQuiet]
  [ReadyToSplice] [Matches]

public theorem liftPilot
    (ok : ∀ d : ℕ → Data,
      letI : Run := Target.run d
      ∀ [FlatRun] [LaunchMode] [LaunchConvergence] [StrongConvergence]
        [WaveRequest] [WaveLaunch] [ModeStrong],
        ∀ L, ∀ᶠ n in atTop, Past.Complete (d n) → Tagged L (d n)) :
    Seed := by
  suffices ∀ A, Pilot Prototype A ∧ FormationOpen from
    ⟨fun A => (this A).1, (this 0).2⟩
  intro A
  obtain ⟨c, hc⟩ : ∃ c, Premises c := ReadyToSplice.centers
  let L := A * μ ^ 2
  obtain ⟨_, _, good⟩ := neighborhoods
    (fun s d => s = true → Past.Complete d → Tagged L d)
    (fun d _ _ _ _ _ _ => eventually_imp_distrib_left.mpr fun strong =>
      letI : ModeStrong := ⟨strong⟩
      ok d L)
    c hc
  obtain ⟨n, ⟨wit, _, v, _, _, _, openV, mem, win⟩, ⟨vac, tail⟩, quiet⟩ :=
    (good.and (hc.1.tail.and (CentersQuiet.quiet c hc.1))).exists
  obtain ⟨R, tail'⟩ := RestTail.tail
  have static : (c n).StaticEnd μ (max 1 R) := fun x hx =>
    (tail x ((le_max_left _ _).trans hx)).trans
      (tail' x ((le_max_right _ _).trans hx))
  let p : AF := AF.static vac RestTail.pos static
  obtain ⟨r, hr⟩ := Past.Stability.exists_open quiet
  obtain ⟨u, openU, memU, past⟩ := hr r le_rfl
  have h : ∀ᶠ q in 𝓝 p, Tagged L q.d := by
    filter_upwards [(AF.isOpen_wide openU).mem_nhds memU, (AF.isOpen_strong openV).mem_nhds mem]
      with q hu hv
    exact win q.m 0 q.d hv rfl (past q.d hu)
  obtain ⟨X, hX, hx, room, _⟩ := h.self_of_nhds
  refine ⟨⟨p, X, test L, ⟨_, static⟩, ?_, hX, hx, room, ?_⟩, ?_⟩
  · obtain ⟨U, ne, op, sub, w⟩ := wit
    exact ⟨_, isCompact_rad_le 0.132, U, op, ne, fun x hx => (sub x hx).2.le, w⟩
  · filter_upwards [h] with q ⟨Y, hY, hy, _, _, h⟩
    exact ⟨Y, hY, hy, h⟩
  · obtain ⟨V, sub, op, mem⟩ := mem_nhds_iff.mp h
    refine ⟨V, op, ⟨p, mem⟩, fun q hq => ?_⟩
    obtain ⟨Y, hY, hy, _, f, _, winY, _⟩ := sub hq
    exact ⟨Y, hY, hy, winY.2.1, f⟩

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint
