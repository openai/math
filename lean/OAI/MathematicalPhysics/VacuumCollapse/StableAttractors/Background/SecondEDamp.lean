module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEDampDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEWaveAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

-- internal

/-!
# Compact robustness of the pointwise damping test

Damping norms can be chosen once at the base and used for perturbations.
One only needs the metric value, effective settings and constraint to
remain close, as will be needed even where metric derivatives need
not all remain close. Indeed the test state lives in a compact set
by periodicity and the strict damping conditions persist in an
open neighborhood of it (`Strict.eventually` for temporal metric).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background

set_option autoImplicit false

public section
noncomputable section

open StableAttractors.Extensions

open Cyl ER

-- begin internal

private theorem grad_per {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X 4 → F} {L : ℝ} (hp : Periodic f L) :
    Periodic (grad4 f) L := fun x =>
  funext fun i => Function.Periodic.pd hp i x

private def testState (s : Frozen) (m : TenF) (n : X 4 → Norms) (x : X 4) :=
  (m x, s.a x, s.C m x, n x, grad4 n x)

private theorem compact_state {s : Frozen} {m : TenF} {n : X 4 → Norms} {L c lo hi : ℝ}
    (hm : COn 1 m (tube 1)) (hn : COn ⊤ n (tube 1)) (hp : Periodic n L)
    (h : s.Optic m L c lo hi) :
    IsCompact (testState s m n '' tube 1) := by
  apply (PeriodCompact.tube h.period 1).image
  · intro x
    dsimp only [testState, Frozen.C]
    rw [h.periodic, h.periodic_a, hp, grad_per h.periodic, grad_per hp]
  · intro x hx
    have hc : CAt 0 (s.C m) x := Frozen.C_cAt (hm x hx)
      (h.good x hx).eventually_temporal.self_of_nhds ((h.a x hx).lower bot_le)
    have dn : CAt 0 (grad4 n) x := grad4_cAt ((hn x hx).lower le_top)
    apply ContinuousAt.continuousWithinAt
    exact (hm x hx).continuousAt.prodMk ((h.a x hx).continuousAt.prodMk
      (hc.continuousAt.prodMk ((hn x hx).continuousAt.prodMk dn.continuousAt)))

-- end internal

theorem Good.cool {b : Background} {cfg : Source.Config} [cfg.EReady] (h : b.Good cfg) :
    Cool b b.L b.dampNorm := /-impl-/ by
  have chosen (s : Side) := Classical.epsilon_spec (h.damp s)
  refine ⟨fun s => (chosen s).1, fun s => (chosen s).2.1, fun s => (chosen s).2.2, ?_⟩
  let state (s : Side) := testState (b.frozen s) (b.g s) (b.dampNorm s)
  let K := ⋃ s, state s '' tube 1
  have compact : IsCompact K := by
    let : Fintype Side := ⟨{.inner, .outer}, by intro s; cases s <;> decide⟩
    apply isCompact_iUnion
    intro s
    obtain ⟨_, _, _, ho⟩ : ∃ c lo hi, (b.frozen s).Optic (b.g s) b.L c lo hi := by
      cases s
      · exact ⟨_, _, _, h.bounds.1.toOptic⟩
      · exact ⟨_, _, _, h.bounds.2.toOptic⟩
    exact compact_state ((h.geometry.metric s).lower (le_trans (by decide) size_200))
      (chosen s).1 (chosen s).2.1 ho
  have good : K ⊆ interior {y | Strict y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2} := by
    refine Set.iUnion_subset fun s => ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (Strict.eventually ((chosen s).2.2 x hx)
      (h.geometry.geo.good.good s x hx).eventually_temporal.self_of_nhds)
  obtain ⟨ε, hε, ok⟩ := compact.exists_cthickening_subset_open isOpen_interior good
  refine ⟨ε, hε, fun s x hx g a c eg ea ec => ?_⟩
  have hy : (g, a, c, b.dampNorm s x, grad4 (b.dampNorm s) x) ∈ Metric.cthickening ε K := by
    have hxK : state s x ∈ K := Set.mem_iUnion_of_mem s ⟨x, hx, rfl⟩
    refine Metric.mem_cthickening_of_dist_le _ _ _ _ hxK ?_
    simp only [state, testState, Prod.dist_eq, max_le_iff, dist_self]
    exact ⟨eg, ea, ec, hε.le⟩
  have := interior_subset (ok hy)
  exact this

variable {b : Background} {L : ℝ} {n : Side → X 4 → Norms}

/-- Compact range of positive norms. -/
theorem Cool.compact (h : Cool b L n) (hL : 0 < L) (s : Side) :
    IsCompact (n s '' tube 1) ∧
    n s '' tube 1 ⊆ {p | Mat.PosDef (unpack p.1) ∧ Mat.PosDef (unpack p.2)} := /-impl-/ by
  refine ⟨(PeriodCompact.tube hL 1).image (h.periodic s) (h.smooth s).continuousOn, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(h.damp s x hx).posX, (h.damp s x hx).posC⟩

theorem Cool.inverse_bound (h : Cool b L n) (hL : 0 < L) (s : Side) :
    ∃ C : ℝ, ∀ x ∈ tube 1,
      ‖invTen (n s x).1‖ ≤ C ∧ ‖invTen (n s x).2‖ ≤ C := /-impl-/ by
  obtain ⟨hc, good⟩ := h.compact hL s
  have cont : ContinuousOn (fun p => (invTen p.1, invTen p.2)) (n s '' tube 1) := by
    intro p hp
    obtain ⟨u, v⟩ := good hp
    apply ContinuousAt.continuousWithinAt
    exact ((invTen_cAt u.det).continuousAt.comp continuousAt_fst).prodMk
      ((invTen_cAt v.det).continuousAt.comp continuousAt_snd)
  obtain ⟨C, bound⟩ := hc.exists_bound_of_continuousOn cont
  exact ⟨C, fun _ hx => max_le_iff.mp (bound _ ⟨_, hx, rfl⟩)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background
