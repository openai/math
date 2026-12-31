module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Expansion.ExpansionAnchor

/-!
# Station conditions for building the perturbed horizon

Fix a valid tangent station, including the target order `k`. For each
sufficiently long stride (taking some number of periods of the station),
we obtain a model (in particular, a radius for the north-south test)
and a mapping property. Namely, configurations fitting the hypotheses
below can be fed to the graph construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter World
open scoped NNReal ContDiff Matrix.Norms.Elementwise

/-- Geometric hypotheses at a given stride `T`.

`gN` is the actual normalized metric family; we require
convergence (on all fixed windows, including smooth control on
the pin patch) and a timelike anchor there. `g` is the actual
physical metric family.

`lo` and `cap` can be any strict radial limits below and above
the horizon. `L` is as in `Graph.Criterion`.
-/
structure Fit (s : Scene) (k : ℕ) (o T lo : ℝ) (L : ℝ≥0) (gate cap : RadGraph)
    (gN g : ℕ → V 4 → Mat 4 4) : Prop where
  times : o ∈ Ioo 0 T
  rim_lt : rim < lo
  le_cap : ∀ q, rad q.2 = 1 → s.Γ.r q ∈ Ioo lo (cap.r q)
  model_bound : ∀ t x, ‖x‖ ≤ 1 → ‖fderiv ℝ s.Γ.r (t, x)‖ < L
  cap_cont : ∀ q, rad q.2 = 1 → ContinuousAt cap.r q
  cap_period : Function.Periodic cap.r (s.P, 0)
  gate_cont : ∀ q, rad q.2 = 1 → ContinuousAt gate.r q
  gate_period : Function.Periodic gate.r (s.P, 0)
  pin : ∀ t, gate.gap (s.pinPt t) < 0
  cdN : ∀ᶠ i in atTop, ContDiff ℝ (k + 5 : ℕ) (gN i)
  slicedN : ∀ᶠ i in atTop, ∀ p, Sliced (gN i p)
  cd : ∀ᶠ i in atTop, ContDiff ℝ 1 (g i)
  conformal : ∀ᶠ i in atTop, ∀ p, ∃ c > (0 : ℝ), g i p = c • gN i p
  tends : ∀ p, TendsCAt (k + 5 : ℕ) deep
    (fun i x => gN i.1 (tx (i.2 * s.P) 0 + x)) s.g p
  slow : ∀ᶠ i in atTop, ∀ p, rim < rad (sp p) → gate.gap p < 0 →
    SlowCAt (atBot : Filter ℤ) (fun n => (n : ℝ))
      (fun n x => gN i (tx (n * s.P) 0 + x)) p
  anchored : Expansion.Anchored gN (fun t => sp (s.pinPt t))

structure Ready (s : Scene) (k : ℕ) (T radius : ℝ) : Prop where
  good : (s.model radius).Good T
  input : ∀ {o lo L gate cap gN g}, s.Fit k o T lo L gate cap gN g →
    Input k o T lo L gate cap (s.model radius) g

class FitAPI : Prop where
  ready {s : Scene} {k : ℕ} {inner : ℝ} (h : s.Valid k inner) :
    ∀ᶠ n : ℕ in atTop, ∃ r, s.Ready k (n * s.P) r

namespace Valid
export FitAPI (ready)
end Valid

lemma Local.exists_model_bound {s : Scene} {k : ℕ} (h : s.Local k) :
    ∃ L : ℝ≥0, ∀ t x, ‖x‖ ≤ 1 → ‖fderiv ℝ s.Γ.r (t, x)‖ < L := by
  have hc : Continuous (fderiv ℝ s.Γ.r) :=
    h.Γ_cd.continuous_fderiv (by simp)
  have hK := (isCompact_Icc (a := 0) (b := s.P)).prod (isCompact_closedBall (0 : V 3) 1)
  obtain ⟨M, hM⟩ := (hK.image hc.norm).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_gt M
  refine ⟨m, fun t x hx => ?_⟩
  obtain ⟨z, hz, -⟩ := existsUnique_add_zsmul_mem_Ico h.P_pos t 0
  rw [zero_add] at hz
  rw [NNReal.coe_natCast, ← (Aj.period_df h.Γ_period).zsmul z (t, x)]
  refine lt_of_le_of_lt (hM ⟨_, ⟨Ico_subset_Icc_self hz, ?_⟩, rfl⟩) hm
  change x + z • (0 : V 3) ∈ Metric.closedBall 0 1
  rwa [smul_zero, add_zero, Metric.mem_closedBall, dist_zero_right]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene
