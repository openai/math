module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Compactness helpers for earliest arrivals
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival

set_option autoImplicit false

open Set Filter
open scoped Topology NNReal

variable {ι X Y : Type*} {l : Filter ι} {u : Ultrafilter ι}

lemma ev_choose {p : ι → X → Prop} [l.NeBot] (h : ∀ᶠ i in l, ∃ x, p i x) :
    ∃ x : ι → X, ∀ᶠ i in l, p i (x i) := by
  classical
  obtain ⟨_, x, _⟩ := h.exists
  have : Nonempty X := ⟨x⟩
  exact ⟨fun i => Classical.epsilon (p i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

lemma compact_upper [TopologicalSpace X] {K : Set X} (h : IsCompact K) {xs : ι → X}
    (upper : ∀ O, IsOpen O → K ⊆ O → ∀ᶠ i in u, xs i ∈ O) :
    ∃ x ∈ K, Tendsto xs u (𝓝 x) := by
  have t : Tendsto xs u (𝓝ˢ K) :=
    (hasBasis_nhdsSet K).tendsto_right_iff.mpr (fun O m => upper O m.1 m.2)
  by_contra! n
  have d : Disjoint (u.map xs).toFilter (𝓝ˢ K) :=
    h.disjoint_nhdsSet_right.mpr fun x hx => Ultrafilter.disjoint_iff_not_le.mpr (n x hx)
  exact Ultrafilter.disjoint_iff_not_le.mp d t

/-! ### Continuous convergence from equi-Lipschitz -/

variable [PseudoMetricSpace X] [PseudoMetricSpace Y] {C : ℝ≥0}
  {fs : ι → X → Y} {f : X → Y}

lemma lip_limit [l.NeBot] (lip : ∀ᶠ i in l, LipschitzWith C (fs i))
    (t : ∀ x, Tendsto (fun i => fs i x) l (𝓝 (f x))) :
    LipschitzWith C f :=
  .of_dist_le_mul fun x y => le_of_tendsto ((t x).dist (t y))
    (lip.mono fun _ h => h.dist_le_mul x y)

lemma lip_eval (lip : ∀ᶠ i in l, LipschitzWith C (fs i))
    {x : X} {y : Y} (t : Tendsto (fun i => fs i x) l (𝓝 y)) {xs : ι → X}
    (tx : Tendsto xs l (𝓝 x)) :
    Tendsto (fun i => fs i (xs i)) l (𝓝 y) := by
  refine t.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (lip.mono fun _ h => h.dist_le_mul x _) ?_)
  simpa using ((tendsto_const_nhds (x := x)).dist tx).const_mul (C : ℝ)

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival
