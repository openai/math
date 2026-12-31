module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Line
public import Mathlib.Topology.MetricSpace.Isometry
import OAI.NumberTheory.Langlands.CAT0Projection
import Mathlib.Tactic.Linarith

/-!
# Projection lemma for commuting activations

Abstracted sr-translation §31. Short argument via midpoint to cold infinity.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Langlands

open _root_.Filter
open scoped Topology

lemma proj_box {X Y Z T : Type*}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace T]
    [CAT0 X] [CAT0 Y] [CAT0 Z] [CAT0 T] [CompleteSpace X] [Nonempty X]
    (B : X → Y) (B' : Z → T) (A : ℝ → X → Z) (A' : ℝ → Y → T)
    (iB : Isometry B) (iB' : Isometry B') (iA' : ∀ s, Isometry (A' s))
    (comm : ∀ s x, A' s (B x) = B' (A s x))
    {q} (lines : ∀ y, Ruler (A' · y) q)
    (D : T → Y) (lip : ∀ x y, dist (D x) (D y) ≤ dist x y)
    (pres : ∀ z, D (B' z) ∈ Set.range B)
    (cold : ∀ y, Tendsto (fun s => D (A' s y)) atTop (𝓝 y))
    (y : Y) :
    ∃ p : X, ∀ s z, dist (A' s (B p)) (B' z) ≤ dist (A' s y) (B' z) := by
  have hp := iB.geoConvex_range.isGeoProj iB.isUniformInducing.isComplete_range
    (Set.range_nonempty _) y
  obtain ⟨p, pe⟩ := hp.1
  rw [← pe] at hp
  refine ⟨p, fun s z => ?_⟩
  have mem : A' s (B p) ∈ Set.range B' := ⟨_,(comm s p).symm⟩
  suffices IsGeoProj (Set.range B') (A' s y) (A' s (B p)) from
    this.dist_le (isGeoProj_self (Set.mem_range_self z))
  apply isGeoProj_of_min iB'.geoConvex_range mem
  rintro _ ⟨u,rfl⟩
  rw [(iA' s).dist_eq]
  by_contra! e
  obtain ⟨v,hv⟩ := ((cold y).eventually
    (Metric.ball_mem_nhds _ (half_pos (sub_pos.mpr e)))).exists
  rw [dist_comm] at hv
  let w := v+v-s
  have r : A' v y = interp (A' s y) (A' w y) (1/2) := by
    simpa only [show (s+w)/2 = v by dsimp [w]; ring] using (lines y).mid s w
  have d := hp.min (pres (interp u (A w p) (1/2)))
  rw [iB'.interp, ← comm] at d
  have h := d.trans ((dist_triangle _ (D (A' v y)) _).trans
    (add_le_add le_rfl (lip _ _)))
  nth_rw 2 [show A' v y = _ from r] at h
  have hh := dist_interp_interp_le (A' s y) (A' w y) (B' u) (A' w (B p)) (t := 1/2)
    (by norm_num) (by norm_num)
  rw [(iA' w).dist_eq] at hh
  linarith

end OAI.NumberTheory.Langlands.BlochKato.SR
