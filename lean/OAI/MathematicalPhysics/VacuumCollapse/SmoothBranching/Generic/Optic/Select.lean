module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT

/-!
# Countably many local solves

Select every local implicit branch with just countably many choices of
seed for closest-root selection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic

set_option autoImplicit false
@[expose] public section
noncomputable section

open Extensions

open Topology _root_.Filter

variable {ι E F G : Type}

section

variable [MetricSpace E] [MetricSpace F] [Nonempty F]

def closest (s : F) (P : F → Prop) : F :=
  Classical.epsilon fun x => P x ∧ ∀ y, P y → dist x s ≤ dist y s

lemma closest_selection {P : E → F → Prop} {f : E → F} {a : E} {b : F}
    (t : Tendsto f (𝓝 a) (𝓝 b)) (h : ∀ᶠ x in 𝓝 a, P x (f x))
    (u : ∀ᶠ z in 𝓝 (a,b), P z.1 z.2 → z.2 = f z.1)
    {s : ι → F} (hs : DenseRange s) :
    ∃ i, (fun x => closest (s i) (P x)) =ᶠ[𝓝 a] f := by
  obtain ⟨r, hr, uniq⟩ := Metric.eventually_nhds_iff.mp u
  obtain ⟨i, hi⟩ := hs.exists_dist_lt b (show 0 < r/3 by positivity)
  refine ⟨i, ?_⟩
  filter_upwards [h, Metric.ball_mem_nhds a hr,
    t.eventually (Metric.ball_mem_nhds b (show 0 < r/3 by positivity))] with x hx xa fb
  have m (y : F) (hy : P x y) (d : dist y (s i) ≤ dist (f x) (s i)) : y = f x := by
    refine uniq (y := (x,y)) (max_lt xa ?_) hy
    change dist (f x) b < _ at fb
    change dist y b < _
    linarith [dist_triangle y (s i) b, dist_triangle (f x) b (s i), dist_comm b (s i)]
  have q : P x (closest (s i) (P x)) ∧
      ∀ y, P x y → dist (closest (s i) (P x)) (s i) ≤ dist y (s i) := by
    apply Classical.epsilon_spec
      (p := fun z => P x z ∧ ∀ y, P x y → dist z (s i) ≤ dist y (s i))
    refine ⟨f x, hx, fun y hy => le_of_not_gt fun d => ?_⟩
    exact d.ne (congrArg (dist · (s i)) (m y hy d.le))
  exact m _ q.1 (q.2 _ hx)

end

open TopologicalSpace
open scoped ContDiff

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ∞ω} {R : E × F → G} {a : E} {b : F}

def solveAt (s : F) (R : E × F → G) (x : E) :=
  closest s fun y => R (x,y) = 0

lemma solves {s : ι → F} (hs : DenseRange s)
    (hk : 1 ≤ k) (hc : ContDiffAt ℝ k R (a,b)) (hz : R (a,b) = 0)
    (hd : (fderiv ℝ (fun y => R (a,y)) b).IsInvertible) :
    ∃ i, solveAt (s i) R a = b ∧ ContDiffAt ℝ k (solveAt (s i) R) a ∧
      (∀ᶠ x in 𝓝 a, R (x,solveAt (s i) R x) = 0) ∧
      ∀ᶠ z in 𝓝 (a,b), R z = 0 → z.2 = solveAt (s i) R z.1 := by
  obtain ⟨_, _, f, rfl, _, h, _, u⟩ :=
    (hc.tendsCAt (l := pure ())).exists_implicit hk hz hd
  obtain ⟨i, e⟩ := closest_selection (P := fun x y => R (x,y) = 0)
    f.contDiffAt.continuousAt h u hs
  change solveAt (s i) R =ᶠ[𝓝 a] _ at e
  refine ⟨i, e.self_of_nhds, f.contDiffAt.congr_of_eventuallyEq e, ?_, ?_⟩
  · filter_upwards [h, e] with x hx ex; rwa [ex]
  · filter_upwards [u, continuousAt_fst.eventually e] with _ k eq
    rwa [eq]

variable [SeparableSpace F]

def solve (R : E × F → G) (i : ℕ) := solveAt (denseSeq F i) R

lemma solve_here (hk : 1 ≤ k) (hc : ContDiffAt ℝ k R (a,b)) (hz : R (a,b) = 0)
    (hd : (fderiv ℝ (fun y => R (a,y)) b).IsInvertible) :
    ∃ i, solve R i a = b ∧ ContDiffAt ℝ k (solve R i) a ∧
      ∀ᶠ x in 𝓝 a, R (x,b) = 0 → solve R i x = b := by
  obtain ⟨i, h, c, _, u⟩ := solves (denseRange_denseSeq F) hk hc hz hd
  exact ⟨i, h, c, ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually u).mono
    fun _ e h => (e h).symm⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic
