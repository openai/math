module

public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Solving a half contraction

Distinguished fixed point by iteration, with a residual bound.
Local theorem: for a parametrized problem, iterate from a fixed point
at the base parameter; this same construction continuously selects a
fixed point at nearby parameters.

Useful for size-only/implicit problems: the definition is canonical,
not depending on a convergence radius or even on successful estimates.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
noncomputable section

open Metric Set Filter Topology

variable {E : Type*} [MetricSpace E]

def iterFix (f : E → E) (x : E) : E :=
  letI : Nonempty E := ⟨x⟩
  limUnder atTop fun n => f^[n] x

/-- Fixed point in the set, with a residual estimate throughout the set. -/
structure HalfFixed (f : E → E) (s : Set E) (y : E) : Prop where
  mem : y ∈ s
  eq : f y = y
  error : ∀ z ∈ s, dist y z ≤ 2 * dist (f z) z

variable {f : E → E} {s : Set E} {x z : E}

theorem HalfFixed.unique (h : HalfFixed f s x) (hz : z ∈ s) (hf : f z = z) : x = z := by
  simpa [hf] using h.error z hz

theorem iterFix_spec (hc : ∀ y ∈ s, ∀ z ∈ s, dist (f y) (f z) ≤ (1/2) * dist y z)
    (hm : MapsTo f s s) (hs : IsComplete s) (hx : x ∈ s) :
    HalfFixed f s (iterFix f x) := /-impl-/ by
  let : Nonempty E := ⟨x⟩
  obtain ⟨y, hy, e, t, -⟩ := ContractingWith.exists_fixedPoint' (K := ⟨1/2, by norm_num⟩)
    hs hm ⟨by show (1 : ℝ)/2 < 1; norm_num,
      LipschitzWith.of_dist_le_mul fun y z => hc y y.2 z z.2⟩ hx (edist_ne_top _ _)
  rw [show iterFix f x = y from t.limUnder_eq]
  refine ⟨hy, e.eq, fun z hz => ?_⟩
  have h := hc y hy z hz
  rw [e.eq] at h
  linarith only [h, dist_triangle y (f z) z]

theorem iterFix_ball [CompleteSpace E] {r : ℝ}
    (hc : ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
      dist (f y) (f z) ≤ (1/2) * dist y z)
    (hx : dist (f x) x ≤ r/2) :
    HalfFixed f (closedBall x r) (iterFix f x) := /-impl-/ by
  have mem := mem_closedBall_self (x := x) (show 0 ≤ r by linarith only [dist_nonneg.trans hx])
  refine iterFix_spec hc (fun y hy => ?_) isClosed_closedBall.isComplete mem
  refine mem_closedBall.mpr ((dist_triangle _ (f x) _).trans ?_)
  linarith only [hx, hc y hy x mem, mem_closedBall.mp hy]

/-- Local stability for a locally contracting family which is continuous
in the parameter. -/
theorem iterFix_near {P : Type*} [TopologicalSpace P] [CompleteSpace E]
    {f : P → E → E} {p : P} (hx : f p x = x)
    (h : ∀ᶠ q in 𝓝 (p, x, x),
      ContinuousAt (fun a => f a q.2.1) q.1 ∧
      dist (f q.1 q.2.1) (f q.1 q.2.2) ≤ (1/2) * dist q.2.1 q.2.2) :
    let g a := iterFix (f a) x
    ∃ s ∈ 𝓝 x, ∀ᶠ a in 𝓝 p, ContinuousAt g a ∧ HalfFixed (f a) s (g a) := /-impl-/ by
  intro g
  obtain ⟨U, hU, V, hV, H⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r, hr, hB⟩ := nhds_basis_closedBall.mem_iff.mp hV
  let s := closedBall x r
  have both {a y z} (ha : a ∈ U) (hy : y ∈ s) (hz : z ∈ s) :=
    H (a := (a, y, z)) ⟨ha, hB (mem_closedBall.mpr (by rw [Prod.dist_eq]; exact max_le hy hz))⟩
  have ht : Tendsto (fun a => f a x) (𝓝 p) (𝓝 x) := by
    simpa only [hx] using h.self_of_nhds.1.tendsto
  have good : ∀ᶠ a in 𝓝 p, HalfFixed (f a) s (g a) := by
    filter_upwards [hU, ht.eventually (closedBall_mem_nhds x (half_pos hr))] with a ha he
    exact iterFix_ball (fun _ hy _ hz => (both ha hy hz).2) he
  refine ⟨s, closedBall_mem_nhds x hr, ?_⟩
  filter_upwards [good, good.eventually_nhds, hU] with a ha ha' hUa
  refine ⟨tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (ha'.mono fun _ hb => hb.error _ ha.mem) ?_), ha⟩
  simpa only [ha.eq, dist_self, mul_zero] using ((both hUa ha.mem ha.mem).1.tendsto.dist
    (tendsto_const_nhds (x := g a))).const_mul 2

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
