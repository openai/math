module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Hull
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Numerical wedge seams

A Weight is the pair (mass, measured band test) in fixed units. These closed
conditions are used at different stages and different scales, passing to
limits. Note `Threads` doesn't need the test to converge at the outer or
residual slot (only its mass).

The numeric pieces can be wired separately:

* `Blended.converge` upgrades point-value convergence to mesh-piece
  convergence.
* Pass `Coarser` through any limits, then `Coarser.converge`: only one
  weight needs to converge, and both masses need to converge to the same.
* Use `Threads.coincide(_scaled)` to equate two limits.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
open Filter Topology

/-- Primary mass, secondary measurement. -/
abbrev Weight := ℝ × ℂ

/-- The value belongs to every closed convex set containing point values. -/
def Blended {I : Type*} (points : I → Weight) (w : Weight) : Prop :=
  ∀ s : Set Weight, IsClosed s → Convex ℝ s → (∀ i, points i ∈ s) → w ∈ s

/-- Filtered deficit bound for the measured test, comparing total and grade sum. -/
structure Coarser (k : ℝ) (whole pieces : Weight) : Prop where
  nn : 0 ≤ whole.1
  le : whole.1 ≤ pieces.1
  bound (δ : ℝ) (pos : 0 < δ) (small : δ ≤ 1/2) :
    dist whole.2 pieces.2 ≤ k * (3 * δ * pieces.1 + δ⁻¹ * (pieces.1 - whole.1))

/-- Crossing bound. `c` can include bandwidth factor. -/
def Threads (c : ℝ) (left right out rest : Weight) : Prop :=
  dist left.2 right.2 ≤ c * (right.1 + rest.1 - out.1)

variable {x y z u : Weight} {k c r : ℝ}

lemma Coarser.scale (h : Coarser k x y) (hr : 0 ≤ r) :
    Coarser k (r • x) (r • y) where
  nn := mul_nonneg hr h.nn
  le := mul_le_mul_of_nonneg_left h.le hr
  bound δ pos small := by
    change dist (r • x.2) (r • y.2) ≤ k * (3 * δ * (r * y.1) + δ⁻¹ * (r * y.1 - r * x.1))
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (h.bound δ pos small) hr).trans (le_of_eq (by ring))

lemma Threads.scale (h : Threads c x y z u) (hr : 0 ≤ r) :
    Threads c (r • x) (r • y) (r • z) (r • u) := by
  change dist (r • x.2) (r • y.2) ≤ c * (r * y.1 + r * u.1 - r * z.1)
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hr, ← mul_add, ← mul_sub, mul_left_comm _ r]
  exact mul_le_mul_of_nonneg_left h hr


lemma Coarser.mono (h : Coarser k x y) (hc : k ≤ c) :
    Coarser c x y where
  nn := h.nn
  le := h.le
  bound δ pos small := by
    have := h.nn.trans h.le
    have := sub_nonneg_of_le h.le
    exact (h.bound δ pos small).trans (by gcongr)

variable {ι : Type*} {l : Filter ι} {a b d e : ι → Weight}

lemma Blended.converge {J : ι → Type*} [∀ i, Nonempty (J i)] {f : ∀ i, J i → Weight}
    (h : ∀ᶠ i in l, Blended (f i) (a i))
    (t : ∀ j : ∀ i, J i, Tendsto (fun i => f i (j i)) l (𝓝 x)) :
    Tendsto a l (𝓝 x) := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hδε⟩ := exists_between hε
  let s := Metric.closedBall x δ
  choose j hj using show ∀ i, ∃ j, f i j ∈ s → ∀ j', f i j' ∈ s from by
    intro i
    by_cases b : ∀ j, f i j ∈ s
    · exact ⟨Classical.ofNonempty,fun _ => b⟩
    push Not at b
    obtain ⟨j,hj⟩ := b
    exact ⟨j,fun h => (hj h).elim⟩
  filter_upwards [h, (t j).eventually (Metric.closedBall_mem_nhds x hδ)] with i hi hit
  exact (hi s Metric.isClosed_closedBall (convex_closedBall _ _) (hj _ hit)).trans_lt hδε

lemma Coarser.converge (h : ∀ᶠ i in l, Coarser k (a i) (b i))
    (ma : Tendsto (fun i => (a i).1) l (𝓝 x.1)) (tb : Tendsto b l (𝓝 x)) :
    Tendsto a l (𝓝 x) := by
  refine ma.prodMk_nhds (tb.snd_nhds.congr_dist (Metric.tendsto_nhds.mpr fun ε hε => ?_))
  have tz : Tendsto (fun δ : ℝ => k * (3 * δ * x.1)) (𝓝[>] 0) (𝓝 0) := by
    have ti : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((ti.const_mul 3).mul_const x.1).const_mul k
  obtain ⟨δ,⟨pos,small⟩,hd⟩ :=
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num))).and (tz.eventually (gt_mem_nhds hε))).exists
  have t := ((tb.fst_nhds.const_mul (3 * δ)).add
    ((tb.fst_nhds.sub ma).const_mul δ⁻¹)).const_mul k
  rw [sub_self, mul_zero, add_zero] at t
  filter_upwards [h, t.eventually (gt_mem_nhds hd)] with i hi hit
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
  exact (hi.bound δ pos small).trans_lt hit

variable [l.NeBot]

lemma Coarser.limit (h : ∀ᶠ i in l, Coarser k (a i) (b i))
    (ta : Tendsto a l (𝓝 x)) (tb : Tendsto b l (𝓝 y)) :
    Coarser k x y where
  nn := ge_of_tendsto ta.fst_nhds (h.mono fun _ => Coarser.nn)
  le := le_of_tendsto_of_tendsto ta.fst_nhds tb.fst_nhds (h.mono fun _ => Coarser.le)
  bound δ pos small := le_of_tendsto_of_tendsto (ta.snd_nhds.dist tb.snd_nhds)
    (((tb.fst_nhds.const_mul _).add ((tb.fst_nhds.sub ta.fst_nhds).const_mul _)).const_mul _)
    (h.mono fun _ hi => hi.bound δ pos small)

lemma Threads.limit (h : ∀ᶠ i in l, Threads c (a i) (b i) (d i) (e i))
    (ta : Tendsto a l (𝓝 x)) (tb : Tendsto b l (𝓝 y))
    (td : Tendsto d l (𝓝 z)) (te : Tendsto e l (𝓝 u)) :
    Threads c x y z u :=
  le_of_tendsto_of_tendsto (ta.snd_nhds.dist tb.snd_nhds) (((tb.fst_nhds.add te.fst_nhds).sub td.fst_nhds).const_mul _) h


lemma Threads.coincide (h : ∀ᶠ i in l, Threads c (a i) (b i) (d i) (e i))
    (ta : Tendsto a l (𝓝 x)) (tb : Tendsto b l (𝓝 y))
    (td : Tendsto (fun i => (d i).1) l (𝓝 y.1)) (te : Tendsto (fun i => (e i).1) l (𝓝 0)) :
    x.2 = y.2 := by
  simpa using le_of_tendsto_of_tendsto (ta.snd_nhds.dist tb.snd_nhds)
    (((tb.fst_nhds.add te).sub td).const_mul _) h

/-- Passing a crossing through an outer limit, with the main three slots
of comparable thickness and the rest negligible (mass per unit thickness
can stay the same there). In the hypothesis units use residual factor `η`,
left `s`, right `t`, relative to `d`. -/
lemma Threads.coincide_scaled {s t η : ι → ℝ}
    (h : ∀ᶠ i in l, Threads c (s i • a i) (t i • b i) (d i) (η i • e i))
    (hs : Tendsto s l (𝓝 1)) (ht : Tendsto t l (𝓝 1)) (hη : Tendsto η l (𝓝 0))
    (ta : Tendsto a l (𝓝 x)) (tb : Tendsto b l (𝓝 y))
    (td : Tendsto (fun i => (d i).1) l (𝓝 y.1))
    (te : Tendsto (fun i => (e i).1) l (𝓝 y.1)) :
    x.2 = y.2 :=
  Threads.coincide h (one_smul ℝ x ▸ hs.smul ta) (one_smul ℝ y ▸ ht.smul tb) td
    (zero_smul ℝ y.1 ▸ hη.smul te)


section Hull

variable {T : Type}

/-- Cone of reachable profile-value pairs. -/
structure Transfers (Owns : (T → ℝ) → Weight → Prop) : Prop where
  join {p q x y} : Owns p x → Owns q y → Owns (p + q) (x + y)
  scale {p x} (r : ℝ) (hr : 0 < r) : Owns p x → Owns (r • p) (r • x)
  /-- Continuity in the profile, tested against a new ultrafilter. -/
  limit {p x} (hx : Owns p x) {I : Type} (U : Ultrafilter I)
    (ci : ∃ n : I → ℕ, Tendsto n U atTop)
    (q : I → T → ℝ) (y : I → Weight)
    (hy : ∀ i, Owns (q i) (y i))
    (hp : ∀ t, Tendsto (fun i => q i t) U (𝓝 (p t))) : Tendsto y U (𝓝 x)

namespace Transfers

variable {Owns : (T → ℝ) → Weight → Prop} (h : Transfers Owns)

include h

/-- Finite convex combinations are reachable again, by convexity of the cone. -/
lemma stays : Convex ℝ {px : (T → ℝ) × Weight | Owns px.1 px.2} := by
  intro px hx qy hy a b ha hb hab
  rcases ha.eq_or_lt with rfl|ha
  · rw [zero_add] at hab
    simpa [hab] using hy
  rcases hb.eq_or_lt with rfl|hb
  · rw [add_zero] at hab
    simpa [hab] using hx
  exact h.join (h.scale a ha hx) (h.scale b hb hy)


/-- Finite-support profile inequalities imply membership of the weight in
the closed convex hull. -/
lemma blend {p : T → ℝ} (hx : Owns p x)
    {q : ι → T → ℝ} (hy : ∀ i, Owns (q i) (a i))
    (s : CanSelect (Function.swap q) p) :
    Blended a x := by
  -- Approximate by finite combinations. One more ultralimit assembles them.
  classical
  let U : Ultrafilter (Finset T × ℕ) := .of atTop
  choose B hb using fun i : Finset T × ℕ =>
    s.exists_blend i.1 (show (0 : ℝ) < 1 / (i.2 + 1 : ℝ) by positivity)
  let mix i := ∑ j, (B i).w j • (q ((B i).pt j), a ((B i).pt j))
  have hm (i) : Owns (mix i).1 (mix i).2 :=
    h.stays.sum_mem (fun j _ => ((B i).pos j).le) (B i).sum (fun j _ => hy _)
  have ci : Tendsto Prod.snd U.toFilter atTop :=
    tendsto_atTop.2 fun n => Ultrafilter.of_le atTop <|
      (eventually_ge_atTop (∅, n)).mono (fun i hi => hi.2)
  have mp (t : T) : Tendsto (fun i => (mix i).1 t) U (𝓝 (p t)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    apply Ultrafilter.of_le atTop
    filter_upwards [eventually_ge_atTop ({t}, n)] with i hi

    have eq : (mix i).1 t = (B i).eval (Function.swap q t) := by
      simp [mix, Prod.fst_sum, Blend.eval, Finset.sum_apply, Function.swap]
    rw [eq]
    refine (hb i t (hi.1 (Finset.mem_singleton_self t))).trans (lt_of_le_of_lt ?_ hn)
    gcongr
    exact hi.2
  have tr : Tendsto (fun i => (mix i).2) U (𝓝 x) :=
    h.limit hx U ⟨_,ci⟩ _ _ hm mp
  intro C hc hv hall
  refine hc.mem_of_tendsto tr (Eventually.of_forall fun i => ?_)
  rw [show (mix i).2 = ∑ j, (B i).w j • a ((B i).pt j) by simp [mix, Prod.snd_sum]]
  exact hv.sum_mem (fun j _ => ((B i).pos j).le) (B i).sum (fun _ _ => hall _)

end Transfers
end Hull
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
