module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.ENat.Basic
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# North-south dynamics, interface

Used for the angular block dynamics of the closed null graph. See the
last paragraph of the proof of *Selecting the boundary*; also *How a
first ray acquires its frequency* and *Angular probabilities and
moments* in the observables section.

The seam index counts into the past. `A n x` denotes the angle at
seam `n` of a generator with label `x`. `F` is the limiting **forward**
block map. So after discarding a bounded initial interval,
the indices on the sink side form an initial segment of the
remainder; `depth x` marks its endpoint (in blocks). We prove the dichotomy
and a uniform estimate for sums of observables over subsegments,
splitting the sum according to depth.

* `Model`: hypothesis on `F` provided by engine
* `Stats`: conclusions (including existence/properties of `star`,
  the label asymptotic to the sink)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS

set_option autoImplicit false

@[expose] public section

open Set Filter Topology

variable {X : Type*} [MetricSpace X]

/--
Long-block estimates on the limiting dynamics.

Compatibility with the paper: take `r` small *before* fixing the
long multiple of the period. For a north-south periodic flow on
the sphere (two hyperbolic poles; every point other than the poles
is in the backward source basin and forward sink basin), backward
iterates converge in C¹ to the source on a slightly enlarged source
disk. Likewise, forward iterates converge in C¹ to the sink on an
enlarged complement. Indeed a power of the return is contracting
in a chart on a trapping disk and compact subsets of the basin enter
with a uniform time bound. The distance estimates in this hypothesis
follow, even with ambient max norm: on close pairs compare in local
bi-Lipschitz sphere charts on convex balls using the C¹ convergence;
on other pairs C⁰ convergence suffices.
-/
structure Model (K : Set X) (src sink : X) (r : ℝ) (F : X → X) : Prop where
  src_mem : src ∈ K
  sink_mem : sink ∈ K
  pos : 0 < r
  apart : r < dist sink src
  src_fixed : F src = src
  sink_fixed : F sink = sink
  sink_contract {x y : X} : x ∈ K → y ∈ K → r ≤ dist x src → r ≤ dist y src →
    dist (F x) (F y) ≤ dist x y / 4
  src_contract {x : X} : x ∈ K → dist (F x) src ≤ 2 * r → dist x src ≤ dist (F x) src / 4

/-- A bounded observable with limits near each pole. -/
structure Observable (K : Set X) (src sink : X) (b : ℕ → X → ℝ) (s t : ℝ) : Prop where
  bounded : ∃ C, ∀ n, ∀ x ∈ K, |b n x| ≤ C
  src : Tendsto (Function.uncurry b) (atTop ×ˢ 𝓝[K] src) (𝓝 s)
  sink : Tendsto (Function.uncurry b) (atTop ×ˢ 𝓝[K] sink) (𝓝 t)

/-- Statistics of an ancient family of generators. -/
structure Stats (K : Set X) (src sink : X) (r : ℝ) (A : ℕ → X → X)
    (depth : X → ℕ∞) (star : X) : Prop where
  star_mem : star ∈ K
  tendsto_star : Tendsto (fun n => A n star) atTop (𝓝 sink)
  ordinary {x : X} : x ∈ K → x ≠ star → Tendsto (fun n => A n x) atTop (𝓝 src)
  depth_eq_top {x : X} : x ∈ K → (depth x = ⊤ ↔ x = star)
  threshold : ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, n < depth x ↔ r ≤ dist (A n x) src
  shrinks {U : Set X} : U ∈ 𝓝 star → ∃ n : ℕ, ∀ x ∈ K, n < depth x → x ∈ U
  /-- Observe at runs of consecutive blocks. Here block `j` goes from seam
  `j+1` to seam `j` and `b j` is evaluated at the input. -/
  sum_error {b : ℕ → X → ℝ} {s t : ℝ} :
    Observable K src sink b s t → ∀ {ε : ℝ}, 0 < ε →
    ∃ C, 0 < C ∧ ∀ m n : ℕ, ∀ x ∈ K,
      ∑ j ∈ Finset.Ico m n,
        |b j (A (j + 1) x) - (if j < depth x then t else s)| ≤ C + ε * ↑(n - m)

/-- Number of blocks in the sink portion of a prefix. -/
noncomputable def count (n : ℕ) (d : ℕ∞) : ℕ := (min (n : ℕ∞) d).toNat

lemma coe_count (n : ℕ) (d : ℕ∞) : (count n d : ℕ∞) = min (n : ℕ∞) d :=
  ENat.natCast_toNat ((min_le_left ..).trans_lt (ENat.natCast_lt_top _)).ne

lemma count_le (n : ℕ) (d : ℕ∞) : count n d ≤ n := by
  rw [← ENat.natCast_le_natCast, coe_count]
  exact min_le_left ..

lemma lt_count {n j : ℕ} {d : ℕ∞} : j < count n d ↔ j < n ∧ (j : ℕ∞) < d := by
  rw [← ENat.natCast_lt_natCast, coe_count, lt_min_iff, ENat.natCast_lt_natCast]

lemma count_of_le {n : ℕ} {d : ℕ∞} (h : (n : ℕ∞) ≤ d) : count n d = n := by
  rw [count, min_eq_left h, ENat.toNat_natCast]

open Finset in
lemma sum_phase (n : ℕ) (d : ℕ∞) (sink src : ℝ) :
    (∑ j ∈ Finset.range n, if j < d then sink else src) =
      sink * count n d + src * ((n : ℝ) - count n d) := by
  have cut : {j ∈ Finset.range n | (j : ℕ) < d} = Finset.range (count n d) := by
    ext; rw [mem_filter, Finset.mem_range, Finset.mem_range, lt_count]
  have cards := card_filter_add_card_filter_not (s := Finset.range n) (fun j => j < d)
  rw [cut, card_range, card_range] at cards
  rw [sum_ite, sum_const, sum_const, cut, card_range, nsmul_eq_mul, nsmul_eq_mul]
  have h := congrArg (fun k : ℕ => (k : ℝ)) cards
  rw [Nat.cast_add] at h
  rw [← h, add_sub_cancel_left, mul_comm _ sink, mul_comm _ src]

namespace Stats

variable {K : Set X} {src sink : X} {r : ℝ} {A : ℕ → X → X} {depth : X → ℕ∞} {star : X}
  (h : Stats K src sink r A depth star) {b : ℕ → X → ℝ} {s t ε : ℝ}

include h

/-- Uniform sum asymptotics for all generators. -/
theorem sum_prefix (hb : Observable K src sink b s t) (hε : 0 < ε) :
    ∃ C, 0 < C ∧ ∀ (n : ℕ), ∀ x ∈ K,
      |(∑ j ∈ Finset.range n, b j (A (j + 1) x)) -
        (t * count n (depth x) + s * ((n : ℝ) - count n (depth x)))| ≤ C + ε * n := by
  obtain ⟨C, hC, hh⟩ := h.sum_error hb hε
  refine ⟨C, hC, fun n x hx => ?_⟩
  rw [← sum_phase, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa only [Nat.Ico_zero_eq_range, Nat.sub_zero] using hh 0 n x hx

/-- A uniform upper bound on arbitrary blocks, if both limiting gains are nonpositive. -/
theorem sum_upper (hb : Observable K src sink b s t) (hs : s ≤ 0) (ht : t ≤ 0)
    (hε : 0 < ε) :
    ∃ C, 0 < C ∧ ∀ m n : ℕ, ∀ x ∈ K,
      ∑ j ∈ Finset.Ico m n, b j (A (j + 1) x) ≤ C + ε * ↑(n - m) := by
  obtain ⟨C, hC, hh⟩ := h.sum_error hb hε
  refine ⟨C, hC, fun m n x hx => le_trans (Finset.sum_le_sum fun j _ => ?_) (hh m n x hx)⟩
  refine le_trans ((le_sub_self_iff _).mpr ?_) (le_abs_self _)
  split
  · exact ht
  · exact hs

end Stats

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS
