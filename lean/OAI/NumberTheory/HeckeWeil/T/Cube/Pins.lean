module
public import OAI.NumberTheory.HeckeWeil.T.Cube.Base
public import OAI.NumberTheory.HeckeWeil.T.Cube.MicroConclusion
public import OAI.NumberTheory.Transcendence.Schanuel.Cube.Scaffold

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Tensor TensorPrice Finset Filter Topology
open Geodesic (Geometry)
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] {r b : Batch}

namespace Challenge

variable (c : Challenge (E := E) K ι)

/-- Challenge reference price. -/
def price : Price K ι := c.H.pull c.v

/-- Boundary reference price. -/
def ref (r) := c.H.pull (refPos r c.v)

/-- Boundary price close to reference tests. -/
structure Near (p : Price K (Boundary ι r)) : Prop where
  pairs (i j) : |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 3
  estimate : |baseline p - baseline (c.ref r)| ≤ 1 / 8
  remote (W) : W ∈ c.L → r.h * p.pull (far r) W ≤ c.price W + c.η

lemma ref_remote [Laws] [Geometry K] (r) (W) :
    r.h * (c.ref r).pull (far r) W = c.price W := by
  rw [ref, ← Price.pull_comp]
  have e : refPos r c.v ∘ far r = fun i => (r.n : ℝ) • c.v i := rfl
  rw [e, c.base.homog.place r.pos_real.le, ← mul_assoc, mul_comm r.h,
    r.n_mul_h, one_mul, price]

private lemma eventually_abs {A : Type*} [TopologicalSpace A] (x : A) {f : A → ℝ}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |f y - f x| ≤ ε :=
  (hf.tendsto x).eventually (Metric.closedBall_mem_nhds _ hε)

lemma nhds [Laws] [Geometry K] (r) : ∀ᶠ p in 𝓝 (c.ref r), c.Near p := by
  have hp : ∀ᶠ p in 𝓝 (c.ref r), ∀ i j,
      |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 3 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rw [← c.base.dist, ← Price.d_pull]
    exact eventually_abs _ (Price.continuous_d i j) (pow_pos r.hpos _)
  have h : ∀ᶠ p in 𝓝 (c.ref r), ∀ W ∈ c.L, r.h * p.pull (far r) W ≤ c.price W + c.η := by
    refine (eventually_all_finset _).mpr fun W _ => ?_
    have cont : Continuous (fun p : Price K (Boundary ι r) => r.h * p.pull (far r) W) :=
      continuous_const.mul (Price.continuous_eval _)
    exact (cont.tendsto _).eventually
      (ge_mem_nhds (by rw [c.ref_remote]; exact lt_add_of_pos_right _ c.pos))
  filter_upwards [hp, eventually_abs (c.ref r) continuous_baseline (ε := 1 / 8) (by norm_num), h]
    with p hp' hb h'
  exact ⟨hp', hb, h'⟩

/-- Outline from this challenge and coarse mesh. -/
abbrev outline [Nontrivial E] [Laws] [Geometry K] (r : Batch) : Outline c.H where
  B := Boundary ι r
  b := refPos r c.v
  unit := ⟨_, _, ref_unit ..⟩
  U := {p | c.Near p}
  nhds := c.nhds r
  β := baseline (c.ref r)
  nonneg := baseline_nonneg _
  C := budget ι r

/-- Coefficient of allowed distance to designated anchor, in bin units. -/
def allowance : ℝ :=
  Fintype.card (Corner ι) * (extent c.v + 1) + c.price c.T

omit [InnerProductSpace ℝ E] in
lemma allowance_nonneg : 0 ≤ c.allowance := by
  have := extent_nonneg c.v
  have := c.price.nonneg c.T
  unfold allowance; positivity

variable {c}

lemma Near.pins_bound [Laws] {p : Price K (Boundary ι r)} (h : c.Near p) (i) :
    p.width (pins i) ≤ r.h ^ 2 * (Fintype.card (Corner ι) * (extent c.v + 1)) := by
  refine (Laws.width_star p _ (anchor r i.val)).trans ?_
  calc
    _ ≤ ∑ _ : Corner ι, (r.h ^ 2 * extent c.v + r.h ^ 2) := by
      apply sum_le_sum
      intro z _
      refine (sub_le_iff_le_add'.mp (abs_le.mp (h.pairs _ _)).2).trans ?_
      exact add_le_add (ref_pins c.v i z)
        (pow_le_pow_of_le_one r.hpos.le r.h_le (by decide : 2 ≤ 3))
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

lemma Near.close [Laws] {q : Price K (Sites ι r b)} (h : c.Near (q.pull Sum.inl))
    (low : q (scaffold K ι r b).obj ≤
      J ι r b * (baseline (q.pull Sum.inl) + c.price c.T)) (x : Hidden ι r b) :
    q.d (.inr x) (.inl (mark r b x.val)) ≤ r.h ^ 2 * c.allowance := by
  let i : Cell ι r := ⟨_, cell_box b.pos x.2⟩
  have w : q.width (span b i) ≤ r.h ^ 2 * c.allowance := by
    rw [allowance, mul_add]
    exact (sub_le_iff_le_add'.mp (width_gap q low i)).trans (add_le_add (h.pins_bound _) le_rfl)
  change q.d _ (.inl (anchor r i.val)) ≤ _
  rw [← pins_zero]
  exact (Laws.d_width q (span b i) (.inr ⟨x, rfl⟩) (.inl boxZero)).trans w

lemma Near.net {X : Type} [MetricSpace X] {p : Price K X} (e : p.d = dist)
    {A : Boundary ι r → X} (h : c.Near (p.pull A)) : Net c.v A := by
  intro a b
  rw [← e, ← Price.d_pull]
  exact h.pairs ..

end Challenge

end OAI.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid
