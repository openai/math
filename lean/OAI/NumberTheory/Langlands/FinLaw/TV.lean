module

public import OAI.NumberTheory.Langlands.FinLaw.Map
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Tactic.LinearCombination

/-!
# Total variation distance

Metric and convergence criterion: equivalent to pointwise convergence
(if the limit is a finite law).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FinLaw

open Filter Topology

variable {α β : Type*}

/-- Total variation distance (probability convention, max event discrepancy). -/
def tv (p q : FinLaw α) : ℝ :=
  ∑ x ∈ p.support, max (p x - q x) 0

section

variable (p q : FinLaw α)

lemma tv_of_subset {s : Finset α} (hp : p.support ⊆ s) :
    p.tv q = ∑ x ∈ s, max (p x - q x) 0 :=
  Finset.sum_subset hp fun x _ hx =>
    max_eq_right (sub_nonpos.mpr ((p.eq_zero hx).le.trans (q.nonneg x)))

lemma tv_eq_half_sum {s : Finset α} (hp : p.support ⊆ s) (hq : q.support ⊆ s) :
    p.tv q = (∑ x ∈ s, |p x - q x|) / 2 := by
  have he (a b : ℝ) : |a-b| = 2 * max (a-b) 0 - (a-b) := by
    rcases le_total 0 (a-b) with h|h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  simp_rw [he]
  rw [tv_of_subset p q hp, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, p.sum_one_of_subset hp, q.sum_one_of_subset hq]
  ring

lemma tv_univ [Fintype α] :
    p.tv q = (∑ x, |p x - q x|) / 2 :=
  tv_eq_half_sum p q (Finset.subset_univ _) (Finset.subset_univ _)

lemma tv_comm : p.tv q = q.tv p := by
  classical
  rw [tv_eq_half_sum p q Finset.subset_union_left Finset.subset_union_right,
      tv_eq_half_sum q p Finset.subset_union_right Finset.subset_union_left]
  simp only [abs_sub_comm]

lemma expect_sub_le_tv (f : α → ℝ) {c : ℝ}
    (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ c) :
    p.expect f - q.expect f ≤ p.tv q * c := by
  classical
  rw [p.expect_of_subset (s := p.support ∪ q.support) Finset.subset_union_left,
      q.expect_of_subset (s := p.support ∪ q.support) Finset.subset_union_right,
      ← Finset.sum_sub_distrib,
      p.tv_of_subset q (s := p.support ∪ q.support) Finset.subset_union_left, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← sub_mul]
  exact mul_le_mul (le_max_left ..) (hb x) (hn x) (le_max_right ..)

lemma prob_sub_le_tv (s : Set α) : p.prob s - q.prob s ≤ p.tv q := by
  classical
  rw [prob_eq_expect, prob_eq_expect, ← mul_one (p.tv q)]
  exact expect_sub_le_tv _ _ _ (fun _ => by split <;> simp) (fun _ => by split <;> simp)

lemma tv_eq_prob_sub :
    p.tv q = p.prob {x | q x ≤ p x} - q.prob {x | q x ≤ p x} := by
  classical
  let s := p.support ∪ q.support
  have hp : p.support ⊆ s := Finset.subset_union_left
  have hq : q.support ⊆ s := Finset.subset_union_right
  rw [prob_eq_expect, prob_eq_expect, p.expect_of_subset hp, q.expect_of_subset hq,
      ← Finset.sum_sub_distrib, p.tv_of_subset q hp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← sub_mul]
  split
  · rename_i h
    rw [mul_one, max_eq_left (sub_nonneg.mpr h)]
  · rename_i h
    rw [mul_zero, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

lemma tv_le {r : ℝ} (h : ∀ s, p.prob s - q.prob s ≤ r) : p.tv q ≤ r := by
  rw [tv_eq_prob_sub]
  exact h _

lemma abs_prob_sub_le_tv (s : Set α) : |p.prob s - q.prob s| ≤ p.tv q :=
  abs_sub_le_iff.mpr ⟨p.prob_sub_le_tv q s, (q.prob_sub_le_tv p s).trans_eq (q.tv_comm p)⟩

lemma abs_mass_sub_le_tv (x : α) : |p x - q x| ≤ p.tv q := by
  simpa only [prob_singleton] using p.abs_prob_sub_le_tv q {x}

lemma tv_triangle (r : FinLaw α) : p.tv r ≤ p.tv q + q.tv r := by
  refine tv_le _ _ fun s => ?_
  linear_combination p.prob_sub_le_tv q s + q.prob_sub_le_tv r s

end

instance : MetricSpace (FinLaw α) where
  dist := tv
  dist_self p := by simp [tv]
  dist_comm := tv_comm
  dist_triangle := tv_triangle
  eq_of_dist_eq_zero {p q} h :=
    ext fun x => sub_eq_zero.mp (abs_nonpos_iff.mp ((p.abs_mass_sub_le_tv q x).trans_eq h))

section

variable (p q : FinLaw α)

lemma dist_eq_tv : dist p q = p.tv q := rfl

lemma tv_nonneg : 0 ≤ p.tv q := by rw [← dist_eq_tv]; exact dist_nonneg

@[simp] lemma tv_self : p.tv p = 0 := dist_self p

lemma tv_le_one : p.tv q ≤ 1 :=
  tv_le _ _ fun s => (sub_le_self _ (q.prob_nonneg s)).trans (p.prob_le_one s)

lemma tv_map_le (X : α → β) : (p.map X).tv (q.map X) ≤ p.tv q := by
  refine tv_le _ _ fun s => ?_
  rw [prob_map, prob_map]
  exact prob_sub_le_tv ..

lemma tv_bind_le (f g : α → FinLaw β) :
    (p.bind f).tv (q.bind g) ≤ p.tv q + q.expect (fun x => (f x).tv (g x)) := by
  refine tv_le _ _ fun s => ?_
  rw [prob_bind, prob_bind]
  calc
    _ = (p.expect (fun x => (f x).prob s) - q.expect (fun x => (f x).prob s)) +
          q.expect (fun x => (f x).prob s - (g x).prob s) := by rw [expect_sub]; ring
    _ ≤ _ := add_le_add
      ((expect_sub_le_tv p q (fun x => (f x).prob s) (fun _ => prob_nonneg ..)
        (fun _ => prob_le_one ..)).trans_eq (mul_one _))
      (q.expect_mono fun _ _ => prob_sub_le_tv ..)

lemma tv_prod_le (r s : FinLaw β) : (p.prod r).tv (q.prod s) ≤ p.tv q + r.tv s := by
  rw [prod_eq_bind, prod_eq_bind]
  exact (tv_bind_le ..).trans (add_le_add le_rfl (q.expect_le fun _ _ => tv_map_le ..))

lemma tv_map_map_le (X Y : α → β) :
    (p.map X).tv (p.map Y) ≤ p.prob {x | X x ≠ Y x} := by
  classical
  refine tv_le _ _ fun s => ?_
  rw [prob_map, prob_map, prob_eq_expect, prob_eq_expect, prob_eq_expect, ← expect_sub]
  refine p.expect_mono fun x _ => ?_
  by_cases h : X x = Y x
  · simp [h]
  · simp only [Set.mem_ofPred, ne_eq, h, not_false_eq_true, ↓reduceIte]
    split <;> split <;> norm_num

end

section Topology

variable {ι : Type*} {l : Filter ι} {P : ι → FinLaw α} {p : FinLaw α}

lemma tendsto_prob (h : Tendsto P l (𝓝 p)) (s : Set α) :
    Tendsto (fun i => (P i).prob s) l (𝓝 (p.prob s)) := by
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => (P i).abs_prob_sub_le_tv p s) h

lemma tendsto_mass (h : Tendsto P l (𝓝 p)) (x : α) :
    Tendsto (fun i => P i x) l (𝓝 (p x)) := by
  simpa only [prob_singleton] using tendsto_prob h {x}

lemma tendsto_iff : Tendsto P l (𝓝 p) ↔ ∀ x, Tendsto (fun i => P i x) l (𝓝 (p x)) := by
  refine ⟨tendsto_mass, fun h => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_comm _ p, dist_eq_tv, tv]
  conv_rhs => rw [← Finset.sum_const_zero (s := p.support)]
  refine tendsto_finsetSum _ fun x _ => ?_
  simpa only [sub_self, max_self] using
    ((h x).const_sub (p x)).max (tendsto_const_nhds (x := (0:ℝ)))

lemma tendsto_bind (h : Tendsto P l (𝓝 p)) {F : ι → α → FinLaw β} {f : α → FinLaw β}
    (hf : ∀ x ∈ p.support, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto (fun i => (P i).bind (F i)) l (𝓝 (p.bind f)) := by
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => tv_bind_le (P i) p (F i) f) ?_
  conv_rhs => rw [← zero_add 0]
  refine h.add ?_
  conv_rhs => rw [← Finset.sum_const_zero (s := p.support)]
  unfold expect
  refine tendsto_finsetSum _ fun x hx => ?_
  simp_rw [← dist_eq_tv]
  simpa only [mul_zero] using
    (tendsto_iff_dist_tendsto_zero.mp (hf x hx)).const_mul (p x)

lemma tendsto_map (h : Tendsto P l (𝓝 p)) (X : α → β) :
    Tendsto (fun i => (P i).map X) l (𝓝 (p.map X)) :=
  tendsto_bind h fun _ _ => tendsto_const_nhds

lemma tendsto_prod (h : Tendsto P l (𝓝 p)) {Q : ι → FinLaw β} {q : FinLaw β}
    (hq : Tendsto Q l (𝓝 q)) :
    Tendsto (fun i => (P i).prod (Q i)) l (𝓝 (p.prod q)) := by
  simp only [prod_eq_bind]
  exact tendsto_bind h fun _ _ => tendsto_map hq _

lemma tendsto_expect [Finite α] (h : Tendsto P l (𝓝 p))
    {F : ι → α → ℝ} {f : α → ℝ} (hf : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto (fun i => (P i).expect (F i)) l (𝓝 (p.expect f)) := by
  let := Fintype.ofFinite α
  simp only [expect_univ]
  exact tendsto_finsetSum _ fun x _ => (tendsto_mass h x).mul (hf x)

variable [TopologicalSpace ι]

@[fun_prop] lemma continuous_prob (h : Continuous P) (s : Set α) :
    Continuous (fun i => (P i).prob s) :=
  continuous_iff_continuousAt.mpr fun i => tendsto_prob (h.tendsto i) s

@[fun_prop] lemma continuous_mass (h : Continuous P) (x : α) :
    Continuous (fun i => P i x) :=
  continuous_iff_continuousAt.mpr fun i => tendsto_mass (h.tendsto i) x

lemma continuous_iff : Continuous P ↔ ∀ x, Continuous (fun i => P i x) :=
  ⟨continuous_mass, fun h => continuous_iff_continuousAt.mpr fun i =>
    tendsto_iff.mpr fun x => (h x).tendsto i⟩

@[fun_prop] lemma continuous_map (h : Continuous P) (X : α → β) :
    Continuous (fun i => (P i).map X) :=
  continuous_iff_continuousAt.mpr fun i => tendsto_map (h.tendsto i) X

@[fun_prop] lemma continuous_prod (h : Continuous P) {Q : ι → FinLaw β} (hq : Continuous Q) :
    Continuous (fun i => (P i).prod (Q i)) :=
  continuous_iff_continuousAt.mpr fun i => tendsto_prod (h.tendsto i) (hq.tendsto i)

@[fun_prop] lemma continuous_bind (h : Continuous P) {F : ι → α → FinLaw β}
    (hf : ∀ x, Continuous (fun i => F i x)) :
    Continuous (fun i => (P i).bind (F i)) :=
  continuous_iff_continuousAt.mpr fun i =>
    tendsto_bind (h.tendsto i) (fun x _ => (hf x).tendsto i)

@[fun_prop] lemma continuous_expect [Finite α] (h : Continuous P) {F : ι → α → ℝ}
    (hf : ∀ x, Continuous (fun i => F i x)) :
    Continuous (fun i => (P i).expect (F i)) :=
  continuous_iff_continuousAt.mpr fun i =>
    tendsto_expect (h.tendsto i) (fun x => (hf x).tendsto i)

end Topology
end OAI.NumberTheory.Langlands.FinLaw
