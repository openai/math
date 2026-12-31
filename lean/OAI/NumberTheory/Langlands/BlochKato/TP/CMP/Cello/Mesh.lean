module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Cone

/-!
# Meshing the layers

The partition bump uses a difference of steps, equivalently
a product of opposing steps. We retain some zero increments,
using hulls instead of actual supports for eligibility tests.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello

open Real
open scoped ContDiff

def bump (x : ℝ) :=
  smoothTransition (2*x+3/2) - smoothTransition (2*x-1/2)

lemma bump_nonneg (x : ℝ) : 0 ≤ bump x :=
  sub_nonneg.mpr (smoothTransition.monotone (by linarith))

lemma bump_smooth : ContDiff ℝ ∞ bump := by unfold bump; fun_prop

lemma bump_focus {x : ℝ} (hx : bump x ≠ 0) : |x| ≤ 3/4 := by
  rw [abs_le]
  constructor
  · by_contra! h
    exact hx (by rw [bump, smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), sub_zero])
  · by_contra! h
    exact hx (by rw [bump, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith), sub_self])

lemma bump_pair {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) : bump x + bump (x-1) = 1 := by
  rw [bump, bump, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (x := 2*(x-1) - 1/2) (by linarith),
    show 2*(x-1)+3/2 = 2*x-1/2 by ring]
  ring

lemma bump_compact : HasCompactSupport bump :=
  .of_support_subset_isCompact isCompact_Icc fun _ h => abs_le.mp (bump_focus h)

lemma bump_pair_only {x : ℝ} {z : ℤ} (h : bump (x - z) ≠ 0) :
    z = ⌊x⌋ ∨ z = ⌊x⌋ + 1 := by
  have hb := abs_le.mp (bump_focus h)
  have hlo : ⌊x⌋ < z + 1 := by
    exact_mod_cast (show (⌊x⌋ : ℝ) < z + 1 by linarith [Int.floor_le x])
  have hup : z < ⌊x⌋ + 2 := by
    exact_mod_cast (show (z : ℝ) < ⌊x⌋ + 2 by linarith [Int.lt_floor_add_one x])
  omega

namespace Deck

variable (D : Deck)

/-- Unmeshed layer s, in leaf units at lag x. -/
def layer (s : ℕ) (x : ℝ) :=
  if s = 0 then Free.leaf x else D.σ * Real.exp (-x)

@[simp] lemma layer_zero (x : ℝ) : D.layer 0 x = Free.leaf x := rfl

lemma layer_smooth (s : ℕ) : ContDiff ℝ ∞ (D.layer s) := by
  cases s
  · exact Free.smooth
  · change ContDiff ℝ ∞ (fun x => D.σ * Real.exp (-x))
    fun_prop

lemma layer_nonneg (s : ℕ) (x : ℝ) : 0 ≤ D.layer s x := by
  unfold layer
  split
  · exact Free.nonneg _
  · exact mul_nonneg D.σ_pos.le (Real.exp_pos _).le

lemma layer_sum (k : ℕ) (x : ℝ) :
    Real.exp x * ∑ s ∈ Finset.range (k+1), D.layer s x = Free.thick x + D.σ * k := by
  induction k with
  | zero => simp [Free.thick]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, layer, ite_eq_right k.succ_ne_zero]
    rw [mul_left_comm, ← Real.exp_add]
    simp; ring

lemma center_gap {s : ℕ} {z : ℤ} {x c : ℝ}
    (h : |x / D.mesh s - z| ≤ c) : |x - D.center s z| ≤ c * D.mesh s := by
  calc
    _ = |(x / D.mesh s - z) * D.mesh s| := by
      rw [sub_mul, div_mul_cancel₀ _ (D.mesh_pos s).ne', center, mul_comm]
    _ ≤ _ := by
      rw [abs_mul, abs_of_pos (D.mesh_pos _)]
      exact mul_le_mul_of_nonneg_right h (D.mesh_pos s).le

lemma valid_near {s : ℕ} {x : ℝ} (h : D.layer s x ≠ 0) {z : ℤ}
    (hz : |x / D.mesh s - z| ≤ 1) : D.Valid s z := by
  rintro rfl
  obtain ⟨hl,hu⟩ := Free.focus h
  constructor <;> linarith [abs_le.mp (D.center_gap hz), D.mesh_le 0, D.scales]

end Deck

namespace Node

variable {D : Deck} (p : Node D)

/-- Increment as a function of lag. -/
def inc (x : ℝ) := D.layer p.s x * bump (x / D.mesh p.s - p.z)

lemma nonneg (x : ℝ) : 0 ≤ p.inc x := mul_nonneg (D.layer_nonneg p.s x) (bump_nonneg _)

lemma smooth : ContDiff ℝ ∞ p.inc :=
  (D.layer_smooth p.s).mul (bump_smooth.comp (by fun_prop))

variable {p} {x : ℝ}

lemma bump_ne (h : p.inc x ≠ 0) : bump (x / D.mesh p.s - p.z) ≠ 0 := by
  exact right_ne_zero_of_mul h

lemma focus (h : p.inc x ≠ 0) : |x - p.center| ≤ 3/4 * D.mesh p.s :=
  D.center_gap (bump_focus (bump_ne h))

lemma focus_hull (h : p.inc x ≠ 0) : x ∈ p.hull :=
  mem_hull (by linarith [focus h, D.mesh_le p.s, D.σ_pos])

lemma compact (p : Node D) : HasCompactSupport p.inc :=
  .of_support_subset_isCompact (isCompact_closedBall p.center _) fun _ h => by
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact focus h

lemma separated {q : Node D} (h : ¬p ≤ q) (h' : ¬ q ≤ p) :
    ∃ ε > 0, ∀ x y : ℝ, p.inc x ≠ 0 → q.inc y ≠ 0 → ε ≤ dist x y := by
  refine ⟨D.mesh p.s / 4, by linarith [D.mesh_pos p.s], fun x y hx hy => ?_⟩
  rw [Real.dist_eq]
  by_contra! hc
  exact not_or.mpr ⟨h,h'⟩ (comparable (by
    rw [abs_lt]
    constructor <;> linarith [abs_le.mp (focus hx), abs_le.mp (focus hy),
      abs_lt.mp hc, D.mesh_pos q.s]))

variable (D)

/-- At a lag and in a layer, at most two nodes contribute; these give a partition. -/
lemma active (x : ℝ) (s : ℕ) : ∃ S : Finset (Node D),
    (∀ p ∈ S, p.s = s) ∧ (∑ p ∈ S, p.inc x) = D.layer s x ∧
    (∀ p, p.s = s → p.inc x ≠ 0 → p ∈ S) := by
  classical
  by_cases h : D.layer s x = 0
  · refine ⟨∅, by simp, by simp [h], fun p hp hn => ?_⟩
    exact (hn (by rw [inc, hp, h, zero_mul])).elim
  let y := x / D.mesh s
  have hl : 0 ≤ y - ⌊y⌋ := sub_nonneg.mpr (Int.floor_le _)
  have hu : y - ⌊y⌋ ≤ 1 := by linarith [Int.lt_floor_add_one y]
  have hl' : |y - ⌊y⌋| ≤ 1 := by rwa [abs_of_nonneg hl]
  have hu' : |y - (⌊y⌋ + 1 : ℤ)| ≤ 1 := by push_cast; rw [abs_le]; constructor <;> linarith
  let a : Node D := ⟨s,⌊y⌋,D.valid_near h hl'⟩
  let b : Node D := ⟨s,⌊y⌋+1,D.valid_near h hu'⟩
  have ne : a ≠ b := by
    intro e
    have : ⌊y⌋ = ⌊y⌋+1 := congrArg z e
    omega
  refine ⟨{a,b}, by simp [a, b], ?_, ?_⟩
  · rw [Finset.sum_pair ne]
    change D.layer s x * bump (y - ⌊y⌋) + D.layer s x * bump (y - (⌊y⌋ + 1 : ℤ)) = _
    rw [← mul_add, Int.cast_add, Int.cast_one, ← sub_sub, bump_pair hl hu, mul_one]
  · intro p hp hn
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hb := bump_ne hn
    rw [hp] at hb
    exact (bump_pair_only hb).imp (Node.ext hp) (Node.ext hp)

variable {D} {S : Finset (Node D)} {k : ℕ}

lemma sum_layer_eq (hs : ∀ p ∈ S, p.s = k)
    (hc : ∀ p, p.s = k → p.inc x ≠ 0 → p ∈ S) :
    (∑ p ∈ S, p.inc x) = D.layer k x := by
  obtain ⟨_,ht,he,ha⟩ := active D x k
  rw [← he]
  exact Finset.sum_congr_of_eq_on_inter
    (fun p hp hn => not_ne_iff.mp fun hz => hn (ha p (hs p hp) hz))
    (fun p hp hn => not_ne_iff.mp fun hz => hn (hc p (ht p hp) hz))
    (fun _ _ _ => rfl)

lemma sum_layer_le (hs : ∀ p ∈ S, p.s = k) (x : ℝ) :
    (∑ p ∈ S, p.inc x) ≤ D.layer k x := by
  classical
  obtain ⟨t,ht,_,ha⟩ := active D x k
  calc
    _ ≤ ∑ p ∈ S ∪ t, p.inc x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun p _ _ => p.nonneg x)
    _ = _ := sum_layer_eq (fun p hp => (Finset.mem_union.mp hp).elim (hs p) (ht p))
      (fun p hp hz => Finset.mem_union_right _ (ha p hp hz))

lemma thick_le (hs : ∀ p ∈ S, p.s ≤ k) (x : ℝ) :
    Real.exp x * (∑ p ∈ S, p.inc x) ≤ Free.thick x + D.σ * k := by
  have hm : ∀ p ∈ S, p.s ∈ Finset.range (k+1) :=
    fun p hp => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hs p hp))
  rw [← D.layer_sum, ← Finset.sum_fiberwise_of_maps_to hm]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ => sum_layer_le (fun _ h => (Finset.mem_filter.mp h).2) x)
    (Real.exp_pos _).le

lemma thick_eq (hs : ∀ p ∈ S, p.s ≤ k)
    (hc : ∀ p, p.s ≤ k → p.inc x ≠ 0 → p ∈ S) :
    Real.exp x * (∑ p ∈ S, p.inc x) = Free.thick x + D.σ * k := by
  have hm : ∀ p ∈ S, p.s ∈ Finset.range (k+1) :=
    fun p hp => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hs p hp))
  rw [← D.layer_sum, ← Finset.sum_fiberwise_of_maps_to hm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => sum_layer_eq (fun _ h => (Finset.mem_filter.mp h).2)
    (fun p hp hz => Finset.mem_filter.mpr ⟨hc p ?_ hz, hp⟩)
  rw [hp]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

end Node

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
