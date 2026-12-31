module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Root growth for nonnegative submultiplicative sequences

Allows zeros; provides a bound by constant times any larger exponential.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open Filter Topology

def root (f : ℕ → ℝ) (n : ℕ) :=
  f n ^ ((n : ℝ)⁻¹)

def growth (f : ℕ → ℝ) :=
  ⨅ n : {n : ℕ // 0 < n}, root f n

structure Geometric (f : ℕ → ℝ) : Prop where
  nn (n : ℕ) : 0 < n → 0 ≤ f n
  times (m n : ℕ) : 0 < m → 0 < n → f (m+n) ≤ f m * f n

namespace Geometric

variable {f : ℕ → ℝ} (g : Geometric f)
include g

lemma root_nn (n) (hn : 0 < n) : 0 ≤ root f n := Real.rpow_nonneg (g.nn n hn) _

lemma le_root_iff {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    r ≤ root f n ↔ r ^ n ≤ f n := by
  have hn' : 0 < (n : ℝ) := by positivity
  rw [root, Real.le_rpow_inv_iff_of_pos hr (g.nn _ hn) hn', Real.rpow_natCast]

lemma le_root (n) (hn : 0 < n) : growth f ≤ root f n :=
  ciInf_le (f := fun i : {i : ℕ // 0 < i} => root f i)
    ⟨0, by rintro _ ⟨i,rfl⟩; exact g.root_nn _ i.property⟩ ⟨n,hn⟩

lemma le_growth {r : ℝ} (hr : 0 ≤ r) (h : ∀ n, 0 < n → r ^ n ≤ f n) : r ≤ growth f :=
  le_ciInf fun i => (g.le_root_iff i.property hr).mpr (h _ i.property)

lemma nonneg : 0 ≤ growth f := le_ciInf fun i => g.root_nn _ i.property

lemma pow_le (n) (hn : 0 < n) : growth f ^ n ≤ f n :=
  (g.le_root_iff hn g.nonneg).mp (g.le_root n hn)

lemma bound {a : ℝ} (ha : growth f < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, f n ≤ C * a ^ n := by
  have pa := lt_of_le_of_lt g.nonneg ha
  obtain ⟨m,mp,hm⟩ : ∃ m, 0 < m ∧ f m < a ^ m := by
    by_contra! hh
    exact (g.le_growth pa.le hh).not_gt ha
  obtain ⟨C,hC⟩ := ((Set.finite_Iic m).image (fun n => f n / a ^ n)).bddAbove
  use max C 0, le_max_right _ _
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases mn : n ≤ m
    · exact (div_le_iff₀ (pow_pos pa n)).mp
        ((hC ⟨n,mn,rfl⟩).trans (le_max_left ..))
    have hp : 0 < n - m := by omega
    have hi := ih (n-m) (by omega)
    generalize he : n - m = k at hp hi
    rw [show n = k + m by omega, pow_add, ← mul_assoc]
    exact (g.times _ _ hp mp).trans
      (mul_le_mul hi hm.le (g.nn m mp) (mul_nonneg (le_max_right ..) (pow_pos pa k).le))

lemma eventually_lt {C a b : ℝ} (ha : 0 ≤ a) (h : ∀ n, f n ≤ C * a ^ n)
    (lt : a < b) : ∀ᶠ n in atTop, root f n < b := by
  have bp := ha.trans_lt lt
  have t : Tendsto (fun n : ℕ => C * (a/b)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg ha bp.le) ((div_lt_one bp).mpr lt)).const_mul C
  filter_upwards [eventually_gt_atTop 0, t.eventually (gt_mem_nhds zero_lt_one)]
    with n hn hb
  change C * (a/b)^n < 1 at hb
  rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos bp n)] at hb
  rw [← not_le, g.le_root_iff hn bp.le]
  exact ((h n).trans_lt hb).not_ge

lemma bound_growth {C a : ℝ} (ha : 0 ≤ a) (h : ∀ n, f n ≤ C * a ^ n) :
    growth f ≤ a := by
  by_contra! lt
  obtain ⟨n,hn,hb⟩ := ((eventually_gt_atTop 0).and (g.eventually_lt ha h lt)).exists
  exact hb.not_ge (g.le_root n hn)

lemma limits : Tendsto (root f) atTop (𝓝 (growth f)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact hb.trans_le (g.le_root n hn)
  · intro b hb
    obtain ⟨a,ha,hb'⟩ := exists_between hb
    obtain ⟨C,_,h⟩ := g.bound ha
    exact g.eventually_lt (g.nonneg.trans ha.le) h hb'

end Geometric

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
