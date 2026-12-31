module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Chain
import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Restrict
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Histogram

/-!
# Chain rigidity via sparse swap

Compare a right step with any rank admitted at that subinterval
of a chain. The swap inequality iterated on a binary stack,
amplified via tensor powers, gives one bound; leastness the other.
No entropy needed here beyond the trim action theory.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Trim
open scoped Ac NNReal
open Entropy Entropy.Moment
open Real Filter Topology

variable {C : Ac.{0}} [Tensor C] {X Y : C} {r s t : Rank C} {w : ℝ}

private lemma win {σ x y : ℝ} (hy : 0 ≤ y) (hσ : 0 ≤ σ) (hs : σ < 1)
    (h : ∀ n k : ℕ, x ^ n ≤ k * y ^ n + σ ^ k) : x ≤ y := by
  have l : Tendsto (fun j : ℕ => max y (σ ^ j)) atTop (𝓝 y) := by
    simpa [hy] using tendsto_const_nhds (x := y) |>.max
      (tendsto_pow_atTop_nhds_zero_of_lt_one hσ hs)
  apply ge_of_tendsto l
  filter_upwards with j
  apply amplify j (hy.trans (le_max_left ..))
  intro n _
  have k : (j : ℝ) * n + 1 ≤ (n + 1 : ℝ) ^ j := by
    rw [add_comm, add_comm (n : ℝ)]
    exact one_add_mul_le_pow (by linarith) _
  apply (h n (j * n)).trans
  rw [Nat.cast_mul, pow_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right k (by positivity))
  rw [add_mul, one_mul]
  gcongr
  · exact le_max_left ..
  · exact le_max_right ..

variable (h : Step w r t) (f : Mor X Y)
include h

private lemma normalized (hd : 0 < (r.dim X : ℝ)) :
    (r.val f : ℝ) / r.dim X ≤ ((t.val f : ℝ) / r.dim X) ^ w := by
  rw [Real.div_rpow (by positivity) hd.le, div_le_div_iff₀ hd (by positivity)]
  have c : (r.val f : ℝ) ≤ (r.dim X : ℝ) ^ (1 - w) * (t.val f : ℝ) ^ w := by exact_mod_cast h.covers f
  apply (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq
  rw [mul_right_comm, ← Real.rpow_add hd, sub_add_cancel, rpow_one, mul_comm]

private lemma stack (hd : 0 < (r.dim X : ℝ)) :
    2 ^ (-w) * ((t.val (vertical f) : ℝ) / (r.dim X : ℝ) ^ 2) ^ w ≤ ((t.val f : ℝ) / r.dim X) ^ w := by
  rw [rpow_neg (by norm_num), inv_mul_le_iff₀ (by positivity), ← Real.mul_rpow (by norm_num) (by positivity)]
  apply rpow_le_rpow (by positivity) _ h.pos.le
  rw [div_le_iff₀ (by positivity)]
  have e : t.val (vertical f) ≤ 2 * t.val f * r.dim X := by
    apply (t.lift ..).trans_eq
    rw [t.mul, t.mul, ← h.dim, two_mul, add_mul, mul_comm (t.val (aid _))]
  rw [← NNReal.coe_le_coe] at e
  push_cast at e
  exact e.trans_eq (by field_simp)

variable (d : s.dim = r.dim) (swap : ∀ {X Y} (f : Mor X Y), 0 < r.dim X →
      (s.val f / r.dim X) ^ w ≤ r.val f / r.dim X +
        (2 : ℝ≥0) ^ (-w) * (s.val (vertical f) / (r.dim X) ^ 2) ^ w)
include d swap

private lemma iterate (hd : 0 < (r.dim X : ℝ)) (k : ℕ) :
    ((s.val f : ℝ) / r.dim X) ^ w ≤ k * ((t.val f : ℝ) / r.dim X) ^ w + (2 ^ (-w)) ^ k := by
  induction k generalizing X Y with
  | zero =>
    rw [Nat.cast_zero, zero_mul, zero_add, pow_zero]
    exact rpow_le_one (by positivity) ((div_le_one hd).mpr (by rw [← d]; exact s.le_dim_dom _)) h.pos.le
  | succ k ih =>
    specialize ih (vertical f) (by rw [r.dim_mul, NNReal.coe_mul]; positivity)
    rw [r.dim_mul, NNReal.coe_mul, ← sq] at ih
    have swap := swap f (by exact_mod_cast hd)
    rw [← NNReal.coe_le_coe] at swap
    push_cast at swap
    apply swap.trans
    apply (add_le_add (normalized h f hd)
      (mul_le_mul_of_nonneg_left ih (by positivity))).trans
    rw [mul_add, mul_left_comm _ (k : ℝ), Nat.cast_succ, add_mul, one_mul,
      ← add_assoc, add_comm _ ((k : ℝ) * _), pow_succ' _ k]
    exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left
      (stack h f hd) (by positivity)) _) _

lemma rigidity (cov : Covers r w s.quoted) : s = t := by
  ext X Y f
  refine le_antisymm ?_ (NNReal.coe_le_coe.mpr
    ((h.criterion (.soft (by rw [← d]; exact soft_rank s))).mp cov f))
  rcases (show 0 ≤ (r.dim X : ℝ) by positivity).eq_or_lt with e | hd
  · rw [← d] at e
    exact (show (s.val f : ℝ) ≤ s.dim X from s.le_dim_dom _).trans (e.ge.trans (by positivity))
  have hb : 0 ≤ (t.val f : ℝ) / r.dim X := by positivity
  rw [← div_le_div_iff_of_pos_right hd, ← rpow_le_rpow_iff (by positivity) hb h.pos]
  apply win (σ := 2 ^ (-w)) (by positivity) (by positivity)
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos h.pos))
  intro n k
  rw [rpow_pow_comm (by positivity), rpow_pow_comm hb, div_pow, div_pow,
    ← cost_pow, ← dim_pow, ← cost_pow]
  exact iterate h (powArr f n) d swap (by rw [dim_pow]; positivity) k

omit h d swap

public lemma Chain.eq_trim {T : Set ℝ} {s : ℝ → ℝ → Rank C}
    (h : Chain T s) {i j : ℝ} (hi : i ∈ T) (hj : j ∈ T) (lt : i < j) :
    s i j = (s 0 1).trim i j := by
  obtain ⟨p, q⟩ := (show Cut i j from ⟨(h.sub hi).1, lt, (h.sub hj).2⟩).duet (s 0 1)
  have u := lt.trans_le (h.sub hj).2
  have d := h.dim hi h.one u
  have k : s i 1 = (s 0 1).trim i 1 := by
    rcases (h.sub hi).1.eq_or_lt with rfl|g
    · rw [whole]
    have a := h.triple h.zero hi h.one g u
    rw [sub_zero, sub_zero, div_one, div_one] at a
    apply rigidity p d a.swap_right
    intro X Y f
    rw [← h.dim h.zero hi g, sub_sub_cancel]
    simpa only [Mor.aid_seq] using! a.compose (aid _) f
  rcases (h.sub hj).2.eq_or_lt with rfl|g
  · exact k
  rw [← k] at q
  have a := h.triple hi hj h.one lt g
  apply congrArg Rank.op (rigidity q (s := (s i j).op)
    (funext fun X => congrFun ((h.dim hi hj lt).trans d.symm) X.unop)
    (fun f hf => a.swap_left f.unop hf) _)
  intro X Y f
  change (s i 1).val f.unop ≤ (s i 1).dim X.unop ^ _ * _
  rw [d, ← h.dim hj h.one g, mul_comm,
    show 1 - (j - i) / (1 - i) = (1 - j) / (1 - i) by field_simp; ring]
  simpa only [Mor.seq_aid] using! a.compose f.unop (aid _)

end Trim

end OAI.NumberTheory.Langlands.BlochKato.Price
