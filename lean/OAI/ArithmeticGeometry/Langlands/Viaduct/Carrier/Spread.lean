module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Modification
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Crate

/-!
# Smoothing capacity on a strike grid
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


variable {g h : V.Cut → ℝ} {r s : ℝ}

/-- Measure of perturbation on cuts. -/
structure Jump (g : V.Cut → ℝ) (L : ℝ) : Prop where
  nn : 0 ≤ L
  bot : g ⊥ = 0
  lip (x y) : |g x - g y| ≤ L * dist x y

variable [Coherent R]

lemma Jump.abs {L : ℝ} (hg : Jump g L) (x : V.Cut) : |g x| ≤ L * V.rank := by
  have h := hg.lip x ⊥
  rw [hg.bot, sub_zero, dist_comm, dist_eq_rdist, rdist_of_le bot_le, rk_bot, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (rk_le x) hg.nn)

lemma Wins.cost {L : ℝ} {x} (hx : Wins g r x) (hr : 0 ≤ r)
    (hg : Jump g L) : fee x ≤ L * V.rank := by
  have t := hx.2 _ (.bot _)
  rw [net, hg.bot, fee_bot, rk_bot, net] at t
  linarith [le_abs_self (g x), hg.abs x, mul_nonneg hr (rk_nonneg x)]

open Classical in
def head (g : V.Cut → ℝ) (r : ℝ) : V.Cut :=
  if h : Venue g then (h.wins r).choose else ⊥

omit [Coherent R] in
lemma Venue.best (hg : Venue g) (r : ℝ) : Wins g r (head g r) := by
  rw [head, dite_eq_left hg]
  exact (hg.wins r).choose_spec

def cap (g : V.Cut → ℝ) (r : ℝ) : ℝ := net g (head g r) - r * rk (head g r)

omit [Coherent R] in
lemma Venue.mono (hg : Venue g) {L : ℝ} (hh : Jump h L)
    {x y} (hx : Wins g r x) (hy : Wins (g+h) s y) (hlt : L < s - r) :
    y ≤ x := by
  have hu := hx.2 _ (hx.1.sup hy.1)
  have hl := hy.2 _ (hx.1.inf hy.1)
  have hv := hg.super hx.1 hy.1
  have hj := (abs_le.mp (hh.lip y (x ⊓ y))).2
  rw [dist_comm, dist_eq_rdist, rdist_of_le inf_le_right] at hj
  unfold net at hu hl hv
  simp only [Pi.add_apply] at hl
  apply gap_nonpos.mp
  rw [gap, inf_comm]
  apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr hlt)
  linarith [congrArg (r * ·) (rk_sup_add_rk_inf x y)]

omit [Coherent R] in
lemma Jump.neg {L : ℝ} (hh : Jump h L) : Jump (-h) L where
  nn := hh.nn
  bot := by simp [hh.bot]
  lip x y := by
    rw [Pi.neg_apply, Pi.neg_apply, ← neg_sub', abs_neg]
    exact hh.lip x y

omit [Coherent R] in
lemma Venue.anti (hg : Venue g) (hrs : r < s) : head g s ≤ head g r := by
  have hj : Jump (0 : V.Cut → ℝ) 0 := ⟨le_rfl, rfl, by simp⟩
  exact hg.mono hj (hg.best r) (by rw [add_zero]; exact hg.best s) (sub_pos.mpr hrs)

omit [Coherent R] in
lemma Venue.osc (hg : Venue g) (hb : Venue (g+h)) {L : ℝ} (hh : Jump h L)
    {a : ℝ} (ha : L < a) (r : ℝ) :
    cap (g+h) (r+a) - cap g (r+a) ≤ h (head g (r+a)) +
      L * (rk (head g r) - rk (head g (r + 2*a))) := by
  let y := head (g+h) (r+a)
  have hy : Wins (g+h) (r+a) y := hb.best _
  have up := hg.mono hh (hg.best r) hy (by linarith)
  have tmp : Wins (g+h+ -h) (r+2*a) (head g (r+2*a)) := by
    rw [add_neg_cancel_right]; exact hg.best _
  have lo := hb.mono hh.neg hy tmp (by linarith)
  have d : dist y (head g (r+a)) ≤ rk (head g r) - rk (head g (r+2*a)) := by
    have ap := hh.nn.trans_lt ha
    rw [dist_eq_rdist, rdist_eq]
    exact sub_le_sub (rk_mono (sup_le up (hg.anti (by linarith))))
      (rk_mono (le_inf lo (hg.anti (by linarith))))
  have hj := (abs_le.mp (hh.lip y (head g (r+a)))).2.trans
    (mul_le_mul_of_nonneg_left d hh.nn)
  have hv := (hg.best (r+a)).2 y hy.1
  change net (g+h) y - _ - _ ≤ _
  rw [net, Pi.add_apply, cap]
  rw [net] at hv
  linarith only [hj,hv]

def avg (n : ℕ) (f : ℕ → ℝ) : ℝ := (∑ i ∈ Finset.range n, f i) / n

lemma avg_add (n : ℕ) (f g : ℕ → ℝ) :
    avg n (fun i => f i + g i) = avg n f + avg n g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

lemma avg_sub (n : ℕ) (f g : ℕ → ℝ) :
    avg n (fun i => f i - g i) = avg n f - avg n g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

lemma avg_mul (n : ℕ) (r : ℝ) (f : ℕ → ℝ) :
    avg n (fun i => r * f i) = r * avg n f := by
  rw [avg, ← Finset.mul_sum, mul_div_assoc]
  rfl

lemma avg_const {n : ℕ} (hn : 0 < n) (x : ℝ) : avg n (fun _ => x) = x := by
  rw [avg, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]

lemma avg_mono {n : ℕ} {f g : ℕ → ℝ} (h : ∀ i < n, f i ≤ g i) :
    avg n f ≤ avg n g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi))
    (Nat.cast_nonneg n)

lemma avg_le {n : ℕ} {f : ℕ → ℝ} {x : ℝ} (hn : 0 < n) (h : ∀ i < n, f i ≤ x) :
    avg n f ≤ x := (avg_mono h).trans_eq (avg_const hn x)

def soft (n : ℕ) (a : ℝ) (g : V.Cut → ℝ) : ℝ :=
  avg n fun i => cap g (i*(2*a) + a)

variable {n : ℕ} {a : ℝ}

lemma soft_le (hv : V.Neutral) (ha : 0 ≤ a) (g : V.Cut → ℝ) :
    soft n a g ≤ avg n (fun i => g (head g (i*(2*a)+a))) := by
  refine avg_mono fun i _ => ?_
  exact (sub_le_self _ (mul_nonneg (by positivity) (rk_nonneg _))).trans
    (sub_le_self _ (fee_nn hv _))

lemma Venue.raise (hg : Venue g) (hn : 0 < n) (ha : 0 ≤ a) :
    net g (head g 0) - n * (2*a) * V.rank ≤ soft n a g := by
  rw [← avg_const hn (_ - _)]
  apply avg_mono
  intro i hi
  have it : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  have le : i * (2*a) + a ≤ n * (2*a) := by nlinarith
  unfold cap
  refine le_trans ?_ ((hg.best _).2 _ (hg.best 0).1)
  exact sub_le_sub le_rfl (mul_le_mul le (rk_le _) (rk_nonneg _) (by positivity))

lemma Venue.rise (hg : Venue g) (hb : Venue (g+h)) {L : ℝ} (hh : Jump h L)
    (ha : L < a) (n : ℕ) :
    soft n a (g+h) - soft n a g ≤
      avg n (fun i => h (head g (i*(2*a) + a))) + L * V.rank / n := by
  let b (i : ℕ) := rk (head g (i*(2*a)))
  rw [soft, soft, ← avg_sub]
  calc
    _ ≤ avg n (fun i => h (head g (i*(2*a) + a)) + L * (b i - b (i+1))) := by
      refine avg_mono fun i _ => ?_
      unfold b
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact hg.osc hb hh ha _
    _ ≤ _ := by
      rw [avg_add]
      refine add_le_add le_rfl ?_
      rw [avg, ← Finset.mul_sum, Finset.sum_range_sub' b]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left
        ((sub_le_self (b 0) (rk_nonneg _)).trans (rk_le _)) hh.nn

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
