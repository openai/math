module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Side
public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Laws
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Bid
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Histogram

/-!
# Type tests for trim comparison

Tensor words of a given type, the test quantity obtained from stacking
them, and the associated bound on entropy.

MS: price:trims:comparison.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment

open scoped Ac
open Set MeasureTheory Filter Topology

variable {C : Ac.{0}} [Tensor C] {X Y Z W : C}

/-- Word index of given length. -/
def Word : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Word n

instance : (n : ℕ) → Fintype (Word n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    letI := instFintypeWord n
    inferInstanceAs (Fintype (Bool × Word n))

def count : {n : ℕ} → Word n → ℕ
  | 0, _ => 0
  | _ + 1, (false, i) => count i
  | _ + 1, (true, i) => count i + 1

def letterObj (X Y : C) : (n : ℕ) → Word n → C
  | 0, _ => tUnit C
  | n + 1, (b, i) => duo X Y b ⊗ₒ letterObj X Y n i

def word (f : Mor X Y) : (n : ℕ) → Rows (powObj X n) (letterObj X Y n)
  | 0 => fun _ => aid (tUnit C)
  | n + 1 => joint (probe f) (word f n)

abbrev Bucket (n k : ℕ) := {i : Word n // count i = k}

def entries (f : Mor X Y) (n k : ℕ) :
    Rows (powObj X n) (fun i : Bucket n k => letterObj X Y n i) :=
  fun i => word f n i

/-- Rank of vertical stack of all words with k f-letters. -/
def tally (r : Rank C) (f : Mor X Y) (n k : ℕ) := height r (entries f n k)

def priceBound (d p c : ℝ) (n k : ℕ) :=
  (d ^ n) ^ (1 - p⁻¹) * ((n.choose k : ℝ) * d ^ (n - k) * c ^ k) ^ p⁻¹

def Tests (r : Rank C) (f : Mor X Y) (p c : ℝ) : Prop :=
  ∀ n, 0 < n → ∀ k ≤ n, tally r f n k ≤ priceBound (r.dim X) p c n k

lemma count_le {n} (i : Word n) : count i ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rcases i with ⟨_|_, i⟩
    · exact (ih i).trans (Nat.le_succ n)
    · exact Nat.succ_le_succ (ih i)

lemma card_bucket (n k : ℕ) : Fintype.card (Bucket n k) = n.choose k := by
  rw [Fintype.card_subtype, ← Nat.cast_id (n := Finset.card _), ← Finset.sum_boole]
  induction n generalizing k with
  | zero =>
    change (∑ _ : Unit, if 0=k then 1 else 0) = _
    cases k <;> simp
  | succ n ih =>
    change (∑ i : Bool × Word n, if @count (n + 1) i=k then 1 else 0) = _
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    cases k <;> simp only [count, Nat.succ.injEq, ih, Nat.succ_ne_zero, ↓reduceIte]
    · rw [Finset.sum_const_zero, zero_add]
      exact (ih 0).trans (by simp)
    · exact congrArg (_ + ·) (ih _)

lemma dim_pow (r : Rank C) (X : C) (n : ℕ) :
    (r.dim (powObj X n) : ℝ) = (r.dim X : ℝ) ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact_mod_cast r.unit
  | succ n ih => rw [powObj, r.dim_mul, NNReal.coe_mul, ih, pow_succ']

lemma tally_le (r : Rank C) (f : Mor X Y) (n k : ℕ) :
    tally r f n k ≤ (r.dim X : ℝ) ^ n := by
  rw [← dim_pow]
  exact r.le_dim_dom _

lemma tally_nn (r : Rank C) (f : Mor X Y) (n k : ℕ) : 0 ≤ tally r f n k :=
  height_nn ..

private lemma shape_sum {I J : Type} {H : (I → ℝ) → ℝ} (h : Shape H)
    (g : J → I → ℝ) (s : Finset J) :
    H (∑ j ∈ s, g j) ≤ ∑ j ∈ s, H (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert j _ hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h.add ..).trans (add_le_add le_rfl ih)

variable (r : Rank C) (f : Mor X Y) {p c a : ℝ}

private lemma plain {I : Type} [Finite I] {U : I → C} (A : Rows X U) :
    entropy r A 1 = height r A := by
  rw [entropy_cash (z:=1) r A 1 (fun _ => cost_one _)]
  exact congrArg _ (funext fun _ => one_scalar _)

def weight (a : ℝ) (n : ℕ) (i : Word n) := a ^ (n - count i)

lemma word_entropy (ha : 0 ≤ a) (n : ℕ) :
    entropy r (probe f) (duo a 1) ^ n = entropy r (word f n) (weight a n) := by
  induction n with
  | zero =>
    rw [pow_zero, show weight a 0 = 1 from funext fun _ => pow_zero a, plain]
    rw [← cost_one r]
    exact le_antisymm (height_row r (word f 0) ()) (r.le_dim_dom _)
  | succ n ih =>
    have w : weight a (n + 1) = grid (duo a 1) (weight a n) := by
      funext ⟨b, i⟩
      cases b <;> simp only [weight, count, grid, duo]
      · rw [Nat.succ_sub (count_le i), pow_succ']
      · rw [one_mul, Nat.add_sub_add_right]
    rw [w, pow_succ', ih]
    exact (entropy_joint r (probe f) (word f n)
      (by rintro (_|_); exact ha; exact zero_le_one) (fun _ => pow_nonneg ha _)).symm

lemma by_bucket (ha : 0 ≤ a) (n : ℕ) :
    entropy r (probe f) (duo a 1) ^ n ≤
      ∑ k ∈ Finset.range (n + 1), a ^ (n - k) * tally r f n k := by
  rw [word_entropy _ _ ha]
  let term (k : ℕ) (i : Word n) := if count i = k then a ^ (n - k) else 0
  have w : weight a n = ∑ k ∈ Finset.range (n + 1), term k := by
    funext i
    simp [term, weight, count_le]
  rw [w]
  apply le_trans (shape_sum (entropy_shape ..) term _)
  refine Finset.sum_le_sum (fun k _ => ?_)
  rw [tally, ← plain, ← entropy_scale _ _ (pow_nonneg ha _)]
  apply entropy_le _ (aid _)
  intro i
  unfold term
  split
  · right
    exact ⟨⟨i, ‹_›⟩, by simp, by rw [Mor.aid_seq]; exact .refl _⟩
  · left; rfl

lemma bucket_le (ha : 0 ≤ a) (n k : ℕ) :
    a ^ (n - k) * tally r f n k ≤ entropy r (probe f) (duo a 1) ^ n := by
  rw [word_entropy _ _ ha, tally, ← plain, ← entropy_scale _ _ (pow_nonneg ha _)]
  apply entropy_le _ (aid _)
  intro i
  right
  exact ⟨i.val, by simp [weight, i.2], by rw [Mor.aid_seq]; exact .refl _⟩

/-- Explicit entropy approximation up to factor tending to 1. -/
lemma bucket_bounds (ha : 0 ≤ a) (n : ℕ) (hn : 0 < n) :
    let s := ∑ k ∈ Finset.range (n + 1), a ^ (n - k) * tally r f n k
    let e := entropy r (probe f) (duo a 1)
    e ≤ rt n s ∧ rt n s ≤ rt n (1 + n) * e := by
  intro s e
  have l : e ^ n ≤ s := by_bucket r f ha n
  have u : s ≤ (1 + n) * e ^ n := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      add_comm (n : ℝ)] using
      Finset.sum_le_sum (s := Finset.range (n + 1)) (fun k _ => bucket_le r f ha n k)
  have nn : 0 ≤ e := entropy_nn ..
  have p := pow_nonneg nn n
  rw [← rt_pow nn hn, ← rt_mul (by positivity) p]
  exact ⟨rt_le p l, rt_le (p.trans l) u⟩

section
open Real

private lemma single (hp : 1 ≤ p) (hc : 0 ≤ c) (ha : 0 ≤ a) {d : ℝ} (hd : 0 ≤ d)
    {n k : ℕ} (hk : k ≤ n) :
    a ^ (n - k) * priceBound d p c n k ≤ (d ^ (1 - p⁻¹) * (a ^ p * d + c) ^ p⁻¹) ^ n := by
  have pp : 0 < p := zero_lt_one.trans_le hp
  rw [mul_pow, rpow_pow_comm hd, rpow_pow_comm (by positivity), priceBound,
    mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have u : a ^ (n - k) = ((a ^ p) ^ (n - k)) ^ p⁻¹ := by
    rw [← rpow_pow_comm (by positivity), ← rpow_mul ha, mul_inv_cancel₀ pp.ne', rpow_one]
  rw [u, ← Real.mul_rpow (by positivity) (by positivity), add_comm, add_pow]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  exact le_trans (le_of_eq (by rw [mul_pow]; ring)) (Finset.single_le_sum
    (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

lemma Tests.bound (hp : 1 ≤ p) (hc : 0 ≤ c) (ha : 0 ≤ a) (T : Tests r f p c) :
    a * (r.dim X : ℝ) + tail r f a ≤
      (r.dim X : ℝ) ^ (1 - p⁻¹) * (a ^ p * (r.dim X : ℝ) + c) ^ p⁻¹ := by
  rw [tail, add_sub_cancel]
  apply amplify 1 (by positivity)
  intro n hn
  apply le_trans (by_bucket r f ha n)
  rw [pow_one, ← show ((Finset.range (n + 1)).card : ℝ) = n + 1 by simp, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ (fun k hk => ?_)
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (mul_le_mul_of_nonneg_left (T n hn k hk') (by positivity)).trans
    (single hp hc ha (by positivity) hk')

end

/-! ## Tests from a competitor -/

open NNReal Trim
variable {w : ℝ} {e : Quote C}

/-- Any inequality of this monomial form passes from soft to cheap. -/
lemma upgrade (g : Mor Z W) (u : ℝ≥0) (k : ℕ)
    (bound : ∀ e : Quote C, Soft r.dim e → e.val g ≤ u * e.val f ^ k)
    (h : Cheap r.dim e) : e.val g ≤ u * e.val f ^ k := by
  induction h with
  | soft s => exact bound _ s
  | geo _ _ ht h ih ih' =>
    refine (mul_le_mul' (rpow_le_rpow ih ht) (rpow_le_rpow ih' (sub_nonneg.mpr h))).trans_eq ?_
    rw [mul_rpow, mul_rpow, mul_mul_mul_comm, ← rpow_add_of_nonneg _ ht (sub_nonneg.mpr h),
      add_sub_cancel, rpow_one, ← rpow_natCast_mul, ← rpow_natCast_mul]
    simp only [mul_pow, ← rpow_mul_natCast, mul_comm (k : ℝ)]

lemma cheap_power (h : Cheap r.dim e) (n : ℕ) :
    e.val (powArr f n) ≤ e.val f ^ n := by
  rw [← one_mul (e.val f ^ _)]
  apply upgrade r f _ _ _ _ h
  intro e s
  rw [one_mul]
  induction n with
  | zero => rw [pow_zero, ← r.unit]; exact s.cap _
  | succ n ih =>
    rw [pow_succ']
    exact (s.tensor ..).trans (mul_le_mul_right ih _)

private lemma cap_word (h : Soft r.dim e) (n : ℕ) (i : Word n) :
    e.val (word f n i) ≤ r.dim X ^ (n - count i) * e.val f ^ count i := by
  induction n with
  | zero =>
    simp only [count, tsub_self, pow_zero, mul_one]
    rw [← r.unit]
    exact h.cap _
  | succ n ih =>
    rcases i with ⟨b, i⟩
    refine (h.tensor (probe f b) (word f n i)).trans ?_
    cases b
    · rw [count, Nat.succ_sub (count_le i), pow_succ', mul_assoc]
      exact mul_le_mul' (h.cap _) (ih i)
    · rw [count, Nat.add_sub_add_right, pow_succ', mul_left_comm]
      exact mul_le_mul_right (ih i) _

private lemma lifted {n k : ℕ} {s : Finset (Bucket n k)} (hs : s.Nonempty) :
    ∃ (W : C) (g : Mor (powObj X n) W),
      (∀ e : Quote C, Soft r.dim e →
        e.val g ≤ s.card * (r.dim X ^ (n - k) * e.val f ^ k)) ∧
      ∀ i ∈ s, Supplied (entries f n k i) g := by
  have cap (i : Bucket n k) (e : Quote C) (h : Soft r.dim e) := cap_word r f h n i
  simp only [show ∀ i : Bucket n k, count i.1 = k from fun i => i.2] at cap
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simp only [Finset.card_singleton, Nat.cast_one, one_mul]
    exact ⟨_, entries f n k i, cap i, by simpa using Supplied.refl (entries f n k i)⟩
  | cons i s _ _ ih =>
    obtain ⟨_, g, hi, k'⟩ := ih
    refine ⟨_, bip.lift (entries f n k i) g, ?_, ?_⟩
    · intro e h
      rw [Finset.card_cons, Nat.cast_add, Nat.cast_one, add_comm, add_mul, one_mul]
      exact (h.lift ..).trans (add_le_add (cap i e h) (hi e h))
    · intro j hj
      rcases Finset.mem_cons.mp hj with rfl | hj
      · exact supplied_fst ..
      · exact (k' _ hj).trans (supplied_snd ..)

lemma cheap_tests (hp : 1 ≤ p) (hc : Cheap r.dim e) (h : Covers r p⁻¹ e) :
    Tests r f p (e.val f) := by
  have pp := zero_lt_one.trans_le hp
  intro n _ k hk
  have hs : (Finset.univ : Finset (Bucket n k)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, card_bucket]; exact Nat.choose_pos hk
  obtain ⟨_, g, hx, K⟩ := lifted r f hs
  rw [Finset.card_univ, card_bucket] at hx
  simp only [← mul_assoc] at hx
  refine le_trans (height_le_cost r (fun i => K i (Finset.mem_univ i))) ?_
  rw [priceBound, ← dim_pow]
  have a := (h g).trans (mul_le_mul_right
    (rpow_le_rpow (upgrade r f g _ _ hx hc) (by positivity)) _)
  exact_mod_cast a

lemma candidate_tests (hp : 1 ≤ p) (hw : w ∈ Icc (0 : ℝ) 1)
    (h : Candidate r (1 - p⁻¹) (1 - p⁻¹ + w * p⁻¹) e) :
    Tests r f p ((Mix r w e).val f) :=
  cheap_tests r f hp (Cheap.mix r (.soft h.toSoft) hw.1 hw.2)
    ((separates ..).mp (fun g => h.cover g))

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment
