module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

/-!
# Tensor Bernstein positivity by packing

A box polynomial (degree four in each of three variables) is certified
positive by a single integer encoding all 125 Bernstein coefficients,
with the binomial factors included.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Bern

open Finset

def B : ℕ := 2 ^ 48

abbrev Tri := ℕ × ℕ × ℕ

def diag (a : ℕ) : Tri := (a, a, a)

def idx (e : Tri) : ℕ := e.1 + 5 * e.2.1 + 25 * e.2.2

theorem idx_add (e f : Tri) : idx (e + f) = idx e + idx f := by
  simp [idx]
  omega

theorem idx_lt {e : Tri} (he : e ≤ diag 4) : idx e < 125 := by
  rcases he with ⟨h, h', h''⟩
  unfold idx
  simp only [diag] at *
  omega

def decode (i : ℕ) : Tri := (i % 5, (i/5) % 5, i/25)

theorem decode_idx {e : Tri} (he : e ≤ diag 4) : decode (idx e) = e := by
  rcases e with ⟨i, j, k⟩
  rcases he with ⟨h,h',h''⟩
  simp only [diag] at *
  simp [decode, idx]
  omega

def fac (x : ℝ) (d i : ℕ) : ℝ := (1 - x) ^ (d - i) * x ^ i

theorem fac_add (x : ℝ) {d d' i i' : ℕ} (h : i ≤ d) (h' : i' ≤ d') :
    fac x (d+d') (i+i') = fac x d i * fac x d' i' := by
  unfold fac
  rw [show d+d'-(i+i') = d-i+(d'-i') by omega, pow_add, pow_add]
  ring

theorem fac_nonneg {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) 1) (d i : ℕ) : 0 ≤ fac x d i :=
  mul_nonneg (pow_nonneg (sub_nonneg.mpr h.2) _) (pow_nonneg h.1 _)

theorem fac_pos {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) : ∃ i ≤ d, 0 < fac x d i := by
  rcases eq_or_lt_of_le h.1 with e|e
  · exact ⟨0, d.zero_le, by simp [fac, ← e]⟩
  exact ⟨d, le_rfl, by simpa [fac] using pow_pos e d⟩

abbrev W := ℝ × ℝ × ℝ

def Inside (w : W) : Prop := w.1 ∈ Set.Icc (0 : ℝ) 1 ∧
  w.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ w.2.2 ∈ Set.Icc (0 : ℝ) 1

def weight (w : W) (d e : Tri) : ℝ :=
  fac w.1 d.1 e.1 * fac w.2.1 d.2.1 e.2.1 * fac w.2.2 d.2.2 e.2.2

theorem weight_add (w : W) {d d' e e' : Tri} (h : e ≤ d) (h' : e' ≤ d') :
    weight w (d+d') (e+e') = weight w d e * weight w d' e' := by
  simp only [weight, Prod.fst_add, Prod.snd_add, fac_add _ h.1 h'.1,
    fac_add _ h.2.1 h'.2.1, fac_add _ h.2.2 h'.2.2]
  ring

variable {w : W} {d : Tri}

theorem weight_nonneg (hw : Inside w) (e : Tri) : 0 ≤ weight w d e :=
  mul_nonneg (mul_nonneg (fac_nonneg hw.1 _ _) (fac_nonneg hw.2.1 _ _)) (fac_nonneg hw.2.2 _ _)

theorem weight_pos (hw : Inside w) : ∃ e ≤ d, 0 < weight w d e := by
  obtain ⟨i, hi, i'⟩ := fac_pos hw.1 d.1
  obtain ⟨j, hj, j'⟩ := fac_pos hw.2.1 d.2.1
  obtain ⟨k, hk, k'⟩ := fac_pos hw.2.2 d.2.2
  exact ⟨(i,j,k), ⟨hi,hj,hk⟩, mul_pos (mul_pos i' j') k'⟩

/-- `z` encodes a box polynomial of multidegree `d`, Bernstein expansion
mass at most `m` and value `x` at `w`. -/
def Tracks (w : W) (d : Tri) (m z : ℤ) (x : ℝ) : Prop :=
  ∃ α : Type, ∃ _ : Fintype α, ∃ e : α → Tri, ∃ c : α → ℤ,
    (∀ i, e i ≤ d) ∧ (∑ i, |c i|) ≤ m ∧
    z = ∑ i, c i * B ^ idx (e i) ∧ x = ∑ i, c i * weight w d (e i)

namespace Tracks

theorem single (e : Tri) (he : e ≤ d) (c : ℤ) :
    Tracks w d |c| (c * B ^ idx e) (c * weight w d e) :=
  ⟨Unit, inferInstance, fun _ => e, fun _ => c, fun _ => he, by simp⟩

theorem int (c : ℤ) : Tracks w 0 |c| c c := by
  simpa [weight, fac, idx] using single (w := w) 0 le_rfl c

theorem zero : Tracks w d 0 0 0 := by
  simpa using single (w := w) d le_rfl 0

variable {m z m' z' : ℤ} {x x' : ℝ}

theorem mono (h : Tracks w d m z x) (hm : m ≤ m') : Tracks w d m' z x := by
  obtain ⟨α, _, e, c, hd, hc, h⟩ := h
  exact ⟨α, ‹_›, e, c, hd, hc.trans hm, h⟩

theorem neg (h : Tracks w d m z x) : Tracks w d m (-z) (-x) := by
  obtain ⟨α, _, e, c, hd, hc, rfl, rfl⟩ := h
  exact ⟨α, ‹_›, e, -c, hd, by simp [hc]⟩

theorem add (h : Tracks w d m z x) (h' : Tracks w d m' z' x') :
    Tracks w d (m+m') (z+z') (x+x') := by
  obtain ⟨α, _, e, c, hd, hc, rfl, rfl⟩ := h
  obtain ⟨β, _, f, g, hd', hg, rfl, rfl⟩ := h'
  exact ⟨α ⊕ β, inferInstance, Sum.elim e f, Sum.elim c g, by
    simp [hd, hd', Fintype.sum_sum_type]
    exact add_le_add hc hg⟩

theorem sub (h : Tracks w d m z x) (h' : Tracks w d m' z' x') :
    Tracks w d (m+m') (z-z') (x-x') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

theorem mul {d' : Tri} (h : Tracks w d m z x) (h' : Tracks w d' m' z' x') :
    Tracks w (d+d') (m*m') (z*z') (x*x') := by
  obtain ⟨α, _, e, c, hd, hc, rfl, rfl⟩ := h
  obtain ⟨β, _, f, g, hd', hg, rfl, rfl⟩ := h'
  refine ⟨α × β, inferInstance, fun i => e i.1 + f i.2, fun i => c i.1 * g i.2,
    fun i => ⟨Nat.add_le_add (hd _).1 (hd' _).1, Nat.add_le_add (hd _).2.1 (hd' _).2.1,
      Nat.add_le_add (hd _).2.2 (hd' _).2.2⟩, ?_, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul hc hg (sum_nonneg fun _ _ => abs_nonneg _)
      ((sum_nonneg fun _ _ => abs_nonneg _).trans hc))
    simp [Fintype.sum_prod_type, abs_mul, sum_mul_sum]
  · simp_rw [sum_mul_sum, Fintype.sum_prod_type, idx_add, pow_add]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  · simp_rw [sum_mul_sum, Fintype.sum_prod_type, Int.cast_mul, weight_add _ (hd _) (hd' _)]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm ..

theorem intMul (h : Tracks w d m z x) (c : ℤ) :
    Tracks w d (|c| * m) (c*z) (c*x) := by simpa using (int c).mul h

theorem collect (h : Tracks w (diag 4) m z x) :
    ∃ a : ℕ → ℤ, (∀ i, |a i| ≤ m) ∧
      z = ∑ i ∈ range 125, a i * B ^ i ∧
      x = ∑ i ∈ range 125, a i * weight w (diag 4) (decode i) := by
  obtain ⟨α, _, e, c, hd, hc, rfl, rfl⟩ := h
  refine ⟨fun i => ∑ t with idx (e t) = i, c t, fun i =>
    (abs_sum_le_sum_abs ..).trans (le_trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)) hc), ?_, ?_⟩
  · rw [← sum_fiberwise_of_maps_to (fun t _ => mem_range.mpr (idx_lt (hd t)))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    apply sum_congr rfl
    intro t ht
    rw [(mem_filter.mp ht).2]
  · rw [← sum_fiberwise_of_maps_to (fun t _ => mem_range.mpr (idx_lt (hd t)))]
    refine sum_congr rfl fun i _ => ?_
    rw [Int.cast_sum, sum_mul]
    apply sum_congr rfl
    intro t ht
    rw [← (mem_filter.mp ht).2, decode_idx (hd t)]

end Tracks

def half : ℕ := 2 ^ 47

def bias (n : ℕ) : ℕ :=
  Nat.rec 0 (fun _ x => half + B * x) n

def high (n : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => true) (fun _ f z => decide (half < z % B) && f (z / B)) n

def positive (z : ℤ) : Bool := high 125 (z + bias 125).toNat

theorem high_digits (d : ℕ → ℕ) (hd : ∀ i, d i < B) (n : ℕ)
    (h : high n (∑ i ∈ range n, d i * B ^ i)) : ∀ i < n, half < d i := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    let tail := ∑ i ∈ range n, d (i+1) * B ^ i
    have eq : (∑ i ∈ range (n+1), d i * B ^ i) = d 0 + B * tail := by
      unfold tail; rw [sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [eq] at h
    let z := d 0 + B * tail
    change (decide (half < z % B) && high n (z / B)) = true at h
    rw [show z = d 0 + B * tail from rfl, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt (hd 0), zero_add, Nat.mod_eq_of_lt (hd 0),
      Bool.and_eq_true, decide_eq_true_eq] at h
    rintro (_|i) hi
    · exact h.1
    exact ih (d := fun i => d (i+1)) (fun i => hd _) h.2 i (by omega)

theorem bias_sum (n : ℕ) : bias n = ∑ i ∈ range n, half * B ^ i := by
  induction n with
  | zero => rw [range_zero, sum_empty]; rfl
  | succ n ih =>
    change half + B * bias n = _
    rw [ih, sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
    exact congrArg (· + half) (sum_congr rfl fun i _ => by ring)

theorem Tracks.pos {m z : ℤ} {x : ℝ} (h : Tracks w (diag 4) m z x) (hw : Inside w)
    (hm : m < half) (hz : positive z) : 0 < x := by
  obtain ⟨a, ha, rfl, rfl⟩ := h.collect
  let d (i : ℕ) := (a i + half).toNat
  have hm' : (B : ℤ) = (half : ℤ) + half := by decide
  have hd (i : ℕ) : (d i : ℤ) = a i + half :=
    Int.toNat_of_nonneg (by have := (abs_le.mp (ha i)).1; omega)
  have hdb (i : ℕ) : d i < B := by
    have := (abs_le.mp (ha i)).2
    have := hd i
    omega
  have cast : ((∑ i ∈ range 125, d i * B ^ i : ℕ) : ℤ) =
      (∑ i ∈ range 125, a i * B ^ i) + bias 125 := by
    rw [bias_sum]
    simp [hd, add_mul, sum_add_distrib]
  rw [positive, ← cast, Int.toNat_natCast] at hz
  have ap (i : ℕ) (hi : i ∈ range 125) : (0 : ℝ) < a i := by
    have := high_digits d hdb _ hz i (mem_range.mp hi)
    have := hd i
    exact_mod_cast (by omega : (0 : ℤ) < a i)
  refine sum_pos' (fun i hi => mul_nonneg (ap i hi).le (weight_nonneg hw _)) ?_
  obtain ⟨e, he, hp⟩ := weight_pos (d := diag 4) hw
  have hi := mem_range.mpr (idx_lt he)
  exact ⟨_, hi, mul_pos (ap _ hi) (by rwa [decode_idx he])⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Bern
