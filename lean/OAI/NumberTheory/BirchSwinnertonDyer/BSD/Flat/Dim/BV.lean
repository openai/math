module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Precision
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
## Joint template corrections

When replacing a product of many binary indicators by expansions using signed
powers of two plus correction terms, we may discard summands with too much
correction of either type and still have accuracy exponential even on scale larger
than the total work. The proof follows the lemma “Substitution at a
prescribed exponent” in AT (*Arithmetic tensor geometry*). First discard
too-heavy low corrections (where high terms can be summed with ordinary to
cancel). Then discard too-heavy high corrections by divisibility.

`Expansion` indexes a template and counts correction mass. For each entry separately
we give the contribution of each choice (including any exterior scalar).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

structure Expansion where
  Choice : Type
  [finite : Fintype Choice]
  /-- Optional correction label: false = low, true = high. -/
  corr : Choice → Option Bool
  size : ℕ
  pos : 0 < size

attribute [instance] Expansion.finite

namespace Expansion

variable {R : ℕ}

def piece (d : Expansion) (f : d.Choice → ℚ) (k : Option Bool) : ℚ :=
  ∑ j, if d.corr j = k then f j else 0

/-- Exact decomposition with correction guarantees, at accuracy rate R. -/
structure Sound (d : Expansion) (R : ℕ) (x : ℚ) (f : d.Choice → ℚ) : Prop where
  digit : Dig x
  sum : ∑ j, f j = x
  low : PowBd (-(R : ℤ) * d.size) (d.piece f (some false))
  high : High ((R : ℤ)^2 * d.size) (d.piece f (some true))
  den : High (-2 * (R : ℤ) * d.size) (d.piece f (some false))

theorem Sound.piece_high {d : Expansion} {x : ℚ} {f : d.Choice → ℚ}
    (h : d.Sound R x f) (k : Option Bool) :
    High (-2 * (R : ℤ) * d.size) (d.piece f k) := by
  let D := -2 * (R : ℤ) * d.size
  have hn : D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (by positivity)
  have hu := h.high.mono (hn.trans (by positivity))
  match k with
  | some false => exact h.den
  | some true => exact hu
  | none =>
    have e : d.piece f none = x - d.piece f (some false) - d.piece f (some true) := by
      rw [← h.sum]
      unfold piece
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases d.corr j with _ | (_|_) <;> simp
    rw [e]
    exact ((h.digit.intVal.high.mono hn).sub h.den).sub hu

theorem Sound.mask_low {d : Expansion} {x : ℚ} {f : d.Choice → ℚ}
    (h : d.Sound R x f) (b : Bool) :
    PowBd (1 - (R : ℤ) * ((if b then d.size else 0 : ℕ) : ℤ))
      (∑ j, if decide (d.corr j = some false) = b then f j else 0) := by
  cases b with
  | false =>
    simp only [decide_eq_false_iff_not, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero]
    convert h.digit.powBd.sub (h.low.mono (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))) using 1
    · simp
    rw [← h.sum, piece, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by split <;> simp_all)
  | true =>
    simp only [↓reduceIte, decide_eq_true_eq]
    exact h.low.mono (by rw [neg_mul]; omega)

/-- Correction weight charged for a particular expansion choice. -/
def charge (d : Expansion) (j : d.Choice) (b : Bool) : ℕ :=
  if d.corr j = some b then d.size else 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → Expansion)
  (f : (i : ι) → (d i).Choice → ℚ)

theorem sum_profile {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a : (i : ι) → (d i).Choice → κ) (P : (ι → κ) → Prop) [DecidablePred P] :
    (∑ j : ∀ i, (d i).Choice, if P (fun i => a i (j i)) then ∏ i, f i (j i) else 0) =
     ∑ v ∈ Finset.univ.filter P, ∏ i, ∑ c, if a i c = v i then f i c else 0 := by
  simp_rw [Fintype.prod_sum, Finset.prod_ite_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mem_univ, true_implies]
  simp_rw [show ∀ v : ι → κ, (∀ i, a i (j i) = v i) ↔ (fun i => a i (j i)) = v from
    fun _ => funext_iff.symm]
  simp

/-- Sufficient rate for replacing total size ≤ A⋅W through precision r⋅W,
keeping only joint choices with B⋅charge ≤ W for each correction class. -/
def rate (A r B : ℕ) : ℕ := (r + 2*A) * B + 1

private theorem big {A r B R W s : ℕ} (hr : rate A r B ≤ R) (h : W < B * s) :
    (r : ℤ) * W + 2 * (A * W) ≤ (R : ℤ) * s := by
  exact_mod_cast show r * W + 2 * (A * W) ≤ R * s from calc
    _ = (r + 2*A) * W := by ring
    _ ≤ (r + 2*A) * (B*s) := Nat.mul_le_mul_left _ h.le
    _ ≤ R * s := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans hr)

private theorem high_aux {A r B R W s S : ℕ} (hr : rate A r B ≤ R)
    (h : W < B * s) (hS : S ≤ A * W) :
    (r : ℤ) * W ≤ (R : ℤ)^2 * s - 2 * R * S := by
  have hR : 1 ≤ (R : ℤ) := by unfold rate at hr; omega
  have hS' : (S : ℤ) ≤ A * W := by exact_mod_cast hS
  nlinarith [big hr h,
    mul_le_mul_of_nonneg_left (big hr h) (show 0 ≤ (R:ℤ) by positivity),
    mul_le_mul_of_nonneg_left hS' (show 0 ≤ (R:ℤ) by positivity),
    mul_le_mul_of_nonneg_right hR (show 0 ≤ (r:ℤ) * W by positivity)]

variable {A r B W : ℕ} {x : ι → ℚ}

private theorem low_bad (hr : rate A r B ≤ R)
    (hvol : ∑ i, (d i).size ≤ A * W) (hs : ∀ i, (d i).Sound R (x i) (f i)) :
    PowBd (-((r : ℤ) * W)) (∑ j : ∀ i, (d i).Choice,
      if W < B * ∑ i, (d i).charge (j i) false then ∏ i, f i (j i) else 0) := by
  let P (v : ι → Bool) := W < B * ∑ i, if v i then (d i).size else 0
  have e := sum_profile d f (fun i c => decide ((d i).corr c = some false)) P
  simp only [P,decide_eq_true_eq] at e
  unfold charge
  rw [e]
  refine (PowBd.sum' (n := Fintype.card ι) (k := -((r:ℤ)*W)-Fintype.card ι)
    ((Finset.card_filter_le ..).trans (by simp)) ?_).mono (by omega)
  intro v hv
  have hb := big hr (Finset.mem_filter.mp hv).2
  push_cast only [Nat.cast_sum] at hb
  have hc : (Fintype.card ι:ℤ) ≤ A * W := by
    exact_mod_cast show Fintype.card ι ≤ A * W by
      have m : (∑ _ : ι, 1) ≤ ∑ i, (d i).size := Finset.sum_le_sum fun i _ => (d i).pos
      simpa using m.trans hvol
  refine (PowBd.prod fun i => (hs i).mask_low (v i)).mono ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  omega

private theorem high_bad (hr : rate A r B ≤ R)
    (hvol : ∑ i, (d i).size ≤ A * W) (hs : ∀ i, (d i).Sound R (x i) (f i)) :
    High ((r : ℤ) * W) (∑ j : ∀ i, (d i).Choice,
      if B * ∑ i, (d i).charge (j i) false ≤ W ∧ W < B * ∑ i, (d i).charge (j i) true
        then ∏ i, f i (j i) else 0) := by
  let w (v : ι → Option Bool) (b : Bool) (i : ι) : ℕ := if v i = some b then (d i).size else 0
  let P (v : ι → Option Bool) := B * ∑ i, w v false i ≤ W ∧ W < B * ∑ i, w v true i
  have e := sum_profile d f (fun i => (d i).corr) P
  dsimp only [P, w] at e
  unfold charge
  rw [e]
  refine High.sum' fun v hv => ?_
  have hs' (i) : High ((R:ℤ)^2 * (w v true i) - 2 * R * (d i).size)
      ((d i).piece (f i) (v i)) := by
    unfold w
    split
    · rename_i h
      rw [h]
      exact (hs i).high.mono (sub_le_self _ (by positivity))
    · rw [Nat.cast_zero, mul_zero, zero_sub, ← neg_mul, ← neg_mul]
      exact (hs i).piece_high _
  refine (High.prod hs').mono ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum]
  exact high_aux hr (Finset.mem_filter.mp hv).2.2 hvol

/-- Joint replacement theorem, per-entry version. Apply under integral
contractions using `Through.mul_left`, `Through.sum`, `Through.clip`. -/
theorem batch (hr : rate A r B ≤ R)
    (hvol : ∑ i, (d i).size ≤ A * W) (hs : ∀ i, (d i).Sound R (x i) (f i)) :
    Through ((r:ℤ) * W) (∏ i, x i) (∑ j : ∀ i, (d i).Choice,
      if ∀ b, B * ∑ i, (d i).charge (j i) b ≤ W then ∏ i, f i (j i) else 0) := by
  refine ⟨_, high_bad d f hr hvol hs, ?_⟩
  convert low_bad d f hr hvol hs using 1
  simp_rw [show x = fun i => ∑ j, f i j from funext fun i => (hs i).sum.symm, Fintype.prod_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Bool.forall_bool]
  split_ifs <;> first | omega | simp

end Expansion

/-! Rail index type, and finiteness of binary vectors. -/

def bitVecEquiv (n : ℕ) : BitVec n ≃ Fin (2^n) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv _ := rfl
  right_inv _ := rfl

scoped instance {n : ℕ} : Fintype (BitVec n) := Fintype.ofEquiv _ (bitVecEquiv n).symm

@[simp] theorem card_bitVec (n : ℕ) : Fintype.card (BitVec n) = 2^n := by
  rw [Fintype.card_congr (bitVecEquiv n), Fintype.card_fin]

/-- Rail labels, indexed by axis, end (false = negative), and slot. -/
abbrev Rail (k : ℕ) (Slot : Type) := Fin k → Bool → Slot → Bool

variable {k : ℕ} {Slot : Type}

open Classical in
noncomputable def railId (x : Rail k Slot) : ℚ :=
  if ∀ i, x i false = x i true then 1 else 0

theorem railId_eq (x : Rail k Slot) [Decidable (∀ i, x i false = x i true)] :
    railId x = if ∀ i, x i false = x i true then 1 else 0 := by
  unfold railId
  congr

theorem dig_railId (x : Rail k Slot) : Dig (railId x) := by
  unfold railId
  split <;> simp

theorem card_rail [Fintype Slot] [DecidableEq Slot] :
    Fintype.card (Rail k Slot) = 2^(2*k*Fintype.card Slot) := by
  simp [Rail,← pow_mul]
  ac_rfl


/-! Wire motif template API. -/

abbrev Ends {D : Type} (w : D → ℕ) := (e : D) → Bool → BitVec (w e)
abbrev Words {D : Type} (w : D → ℕ) := (e : D) → BitVec (w e)

variable {P D S : Type}

def Words.ends {w : D → ℕ} (x : Words w) : Ends w := fun e _ => x e

/-- Agreement at point p. -/
def Ends.agree {w : D → ℕ} (x : Ends w) (loc : D → Bool → P) (p : P) (y : Ends w) : Prop :=
  ∀ e i, loc e i = p → x e i = y e i

open Classical in
noncomputable def wireId {w : D → ℕ} (x : Ends w) : ℚ :=
  if ∀ e, x e false = x e true then 1 else 0

def WireConn (loc : S → Bool → P) : Prop :=
  ∀ f : P → Bool, (∀ e, f (loc e false) = f (loc e true)) → ∀ p q, f p = f q

/-- A template summand, expanding demand wires in terms of supply wires with
a ternary restriction at each point. -/
structure Move (dem : D → Bool → P) (sup : S → Bool → P) (w : D → ℕ) where
  power : ℤ
  width : S → ℕ
  ker : P → Ends w → Ends width → ℚ
  loc {p x x' y y'} : Ends.agree x dem p x' → Ends.agree y sup p y' →
    ker p x y = ker p x' y'
  digit (p x y) : Dig (ker p x y)


/-- Choice index, correction class, charged size, and individual wire summands. -/
structure Template (dem : D → Bool → P) (sup : S → Bool → P) (w : D → ℕ)
    extends Expansion where
  move : Choice → Move dem sup w

variable {dem : D → Bool → P} {sup : S → Bool → P} {w : D → ℕ}
    [Fintype P] [Fintype S] [DecidableEq S]

def Move.eval (m : Move dem sup w) (x : Ends w) : ℚ :=
  ∑ y : Words m.width, ∏ p, m.ker p x y.ends

theorem Move.intVal_eval (m : Move dem sup w) (x : Ends w) : IntVal (m.eval x) :=
  IntVal.sum (fun _ => IntVal.prod (fun _ => (m.digit ..).intVal))

def Move.value (m : Move dem sup w) (x : Ends w) : ℚ :=
  2^m.power * m.eval x

/-- Template soundness with error rate R. -/
def Template.Valid (t : Template dem sup w) (R : ℕ) : Prop :=
  ∀ x, t.toExpansion.Sound R (wireId x) (fun j => (t.move j).value x)

theorem card_words (v : S → ℕ) : Fintype.card (Words v) = 2^(∑ s, v s) := by
  simp [Words,Finset.prod_pow_eq_pow_sum]

theorem Move.powBd_eval (m : Move dem sup w) (x : Ends w) :
    PowBd ((∑ s, m.width s : ℕ) : ℤ) (m.eval x) := by
  simpa only [zero_add,Move.eval] using PowBd.sum (card_words m.width).le
    (fun y => (Dig.prod (fun p => m.digit p x y.ends)).powBd)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
