module

public import OAI.Analysis.AsymptoticField.SeparatedParameters.Definition
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Order.Filter.Finite
import Mathlib.Basic.Finite.Prod


namespace OAI.Analysis.AsymptoticField

@[expose] public section

namespace SeparatedParameters.Separate
open Set Filter

def Rel {α : Type} [LinearOrder α] : Ordering → α → α → Prop
  | .lt => (· < ·)
  | .eq => (· = ·)
  | .gt => (· > ·)

/-! ## Rational coefficients

Store a coefficient as (P-N)/D, so we can compute with naturals in
the kernel. The intent is to use reduced fractions with P or N zero;
the only invariant we need for soundness is that D is positive
(by representation, D - 1). GCDs help keep the numbers small;
like the other arithmetic they are primitive for kernel reduction.
-/

-- Use primitive operations throughout (Nat.add, ble, etc.).
structure Q where
  pos : ℕ
  neg : ℕ
  pred : ℕ

namespace Q

def den (a : Q) := a.pred.add 1
theorem den_pos (a : Q) : 0 < a.den := Nat.succ_pos _

noncomputable def val (a : Q) : ℝ := (a.pos - (a.neg : ℝ)) / a.den

def raw (p n d : ℕ) : Q := ⟨p, n, d.sub 1⟩

lemma val_raw (p n : ℕ) {d : ℕ} (h : 0 < d) :
    (raw p n d).val = (p - (n : ℝ)) / d := by
  exact congrArg (fun e : ℕ => _ / (e : ℝ)) (Nat.sub_add_cancel h)

def nat (n : ℕ) : Q := raw n 0 1

lemma val_nat (n : ℕ) : (nat n).val = n := by
  simp only [nat, val_raw _ _ Nat.zero_lt_one, Nat.cast_zero, sub_zero, Nat.cast_one, div_one]

def minus (a : Q) : Q := ⟨a.neg, a.pos, a.pred⟩

lemma val_minus (a : Q) : a.minus.val = -a.val := by
  rw [val, val, ← neg_div, neg_sub]; rfl

def frac (n d : ℕ) : Q :=
  let g := n.gcd d
  raw (n.div g) 0 (d.div g)

lemma val_frac (n : ℕ) {d} (h : 0 < d) : (frac n d).val = (n : ℝ) / d := by
  have hg := Nat.gcd_pos_of_pos_right n h
  change (raw (n / _) 0 (d / _)).val = _
  rw [val_raw _ _ (Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_right n d)) hg),
    Nat.cast_zero, sub_zero, Nat.cast_div (Nat.gcd_dvd_left n d),
    Nat.cast_div (Nat.gcd_dvd_right n d), div_div_div_cancel_right₀]
  all_goals exact Nat.cast_ne_zero.mpr hg.ne'

def make (p n d : ℕ) : Q :=
  bif n.ble p then frac (p.sub n) d else (frac (n.sub p) d).minus

lemma val_make (p n : ℕ) {d : ℕ} (h : 0 < d) :
    (make p n d).val = (p - (n : ℝ)) / d := by
  rw [make, Nat.sub_eq, Nat.sub_eq]
  cases e : n.ble p
  · have en : p ≤ n := le_of_not_ge (mt Nat.ble_eq.mpr (by simp [e]))
    rw [Bool.cond_false, val_minus, val_frac _ h, Nat.cast_sub en, ← neg_div, neg_sub]
  · rw [Bool.cond_true, val_frac _ h, Nat.cast_sub (Nat.ble_eq.mp e)]

def add (x y : Q) : Q := make
  ((x.pos.mul y.den).add (x.den.mul y.pos))
  ((x.neg.mul y.den).add (x.den.mul y.neg)) (x.den.mul y.den)
def mul (x y : Q) : Q := make
  ((x.pos.mul y.pos).add (x.neg.mul y.neg))
  ((x.pos.mul y.neg).add (x.neg.mul y.pos)) (x.den.mul y.den)

lemma val_add (x y : Q) : (add x y).val = x.val + y.val := by
  simp only [add, Nat.add_eq, Nat.mul_eq, val_make _ _ (Nat.mul_pos x.den_pos y.den_pos),
    Nat.cast_add, Nat.cast_mul]
  rw [val, val, div_add_div _ _ (Nat.cast_ne_zero.mpr x.den_pos.ne')
    (Nat.cast_ne_zero.mpr y.den_pos.ne')]
  congr 1
  rw [sub_mul, mul_sub, sub_add_sub_comm]

lemma val_mul (x y : Q) : (mul x y).val = x.val * y.val := by
  simp only [mul, Nat.add_eq, Nat.mul_eq, val_make _ _ (Nat.mul_pos x.den_pos y.den_pos),
    Nat.cast_add, Nat.cast_mul]
  rw [val, val, div_mul_div_comm]
  congr 1
  rw [sub_mul, mul_sub, mul_sub, sub_sub_eq_add_sub, sub_add_eq_add_sub, sub_sub]

def isZero (x : Q) := x.pos.beq x.neg

lemma isZero_iff (x : Q) : x.isZero = true ↔ x.val = 0 := by
  simp [isZero, Nat.beq_eq, val, sub_eq_zero, x.den_pos.ne']

def sign (x : Q) : Ordering :=
  bif x.isZero then .eq else bif x.pos.ble x.neg then .lt else .gt

def inv (x : Q) : Q :=
  match x.sign with
  | .gt => raw x.den 0 (x.pos.sub x.neg)
  | .eq => nat 0
  | .lt => raw 0 x.den (x.neg.sub x.pos)

lemma rel_sign_nat (x : Q) : Rel x.sign x.pos x.neg := by
  rw [sign, isZero]
  cases e : x.pos.beq x.neg
  · have ne := mt Nat.beq_eq.mpr (by rw [e]; decide)
    cases h : x.pos.ble x.neg
    · exact lt_of_not_ge (mt Nat.ble_eq.mpr (by rw [h]; decide))
    · exact lt_of_le_of_ne (Nat.ble_eq.mp h) ne
  · exact Nat.beq_eq.mp e

lemma rel_sign (x : Q) : Rel x.sign x.val 0 := by
  have hd : 0 < (x.den : ℝ) := Nat.cast_pos.mpr x.den_pos
  have h := x.rel_sign_nat
  generalize x.sign = o at *
  cases o
  · exact div_neg_of_neg_of_pos (sub_neg.mpr (Nat.cast_lt.mpr h)) hd
  · rw [val, Rel, show _ = _ from h, sub_self, zero_div]
  · exact div_pos (sub_pos.mpr (Nat.cast_lt.mpr h)) hd

lemma val_inv (x : Q) : x.inv.val = x.val⁻¹ := by
  have h := x.rel_sign_nat
  rw [inv]
  conv => rhs; rw [val, inv_div]
  generalize x.sign = o at *
  cases o <;> simp only [Rel] at h ⊢
  · rw [Nat.sub_eq, val_raw _ _ (Nat.sub_pos_of_lt h), Nat.cast_sub h.le,
      Nat.cast_zero, zero_sub, ← neg_div_neg_eq, neg_neg, neg_sub]
  · rw [val_nat, Nat.cast_zero, h, sub_self, div_zero]
  · rw [Nat.sub_eq, val_raw _ _ (Nat.sub_pos_of_lt h), Nat.cast_sub h.le, Nat.cast_zero, sub_zero]

def int : ℤ → Q
  | .ofNat n => nat n
  | .negSucc n => (nat n.succ).minus

def rat (r : ℚ) : Q := mul (int r.num) (inv (nat r.den))

def sci (m : ℕ) (s : Bool) (e : ℕ) : Q :=
  bif s then frac m (Nat.pow 10 e) else nat (m.mul (Nat.pow 10 e))

lemma val_int (z : ℤ) : (int z).val = z := by
  cases z <;> simp [int, val_nat, val_minus]

lemma val_rat (r : ℚ) : (rat r).val = r := by
  rw [rat, val_mul, val_int, val_inv, val_nat, ← div_eq_mul_inv, ← Rat.cast_def]

lemma val_sci (m : ℕ) (s : Bool) (e : ℕ) :
    (sci m s e).val = OfScientific.ofScientific m s e := by
  rw [← Rat.cast_ofScientific, Lean.Grind.LawfulOfScientific.ofScientific_def]
  have h : 0 < (10 : ℕ) ^ e := Nat.pow_pos (by decide)
  rw [sci, Nat.mul_eq, Nat.pow_eq]
  cases s <;> simp [val_nat, val_frac _ h]

end Q

/-! ## Monomials

A word codes a power product. In normal form the indices (`q : ℚ`)
are strictly decreasing, so higher priority first, and each power is
nonzero. -/

abbrev Letter := ℚ × ℤ
abbrev Word := List Letter

-- Direct recursor for kernel reduction performance on short lists
def fold {α β : Type} (z : β) (f : α → List α → β → β) : List α → β :=
  List.rec z f

lemma fold_cons {α β : Type} (z : β) (f : α → List α → β → β) a t :
    fold z f (a :: t) = f a t (fold z f t) := rfl

namespace Word

/-- A Laurent monomial: list of variable-power pairs,
usually in descending order of priority. -/
noncomputable def eval (p : Params) : Word → ℝ
  | [] => 1
  | a :: t => p.B a.1 ^ a.2 * eval p t

lemma pos (p : Params) (w : Word) : 0 < w.eval p := by
  induction w with
  | nil => exact zero_lt_one
  | cons _ _ ih => exact mul_pos (zpow_pos (p.B_pos _) _) ih

def inv : Word → Word := fold [] fun a _ r => (a.1, -a.2) :: r

def insert (a : Letter) : Word → Word :=
  fold [a] fun b t r =>
    bif a.1 == b.1 then
      let z := a.2 + b.2
      bif z == 0 then t else (a.1, z) :: t
    else bif a.1 < b.1 then b :: r else a :: b :: t

def mulAux (x y : Word) : Word := fold y (fun a _ => insert a) x

def mul (x y : Word) : Word :=
  match y with
  | [] => x
  | _ :: _ => mulAux x y

def div (x y : Word) := mul x (inv y)

variable (p : Params)

lemma eval_inv (w : Word) : eval p (inv w) = (eval p w)⁻¹ := by
  unfold inv
  induction w with
  | nil => exact inv_one.symm
  | cons => simp only [eval, fold_cons, zpow_neg, mul_inv, *]

lemma eval_insert (a) (w : Word) : eval p (insert a w) = p.B a.1 ^ a.2 * eval p w := by
  unfold insert
  induction w with
  | nil => rfl
  | cons b t ih =>
    simp only [eval, fold_cons, Bool.cond_eq_ite, beq_iff_eq] at ih ⊢
    split
    · rename_i h
      rw [← h, ← mul_assoc, ← zpow_add₀ (p.B_pos _).ne']
      split
      · rename_i h'; rw [h', zpow_zero, one_mul]
      · rfl
    · split
      · rw [eval, ih, mul_left_comm]
      · rfl

lemma eval_mul (x y : Word) : eval p (mul x y) = eval p x * eval p y := by
  cases y
  · exact (mul_one _).symm
  · rw [mul, mulAux]
    induction x with
    | nil => exact (one_mul _).symm
    | cons _ _ ih => rw [fold_cons, eval_insert, ih]; exact (mul_assoc ..).symm

lemma eval_div (x y : Word) : eval p (div x y) = eval p x / eval p y := by
  rw [div, eval_mul, eval_inv, div_eq_mul_inv]

/-- For sorting: compare by dividing and looking at the leading power.
An equality verdict certifies equal value, the other cases are just
heuristics. -/
def cmp (x y : Word) : Ordering :=
  match div x y with
  | [] => .eq
  | a :: _ => match a.2 with
    | .ofNat _ => .gt
    | _ => .lt

lemma eval_eq {x y : Word} (h : cmp x y = .eq) : eval p x = eval p y := by
  rw [← div_eq_one_iff_eq (pos p y).ne', ← eval_div]
  rw [cmp] at h
  split at h
  · rename_i e; rw [e]; rfl
  · split at h <;> cases h

def below (q : ℚ) : Word → Bool
  | [] => true
  | a :: t => a.1 < q && below q t

theorem earlier {q : ℚ} {w : Word} (h : below q w) : Earlier q (fun p => w.eval p) := by
  induction w with
  | nil => exact fun _ _ _ => rfl
  | cons a t ih =>
    simp only [below, Bool.and_eq_true, decide_eq_true_eq] at h
    intro p p' ha
    simp only [eval, Params.B, Params.K, ha _ h.1, ih h.2 ha]

/-- Large words: the first power is positive and on a later parameter
than any of the rest. Such words tend to +∞ by the order of choices. -/
def large : Word → Bool
  | [] => false
  | a :: t => 0 < a.2 && below a.1 t

lemma dominates {w : Word} (h : w.large) (c : ℝ) :
    ∀ᶠ p in separated, c < w.eval p := by
  cases w with
  | nil => cases h
  | cons a t =>
    simp only [large, Bool.and_eq_true, decide_eq_true_eq] at h
    have he : Earlier a.1 (fun p => max 1 (c / eval p t)) :=
      fun _ _ ha => congrArg (fun x => max 1 (c / x)) (earlier h.2 ha)
    filter_upwards [he.eventually_lt_B] with p hp
    rw [max_lt_iff] at hp
    rw [eval, ← div_lt_iff₀ (pos p t)]
    exact hp.2.trans_le ((zpow_one _).symm.trans_le
      (zpow_le_zpow_right₀ hp.1.le (Int.add_one_le_of_lt h.1)))

-- An arbitrary computationally cheap height, so there are
-- only finitely many words of bounded weight.
def weight : Word → Nat
  | [] => 0
  | a :: t => ((((weight t).add a.1.num.natAbs).add a.1.den).add a.2.natAbs).add 1

lemma finite (k : ℕ) : {w : Word | w.weight ≤ k}.Finite := by
  induction k with
  | zero =>
    apply (finite_singleton []).subset
    rintro (_ | _) h
    · exact rfl
    · simp [weight, Nat.add_eq] at h
  | succ k ih =>
    let Z := Icc (-(k : ℤ)) k
    let c := fun (a : (ℤ × ℕ) × ℤ × Word) =>
      ((a.1.1 : ℚ) / a.1.2, a.2.1) :: a.2.2
    have hZ : Z.Finite := finite_Icc ..
    have ht := ((hZ.prod (finite_Iic k)).prod (hZ.prod ih)).image c
    apply (ht.insert []).subset
    rintro (_ | ⟨⟨q, z⟩, t⟩) h
    · exact Or.inl rfl
    simp only [mem_ofPred_eq, weight, Nat.add_eq] at h
    refine Or.inr ⟨((q.num, q.den), z, t), ?_, ?_⟩
    · simp only [mem_prod, Z, mem_Icc, mem_Iic, mem_ofPred_eq]
      omega
    · simp only [c, Rat.num_div_den]

end Word

/-- Word scaled by a rational coefficient. -/
structure Mon where
  word : Word
  coeff : Q

namespace Mon

def weight (a : Mon) :=
  ((a.word.weight.add a.coeff.pos).add a.coeff.neg).add a.coeff.pred

lemma finite (k : ℕ) : {a : Mon | a.weight ≤ k}.Finite := by
  have h := finite_Iic k
  let mk : Word × ℕ × ℕ × ℕ → Mon := fun (w, p, n, d) => ⟨w, p, n, d⟩
  refine (((Word.finite k).prod (h.prod (h.prod h))).image mk).subset ?_
  rintro ⟨w, p, n, d⟩ hw
  refine ⟨(w, p, n, d), ?_, rfl⟩
  simp only [mem_ofPred_eq, weight, Nat.add_eq] at hw
  simp only [mem_prod, mem_Iic, mem_ofPred_eq]
  omega

noncomputable def eval (p : Params) (a : Mon) := a.word.eval p * a.coeff.val

def mul (a b : Mon) : Mon := ⟨a.word.mul b.word, a.coeff.mul b.coeff⟩
def neg (a : Mon) : Mon := ⟨a.word, a.coeff.minus⟩
def inv (a : Mon) : Mon := ⟨a.word.inv, a.coeff.inv⟩

variable (p : Params)

lemma eval_mul (a b : Mon) : eval p (mul a b) = eval p a * eval p b := by
  simp only [eval, mul, Word.eval_mul, Q.val_mul]
  exact mul_mul_mul_comm ..

lemma eval_neg (a : Mon) : eval p (neg a) = -eval p a := by
  rw [neg, eval, eval, Q.val_minus, mul_neg]

lemma eval_inv (a : Mon) : eval p (inv a) = (eval p a)⁻¹ := by
  rw [inv, eval, eval, Q.val_inv, Word.eval_inv, mul_inv]

def Dominates (a b : Mon) (p : Params) : Prop :=
  a.coeff.val ≠ 0 → (a.word.div b.word).large → 2 * |eval p b| < |eval p a|

lemma dominates (a b : Mon) : ∀ᶠ q in separated, a.Dominates b q := by
  unfold Dominates
  rw [eventually_all]
  intro ha
  rw [eventually_all]
  intro h
  filter_upwards [Word.dominates h (2 * |b.coeff.val| / |a.coeff.val|)] with p hp
  rw [Word.eval_div, div_lt_div_iff₀ (abs_pos.mpr ha) (b.word.pos p),
    mul_right_comm, mul_assoc] at hp
  rw [eval, eval, abs_mul, abs_mul, abs_of_pos (a.word.pos _), abs_of_pos (b.word.pos _)]
  exact hp

end Mon

-- 2^(64³). Use small exponents for kernel reduction.
def limit : ℕ := Nat.pow (Nat.pow (Nat.pow 2 64) 64) 64

end SeparatedParameters.Separate

namespace SeparatedParameters

open Separate Filter

/-- Strong pointwise separation, checking pairs of bounded-weight monomials. -/
class Separated (p : Params) : Prop where
  dominates {a : Mon} : a.weight ≤ limit → ∀ {b : Mon}, b.weight ≤ limit → a.Dominates b p

theorem eventually_isSeparated : ∀ᶠ p in separated, Separated p := by
  have h := Mon.finite limit
  exact (h.eventually_all.mpr fun a _ => h.eventually_all.mpr fun b _ => a.dominates b).mono
    fun _ hp => ⟨fun ha _ hb => hp _ ha _ hb⟩

namespace Separate

/-! ## Laurent polynomials

Addition merges two lists, multiplication forms the sum of rows of
the outer product. These operations (including sign test) are meant
both for reduction in the kernel and for execution as ordinary
functions (e.g., within `trop`). -/

abbrev Poly := List Mon

namespace Poly

noncomputable def eval (p : Params) : Poly → ℝ
  | [] => 0
  | a :: t => a.eval p + eval p t

def prep (w : Word) (c : Q) (t : Poly) : Poly :=
  bif c.isZero then t else ⟨w, c⟩ :: t

-- Given a, t, nextRow = add t: add (a :: t) to input.
-- (Using structural recursion, not direct recursor here: we don't want
-- to compute merge on the tail unless actually taking that branch.)
def merge (a : Mon) (t : Poly) (nextRow : Poly → Poly) : Poly → Poly
  | [] => a :: t
  | b :: u =>
    match a.word.cmp b.word with
    | .lt => b :: merge a t nextRow u
    | .eq => prep a.word (a.coeff.add b.coeff) (nextRow u)
    | .gt => a :: nextRow (b :: u)

def add : Poly → Poly → Poly := fold id merge

def neg : Poly → Poly := fold [] fun a _ r => a.neg :: r

def left (a : Mon) : Poly → Poly := fold [] fun b _ r => a.mul b :: r

def mul (x y : Poly) : Poly :=
  fold [] (fun a t r =>
    let l := left a y
    bif t.isEmpty then l else add l r) x

variable (p : Params)

lemma eval_prep (w c t) : eval p (prep w c t) = w.eval p * c.val + eval p t := by
  rw [prep]
  cases h : c.isZero
  · rfl
  · rw [c.isZero_iff.mp h, mul_zero, zero_add]; rfl

lemma eval_add (x y : Poly) : eval p (add x y) = eval p x + eval p y := by
  unfold add
  induction x generalizing y with
  | nil => exact (zero_add _).symm
  | cons a t ih =>
    rw [fold_cons]
    induction y with
    | nil => exact (add_zero _).symm
    | cons b u hy =>
      rw [merge]
      split
      · rw [eval, hy, add_left_comm]
        rfl
      · rename_i h
        simp only [eval_prep, ih, eval, Q.val_add, Mon.eval, Word.eval_eq p h, mul_add]
        exact add_add_add_comm ..
      · rw [eval, ih, ← add_assoc]
        rfl

lemma eval_neg (x : Poly) : eval p (neg x) = -eval p x := by
  unfold neg
  induction x with
  | nil => exact neg_zero.symm
  | cons => simp only [fold_cons, eval, Mon.eval_neg, *, neg_add]

lemma eval_left (a) (x : Poly) : eval p (left a x) = a.eval p * eval p x := by
  unfold left
  induction x with
  | nil => exact (mul_zero _).symm
  | cons => simp only [fold_cons, eval, Mon.eval_mul, *, mul_add]

lemma eval_mul (x y : Poly) : eval p (mul x y) = eval p x * eval p y := by
  unfold mul
  induction x with
  | nil => exact (zero_mul _).symm
  | cons a t ih =>
    simp only [fold_cons, eval, Bool.cond_eq_ite, List.isEmpty_iff] at ih ⊢
    split
    · subst t; rw [eval_left, eval, add_zero]
    · rw [eval_add, eval_left, ih, add_mul]

/-- Successive-drop check: `falls t a` checks the adjacent
pairs in `a :: t`. -/
def falls : Poly → Mon → Bool :=
  fold (fun _ => true) fun b _ r a =>
    (!a.coeff.isZero && a.weight.ble limit) &&
      (b.weight.ble limit && (a.word.div b.word).large) && r b

def sign? : Poly → Option Ordering
  | [] => some .eq
  | a :: t => bif falls t a then some a.coeff.sign else none

variable [Separated p]

lemma tail_small {x a} (h : falls x a) : eval p x = 0 ∨ |eval p x| < |a.eval p| := by
  induction x generalizing a with
  | nil => exact .inl rfl
  | cons b t ih =>
    simp only [falls, fold_cons, Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with ⟨⟨⟨hn, ha⟩, hb, hl⟩, h⟩
    have hn' : a.coeff.val ≠ 0 := fun e => by rw [a.coeff.isZero_iff.mpr e] at hn; cases hn
    right
    refine lt_of_le_of_lt ?_ (Separated.dominates ha hb hn' hl)
    rw [eval, two_mul]
    refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
    rcases ih h with e | h'
    · rw [e, abs_zero]; exact abs_nonneg _
    · exact h'.le

private lemma rel_tail {x y z : ℝ} {o : Ordering} (hy : Rel o y 0) (hx : 0 < x)
    (hz : z = 0 ∨ |z| < |x * y|) : Rel o (x * y + z) 0 := by
  have h : Rel o (x * y) 0 := by
    cases o
    · exact mul_neg_of_pos_of_neg hx hy
    · exact (mul_eq_zero_of_right _ hy)
    · exact mul_pos hx hy
  rcases hz with rfl | h'
  · rwa [add_zero]
  cases o
  · rw [abs_of_neg h] at h'
    exact lt_neg_iff_add_neg'.mp ((le_abs_self _).trans_lt h')
  · rw [show _ = _ from h, abs_zero] at h'
    exact (not_le.mpr h' (abs_nonneg _)).elim
  · rw [abs_of_pos h] at h'
    exact neg_lt_iff_pos_add.mp ((neg_le_abs _).trans_lt h')

lemma rel_sign {x : Poly} {o} (h : x.sign? = some o) : Rel o (eval p x) 0 := by
  cases x with
  | nil => cases h; exact rfl
  | cons a t =>
    rw [sign?, Bool.cond_eq_ite] at h
    split at h <;> cases h
    exact rel_tail a.coeff.rel_sign (a.word.pos _) (tail_small p ‹_›)

def inv? : Poly → Option Poly
  | [] => some []
  | [a] => some [a.inv]
  | _ :: _ :: _ => none

end Poly

/-! ## Reflection -/

/-- Code for an expression in separated parameters. When normalizable,
stores the corresponding Laurent polynomial. For reified expressions we
arrange that the value (`val p`) is definitionally the original expression. -/
structure Code where
  val : Params → ℝ
  poly : Poly
  ok : Bool
  sound : ok → ∀ p, poly.eval p = val p

namespace Code

noncomputable section

def copy (c : Code) (v : Params → ℝ) (e : ∀ p, c.val p = v p) : Code :=
  { c with val := v, sound := fun h p => (c.sound h p).trans (e p) }

def coeff (v : ℝ) (c : Q) (h : c.val = v) : Code where
  val _ := v
  poly := Poly.prep [] c []
  ok := true
  sound _ _ := by
    rw [Poly.eval_prep, Word.eval, Poly.eval, add_zero, one_mul, h]

def nat (n : ℕ) := coeff n (.nat n) (Q.val_nat n)
def int (z : ℤ) := coeff z (.int z) (Q.val_int z)
def rat (r : ℚ) := coeff r (.rat r) (Q.val_rat r)
def sci (m s e) := coeff _ (.sci m s e) (Q.val_sci ..)
def zero := (nat 0).copy (fun _ => 0) fun _ => Nat.cast_zero
def one := (nat 1).copy (fun _ => 1) fun _ => Nat.cast_one

def B (q : ℚ) : Code where
  val p := p.B q
  poly := [⟨[(q, 1)], Q.nat 1⟩]
  ok := true
  sound _ _ := by simp [Poly.eval, Mon.eval, Word.eval, Q.val_nat]

def neg (x : Code) : Code where
  val p := -x.val p
  poly := x.poly.neg
  ok := x.ok
  sound h _ := by rw [Poly.eval_neg, x.sound h]

def add (x y : Code) : Code where
  val p := x.val p + y.val p
  poly := x.poly.add y.poly
  ok := x.ok && y.ok
  sound h _ := by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
    rw [Poly.eval_add, x.sound a, y.sound b]

def mul (x y : Code) : Code where
  val p := x.val p * y.val p
  poly := x.poly.mul y.poly
  ok := x.ok && y.ok
  sound h _ := by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
    rw [Poly.eval_mul, x.sound a, y.sound b]

def inv (x : Code) : Code where
  val p := (x.val p)⁻¹
  poly := x.poly.inv?.getD []
  ok := x.ok && x.poly.inv?.isSome
  sound h _ := by
    obtain ⟨hx, he⟩ := Bool.and_eq_true_iff.mp h
    rw [← x.sound hx]
    revert he
    match x.poly with
    | [] => exact fun _ => inv_zero.symm
    | [a] => simp [Poly.inv?, Poly.eval, Mon.eval_inv]
    | _ :: _ :: _ => intro; contradiction

def sub (x y : Code) :=
  (x.add y.neg).copy (fun p => x.val p - y.val p) fun _ => (sub_eq_add_neg ..).symm

def div (x y : Code) :=
  (x.mul y.inv).copy (fun p => x.val p / y.val p) fun _ => (div_eq_mul_inv ..).symm

def unknown (f : Params → ℝ) : Code where
  val := f
  poly := []
  ok := false
  sound := by simp

-- Bounded fuel as only modest exponents intended.
def powAux (x : Code) : ℕ → ℕ → Code
  | 0, n => unknown (fun p => x.val p ^ n)
  | k + 1, n =>
    if n == 0 then one
    else if n == 1 then x
    else
      let t := powAux x k (n / 2)
      let y := t.mul t
      if n % 2 == 0 then y else y.mul x

lemma val_powAux (x : Code) (p : Params) (k n : ℕ) :
    (x.powAux k n).val p = x.val p ^ n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [powAux, beq_iff_eq]
    split
    · subst n; rw [pow_zero]; rfl
    split
    · subst n; rw [pow_one]
    split
    · simp only [mul, ih]
      rw [← pow_add, show n / 2 + n / 2 = n by omega]
    · simp only [mul, ih]
      rw [← pow_add, ← pow_succ, show n / 2 + n / 2 + 1 = n by omega]

def pow (x : Code) (n : ℕ) :=
  (x.powAux 1024 n).copy (fun p => x.val p ^ n) fun p => x.val_powAux p ..

/-- Compare by polynomial signs if possible. Otherwise fall back on
the classical comparison. Thus on supported expressions, the result
reduces to a constructor without inspecting `p`. -/
def cmp (x y : Code) (p : Params) : Ordering :=
  let z := x.sub y
  match bif z.ok then z.poly.sign? else none with
  | some o => o
  | none =>
    if x.val p < y.val p then .lt else if x.val p = y.val p then .eq else .gt

lemma rel (x y : Code) (p : Params) [Separated p] :
    Rel (x.cmp y p) (x.val p) (y.val p) := by
  simp only [cmp, Bool.cond_eq_ite]
  split
  · rename_i o h
    split at h
    · rename_i ok
      have h' := Poly.rel_sign p h
      rw [(x.sub y).sound ok] at h'
      cases o
      · exact sub_neg.mp h'
      · exact sub_eq_zero.mp h'
      · exact sub_pos.mp h'
    · contradiction
  · split
    · assumption
    · split
      · assumption
      · exact lt_of_le_of_ne (le_of_not_gt ‹_›) (Ne.symm ‹_›)

end
end Code

inductive Test where | lt | le | eq | ne

namespace Test
variable {R : Type} [LinearOrder R] {x y : R} {o : Ordering}

def rel (t : Test) (x y : R) : Prop :=
  match t with
  | .le => x ≤ y
  | .lt => x < y
  | .eq => x = y
  | .ne => x ≠ y

def check (t : Test) (o : Ordering) : Bool :=
  match t with
  | .le => o != .gt
  | .lt => o == .lt
  | .eq => o == .eq
  | .ne => o != .eq

theorem valid (t : Test) (h : Rel o x y) (c : t.check o) : t.rel x y := by
  cases t <;> cases o <;> cases c <;> try exact h
  · exact le_of_lt h
  · exact le_of_eq h
  · exact ne_of_lt h
  · exact ne_of_gt h

end Test

lemma Code.valid (p : Params) [Separated p] (t : Test) (x y : Code) :
    t.check (x.cmp y p) → t.rel (x.val p) (y.val p) :=
  t.valid (x.rel y p)

/-- A point at which to specialize statements not actually depending
on the parameters. -/
@[implicit_reducible] noncomputable def point : Params := eventually_isSeparated.exists.choose

lemma point_separated : Separated point := eventually_isSeparated.exists.choose_spec

end Separate
end SeparatedParameters
end

/-! ## Tactic -/

open SeparatedParameters in
public theorem SeparatedParameters.Separate.ev {P : Params → Prop}
    (h : ∀ p, Separated p → P p) : Filter.Eventually P separated :=
  eventually_isSeparated.mono fun p hp => h p hp

public meta section
namespace SeparatedParameters.Separate
namespace Build

open Lean Meta Elab Tactic

abbrev M := StateRefT (Std.HashMap (Name × Expr) Expr) MetaM

def cached (ns : Name) (x : Expr) (act : M Expr) : M Expr := do
  if let some y := (← get)[(ns, x)]? then return y
  let y ← act
  modify (·.insert (ns, x) y)
  return y

def ops : NameSet := .ofList [
  ``OfNat.ofNat, ``OfScientific.ofScientific,
  ``Nat.cast, ``Int.cast, ``Rat.cast,
  ``Neg.neg, ``Inv.inv, ``HAdd.hAdd, ``HSub.hSub,
  ``HMul.hMul, ``HDiv.hDiv, ``HPow.hPow]

structure Mode where
  heads : NameSet
  symbolic : Bool

def Mode.const (hs : NameSet) : Mode := ⟨hs, false⟩
def Mode.sep (hs : NameSet) : Mode :=
  ⟨((hs.insert ``Params.B).insert ``Params.S).insert ``Params.K, true⟩

def Mode.head (m : Mode) (x : Expr) : MetaM Expr :=
  whnfHeadPred x fun e => return !(e.getAppFn.constName?.any m.heads.contains)

/-- Reify exponent arithmetic; constant mode skips parameters and powers. -/
partial def reify (m : Mode) (x : Expr) : M Expr :=
  cached ``Code x <| withIncRecDepth do
    let e ← m.head x
    let unary (f : Name) (x : Expr) := return mkApp (mkConst f) (← reify m x)
    let binary (f : Name) (x y : Expr) := return mkApp2 (mkConst f) (← reify m x) (← reify m y)
    match_expr e with
    | OfNat.ofNat _ n _ =>
      if n.rawNatLit? == some 0 then return mkConst ``Code.zero
      if n.rawNatLit? == some 1 then return mkConst ``Code.one
      return mkApp (mkConst ``Code.nat) n
    | OfScientific.ofScientific _ _ m s n =>
      return mkApp3 (mkConst ``Code.sci) m s n
    | Params.B _ q => return mkApp (mkConst ``Code.B) q
    | Params.S _ q => return mkApp (mkConst ``Code.inv) (mkApp (mkConst ``Code.B) q)
    | Nat.cast _ _ n =>
      if m.symbolic && n.hasFVar then
        match_expr ← m.head n with
        | Params.K _ q => return mkApp (mkConst ``Code.B) q
        | _ => pure ()
      return mkApp (mkConst ``Code.nat) n
    | Int.cast _ _ n => return mkApp (mkConst ``Code.int) n
    | Rat.cast _ _ n => return mkApp (mkConst ``Code.rat) n
    | Neg.neg _ _ x => unary ``Code.neg x
    | Inv.inv _ _ x => unary ``Code.inv x
    | HAdd.hAdd _ _ _ _ x y => binary ``Code.add x y
    | HSub.hSub _ _ _ _ x y => binary ``Code.sub x y
    | HMul.hMul _ _ _ _ x y => binary ``Code.mul x y
    | HDiv.hDiv _ _ _ _ x y => binary ``Code.div x y
    | HPow.hPow _ α _ _ x n =>
      unless m.symbolic do throwError "powers not supported"
      unless ← isDefEq α (mkConst ``Nat) do throwError "expected natural exponent"
      return mkApp2 (mkConst ``Code.pow) (← reify m x) n
    | _ => throwError "expected rational expression in separated parameters, found{indentExpr x}"

def closeCode (e : Expr) : MetaM Expr := do
  if !e.hasFVar && !e.hasMVar then return e
  let e ← zetaReduce e
  if e.hasFVar || e.hasMVar then
    throwError "expected closed code"
  return e

def parse? (e : Expr) : Option (Name × Expr × Expr × Expr) := do
  if let some (α, x, y) := e.le? then return (``Test.le, α, x, y)
  if let some (α, x, y) := e.lt? then return (``Test.lt, α, x, y)
  if let some (α, x, y) := e.eq? then return (``Test.eq, α, x, y)
  if let some (α, x, y) := e.ne? then return (``Test.ne, α, x, y)
  none

def instancePoint : MetaM (Expr × Expr) := do
  let p ← synthInstance (mkConst ``Params)
  return (p, ← synthInstance (mkApp (mkConst ``Separated) p))

-- Here and in `tfast` the reifier pattern-matches on operators.
-- Check via the proof term (no need to recognize all the types and
-- instances individually).
def prove (target : Expr) (valid : Expr) (t : Name) (x y : Expr) : MetaM Expr := do
  let proof := mkApp4 valid (mkConst t) x y (← mkEqRefl (toExpr true))
  try check proof catch _ => throwError "comparison didn't check"
  unless ← isDefEq target (← inferType proof) do
    throwError "type mismatch (wrong parameter? unexpected operators?)"
  return proof

private def head (e : Expr) : MetaM Expr :=
  whnfHeadPred e fun e => return ((parse? e).isNone && !e.isAppOf ``Filter.Eventually)

private def mode := Mode.sep ops

private def solve (goal p hp : Expr) : MetaM Expr := do
  let some (t, _, x, y) := parse? goal | throwError "expected comparison"
  let (x, y) ← StateRefT'.run' (do
    return (← closeCode (← reify mode x), ← closeCode (← reify mode y))) {}
  prove goal (mkApp2 (mkConst ``Code.valid) p hp) t x y

/-- Solve a comparison goal over ℝ in separated parameters, either as an
eventual goal directly, or as a pointwise goal under
`[p : Params] [Separated p]`.

```
example : ∀ᶠ p in separated, 12 * p.B 100 < p.B 101 := by separate
```

Supports Laurent polynomials: + − × /, inverse and natural powers;
all denominators must normalize to monomials. Leaves: numbers
(including decimals), `p.B`, `p.S`, casts of `p.K`. Ground expressions
(modulo parameter) only. Use only with small exponents and moderate-size
expressions, including polynomial expansions. -/
elab &"separate" : tactic =>
  closeMainGoalUsing `separate fun target _ => do
    let target ← head (← instantiateMVars target)
    let_expr Filter.Eventually α P f := target | do
      let (p, hp) ← instancePoint
      return ← solve target p hp
    unless ← isDefEq α (mkConst ``Params) do throwError "wrong filter domain"
    unless ← isDefEq f (mkConst ``separated) do throwError "wrong filter"
    let h ← withLocalDeclD `p (mkConst ``Params) fun p =>
      withLocalDeclD `h (mkApp (mkConst ``Separated) p) fun hp => do
        mkLambdaFVars #[p, hp] (← solve (← head (P.beta #[p])) p hp)
    return mkApp2 (mkConst ``ev) P h

end SeparatedParameters.Separate.Build

end

end OAI.Analysis.AsymptoticField
