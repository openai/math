module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Interval arithmetic at the bridge: certification

Support for the proof tactic used in constructing pencils of geodesics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Measure

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open ADS ADS.ZoomCalc

public section
open scoped KArith

open scoped ADS.ZoomCalc.Fast

/-! ### Units -/

@[expose] def gap : ℕ := Nat.mul (Nat.pow 10 200) (Nat.pow 10 200)
@[expose] def cap : ℕ := Nat.mul (Nat.pow 10 250) (Nat.pow 10 250)

variable [Zoom]

/-- A sparse chain of rapidly growing scales; the unit with the
higher index is much larger. Also allow a small positive variable `q`
(e.g., to reason about a perturbation of some launch data). -/
structure Basis where
  u : ℕ → K
  one : ∀ i, 1 ≤ u i
  start : ∀ i, (gap : K) ≤ u i
  sep : ∀ i j, i < j → gap * u i ^ cap ≤ u j
  q : K
  pos : 0 < q
  le : q ≤ 1

/-- Monomials: degree in the chain units, from highest slot down,
and degree in the small variable. -/
inductive Degree
  | nil
  | term (slot : ℕ) (power : ℤ) (lower : Degree)

structure Scale where
  d : Degree
  e : ℤ

/-! Small reduction kernel for monomial multiplication. -/

@[expose] def Degree.push (i : ℕ) (a : ℤ) : Degree → Degree
  | nil => term i a nil
  | term j b s =>
      if i == j then
        if a+b == 0 then s else term i (a+b) s
      else if Nat.ble j i then term i a (term j b s)
      else term j b (push i a s)

@[expose] def Degree.plus : Degree → Degree → Degree
  | nil, y => y
  | term i a x, y => push i a (x.plus y)

@[expose] def Degree.negative : Degree → Degree
  | nil => nil
  | term i a x => term i (-a) x.negative

@[expose] def Degree.mass : Degree → ℕ
  | nil => 0
  | term _ a x => Nat.add a.natAbs x.mass

@[expose] def Degree.within (j : ℕ) : Degree → Bool
  | nil => true
  | term i _ x => Nat.ble i j && x.within j

@[expose] def Degree.huge : Degree → Bool
  | nil => false
  | term _ a nil => decide (0 < a)
  | term i a (term j b t) =>
    let x := term j b t
    decide (0 < a) && decide (0 < i) && x.within (i-1) && Nat.ble x.mass cap

@[expose] def Scale.times (x y : Scale) : Scale := ⟨x.d.plus y.d, x.e+y.e⟩
@[expose] def Scale.one : Scale := ⟨.nil,0⟩

section
noncomputable section
variable (B : Basis)

def Degree.val : Degree → K
  | nil => 1
  | term i a x => B.u i ^ a * x.val

def Scale.val (x : Scale) : K := x.d.val B * B.q ^ x.e

lemma Basis.u_pos (i : ℕ) : 0 < B.u i := lt_of_lt_of_le zero_lt_one (B.one i)
lemma Degree.pos (x : Degree) : 0 < x.val B := by
  induction x with
  | nil => rw [val]; exact zero_lt_one
  | term i a s ih => rw [val]; exact mul_pos (zpow_pos (B.u_pos i) _) ih

lemma Scale.pos (x : Scale) : 0 < x.val B := mul_pos (x.d.pos B) (zpow_pos B.pos _)

lemma Degree.val_push (i : ℕ) (a : ℤ) (t : Degree) :
    (t.push i a).val B = B.u i ^ a * t.val B := by
  induction t with
  | nil => simp only [push,val]
  | term j b t ih =>
    rw [push, val]
    split
    next h =>
      obtain rfl : i = j := eq_of_beq h
      rw [←mul_assoc, ←zpow_add₀ (B.u_pos i).ne']
      split
      next h => rw [eq_of_beq h, zpow_zero, one_mul]
      next => rw [val]
    next =>
      split
      · simp only [val]
      · rw [val, ih, mul_left_comm]

lemma Degree.val_plus (x y : Degree) :
    (x.plus y).val B = x.val B * y.val B := by
  induction x with
  | nil => rw [plus,val,one_mul]
  | term i a t ih => rw [plus,val_push,val,ih,mul_assoc]

lemma Degree.val_negative (x : Degree) :
    x.negative.val B = (x.val B)⁻¹ := by
  induction x with
  | nil => rw [negative,val,inv_one]
  | term i a t ih => rw [negative,val,val,ih,zpow_neg,mul_inv]

lemma Scale.val_times (x y : Scale) :
    (x.times y).val B = x.val B * y.val B := by
  simp only [val,times,Degree.val_plus,zpow_add₀ B.pos.ne']
  karith

lemma Scale.val_one : one.val B = 1 := by simp [one,val,Degree.val]

private lemma gap_pos : (0:K) < gap := Nat.cast_pos.mpr (by decide)
private lemma gap_one : (1:K) ≤ gap := Nat.one_le_cast.mpr (by decide)

lemma Basis.mono : Monotone B.u := by
  apply monotone_iff_forall_lt.mpr
  intro i j h
  refine le_trans ?_ (B.sep i j h)
  refine le_trans ?_ (le_mul_of_one_le_left (pow_nonneg (B.u_pos i).le _) gap_one)
  simpa only [pow_one] using pow_le_pow_right₀ (B.one i) (by decide : 1 ≤ cap)

lemma Degree.inv_le (i : ℕ) (x : Degree) (h : x.within i) :
    (x.val B)⁻¹ ≤ B.u i ^ x.mass := by
  induction x with
  | nil => simp only [val, mass, inv_one, pow_zero, le_rfl]
  | term j b t ih =>
    simp only [within, Bool.and_eq_true, Nat.ble_eq] at h
    rw [val,mul_inv,←zpow_neg,mass,Nat.add_eq,pow_add]
    refine mul_le_mul ?_ (ih h.2) (inv_nonneg.mpr (t.pos B).le) (pow_nonneg (B.u_pos i).le _)
    refine le_trans ?_ (pow_le_pow_left₀ (B.u_pos j).le (B.mono h.1) _)
    rw [←zpow_natCast]
    exact zpow_le_zpow_right₀ (B.one j) (by omega)

lemma Degree.huge_gap (x : Degree) (h : x.huge) :
    (gap : K) ≤ x.val B := by
  have first (i : ℕ) (a : ℤ) (ha : 0 < a) : B.u i ≤ B.u i ^ a := by
    simpa only [zpow_one] using zpow_le_zpow_right₀ (B.one i) (show 1 ≤ a by omega)
  match x with
  | nil => simp [huge] at h
  | term i a nil =>
    simp only [huge,decide_eq_true_eq] at h
    rw [val,val,mul_one]
    exact (B.start i).trans (first i a h)
  | term i a (term j b t) =>
    simp only [huge,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha,hi⟩,hw⟩,hm⟩ := h
    have hh := (Degree.inv_le B _ _ hw).trans (pow_le_pow_right₀ (B.one _) hm)
    rw [val, ←mul_inv_le_iff₀ (Degree.pos B _)]
    exact le_trans (mul_le_mul_of_nonneg_left hh gap_pos.le)
      ((B.sep (i-1) i (by omega)).trans (first i a ha))

end
end

/-! ### Coefficients

`den` is denominator minus one.
-/

structure Cf where
  n : ℤ
  den : ℕ

@[expose] def Cf.integer (n : ℤ) : Cf := ⟨n,0⟩
@[expose] def Cf.neg (x : Cf) : Cf := ⟨-x.n,x.den⟩
@[expose] def Cf.bot (x : Cf) : ℤ := .ofNat (x.den.succ)

structure Weight where
  c : Cf
  s : Scale

@[expose] def Weight.neg (x : Weight) : Weight := ⟨x.c.neg,x.s⟩
@[expose] def Weight.num (n : ℤ) : Weight := ⟨.integer n,.one⟩

noncomputable section

def Cf.val (x : Cf) : K := x.n / (x.bot : K)
lemma Cf.bot_pos (x : Cf) : (0:K) < x.bot :=
  Int.cast_pos.mpr (by change 0 < (x.den.succ:ℤ); omega)
lemma Cf.val_integer (n : ℤ) : (integer n).val = (n:K) := by
  change (n:K) / ((1:ℤ):K) = _
  rw [Int.cast_one,div_one]
lemma Cf.val_neg (x : Cf) : (x.neg.val:K) = -x.val := by
  change ((-x.n:ℤ):K) / (x.bot:K) = _
  rw [Int.cast_neg,neg_div]
  rfl

variable (B : Basis)

def Weight.val (x : Weight) : K := x.c.val * x.s.val B
lemma Weight.val_neg (x : Weight) : x.neg.val B = -x.val B := by
  simp only [val,neg,Cf.val_neg,neg_mul]
lemma Weight.val_num (n : ℤ) : (num n).val B = (n:K) := by
  simp only [val,num,Cf.val_integer,Scale.val_one,mul_one]
lemma Weight.nonneg (x : Weight) (h : 0 ≤ x.c.n) : 0 ≤ x.val B :=
  mul_nonneg (div_nonneg (Int.cast_nonneg h) x.c.bot_pos.le) (x.s.pos B).le
lemma Weight.nonpos (x : Weight) (h : x.c.n ≤ 0) : x.val B ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (Int.cast_nonpos.mpr h) x.c.bot_pos.le) (x.s.pos B).le

/-! Proof primitives. -/

/-- A quantity bounded above by a weight. -/
def Bound (x : K) (a : Weight) : Prop := x ≤ a.val B
def Fits (a b : Weight) : Prop := a.val B ≤ b.val B

lemma fitsRefl (a : Weight) : Fits B a a := le_rfl

lemma fitsNeg (a b : Weight) (h : Fits B b.neg a.neg) : Fits B a b := by
  simpa only [Fits, Weight.val_neg, neg_le_neg_iff] using h

lemma fitsZero (a b : Weight) (h : decide (a.c.n ≤ 0) = true)
    (k : decide (0 ≤ b.c.n) = true) : Fits B a b :=
  (a.nonpos B (of_decide_eq_true h)).trans (b.nonneg B (of_decide_eq_true k))

lemma fitsSame (s : Scale) (a b : Cf)
    (h : decide (a.n * b.bot ≤ b.n * a.bot) = true) : Fits B ⟨a,s⟩ ⟨b,s⟩ := by
  refine mul_le_mul_of_nonneg_right ?_ (s.pos B).le
  exact (div_le_div_iff₀ a.bot_pos b.bot_pos).mpr
    (by exact_mod_cast of_decide_eq_true h)

lemma fitsScale (d : Degree) (e f : ℤ) (a b : Cf)
    (h : decide (f ≤ e) = true) (k : decide (0 ≤ a.n) = true)
    (p : decide (a.n * b.bot ≤ b.n * a.bot) = true) :
    Fits B ⟨a,d,e⟩ ⟨b,d,f⟩ := by
  refine le_trans ?_ (fitsSame B ⟨d,f⟩ a b p)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right_of_le_one₀ B.pos B.le (of_decide_eq_true h))
      (d.pos B).le)
    (div_nonneg (Int.cast_nonneg (of_decide_eq_true k)) a.bot_pos.le)

lemma fitsGap (a b : Weight)
    (g : (b.s.d.plus a.s.d.negative).huge)
    (h : decide (b.s.e ≤ a.s.e) = true)
    (k : decide (0 ≤ b.c.n) = true)
    (p : decide (a.c.n * b.c.bot ≤ gap * b.c.n * a.c.bot) = true) :
    Fits B a b := by
  have hsd := Degree.huge_gap B _ g
  rw [Degree.val_plus,Degree.val_negative, ←div_eq_mul_inv,
    le_div_iff₀ (Degree.pos B _)] at hsd
  have hs : gap * a.s.val B ≤ b.s.val B := by
    simp only [Scale.val,←mul_assoc]
    exact mul_le_mul hsd
      (zpow_le_zpow_right_of_le_one₀ B.pos B.le (of_decide_eq_true h))
      (zpow_nonneg B.pos.le _) (b.s.d.pos B).le
  have hc : a.c.val ≤ (gap:K) * b.c.val := by
    rw [Cf.val,Cf.val,← mul_div_assoc, div_le_div_iff₀ a.c.bot_pos b.c.bot_pos]
    exact_mod_cast of_decide_eq_true p
  refine le_trans (mul_le_mul_of_nonneg_right hc (a.s.pos B).le) ?_
  rw [mul_comm (gap:K),mul_assoc]
  exact mul_le_mul_of_nonneg_left hs
    (div_nonneg (Int.cast_nonneg (of_decide_eq_true k)) b.c.bot_pos.le)

lemma trans (x : K) (a b : Weight) (p : Bound B x a) (q : Fits B a b) : Bound B x b :=
  le_trans p q

def Times (a b c : Weight) : Prop := a.val B * b.val B = c.val B

lemma times (a b : Weight) (c : Cf)
    (h : decide (a.c.n * b.c.n * c.bot = c.n * (a.c.bot * b.c.bot)) = true) :
    Times B a b ⟨c,a.s.times b.s⟩ := by
  have he : (a.c.val:K) * b.c.val = c.val := by
    rw [Cf.val,Cf.val,Cf.val,div_mul_div_comm,
      div_eq_div_iff (mul_pos a.c.bot_pos b.c.bot_pos).ne' c.bot_pos.ne']
    exact_mod_cast of_decide_eq_true h
  simp only [Times,Weight.val,Scale.val_times]
  karith [he * (a.s.val B * b.s.val B)]

lemma add (x y : K) (s : Scale) (a b c : Cf)
    (p : Bound B x ⟨a,s⟩) (q : Bound B y ⟨b,s⟩)
    (h : decide ((a.n*b.bot + b.n*a.bot) * c.bot ≤ c.n * (a.bot*b.bot)) = true) :
    Bound B (x+y) ⟨c,s⟩ := by
  have he : a.val + b.val ≤ (c.val:K) := by
    rw [Cf.val,Cf.val,Cf.val,div_add_div _ _ a.bot_pos.ne' b.bot_pos.ne',
      div_le_div_iff₀ (mul_pos a.bot_pos b.bot_pos) c.bot_pos]
    rw [mul_comm (a.bot:K) (b.n:K)]
    exact_mod_cast of_decide_eq_true h
  refine le_trans (add_le_add p q) ?_
  simpa only [add_mul,Weight.val] using mul_le_mul_of_nonneg_right he (s.pos B).le

def Joint (x y : K) (a : Weight) : Prop :=
  0 < x → 0 < y → x*y ≤ a.val B

lemma nonpos (x : K) (a : Weight) (p : Bound B x a) (h : decide (a.c.n ≤ 0) = true) :
    x ≤ 0 :=
  le_trans p (a.nonpos B (of_decide_eq_true h))

lemma jointLeft (x y : K) (c : Weight) (p : x ≤ 0) : Joint B x y c :=
  fun h => False.elim (h.not_ge p)

lemma jointRight (x y : K) (c : Weight) (p : y ≤ 0) : Joint B x y c :=
  fun _ h => False.elim (h.not_ge p)

lemma jointMul (x y : K) (a b c d : Weight)
    (p : Bound B x a) (q : Bound B y b) (m : Times B a b c) (f : Fits B c d) : Joint B x y d := by
  intro hx hy
  exact le_trans (mul_le_mul p q hy.le (hx.le.trans p))
    (le_trans (le_of_eq m) f)

lemma mul (x y : K) (c : Weight)
    (p : Joint B x y c) (q : Joint B (-x) (-y) c)
    (h : decide (0 ≤ c.c.n) = true) :
    Bound B (x*y) c := by
  rcases lt_or_ge 0 (x*y) with h'|h'
  · rcases mul_pos_iff.mp h' with ⟨a,b⟩|⟨a,b⟩
    · exact p a b
    · simpa only [Bound,neg_mul_neg] using q (neg_pos.mpr a) (neg_pos.mpr b)
  · exact h'.trans (c.nonneg B (of_decide_eq_true h))

lemma mulMinus (x y : K) (a b c : Weight)
    (p : Bound B x a) (q : Bound B (-y) b) (m : Times B a b.neg c)
    (h : decide (a.c.n ≤ 0) = true) (k : decide (b.c.n ≤ 0) = true) :
    Bound B (x*y) c := by
  have y0 : 0 ≤ y := neg_nonpos.mp (nonpos B _ _ q k)
  have lo : b.neg.val B ≤ y := by rw [Weight.val_neg,neg_le]; exact q
  exact le_trans (mul_le_mul_of_nonneg_right p y0) (le_trans
    (mul_le_mul_of_nonpos_left lo (a.nonpos B (of_decide_eq_true h))) (le_of_eq m))

lemma invHi (x : K) (a b : Weight)
    (p : Bound B (-x) a) (m : Times B a.neg b (.num 1))
    (h : decide (a.c.n < 0) = true) : Bound B x⁻¹ b := by
  have pos : 0 < a.neg.val B := by
    rw [Weight.val_neg, neg_pos]
    exact mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr (of_decide_eq_true h)) a.c.bot_pos)
      (a.s.pos B)
  have lo : a.neg.val B ≤ x := by rw [Weight.val_neg,neg_le]; exact p
  rw [Times,Weight.val_num,Int.cast_one] at m
  exact le_trans (inv_anti₀ pos lo) ((inv_eq_of_mul_eq_one_right m).le)

lemma negLt (x : K) (a : Weight) (p : Bound B x a)
    (h : decide (a.c.n < 0) = true) : x < 0 :=
  lt_of_le_of_lt p (mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr (of_decide_eq_true h)) a.c.bot_pos)
    (a.s.pos B))

lemma invAbove (x : K) (hx : x < 0)
    (a b : Weight) (p : Bound B (-x) a)
    (m : Times B a.neg b (.num 1)) : Bound B x⁻¹ b := by
  have lo : a.neg.val B ≤ x := by rw [Weight.val_neg,neg_le]; exact p
  rw [Times,Weight.val_num,Int.cast_one] at m
  exact le_trans ((inv_le_inv_of_neg hx (lo.trans_lt hx)).mpr lo) ((inv_eq_of_mul_eq_one_right m).le)

lemma invNonpos (x : K) (hx : x ≤ 0) : Bound B x⁻¹ (.num 0) := by
  rw [Bound, Weight.val_num, Int.cast_zero]
  exact inv_nonpos.mpr hx

lemma sqrtUp (x : K) (a b : Weight) (p : Bound B x a)
    (m : Times B b b a) (h : decide (0 ≤ b.c.n) = true) :
    Bound B x.sqrt b := by
  rw [Times, ←pow_two] at m
  exact (K.sqrt_mono (show x ≤ _ by rw [m]; exact p)).trans
    (K.sqrt_sq (b.nonneg B (of_decide_eq_true h))).le

lemma sqrtDn (x : K) (a b : Weight) (p : Bound B (-x) a.neg)
    (m : Times B b b a) (h : decide (0 ≤ b.c.n) = true) :
    Bound B (-x.sqrt) b.neg := by
  rw [Times, ←pow_two] at m
  rw [Bound,Weight.val_neg,neg_le_neg_iff,←m] at p
  rw [Bound,Weight.val_neg,neg_le_neg_iff]
  exact (K.sqrt_sq (b.nonneg B (of_decide_eq_true h))).symm.le.trans (K.sqrt_mono p)

/-- Edges in the inference graph. -/
lemma edge (x y : K) (h : x ≤ y) (a : Weight) (p : Bound B y a) :
    Bound B x a := le_trans h p

lemma eq (x y : K) (h : x = y) (a : Weight) (p : Bound B x a) :
    Bound B y a := h ▸ p

def Both (x : K) (a : Weight) := x = a.val B
lemma both (x : K) (a : Weight) (h : Both B x a) : Bound B x a := le_of_eq h
lemma bothNeg (x : K) (a : Weight) (h : Both B x a) : Bound B (-x) a.neg := by
  rw [Bound,Weight.val_neg,neg_le_neg_iff]
  exact le_of_eq h.symm

lemma zero : Both B 0 (.num 0) := by rw [Both,Weight.val_num,Int.cast_zero]
lemma one : Both B 1 (.num 1) := by rw [Both,Weight.val_num,Int.cast_one]
lemma ofNat (n : ℕ) : Both B (n:K) (.num n) := by rw [Both,Weight.val_num,Int.cast_natCast]

lemma sciPos (m e : ℕ) :
    Both B (OfScientific.ofScientific m false e) (.num (m * 10^e : ℕ)) := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_right Bool.false_ne_true]
  rw [NNRat.cast_natCast]
  exact ofNat B _

lemma sciNeg (m e : ℕ) (c : Cf)
    (h : decide (m*c.bot = c.n*(10^e : ℕ)) = true) :
    Both B (OfScientific.ofScientific m true e) ⟨c,.one⟩ := by
  simp only [Both,Weight.val,Scale.val_one,mul_one]
  rw [NNRatCast.ofScientific_eq_ite,ite_eq_left rfl,NNRat.cast_divNat,Cf.val,
    div_eq_div_iff (by positivity) c.bot_pos.ne']
  exact_mod_cast of_decide_eq_true h

lemma unit (i : ℕ) :
    Both B (B.u i) ⟨.integer 1,⟨.term i 1 .nil,0⟩⟩ := by
  simp [Both,Weight.val,Scale.val,Degree.val,Cf.val_integer]

lemma ratio :
    Both B B.q ⟨.integer 1,⟨.nil,1⟩⟩ := by
  simp [Both,Weight.val,Scale.val,Degree.val,Cf.val_integer]

namespace Op

abbrev neg : K → K := Neg.neg
abbrev mul : K → K → K := HMul.hMul

end Op

/-! Rearrangements. -/

lemma asNeg (x : K) : - - x = x := neg_neg _
lemma flipNeg (x y : K) (h : x=y) : -x = -y := by rw [h]
lemma fromEq (x y : K) (h : x=y) : x ≤ y := le_of_eq h
lemma fromEq' (x y : K) (h : x=y) : y ≤ x := ge_of_eq h
lemma reverse (x y : K) (h : x ≤ y) : -y ≤ -x := neg_le_neg h
lemma weaken (x y : K) (h : x < y) : x ≤ y := h.le
lemma diff (x y : K) (h : x ≤ y) : x-y ≤ 0 := sub_nonpos.mpr h
lemma diffNeg (x y : K) : x-y = -(y-x) := (neg_sub y x).symm
lemma le (x y : K) (h : x-y ≤ 0) : x ≤ y := sub_nonpos.mp h
lemma lt (x y : K) (h : x-y < 0) : x < y := sub_neg.mp h
lemma ne (x y : K) (h : x < y) : x ≠ y := ne_of_lt h
lemma ne' (x y : K) (h : y < x) : x ≠ y := ne_of_gt h
lemma leftEq (x y : K) (h : x ≤ y) (k : y ≤ x) : x = y := le_antisymm h k

lemma sum (x y : K) : x+y=x+y := rfl
lemma sumSub (x y : K) : x-y+y=x := sub_add_cancel ..
lemma sumBack (x y z : K) (h : x+y=z) : -z+y= -x := by karith [h]

lemma sumNeg (x y z : K) (h : x+y=z) : -x + -y = -z := by karith [h]
lemma sumBackX (x y z : K) (h : x+y=z) : z + -y = x := by karith [h]
lemma sumBackY (x y z : K) (h : x+y=z) : z + -x = y := by karith [h]
lemma sumBackNegY (x y z : K) (h : x+y=z) : -z+x= -y := by karith [h]
lemma triangle (x y z : K) : (x-y)+(y-z)=x-z := by karith

lemma invNeg (x : K) : (-x)⁻¹ = -x⁻¹ := inv_neg
lemma mulNeg (x y : K) : (-x)*y = -(x*y) := neg_mul ..
lemma mulComm (x y : K) : y*x = x*y := mul_comm ..

lemma minEq (x y : K) : min x y = -max (-x) (-y) := by rw [neg_sup,neg_neg,neg_neg]

lemma absEq (x : K) : |x| = max x (-x) := rfl

lemma maxLeft (x y : K) : x ≤ max x y := le_max_left ..
lemma maxRight (x y : K) : y ≤ max x y := le_max_right ..
lemma supremum (x y : K) (a : Weight) (p : Bound B x a) (q : Bound B y a) :
    Bound B (max x y) a := max_le p q
lemma absPos (x : K) : 0 ≤ |x| := abs_nonneg _
lemma square (x : K) : 0 ≤ x*x := mul_self_nonneg _

/-! Compound operations. -/

lemma divEq (x y : K) : x/y = x * y⁻¹ := div_eq_mul_inv ..
lemma powZero (x : K) : x^(0:ℕ) = 1 := pow_zero _
lemma powOne (x : K) : x^(1:ℕ) = x := pow_one _

lemma powEven (x : K) (n : ℕ) : x^(n+n) = x^n * x^n := pow_add ..
lemma powOdd (x : K) (n : ℕ) : x^(n+1) = x * x^n := pow_succ' ..

lemma powZeroSub (x y : K) : x^(0:ℕ) - y^(0:ℕ) = 0 := by rw [pow_zero,pow_zero,sub_self]
lemma powOneSub (x y : K) : x^(1:ℕ) - y^(1:ℕ) = x-y := by rw [pow_one,pow_one]
lemma powEvenSub (x y : K) (n : ℕ) :
    x^(n+n)-y^(n+n) = (x^n-y^n)*(x^n+y^n) := by
  rw [pow_add, pow_add]
  karith
lemma powOddSub (x y : K) (n : ℕ) :
    x^(n+1)-y^(n+1) = (x-y)*x^n + y*(x^n-y^n) := by
  rw [pow_succ, pow_succ]
  karith

lemma addSub (x y z w : K) : x+y-(z+w) = x-z+(y-w) := by karith
lemma subSub (x y z w : K) : x-y-(z-w) = x-z+(w-y) := by karith
lemma mulSub (x y z w : K) : x*y-z*w = (x-z)*y+z*(y-w) := by karith
lemma negSub (x y : K) : -x - -y = y - x := by karith
lemma divSub (x y z w : K) : x/y-z/w = (x-z)/y+z*(y⁻¹-w⁻¹) := by
  rw [divEq,divEq,divEq]
  karith
lemma subSelf (x : K) : x-x=0 := sub_self _

lemma invSub (x y : K) :
    |x⁻¹-y⁻¹| ≤ max ((x⁻¹)^2) ((y⁻¹)^2) * |x-y| := by
  have self (x : K) : |x⁻¹| = (x⁻¹)^2 * |x| := by
    rw [←sq_abs, abs_inv]
    by_cases h : |x| = 0
    · rw [h,inv_zero,mul_zero]
    rw [sq,mul_assoc,inv_mul_cancel₀ h,mul_one]
  by_cases hx : x = 0
  · rw [hx,inv_zero,zero_sub,zero_sub,abs_neg,abs_neg,self]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _)
  by_cases hy : y = 0
  · rw [hy,inv_zero,sub_zero,sub_zero,self]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _)
  rw [show x⁻¹-y⁻¹= -(x⁻¹*y⁻¹*(x-y)) by field_simp; karith,abs_neg,abs_mul,abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  karith [sq_abs x⁻¹,sq_abs y⁻¹,sq_nonneg (|x⁻¹|-|y⁻¹|),
    le_max_left ((x⁻¹)^2) ((y⁻¹)^2),le_max_right ((x⁻¹)^2) ((y⁻¹)^2)]

lemma sqrtSub (x y : K) :
    |x.sqrt-y.sqrt| ≤ |x-y| / (x.sqrt + y.sqrt) := by
  have sqmax (x : K) : x.sqrt ^ 2 = max x 0 := by
    rcases le_total 0 x with h|h
    · rw [K.sq_sqrt h,max_eq_left h]
    · rw [max_eq_right h,show x.sqrt = 0 from le_antisymm
        (not_lt.mp fun k => (K.sqrt_pos.mp k).not_ge h) (K.sqrt_nonneg x)]
      simp
  have x0 := K.sqrt_nonneg x
  have y0 := K.sqrt_nonneg y
  rcases (add_nonneg x0 y0).eq_or_lt with h | h
  · rw [←h,div_zero]
    exact abs_nonpos_iff.mpr (by karith [x0,y0,h])
  rw [le_div_iff₀ h, ←abs_of_pos h, ←abs_mul]
  rw [mul_comm, ←sq_sub_sq, sqmax, sqmax]
  exact abs_max_sub_max_le_max _ _ _ _ |>.trans (max_le le_rfl (by simp))

end

/-! Shortcut for large positive powers. -/

@[expose] def Degree.multiple (n : ℕ) : Degree → Degree
  | nil => nil
  | term i a s => term i (a*n) (multiple n s)

@[expose] def Scale.power (s : Scale) (n : ℕ) : Scale :=
  ⟨s.d.multiple n,s.e*n⟩

@[expose] def Scale.w (s : Scale) : Weight := ⟨.integer 1,s⟩

variable (B : Basis)

private lemma Degree.val_multiple (s : Degree) (n : ℕ) :
    (s.multiple n).val B = (s.val B)^n := by
  induction s with
  | nil => simp [val,multiple]
  | term i a t ih => rw [multiple,val,val,ih,mul_pow,zpow_mul,zpow_natCast]

private lemma Scale.val_power (s : Scale) (n : ℕ) :
    (s.power n).w.val B = (s.w.val B)^n := by
  simp only [w,power,Weight.val,val,Cf.val_integer,Int.cast_one,one_mul,Degree.val_multiple]
  rw [mul_pow,zpow_mul,zpow_natCast]

lemma upPower (x : K) (n : ℕ) (s : Scale) (h : Bound B x s.w)
    (k : Bound B (-x) s.w) : Bound B (x^n) (s.power n).w := by
  rw [Bound,Scale.val_power]

  refine (le_abs_self _).trans ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le'.mpr ⟨h,k⟩) _

lemma lowPower (x : K) (n : ℕ) (s : Scale) (h : Bound B (-x) s.w.neg) :
    Bound B (-(x^n)) (s.power n).w.neg := by
  rw [Bound,Weight.val_neg,neg_le_neg_iff] at *
  rw [Scale.val_power]
  exact pow_le_pow_left₀ (s.w.nonneg B (by change (0:ℤ) ≤ 1; decide)) h _

lemma literalPower (x : K) (n a : ℕ) (h : Both B x (.num a)) :
    Both B (x^n) (.num (.ofNat (a^n))) := by
  rw [Both,Weight.val_num,Int.cast_natCast] at h
  rw [Both,h,Weight.val_num,←Nat.cast_pow]
  exact (Int.cast_natCast _).symm

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Measure
