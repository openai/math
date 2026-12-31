module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSeed
import Mathlib.Algebra.Order.Ring.Cone

/-!
# Prices

We extend the Robinson field language to, especially, discuss prices (valuation
bounds, or orders of vanishing with respect to our power scale). A price of 0
indicates at worst a subpower loss; prices are additive on multiplying scalars,
and obey the minimum principle on addition. We also use the linear order.

Two layers here:
* General priced groups. The *predicate* is fundamental (convenient for
  arithmetic and for bounds without first checking that valuations are
  defined/nonzero).
* Scalar case `K`. Coins `mon p` have price exactly `p`.
  Also, the raw-flows-through-representatives interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Ultra

/-! ## Price vocabulary -/

class Prices (A : Type) where
  /-- Has valuation at least this (in the chosen power scale). -/
  price : ℝ → A → Prop
  mono {a : A} {p q : ℝ} : price p a → q ≤ p → price q a
  close {a : A} {p : ℝ} : (∀ q, q < p → price q a) → price p a

section Basic

variable {A : Type} [Prices A] {a b : A} {p q r : ℝ}

/-- Has valuation at least this. -/
abbrev Price (p : ℝ) (a : A) : Prop := Prices.price p a

/-- Has valuation higher than this. -/
@[expose] def High (p : ℝ) (a : A) : Prop := ∃ q, p < q ∧ Price q a

/-- Has valuation at most this. -/
@[expose] def Low (p : ℝ) (a : A) : Prop := ¬ High p a

/-- Valuation is exactly this. -/
structure ExactPrice (p : ℝ) (a : A) : Prop where
  price : Price p a
  low : Low p a

theorem Price.close (h : ∀ q, q < p → Price q a) : Price p a := Prices.close h

theorem Price.mono (h : Price p a) (hq : q ≤ p) : Price q a := Prices.mono h hq

theorem Price.high (h : Price p a) (hq : q < p) : High q a := ⟨_, hq, h⟩

theorem High.price (h : High p a) : Price p a :=
  let ⟨_, hq, h⟩ := h
  h.mono hq.le

theorem High.mono (h : High p a) (hq : q ≤ p) : High q a :=
  let ⟨_, hr, h⟩ := h
  h.high (hq.trans_lt hr)

theorem Low.mono (h : Low p a) (hq : p ≤ q) : Low q a := fun g => h (g.mono hq)

theorem Low.of_not (h : ¬Price p a) : Low p a := fun g => h g.price

theorem Price.le (h : Price p a) (g : Low q a) : p ≤ q :=
  le_of_not_gt fun l => g (h.high l)

theorem High.lt (h : High p a) (g : Low q a) : p < q :=
  lt_of_not_ge fun l => g (h.mono l)

theorem ExactPrice.uniq (h : ExactPrice p a) (g : ExactPrice q a) : p = q :=
  le_antisymm (h.price.le g.low) (g.price.le h.low)

theorem ExactPrice.price_iff (h : ExactPrice p a) : Price q a ↔ q ≤ p :=
  ⟨fun g => g.le h.low, h.price.mono⟩

theorem ExactPrice.high_iff (h : ExactPrice p a) : High q a ↔ q < p :=
  ⟨fun g => g.lt h.low, h.price.high⟩

theorem ExactPrice.low_iff (h : ExactPrice p a) : Low q a ↔ p ≤ q :=
  ⟨fun g => h.price.le g, h.low.mono⟩

theorem not_price_iff : ¬ Price p a ↔ ∃ q, q < p ∧ Low q a := by
  constructor
  · intro h
    obtain ⟨q, g⟩ := not_forall.mp (mt Price.close h)
    obtain ⟨hq, g⟩ := Classical.not_imp.mp g
    exact ⟨q, hq, .of_not g⟩
  · rintro ⟨q, hq, h⟩ g
    exact h (g.high hq)

theorem not_low_iff : ¬ Low p a ↔ High p a := not_not

theorem between (h : Price p a) (g : Low q a) : ∃ r, ExactPrice r a := by
  let s := {r | Price r a}
  have hn : s.Nonempty := ⟨p,h⟩
  have hb : BddAbove s := ⟨q, fun _ e => Price.le e g⟩
  refine ⟨sSup s, Price.close ?_, ?_⟩
  · intro r hr
    obtain ⟨r',h',hr'⟩ := exists_lt_of_lt_csSup hn hr
    exact Price.mono h' hr'.le
  · rintro ⟨r,hr,e⟩
    exact hr.not_ge (le_csSup hb e)

end Basic

/-! ## Price spaces -/

/-- All valuations bounded below (each individually). -/
class PriceFinite (A : Type) [Prices A] : Prop where
  exists_price : ∀ a : A, ∃ p : ℝ, Price p a

export PriceFinite (exists_price)

/-- Nonarchimedean separated group. -/
class PriceGroup (A : Type) [Prices A] [AddCommGroup A] : Prop where
  zero {p} : Price p (0 : A)
  add {p} {a b : A} : Price p a → Price p b → Price p (a+b)
  neg {p} {a : A} : Price p a → Price p (-a)
  sep {a : A} : (∀ p, Price p a) → a = 0

class PriceMul (A : Type) [Prices A] [Mul A] : Prop where
  mul {p q} {a b : A} : Price p a → Price q b → Price (p+q) (a*b)

class PriceSMul (R A : Type) [Prices R] [Prices A] [SMul R A] : Prop where
  smul {p q} {r : R} {a : A} : Price p r → Price q a → Price (p+q) (r • a)

class PriceOne (A : Type) [Prices A] [One A] : Prop where
  one : Price 0 (1 : A)

/-- For scalar fields with inversion. -/
class PriceInv (A : Type) [Prices A] [Inv A] : Prop where
  inv {p} {a : A} : Low p a → Price (-p) a⁻¹

/-! ## Additive price arithmetic -/

section Group

variable {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
variable {a b : A} {p q : ℝ}

@[simp] theorem Price.zero : Price p (0 : A) := PriceGroup.zero

theorem Price.add (h : Price p a) (g : Price p b) : Price p (a+b) := PriceGroup.add h g

theorem Price.neg (h : Price p a) : Price p (-a) := PriceGroup.neg h

theorem Price.sub (h : Price p a) (g : Price p b) : Price p (a-b) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem Price.sub_trans {c : A} (h : Price p (a-b)) (g : Price p (b-c)) : Price p (a-c) := by
  simpa only [sub_add_sub_cancel] using h.add g

theorem Price.sub_symm (h : Price p (a-b)) : Price p (b-a) := by
  simpa only [neg_sub] using h.neg

@[simp] theorem price_neg_iff : Price p (-a) ↔ Price p a :=
  ⟨fun h => by simpa only [neg_neg] using h.neg, Price.neg⟩

theorem Price.sum {ι : Type*} {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, Price p (f i)) :
    Price p (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Price p) (fun _ _ => Price.add) Price.zero h

theorem zero_of_price (h : ∀ p, Price p a) : a = 0 := PriceGroup.sep h

theorem eq_of_price (h : ∀ p, Price p (a-b)) : a = b := sub_eq_zero.mp (zero_of_price h)

@[simp] theorem High.zero : High p (0 : A) :=
  Price.zero.high (lt_add_one p)

theorem High.add (h : High p a) (g : High p b) : High p (a+b) := by
  obtain ⟨q,hq,h⟩ := h
  obtain ⟨r,hr,g⟩ := g
  exact ⟨_, lt_min hq hr, (h.mono (min_le_left ..)).add (g.mono (min_le_right ..))⟩

theorem High.neg (h : High p a) : High p (-a) :=
  let ⟨_,hq,h⟩ := h
  h.neg.high hq

theorem High.sub (h : High p a) (g : High p b) : High p (a-b) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem High.sub_trans {c : A} (h : High p (a-b)) (g : High p (b-c)) : High p (a-c) := by
  simpa only [sub_add_sub_cancel] using h.add g

theorem High.sub_symm (h : High p (a-b)) : High p (b-a) := by
  simpa only [neg_sub] using h.neg

theorem High.sum {ι : Type*} {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, High p (f i)) :
    High p (∑ i ∈ s, f i) :=
  Finset.sum_induction f (High p) (fun _ _ => High.add) High.zero h

@[simp] theorem high_neg_iff : High p (-a) ↔ High p a :=
  ⟨fun h => by simpa only [neg_neg] using h.neg, High.neg⟩

@[simp] theorem low_neg_iff : Low p (-a) ↔ Low p a := not_congr high_neg_iff

theorem Low.neg : Low p a → Low p (-a) := low_neg_iff.mpr

theorem Low.ne_zero (h : Low p a) : a ≠ 0 := by
  rintro rfl
  exact h .zero

theorem Low.add (h : Low p a) (g : High p b) : Low p (a+b) := by
  intro e
  apply h
  simpa only [add_sub_cancel_right] using e.sub g

theorem Low.sub (h : Low p a) (g : High p b) : Low p (a-b) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem exists_low (h : a ≠ 0) : ∃ p, Low p a := by
  obtain ⟨p,h⟩ := not_forall.mp (mt zero_of_price h)
  exact ⟨p, .of_not h⟩

theorem ExactPrice.ne_zero (h : ExactPrice p a) : a ≠ 0 := h.low.ne_zero

theorem ExactPrice.neg (h : ExactPrice p a) : ExactPrice p (-a) := ⟨h.price.neg, h.low.neg⟩

theorem ExactPrice.add (h : ExactPrice p a) (g : High p b) : ExactPrice p (a+b) :=
  ⟨h.price.add g.price, h.low.add g⟩

theorem ExactPrice.sub (h : ExactPrice p a) (g : High p b) : ExactPrice p (a-b) :=
  ⟨h.price.sub g.price, h.low.sub g⟩

theorem exists_exact [PriceFinite A] (h : a ≠ 0) : ∃ p, ExactPrice p a :=
  let ⟨_,hl⟩ := exists_low h
  let ⟨_,hp⟩ := exists_price a
  between hp hl

end Group

/-! ## Multiplicative price arithmetic -/

section Mul

variable {A R : Type} [Prices A] [Prices R] {p q : ℝ} {a b : A} {r : R}

theorem Price.one [One A] [PriceOne A] : Price 0 (1 : A) := PriceOne.one

theorem Low.inv [Inv A] [PriceInv A] (h : Low p a) : Price (-p) a⁻¹ :=
  PriceInv.inv h

section

variable [SMul R A] [PriceSMul R A]

theorem Price.smul (h : Price p r) (g : Price q a) : Price (p+q) (r • a) := PriceSMul.smul h g

theorem Price.smul_high (h : Price p r) (g : High q a) : High (p+q) (r • a) :=
  let ⟨_,hq,g⟩ := g
  (h.smul g).high (by gcongr)

theorem High.smul_price (h : High p r) (g : Price q a) : High (p+q) (r • a) :=
  let ⟨_,hp,h⟩ := h
  (h.smul g).high (by gcongr)

theorem High.smul (h : High p r) (g : High q a) : High (p+q) (r • a) :=
  h.smul_price g.price

end

section

variable [Mul A] [PriceMul A]

theorem Price.mul (h : Price p a) (g : Price q b) : Price (p+q) (a*b) := PriceMul.mul h g

instance : PriceSMul A A := ⟨Price.mul⟩

theorem Price.mul_high (h : Price p a) (g : High q b) : High (p+q) (a*b) := h.smul_high g

theorem High.mul_price (h : High p a) (g : Price q b) : High (p+q) (a*b) := h.smul_price g

theorem High.mul (h : High p a) (g : High q b) : High (p+q) (a*b) := h.smul g

end

section
variable [Monoid A] [PriceMul A] [PriceOne A]

theorem Price.pow (h : Price p a) (n : ℕ) : Price (n*p) (a^n) := by
  induction n with
  | zero => simpa only [pow_zero, Nat.cast_zero, zero_mul] using (Price.one (A:=A))
  | succ n ih => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul h

theorem High.pow (h : High p a) {n : ℕ} (hn : 0 < n) : High (n*p) (a^n) :=
  let ⟨_,hp,h⟩ := h
  (h.pow n).high (by gcongr)

end

theorem Price.prod [CommMonoid A] [PriceMul A] [PriceOne A]
    {ι : Type*} {s : Finset ι} {f : ι → A} {P : ι → ℝ}
    (h : ∀ i ∈ s, Price (P i) (f i)) : Price (∑ i ∈ s, P i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact .one

  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem ExactPrice.one [Nontrivial A] [Ring A] [PriceGroup A] [PriceMul A] [PriceOne A] :
    ExactPrice 0 (1 : A) := by
  obtain ⟨_,h⟩ := exists_low (one_ne_zero (α := A))
  obtain ⟨p,h⟩ := between Price.one h
  have h₂ : Price (p+p) (1:A) := by simpa only [mul_one] using h.price.mul h.price
  exact ⟨.one, h.low.mono (by simpa using h₂.le h.low)⟩

section
variable [Field R] [PriceGroup R] [PriceInv R] [AddCommGroup A] [Module R A] [PriceSMul R A]

theorem Low.smul (h : Low p r) (g : Low q a) : Low (p+q) (r • a) := by
  intro e
  apply g
  simpa only [inv_smul_smul₀ h.ne_zero, neg_add_cancel_left] using h.inv.smul_high e

theorem ExactPrice.smul (h : ExactPrice p r) (g : ExactPrice q a) :
    ExactPrice (p+q) (r • a) := ⟨h.price.smul g.price, h.low.smul g.low⟩

end

variable [Field A] [PriceMul A]

theorem Price.div [PriceInv A] (h : Price p a) (g : Low q b) :
    Price (p-q) (a/b) := by
  simpa only [sub_eq_add_neg, div_eq_mul_inv] using h.mul g.inv

theorem High.div [PriceInv A] (h : High p a) (g : Low q b) :
    High (p-q) (a/b) := by
  simpa only [sub_eq_add_neg, div_eq_mul_inv] using h.mul_price g.inv

variable [PriceGroup A]

theorem Price.inv [PriceOne A] (h : Price p a) (hne : a ≠ 0) : Low (-p) a⁻¹ := by
  intro e
  apply (ExactPrice.one (A:=A)).low
  simpa only [mul_inv_cancel₀ hne, add_neg_cancel] using h.mul_high e

variable [PriceInv A]

theorem Low.mul (h : Low p a) (g : Low q b) : Low (p+q) (a*b) := h.smul g
theorem ExactPrice.mul (h : ExactPrice p a) (g : ExactPrice q b) : ExactPrice (p+q) (a*b) :=
  h.smul g

variable [PriceOne A]

theorem ExactPrice.inv (h : ExactPrice p a) : ExactPrice (-p) a⁻¹ :=
  ⟨h.low.inv, h.price.inv h.ne_zero⟩

theorem Low.div (h : Low p a) (g : Price q b) (hne : b ≠ 0) :
    Low (p-q) (a/b) := by
  simpa only [sub_eq_add_neg, div_eq_mul_inv] using h.mul (g.inv hne)

theorem ExactPrice.div (h : ExactPrice p a) (g : ExactPrice q b) : ExactPrice (p-q) (a/b) :=
  ⟨h.price.div g.low, h.low.div g.price g.ne_zero⟩

theorem Low.pow (h : Low p a) (n : ℕ) : Low (n*p) (a^n) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact ExactPrice.one.low
  | succ n ih => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul h

theorem ExactPrice.pow (h : ExactPrice p a) (n : ℕ) : ExactPrice (n*p) (a^n) :=
  ⟨h.price.pow n, h.low.pow n⟩

end Mul

section Numerals

variable {A : Type} [Prices A] [Ring A] [PriceGroup A] [PriceOne A]

theorem Price.natCast (n : ℕ) : Price 0 (n : A) := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact .zero
  | succ n ih => rw [Nat.cast_succ]; exact ih.add .one

theorem Price.intCast (n : ℤ) : Price 0 (n : A) := by
  cases n with
  | ofNat n => simpa using Price.natCast (A:=A) n
  | negSucc n => rw [Int.cast_negSucc]; exact (Price.natCast _).neg

theorem Price.ofNat (n : ℕ) [n.AtLeastTwo] : Price 0 (ofNat(n) : A) :=
  Price.natCast n

end Numerals

/-! ## Reading the arithmetic -/

/-- The representation respects the additive structure. -/
class RepsGroup (A : Type) (R : Type) [Reps A R] [AddCommGroup A] [AddCommGroup R] : Prop where
  zero : Reads (0 : A) 0
  add {a b : A} {x y : Hy R} : Reads a x → Reads b y → Reads (a+b) (x+y)
  neg {a : A} {x : Hy R} : Reads a x → Reads (-a) (-x)

class RepsMul (A : Type) (R : Type) [Reps A R] [Mul A] [Mul R] : Prop where
  mul {a b : A} {x y : Hy R} : Reads a x → Reads b y → Reads (a*b) (x*y)

class RepsOne (A : Type) (R : Type) [Reps A R] [One A] [One R] : Prop where
  one : Reads (1 : A) 1

class RepsSMul (A R B S : Type) [Reps A R] [Reps B S] [SMul A B] [SMul R S] : Prop where
  smul {a : A} {b : B} {x : Hy R} {y : Hy S} : Reads a x → Reads b y → Reads (a • b) (x • y)

class RepsInv (A : Type) (R : Type) [Reps A R] [Inv A] [Zero A] [Inv R] : Prop where
  inv {a : A} {x : Hy R} : Reads a x → a ≠ 0 → Reads (a⁻¹) x⁻¹

namespace Reads

variable {A R B S : Type} [Reps A R] [Reps B S] {a b : A} {x y : Hy R}

section
variable [AddCommGroup A] [AddCommGroup R] [RepsGroup A R]

theorem zero : Reads (0 : A) 0 := RepsGroup.zero
theorem add (h : Reads a x) (g : Reads b y) : Reads (a+b) (x+y) := RepsGroup.add h g
theorem neg (h : Reads a x) : Reads (-a) (-x) := RepsGroup.neg h

theorem sub (h : Reads a x) (g : Reads b y) : Reads (a-b) (x-y) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → A} {g : Hy (ι → R)}
    (h : ∀ i ∈ s, Reads (f i) (g i)) : Reads (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end

theorem one [One A] [One R] [RepsOne A R] : Reads (1 : A) 1 := RepsOne.one

theorem mul [Mul A] [Mul R] [RepsMul A R] (h : Reads a x) (g : Reads b y) :
    Reads (a*b) (x*y) := RepsMul.mul h g

theorem smul [SMul A B] [SMul R S] [RepsSMul A R B S] {b : B} {y : Hy S}
    (h : Reads a x) (g : Reads b y) : Reads (a • b) (x • y) := RepsSMul.smul h g

instance [Mul A] [Mul R] [RepsMul A R] : RepsSMul A R A R := ⟨Reads.mul⟩

theorem pow [Monoid A] [Monoid R] [RepsMul A R] [RepsOne A R] (h : Reads a x) (n : ℕ) :
    Reads (a^n) (x^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem inv [Inv A] [Zero A] [Inv R] [RepsInv A R]
    (h : Reads a x) (hne : a ≠ 0) : Reads a⁻¹ x⁻¹ := RepsInv.inv h hne

theorem div [Field A] [Field R] [RepsMul A R] [RepsInv A R]
    (h : Reads a x) (g : Reads b y) (hne : b ≠ 0) : Reads (a/b) (x/y) := by
  simpa only [div_eq_mul_inv] using h.mul (g.inv hne)

variable [Ring A] [Ring R] [RepsGroup A R] [RepsOne A R]

theorem natCast (n : ℕ) : Reads (n : A) (fun [UIdx] => (n : R)) := by
  induction n with
  | zero => simp only [Nat.cast_zero]; exact .zero
  | succ n ih => simp only [Nat.cast_succ]; exact ih.add .one

theorem intCast (n : ℤ) : Reads (n : A) (fun [UIdx] => (n : R)) := by
  cases n with
  | ofNat n => simpa using Reads.natCast (A:=A) n
  | negSucc n => simp only [Int.cast_negSucc]; exact (Reads.natCast _).neg

theorem ofNat (n : ℕ) [n.AtLeastTwo] : Reads (ofNat(n) : A) ofNat(n) :=
  Reads.natCast n

end Reads

section

/-! ## The scalar case

First the representation interface, including the convention for reading a
raw input (`K.of`, with default zero). Reading is **partial**: forward
calculations habitually use just `Reads`.
-/

variable [Zoom] {a b : K} {x y : Hy ℝ} {p q : ℝ}

instance : RepsGroup K ℝ := ⟨Reads.zeroK, Reads.addK, Reads.negK⟩
instance : RepsOne K ℝ := ⟨Reads.oneK⟩
instance : RepsMul K ℝ := ⟨Reads.mulK⟩

instance : RepsInv K ℝ where
  inv {a x} hx h := by
    have g : ¬Flat x := mt hx.flat_iff.mp h
    obtain ⟨b,hb⟩ := (moderate_inv g).exists_value
    have : a*b = 1 :=
      (hx.mul hb).eq .one ((nz_of_not_flat g).mono fun e => mul_inv_cancel₀ e)
    exact (inv_eq_of_mul_eq_one_right this).symm ▸ hb

theorem Reads.flat_sub_iff (hx : Reads a x) (hy : Reads b y) :
    Flat (x-y) ↔ a = b :=
  (hx.sub hy).flat_iff.trans sub_eq_zero

theorem Reads.of_flat (hx : Reads a x) (h : Flat (y-x)) : Reads a y := by
  obtain ⟨c,hc⟩ := h.moderate.exists_value
  have : c+a = a := by rw [hc.flat_iff.mp h, zero_add]
  simpa only [this, sub_add_cancel] using hc.add hx

open Classical in
/-- Read a family if moderate; otherwise zero. -/
def K.of (x : Hy ℝ) : K := if h : Moderate x then h.exists_value.choose else 0

theorem Moderate.reads (h : Moderate x) : Reads (K.of x) x := by
  rw [K.of, dite_eq_left h]
  exact h.exists_value.choose_spec

theorem Reads.of_eq (hx : Reads a x) : K.of x = a := hx.moderate.reads.uniq hx

/-- Choice of representative, when needed. -/
def rep {A R : Type} [Reps A R] (a : A) : Hy R :=
  (exists_reads a).choose

omit [Zoom] in
theorem Reads.rep {A R : Type} [Reps A R] (a : A) : Reads a (rep a) :=
  (exists_reads a).choose_spec

theorem reads_iff_flat : Reads a x ↔ Flat (x - rep a) :=
  ⟨fun h => (h.flat_sub_iff (.rep a)).mpr rfl, (Reads.rep a).of_flat⟩

theorem reads_zero_iff : Reads (0:K) x ↔ Flat x := by
  refine ⟨fun h => h.flat_iff.mpr rfl, fun h => Reads.zero.of_flat ?_⟩
  simpa only [sub_zero] using h

/-! ### Order on K -/

private def cone : RingCone K where
  carrier := {a | ∃ x : Hy ℝ, Reads a x ∧ Ev (0 ≤ x)}
  zero_mem' := ⟨_,.zero,.of_forall le_rfl⟩
  one_mem' := ⟨_,.one,.of_forall zero_le_one⟩
  add_mem' := by
    rintro a b ⟨x,hx,h⟩ ⟨y,hy,g⟩
    exact ⟨_, hx.add hy, (h.and g).mono fun e => add_nonneg e.1 e.2⟩

  mul_mem' := by
    rintro a b ⟨x,hx,h⟩ ⟨y,hy,g⟩
    exact ⟨_, hx.mul hy, (h.and g).mono fun e => mul_nonneg e.1 e.2⟩
  eq_zero_of_mem_of_neg_mem' := by
    rintro a ⟨x,hx,h⟩ ⟨y,hy,g⟩
    have f : Flat (x+y) := (hx.add hy).flat_iff.mpr (add_neg_cancel _)
    exact hx.flat_iff.mp (f.of_bound (.of_le h (g.mono le_add_of_nonneg_right)))

private local instance : HasMemOrNegMem cone where
  mem_or_neg_mem a := by
    obtain ⟨x,hx⟩ := exists_reads a
    by_cases h : Ev (0 ≤ x)
    · exact .inl ⟨_,hx,h⟩
    · exact .inr ⟨_,hx.neg,(ev_not.mpr h).mono fun g => neg_nonneg.mpr (le_of_not_ge g)⟩

open Classical in
@[no_expose] instance : LinearOrder K := .mkOfAddGroupCone cone

instance : IsStrictOrderedRing K := by
  have : IsOrderedRing K := .mkOfCone cone
  exact IsOrderedRing.toIsStrictOrderedRing K

theorem Reads.le (hx : Reads a x) (hy : Reads b y) (h : Ev (x ≤ y)) : a ≤ b := by
  show b-a ∈ cone
  exact ⟨_, hy.sub hx, h.mono sub_nonneg.mpr⟩

theorem Reads.ev_lt (hx : Reads a x) (hy : Reads b y) (h : a < b) : Ev (x < y) := by
  by_contra e
  exact h.not_ge (hy.le hx ((ev_not.mpr e).mono le_of_not_gt))

theorem Reads.nonneg (hx : Reads a x) (h : Ev (0 ≤ x)) : 0 ≤ a := zero.le hx h

theorem Reads.ev_pos (hx : Reads a x) (h : 0 < a) : Ev (0 < x) := zero.ev_lt hx h

theorem Reads.abs (hx : Reads a x) : Reads |a| |x| := by
  by_cases h : Ev (0 ≤ x)
  · rw [abs_of_nonneg (hx.nonneg h)]
    exact hx.congr (h.mono fun e => (abs_of_nonneg e).symm)
  · have g : Ev (x ≤ 0) := (ev_not.mpr h).mono le_of_not_ge
    rw [abs_of_nonpos (hx.le .zero g)]
    exact hx.neg.congr (g.mono fun e => (abs_of_nonpos e).symm)

theorem Reads.max (hx : Reads a x) (hy : Reads b y) : Reads (max a b) (max x y) := by
  by_cases h : Ev (x ≤ y)
  · rw [max_eq_right (hx.le hy h)]
    exact hy.congr (h.mono fun e => (max_eq_right e).symm)
  · have g : Ev (y ≤ x) := (ev_not.mpr h).mono le_of_not_ge
    rw [max_eq_left (hy.le hx g)]
    exact hx.congr (g.mono fun e => (max_eq_left e).symm)

theorem Reads.min (hx : Reads a x) (hy : Reads b y) : Reads (min a b) (min x y) := by
  by_cases h : Ev (x ≤ y)
  · rw [min_eq_left (hx.le hy h)]
    exact hx.congr (h.mono fun e => (min_eq_left e).symm)
  · have g : Ev (y ≤ x) := (ev_not.mpr h).mono le_of_not_ge
    rw [min_eq_right (hy.le hx g)]
    exact hy.congr (g.mono fun e => (min_eq_right e).symm)

/-! ### Constants and scales -/

/-- The canonical embedding. -/
def K.real : ℝ →+* K where
  toFun c := K.of c
  map_zero' := Reads.zeroK.of_eq
  map_one' := Reads.oneK.of_eq
  map_add' c d := ((Moderate.const c).reads.add (Moderate.const d).reads).of_eq
  map_mul' c d := ((Moderate.const c).reads.mul (Moderate.const d).reads).of_eq

theorem Reads.real (c : ℝ) : Reads (K.real c) c := (Moderate.const c).reads

theorem K.real_strictMono : StrictMono K.real :=
  Monotone.strictMono_of_injective
    (fun _ _ h => (Reads.real _).le (Reads.real _) (.of_forall h))
    K.real.injective

instance : Algebra ℝ K := K.real.toAlgebra

theorem K.real_smul (c : ℝ) (a : K) : c • a = K.real c * a := Algebra.smul_def _ _

/-- The distinguished element of valuation p. -/
def mon (p : ℝ) : K := K.of (stepR p)

theorem Reads.mon (p : ℝ) : Reads (mon p) (stepR p) := (moderate_stepR _).reads

theorem mon_pos (p : ℝ) : 0 < mon p :=
  ((Reads.mon p).nonneg (.of_forall (stepR_pos p).le)).lt_of_ne
    (Ne.symm (mt (Reads.mon p).flat_iff.mpr (not_flat_stepR p)))

@[simp] theorem mon_zero : mon 0 = 1 :=
  (Reads.mon 0).eq .one (.of_forall stepR_zero)

theorem mon_add (p q : ℝ) : mon (p+q) = mon p * mon q :=
  (Reads.mon _).eq ((Reads.mon p).mul (Reads.mon q)) (.of_forall (stepR_add ..))

theorem mon_neg (p : ℝ) : mon (-p) = (mon p)⁻¹ :=
  (Reads.mon _).eq ((Reads.mon p).inv (mon_pos p).ne') (.of_forall (stepR_neg _))

theorem mon_sub (p q : ℝ) : mon (p-q) = mon p / mon q := by
  rw [sub_eq_add_neg, mon_add, mon_neg, div_eq_mul_inv]

/-! ### Price via representatives -/

abbrev thin : Budget := Budget.subpow 0 Zoom.big

theorem thin_le_wide : thin ≤ wide := Budget.subpow_le_poly _ _

theorem stepR_thin_iff : stepR p ≲[thin] stepR q ↔ q ≤ p :=
  (Zoom.huge.rpow_le_rpow (.const _) (.const _)).trans (ev_const.trans neg_le_neg_iff)

theorem stepR_thin_strict_iff : stepR p ≺[thin] stepR q ↔ q < p :=
  (not_congr stepR_thin_iff).trans not_le

theorem Flat.thin (h : Flat x) (p : ℝ) : x ≲[thin] stepR p :=
  .of_abs_le ((h.lt p).mono fun e => e.le.trans (le_abs_self _))

theorem thin_lt (h : x ≲[thin] stepR p) (g : q < p) : Ev (|x| < stepR q) := by
  have h' : x ≺[thin] stepR q :=
    fun e => g.not_ge (stepR_thin_iff.mp (e.trans h))
  exact h'.strict.lt.mono fun e => e.trans_eq (abs_of_pos (stepR_pos _))

theorem thin_close (h : ∀ q, q < p → x ≲[thin] stepR q) : x ≲[thin] stepR p := by
  refine Zoom.huge.bound_subpow_iff.mpr ?_
  intro e he pos
  obtain ⟨r,hr⟩ := std_zero_iff.mp he

  have pr : 0 < r := ev_const.mp ((pos.and hr).mono fun a => a.1.trans_eq a.2)
  obtain ⟨q, lo, hi⟩ := exists_between (sub_lt_self p pr)
  filter_upwards [thin_lt (h q hi) lo, hr] with i lt hr
  rw [abs_of_pos (stepR_pos _), hr, stepR, ← Real.rpow_add Zoom.big_pos,
    ← sub_eq_add_neg, ← neg_sub]
  exact lt.le

instance : Prices K where
  price p a := rep a ≲[thin] stepR p
  mono h hq := h.trans (stepR_thin_iff.mpr hq)
  close := thin_close

private theorem thin_copy (hx : Reads a x) (hy : Reads a y) (h : x ≲[thin] stepR p) :
    y ≲[thin] stepR p := by
  simpa only [sub_add_cancel] using (((hy.flat_sub_iff hx).mpr rfl).thin p).add h

theorem Reads.price_iff (hx : Reads a x) : Price p a ↔ x ≲[thin] stepR p :=
  ⟨thin_copy (.rep a) hx, thin_copy hx (.rep a)⟩

theorem Reads.price_raw_iff (hx : Reads a x) :
    Price p a ↔ ∀ q, q < p → Ev (|x| < stepR q) :=
  hx.price_iff.trans ⟨fun h _ => thin_lt h,
    fun h => thin_close fun q e =>
      .of_abs_le ((h q e).mono fun h => h.le.trans (le_abs_self _))⟩

instance : PriceFinite K where
  exists_price a := by
    obtain ⟨p,h⟩ := moderate_iff.mp (Reads.rep a).moderate
    exact ⟨p, (Reads.rep a).price_iff.mpr
      (.of_abs_le (h.mono fun e => e.trans (le_abs_self _)))⟩

instance : PriceGroup K where
  zero := Reads.zeroK.price_iff.mpr .zero
  add {p a b} h g := by
    obtain ⟨x,hx⟩ := exists_reads a
    obtain ⟨y,hy⟩ := exists_reads b
    exact (hx.add hy).price_iff.mpr ((hx.price_iff.mp h).add (hy.price_iff.mp g))
  neg {p a} h := by
    obtain ⟨x,hx⟩ := exists_reads a
    exact hx.neg.price_iff.mpr (hx.price_iff.mp h).neg
  sep {a} h := by
    obtain ⟨x,hx⟩ := exists_reads a
    refine hx.flat_iff.mp (flat_iff.mpr fun p => ?_)
    exact thin_lt (hx.price_iff.mp (h _)) (lt_add_one p)

instance : PriceMul K where
  mul {p q a b} h g := by
    obtain ⟨x,hx⟩ := exists_reads a
    obtain ⟨y,hy⟩ := exists_reads b
    apply (hx.mul hy).price_iff.mpr
    simpa only [stepR_add] using (hx.price_iff.mp h).mul (hy.price_iff.mp g)

theorem price_mon_iff : Price p (mon q) ↔ p ≤ q :=
  (Reads.mon q).price_iff.trans stepR_thin_iff

theorem ExactPrice.mon (p : ℝ) : ExactPrice p (mon p) :=
  ⟨price_mon_iff.mpr le_rfl, fun ⟨_,hg,g⟩ => hg.not_ge (price_mon_iff.mp g)⟩

theorem Price.mon (p : ℝ) : Price p (mon p) := (ExactPrice.mon p).price

instance : PriceOne K where
  one := mon_zero ▸ Price.mon 0

theorem Price.of_abs_le (h : Price p b) (hle : |a| ≤ |b|) : Price p a := by
  obtain ⟨x,hx⟩ := exists_reads a
  obtain ⟨y,hy⟩ := exists_reads b
  -- clip on the raw side to handle the weak inequality
  have hclip := (hx.max hy.abs.neg).min hy.abs
  rw [max_eq_left (abs_le.mp hle).1, min_eq_left (abs_le.mp hle).2] at hclip
  refine hclip.price_iff.mpr (Budget.Bound.trans (.of_abs_le (.of_forall ?_)) (hy.price_iff.mp h))
  exact abs_le.mpr ⟨le_min (le_max_right ..) (neg_le_self (abs_nonneg _)), min_le_right ..⟩

theorem Price.of_le (h : Price p b) (ha : 0 ≤ a) (hle : a ≤ b) : Price p a :=
  h.of_abs_le ((abs_of_nonneg ha).le.trans (hle.trans (le_abs_self _)))

theorem High.of_abs_le (h : High p b) (hle : |a| ≤ |b|) : High p a :=
  let ⟨_,hq,h⟩ := h
  (h.of_abs_le hle).high hq

theorem Low.of_abs_le (h : Low p a) (hle : |a| ≤ |b|) : Low p b :=
  fun g => h (g.of_abs_le hle)

theorem High.abs_lt (h : High p a) (g : Low p b) : |a| < |b| :=
  lt_of_not_ge fun e => g (h.of_abs_le e)

theorem High.abs_lt_mon (h : High p a) : |a| < mon p :=
  (h.abs_lt (ExactPrice.mon p).low).trans_eq (abs_of_pos (mon_pos p))

theorem Price.of_mon (hle : |a| ≤ ZoomCalc.mon p) : Price p a :=
  (Price.mon p).of_abs_le (hle.trans (le_abs_self _))

theorem price_mon_all_iff : Price p a ↔ ∀ q, q < p → |a| < mon q :=
  ⟨fun h _ e => (h.high e).abs_lt_mon, fun h => Price.close fun _ e => .of_mon (h _ e).le⟩

theorem Low.mon_lt_abs (h : Low p a) (g : p < q) : mon q < |a| :=
  (le_abs_self _).trans_lt (((Price.mon q).high g).abs_lt h)

theorem mon_strictAnti : StrictAnti mon :=
  fun _ q g => (le_abs_self _).trans_lt (((Price.mon q).high g).abs_lt_mon)

theorem exists_mon_lt (h : 0 < a) : ∃ p, mon p < a := by
  obtain ⟨p,g⟩ := exists_low h.ne'
  exact ⟨_, (g.mon_lt_abs (lt_add_one p)).trans_eq (abs_of_pos h)⟩

theorem exists_lt_mon (a : K) : ∃ p, a < mon p :=
  let ⟨p,g⟩ := exists_price a
  ⟨_, (le_abs_self _).trans_lt (g.high (sub_lt_self p one_pos)).abs_lt_mon⟩

instance : PriceInv K where
  inv {p a} h := by
    apply Price.close
    intro q hq
    apply Price.of_mon
    have le := one_div_le_one_div_of_le (mon_pos (-q)) (h.mon_lt_abs (lt_neg.mpr hq)).le
    simpa only [one_div, mon_neg, inv_inv, abs_inv] using le

theorem Reads.ev_lt_iff (hx : Reads a x) (hy : Reads b y) :
    a < b ↔ ∃ p : ℝ, Ev (x + stepR p < y) := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := exists_mon_lt (sub_pos.mpr h)
    exact ⟨p, (hx.add (.mon p)).ev_lt hy (lt_sub_iff_add_lt'.mp hp)⟩
  · rintro ⟨p,hp⟩
    exact (lt_add_of_pos_right _ (mon_pos p)).trans_le
      ((hx.add (.mon p)).le hy (hp.mono le_of_lt))

theorem Reads.high_iff (hx : Reads a x) : High p a ↔ x ≺[thin] stepR p := by
  constructor
  · rintro ⟨q,hq,h⟩ g
    exact hq.not_ge (stepR_thin_iff.mp (g.trans (hx.price_iff.mp h)))
  · intro h
    obtain ⟨e,he,pos,lt⟩ := Zoom.huge.strict_subpow_iff.mp h
    obtain ⟨r,hr⟩ := std_zero_iff.mp he
    have rp : 0 < r := ev_const.mp ((pos.and hr).mono fun v => v.1.trans_eq v.2)
    refine ⟨p+r, lt_add_of_pos_right _ rp, hx.price_iff.mpr (.of_abs_le ?_)⟩
    filter_upwards [lt,hr] with i lt hr

    rw [abs_of_pos (stepR_pos _), hr] at lt
    rw [abs_of_pos (stepR_pos _), stepR_add, show stepR r = _ from Real.rpow_neg Zoom.big_pos.le r,
      ← div_eq_mul_inv]
    exact (le_div_iff₀' (Real.rpow_pos_of_pos Zoom.big_pos _)).mpr lt.le

theorem Reads.low_iff (hx : Reads a x) : Low p a ↔ stepR p ≲[thin] x :=
  (not_congr hx.high_iff).trans not_not

theorem Reads.exactPrice_iff (hx : Reads a x) : ExactPrice p a ↔ x ≐[thin] stepR p :=
  ⟨fun h => ⟨hx.price_iff.mp h.price, hx.low_iff.mp h.low⟩,
    fun h => ⟨hx.price_iff.mpr h.1, hx.low_iff.mpr h.2⟩⟩

theorem Price.real (c : ℝ) : Price 0 (K.real c) := by
  apply (Reads.real c).price_iff.mpr
  simp only [stepR_zero]
  exact .const c

theorem ExactPrice.real {c : ℝ} (hc : c ≠ 0) : ExactPrice 0 (K.real c) := by
  refine ⟨.real _, fun h => ExactPrice.one.low (A:=K) ?_⟩
  simpa only [← map_mul, mul_inv_cancel₀ hc, map_one, add_zero] using
    h.mul_price (.real c⁻¹)

@[simp] theorem price_abs_iff : Price p |a| ↔ Price p a :=
  ⟨fun h => h.of_abs_le (abs_abs _).ge, fun h => h.of_abs_le (abs_abs _).le⟩

@[simp] theorem high_abs_iff : High p |a| ↔ High p a := by simp only [High, price_abs_iff]
@[simp] theorem low_abs_iff : Low p |a| ↔ Low p a := not_congr high_abs_iff

theorem Price.abs (h : Price p a) : Price p |a| := price_abs_iff.mpr h
theorem High.abs (h : High p a) : High p |a| := high_abs_iff.mpr h
theorem Low.abs (h : Low p a) : Low p |a| := low_abs_iff.mpr h
theorem ExactPrice.abs (h : ExactPrice p a) : ExactPrice p |a| := ⟨h.price.abs,h.low.abs⟩

end

/-! ## Sequential completeness -/

open Filter

@[expose] def Convs {A : Type} [Prices A] [Sub A] (f : ℕ → A) (a : A) : Prop :=
  ∀ p : ℝ, ∀ᶠ n in atTop, Price p (f n - a)

@[expose] def PriceCauchy {A : Type} [Prices A] [Sub A] (f : ℕ → A) : Prop :=
  ∀ p : ℝ, ∃ n, ∀ i ≥ n, ∀ j ≥ n, Price p (f i - f j)

class PriceComplete (A : Type) [Prices A] [Sub A] : Prop where
  complete {f : ℕ → A} : PriceCauchy f → ∃ a, Convs f a

theorem PriceCauchy.complete {A : Type} [Prices A] [Sub A] [PriceComplete A] {f : ℕ → A}
    (h : PriceCauchy f) : ∃ a, Convs f a :=
  PriceComplete.complete h

namespace Convs

variable {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
variable {f : ℕ → A} {a b : A} {p : ℝ}

theorem uniq (h : Convs f a) (g : Convs f b) : a = b :=
  eq_of_price fun p =>
    let ⟨_,e,d⟩ := ((h p).and (g p)).exists
    e.sub_symm.sub_trans d

theorem const (a : A) : Convs (fun _ => a) a :=
  fun _ => Eventually.of_forall fun _ => by rw [sub_self]; exact .zero

theorem cauchy (h : Convs f a) : PriceCauchy f :=
  fun p =>
    let ⟨n,e⟩ := eventually_atTop.mp (h p)
    ⟨n, fun _ hi _ hj => (e _ hi).sub_trans (e _ hj).sub_symm⟩

theorem sub_price (h : Convs f a) (g : ∀ᶠ n in atTop, Price p (f n - b)) : Price p (a-b) :=
  let ⟨_,e,d⟩ := ((h p).and g).exists
  e.sub_symm.sub_trans d

theorem price (h : Convs f a) (g : ∀ᶠ n in atTop, Price p (f n)) : Price p a := by
  simpa only [sub_zero] using h.sub_price (b:=0) (p:=p) (by simpa only [sub_zero] using g)

end Convs

instance [Zoom] : PriceComplete K where
  complete {f} h := by
    choose N hN using h
    let m (n : ℕ) := N (n + 1)
    let y (n : ℕ) : Hy ℝ := rep (f (m n))
    have hy (n : ℕ) : Reads (f (m n)) (y n) := .rep _
    have step (k : ℕ) (j : ℕ) (hj : m k ≤ j) : Price (k+1) (f (m k) - f j) :=
      hN _ _ le_rfl _ hj
    obtain ⟨x,hx⟩ := sat (fun k x => |y k - x| < stepR k) (by
      intro n
      let j := (Finset.Iic n).sup m
      have h₀ : Ev (∀ k ≤ n, |y k - rep (f j)| < stepR k) := by
        refine (eventually_all_finite (Set.finite_Iic n)).mpr fun k hk => ?_
        exact ((hy k).sub (.rep _)).price_raw_iff.mp
          (step k j (Finset.le_sup (Finset.mem_Iic.mpr hk))) _ (lt_add_one _)
      exact h₀.mono fun e => ⟨_,e⟩)
    have hm : Moderate x := by
      have hyx : Moderate (y 0 - x) :=
        moderate_iff.mpr ⟨_, (hx 0).mono le_of_lt⟩
      simpa only [sub_sub_cancel] using (hy 0).moderate.sub hyx
    obtain ⟨a,ha⟩ := hm.exists_value
    refine ⟨a, fun p => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt p
    filter_upwards [eventually_ge_atTop (m n)] with j hj
    refine ((step n j hj).mono (hn.trans (lt_add_one _)).le).sub_symm.sub_trans ?_

    exact (Price.of_mon (((hy n).sub ha).abs.le (.mon _) ((hx n).mono le_of_lt))).mono hn.le

/-! ## Discrete coordinates

`IntK` marks the integer points (readings of moderate integers). They have
the usual algebra, and the order-theoretic floor makes sense. Don't assume a
global lift of floor: at integers one must resolve the two possibilities
carefully.
-/

variable [Zoom] {a b : K} {m n : Hy ℤ}

/-- The lattice of moderate hyperintegers in `K`. -/
@[expose] def IntK (a : K) : Prop := ∃ z : Hy ℤ, Reads a (↑z)

namespace IntK

theorem intCast (c : ℤ) : IntK c := ⟨c,.intCast c⟩
theorem natCast (n : ℕ) : IntK n := by simpa using intCast n

@[simp] theorem zero : IntK 0 := by simpa using intCast 0
@[simp] theorem one : IntK 1 := by simpa using intCast 1

theorem add (ha : IntK a) (hb : IntK b) : IntK (a+b) :=
  let ⟨m,hm⟩ := ha
  let ⟨n,hn⟩ := hb
  ⟨m+n, by simpa only [Int.cast_add] using hm.add hn⟩

theorem neg (ha : IntK a) : IntK (-a) :=
  let ⟨m,hm⟩ := ha
  ⟨-m, by simpa only [Int.cast_neg] using hm.neg⟩

theorem sub (ha : IntK a) (hb : IntK b) : IntK (a-b) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

theorem mul (ha : IntK a) (hb : IntK b) : IntK (a*b) :=
  let ⟨m,hm⟩ := ha
  let ⟨n,hn⟩ := hb
  ⟨m*n, by simpa only [Int.cast_mul] using hm.mul hn⟩

end IntK

theorem Reads.lt_int_iff (hm : Reads a (↑m)) (hn : Reads b (↑n)) :
    a < b ↔ Ev (m < n) := by
  constructor
  · intro h
    exact (hm.ev_lt hn h).mono Int.cast_lt.mp
  · intro h
    have : a+1 ≤ b := (hm.add .one).le hn (h.mono fun e => by
      exact_mod_cast Int.add_one_le_of_lt e)
    exact (lt_add_one a).trans_le this

theorem Reads.le_int_iff (hm : Reads a (↑m)) (hn : Reads b (↑n)) :
    a ≤ b ↔ Ev (m ≤ n) := by
  simp only [← not_lt, hn.lt_int_iff hm, ev_not]

theorem Reads.eq_int_iff (hm : Reads a (↑m)) (hn : Reads b (↑n)) :
    a = b ↔ Ev (m = n) := by
  simp only [le_antisymm_iff, hm.le_int_iff hn, hn.le_int_iff hm, ev_and]

theorem IntK.add_one_le (ha : IntK a) (hb : IntK b) (h : a < b) : a + 1 ≤ b := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  exact (hm.add .one).le hn (((hm.lt_int_iff hn).mp h).mono fun e => by
    exact_mod_cast Int.add_one_le_of_lt e)

theorem IntK.exists_floor (a : K) : ∃ z, IntK z ∧ z ≤ a ∧ a < z+1 := by
  obtain ⟨x,hx⟩ := exists_reads a
  have hm : Moderate ↑⌊x⌋ := by
    have : Moderate (x - ↑⌊x⌋) :=
      (Moderate.const 1).of_bound (.of_le
        (.of_forall (sub_nonneg.mpr (Int.floor_le _)))
        (.of_forall (sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le)))
    simpa only [sub_sub_cancel] using hx.moderate.sub this
  obtain ⟨b,hb⟩ := hm.exists_value
  have h₁ : b ≤ a := hb.le hx (.of_forall (Int.floor_le _))
  have h₂ : a ≤ b+1 := hx.le (hb.add .one) (.of_forall (Int.lt_floor_add_one _).le)
  have hi : IntK b := ⟨_,hb⟩
  rcases h₂.lt_or_eq with h|rfl
  · exact ⟨b,hi,h₁,h⟩
  · exact ⟨_,hi.add .one,le_rfl,lt_add_one _⟩

/-- Largest integer point not exceeding the argument. -/
def K.floor (a : K) : K := (IntK.exists_floor a).choose

theorem IntK.floor (a : K) : IntK a.floor := (IntK.exists_floor a).choose_spec.1
theorem K.floor_le (a : K) : a.floor ≤ a := (IntK.exists_floor a).choose_spec.2.1
theorem K.lt_floor_add_one (a : K) : a < a.floor+1 := (IntK.exists_floor a).choose_spec.2.2

theorem IntK.le_floor_iff (ha : IntK a) : a ≤ b.floor ↔ a ≤ b :=
  ⟨fun h => h.trans b.floor_le,
    fun h => le_of_not_gt fun g => b.lt_floor_add_one.not_ge (((floor b).add_one_le ha g).trans h)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
