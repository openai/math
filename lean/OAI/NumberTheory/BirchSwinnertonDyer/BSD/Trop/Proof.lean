module
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
Certificates for tropical (monomial) inequalities.

Key is a compact way to check equality between products in a certificate.
Index a monomial by packing its exponent vector into a natural number
(`key`). At the end, a total degree bound ensures no carries.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop
open scoped NNReal

noncomputable section

structure Ctx where
  base : Nat
  size : Nat
  var : Nat → ℝ≥0

variable (e : Ctx)

def Mon (x : ℝ≥0) (key deg : Nat) : Prop :=
  ∃ p : Fin e.size → Nat,
    key = ∑ i, p i * e.base ^ i.val ∧ (∀ i, p i ≤ deg) ∧
    x = ∏ i, e.var i.val ^ p i

def monOne : ℝ≥0 := 1
def monMul (x y : ℝ≥0) : ℝ≥0 := x*y
def monPow (x : ℝ≥0) (n : Nat) : ℝ≥0 := x^n

lemma Mon.one : Mon e 1 0 0 := ⟨0, by simp⟩

lemma Mon.atom (i : Nat) (h : decide (i < e.size) = true) :
    Mon e (e.var i) (e.base ^ i) 1 := by
  let j : Fin e.size := ⟨i, of_decide_eq_true h⟩
  refine ⟨(fun k ↦ if k = j then 1 else 0), ?_, ?_, ?_⟩
  · simp [ite_mul,j]
  · intro k; dsimp only; split <;> simp
  · simp [j]

lemma Mon.mul (x : ℝ≥0) (k d : Nat) (y : ℝ≥0) (l f : Nat)
    (a : Mon e x k d) (b : Mon e y l f) :
    Mon e (x*y) (k+l) (d+f) := by
  rcases a with ⟨p,rfl,hp,rfl⟩
  rcases b with ⟨q,rfl,hq,rfl⟩
  refine ⟨p+q, ?_, fun i ↦ Nat.add_le_add (hp i) (hq i), ?_⟩
  · simp [add_mul, Finset.sum_add_distrib]
  · simp [pow_add, Finset.prod_mul_distrib]

lemma Mon.pow (x : ℝ≥0) (k d n : Nat) (a : Mon e x k d) :
    Mon e (x^n) (k*n) (d*n) := by
  induction n with
  | zero => simp [Mon.one]
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ]
    exact Mon.mul _ _ _ _ _ _ _ ih a

private lemma digits_unique {b n : Nat} (p q : Fin n → Nat)
    (hp : ∀ i, p i < b) (hq : ∀ i, q i < b)
    (h : (∑ i, p i * b ^ i.val) = ∑ i, q i * b ^ i.val) :
    p = q := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i ↦ q i * _)] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ←mul_assoc,
      ←Finset.sum_mul] at h
    have h0 := congrArg (· % b) h
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hp 0),
      Nat.mod_eq_of_lt (hq 0)] at h0
    rw [h0] at h
    replace h := Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt (hp 0)) (Nat.add_left_cancel h)
    funext i
    refine Fin.cases h0 (fun j ↦ ?_) i
    exact congrFun (ih _ _ (fun i ↦ hp i.succ) (fun i ↦ hq i.succ) h) j

def Rel (strict : Bool) (x y : ℝ≥0) : Prop := if strict then x < y else x ≤ y

def Cert (s : Bool) (k d l f : Nat) : Prop :=
  ∃ x y, Mon e x k d ∧ Mon e y l f ∧ 0 < x ∧ Rel s x y

lemma Cert.mk (s : Bool) (k d l f : Nat) (x y : ℝ≥0)
    (m : Mon e x k d) (n : Mon e y l f) (hx : 0<x) (r : Rel s x y) :
    Cert e s k d l f := ⟨_,_,m,n,hx,r⟩

lemma Cert.mul (s : Bool) (k d l f : Nat) (t : Bool) (p a q b : Nat)
    (h : Cert e s k d l f) (i : Cert e t p a q b) :
    Cert e (s||t) (k+p) (d+a) (l+q) (f+b) := by
  rcases h with ⟨x,y,m,n,hx,r⟩
  rcases i with ⟨u,v,j,o,hu,r'⟩
  refine ⟨_,_, Mon.mul _ _ _ _ _ _ _ m j, Mon.mul _ _ _ _ _ _ _ n o, mul_pos hx hu, ?_⟩
  cases s <;> cases t <;> simp [Rel] at *
  · exact mul_le_mul' r r'
  · exact (mul_lt_mul_of_pos_left r' hx).trans_le (by gcongr)
  · exact (mul_lt_mul_of_pos_right r hu).trans_le (by gcongr)
  · exact (mul_lt_mul_of_pos_right r hu).trans_le (by gcongr)

lemma Cert.pow (s : Bool) (k d l f n : Nat) (h : Cert e s k d l f) :
    Cert e s (k*(n+1)) (d*(n+1)) (l*(n+1)) (f*(n+1)) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    simpa only [Bool.or_self, ←Nat.mul_succ] using Cert.mul e _ _ _ _ _ _ _ _ _ _ ih h

lemma Cert.boom (k d f : Nat) (hd : decide (d<e.base) = true)
    (hf : decide (f<e.base) = true) (h : Cert e true k d k f) : False := by
  rcases h with ⟨x,y,⟨p,hp,bp,rfl⟩,⟨q,hq,bq,rfl⟩,_,r⟩
  obtain rfl : p=q := digits_unique p q
    (fun i ↦ lt_of_le_of_lt (bp i) (of_decide_eq_true hd))
    (fun i ↦ lt_of_le_of_lt (bq i) (of_decide_eq_true hf))
    (hp.symm.trans hq)
  exact (lt_irrefl _) r

-- Explicit-order helpers, partly for support propagation

def P (x : ℝ≥0) : Prop := 0<x

lemma one_pos : P 1 := zero_lt_one
lemma mul_pos (x y : ℝ≥0) (h : P x) (i : P y) : P (x*y) := _root_.mul_pos h i
lemma pos_left (x y : ℝ≥0) (h : P (x*y)) : P x := pos_of_mul_pos_left h (by positivity)
lemma pos_right (x y : ℝ≥0) (h : P (x*y)) : P y := pos_of_mul_pos_right h (by positivity)
lemma pow_pos (x : ℝ≥0) (n : Nat) (h : P x) : P (x^n) := _root_.pow_pos h n
lemma pos_of_pow (x : ℝ≥0) (m : Nat) (h : P (x^(m+1))) : P x :=
  pos_right (x^m) x (by simpa only [←pow_succ] using h)
lemma zero_nil : ¬ P 0 := lt_irrefl _

lemma pos_weak (x y : ℝ≥0) (h : x≤y) (hx : P x) : P y := lt_of_lt_of_le hx h
lemma pos_strict (x y : ℝ≥0) (h : x<y) : P y := (show 0≤x by positivity).trans_lt h
lemma branch (l r : Prop) (h : l ∨ r) (a : l → False) (b : r → False) : False := h.elim a b

-- Simple binary accessor by heap index.
def joinVars (v : ℝ≥0) (left right : Nat → ℝ≥0) : Nat → ℝ≥0 :=
  fun i => cond (i == 0) v
    (cond (i%2==1) left right ((i-1)/2))
def emptyVars (_ : Nat) : ℝ≥0 := 0

/-- Domains transported into the common nonnegative-real monoid. -/
structure Dom where
  α : Type
  [semiring : CommSemiring α]
  [order : LinearOrder α]
  cast : α →+* ℝ
  mono : StrictMono cast

attribute [instance] Dom.semiring Dom.order
namespace Dom
def nat : Dom := ⟨ℕ,Nat.castRingHom _,Nat.strictMono_cast⟩
def int : Dom := ⟨ℤ,Int.castRingHom _,Int.cast_strictMono⟩
def rat : Dom := ⟨ℚ,Rat.castHom _,Rat.cast_strictMono⟩
def real : Dom := ⟨ℝ,RingHom.id _,strictMono_id⟩
def nne : Dom := ⟨ℝ≥0, NNReal.toRealHom, fun _ _ h ↦ h⟩

variable (d : Dom)
def val (x : d.α) : ℝ≥0 := Real.toNNReal (d.cast x)
def OK (x : d.α) (p : ℝ≥0) : Prop := d.cast x = p

lemma valid (x : d.α) (h : 0 ≤ x) : d.OK x (d.val x) :=
  (Real.coe_toNNReal _ (by simpa only [map_zero] using d.mono.monotone h)).symm

lemma nat_ok (x : Nat) : nat.OK x (nat.val x) := nat.valid x (Nat.zero_le _)
lemma nne_ok (x : ℝ≥0) : nne.OK x x := rfl

def monZero : ℝ≥0 := 0
def monNat (n : Nat) : ℝ≥0 := n
def monAdd (x y : ℝ≥0) : ℝ≥0 := x+y
def monMax (x y : ℝ≥0) : ℝ≥0 := max x y
def monMin (x y : ℝ≥0) : ℝ≥0 := min x y
def monTwo : ℝ≥0 := 2

variable (x y : d.α) (p q : ℝ≥0)
lemma zero : d.OK 0 0 := by simp [OK]
lemma one : d.OK 1 1 := by simp [OK]
lemma numeral (n : Nat) : d.OK n (monNat n) := by simp [OK,monNat]
lemma big (n : Nat) [n.AtLeastTwo] : d.OK (OfNat.ofNat n) (monNat n) := numeral _ _
lemma two : d.OK 2 2 := numeral _ _
lemma mul (hx : d.OK x p) (hy : d.OK y q) : d.OK (x*y) (p*q) := by
  simp only [OK,map_mul,NNReal.coe_mul] at *
  rw [hx,hy]
lemma add (hx : d.OK x p) (hy : d.OK y q) : d.OK (x+y) (p+q) := by
  simp only [OK,map_add,NNReal.coe_add] at *
  rw [hx,hy]

lemma pow (n : Nat) (hx : d.OK x p) : d.OK (x^n) (p^n) := by
  simp only [OK,map_pow,NNReal.coe_pow] at *
  rw [hx]
lemma max' (hx : d.OK x p) (hy : d.OK y q) : d.OK (max x y) (max p q) := by
  simp only [OK,d.mono.monotone.map_max,NNReal.coe_max] at *
  rw [hx,hy]
lemma min' (hx : d.OK x p) (hy : d.OK y q) : d.OK (min x y) (min p q) := by
  simp only [OK,d.mono.monotone.map_min,NNReal.coe_min] at *
  rw [hx,hy]

lemma natCast (a : Nat) (b : ℝ≥0) (h : nat.OK a b) : d.OK a b := by
  unfold OK
  rw [map_natCast]
  exact h
lemma intRat (a : Int) (b : ℝ≥0) (h : int.OK a b) : rat.OK (a:ℚ) b := by
  change ((a:ℚ):ℝ) = _
  rw [Rat.cast_intCast]; exact h
lemma intReal (a : Int) (b : ℝ≥0) (h : int.OK a b) : real.OK (a:ℝ) b := h
lemma ratReal (a : ℚ) (b : ℝ≥0) (h : rat.OK a b) : real.OK (a:ℝ) b := h
lemma nneReal (a : ℝ≥0) (b : ℝ≥0) (h : nne.OK a b) : real.OK (a:ℝ) b := h

lemma le (hx : d.OK x p) (hy : d.OK y q) (h : x ≤ y) : p ≤ q := by
  change (p:ℝ) ≤ (q:ℝ)
  unfold OK at hx hy
  rw [←hx, ←hy]
  exact d.mono.monotone h
lemma lt (hx : d.OK x p) (hy : d.OK y q) (h : x < y) : p < q := by
  change (p:ℝ) < (q:ℝ)
  unfold OK at hx hy
  rw [←hx, ←hy]
  exact d.mono h
lemma eq1 (_x : x=y) : x≤y := _x.le
lemma eq2 (_x : x=y) : y≤x := _x.ge
lemma weak (_x : x<y) : x≤y := _x.le
lemma not_lt (_x : ¬ x<y) : y≤x := _root_.not_lt.mp _x
lemma not_le (_x : ¬ x≤y) : y<x := _root_.not_le.mp _x

lemma nat_step (a : Nat) (b : ℝ≥0) (h : nat.OK a b) (hb : P b) : 1≤b := by
  change (a:ℝ) = b at h
  change (0:ℝ)<b at hb
  rw [←h] at hb
  change (1:ℝ) ≤ b
  rw [←h]
  exact_mod_cast (show 1≤a from Nat.succ_le_iff.mpr (by exact_mod_cast hb))
end Dom

lemma two_strict : (1:ℝ≥0)<2 := by norm_num

variable (x y : ℝ≥0)
lemma addL : x ≤ x+y := le_self_add
lemma addR : y ≤ x+y := le_add_self
lemma addUp : x+y ≤ 2*x ∨ x+y ≤ 2*y := by
  rw [two_mul,two_mul]
  rcases le_total y x with h|h
  · left; gcongr
  · right; gcongr

lemma maxL : x ≤ max x y := le_max_left _ _
lemma maxR : y ≤ max x y := le_max_right _ _
lemma maxUp : max x y ≤ x ∨ max x y ≤ y := by
  rcases le_total x y with h|h
  · right; exact max_le h le_rfl
  · left; exact max_le le_rfl h
lemma minL : min x y ≤ x := min_le_left _ _
lemma minR : min x y ≤ y := min_le_right _ _
lemma minDn : x ≤ min x y ∨ y ≤ min x y := by
  rcases le_total x y with h|h
  · left; exact le_min le_rfl h
  · right; exact le_min h le_rfl

lemma numlower (n k : Nat) (h : decide (2^k<n)=true) :
    2^k < Dom.monNat n := by unfold Dom.monNat; exact_mod_cast of_decide_eq_true h
lemma numupper (n k : Nat) (h : decide (n<2^k)=true) :
    Dom.monNat n < 2^k := by unfold Dom.monNat; exact_mod_cast of_decide_eq_true h
lemma numeq1 (n k : Nat) (h : decide (2^k≤n)=true) :
    2^k ≤ Dom.monNat n := by unfold Dom.monNat; exact_mod_cast of_decide_eq_true h
lemma numeq2 (n k : Nat) (h : decide (n≤2^k)=true) :
    Dom.monNat n ≤ 2^k := by unfold Dom.monNat; exact_mod_cast of_decide_eq_true h

lemma ref : x≤x := le_rfl
lemma pow_zero_l : x^0≤1 := by simp
lemma pow_zero_r : 1≤x^0 := by simp

def monDiv : ℝ≥0 := x/y

lemma div_le : x/y*y ≤ x := by
  rcases eq_or_ne y 0 with rfl|h
  · simp
  · rw [div_mul_cancel₀ _ h]
lemma div_ge (h : P y) : x ≤ x/y*y := (div_mul_cancel₀ _ (ne_of_gt h)).ge
lemma div_pos (h : P (x/y)) : (0:ℝ≥0)<y := by
  by_contra! bad
  obtain rfl : y=0 := bad.antisymm (by positivity)
  simp [P] at h

namespace Dom
lemma ratDiv (a b : ℚ) (p q : ℝ≥0) (ha : rat.OK a p) (hb : rat.OK b q) :
    rat.OK (a / b : ℚ) (p/q) := by
  change (a:ℝ) = _ at ha
  change (b:ℝ) = _ at hb
  change ((a/b:ℚ):ℝ) = _
  rw [Rat.cast_div,ha,hb,NNReal.coe_div]
lemma realDiv (a b : ℝ) (p q : ℝ≥0) (ha : real.OK a p) (hb : real.OK b q) :
    real.OK (a / b : ℝ) (p/q) := by
  change a = p at ha; change b = q at hb
  change a/b = _
  rw [ha,hb,NNReal.coe_div]
lemma nneDiv (a b p q : ℝ≥0) (ha : nne.OK a p) (hb : nne.OK b q) :
    nne.OK (a / b : ℝ≥0) (p/q) := by
  change (a:ℝ) = p at ha; change (b:ℝ) = q at hb
  obtain rfl := Subtype.ext ha; obtain rfl := Subtype.ext hb; rfl
lemma natDivLe (a b : Nat) : a/b*b≤a := Nat.div_mul_le_self _ _

lemma natDivPos (a b : Nat) (p q z : ℝ≥0)
    (_ha : nat.OK a p) (hb : nat.OK b q) (hz : nat.OK (a/b:Nat) z)
    (h : P z) : (0:ℝ≥0)<q := by
  change (b:ℝ)=_ at hb; change ((a/b:Nat):ℝ) = _ at hz
  have bne : b ≠ 0 := by
    intro h0
    change (0:ℝ)<z at h
    simp [← hz,h0] at h
  change (0:ℝ)<q
  rw [←hb]
  positivity

lemma natDiv1 (a b : Nat) (p q z : ℝ≥0)
    (ha : nat.OK a p) (hb : nat.OK b q) (hz : nat.OK (a/b:Nat) z) :
    z*q≤p := by
  change (a:ℝ)=_ at ha; change (b:ℝ)=_ at hb; change ((a/b:Nat):ℝ) = _ at hz
  change ((z*q:ℝ≥0):ℝ) ≤ p
  rw [NNReal.coe_mul,←ha,←hb,←hz]
  exact_mod_cast Nat.div_mul_le_self _ _

lemma natDiv2 (a b : Nat) (p q z : ℝ≥0)
    (ha : nat.OK a p) (hb : nat.OK b q) (hz : nat.OK (a/b:Nat) z)
    (h : P q) : p < (z+1)*q := by
  change (a:ℝ)=_ at ha; change (b:ℝ)=_ at hb; change ((a/b:Nat):ℝ) = _ at hz
  change (0:ℝ)<q at h; rw [←hb] at h
  change (p:ℝ) < (( (z+1)*q:ℝ≥0):ℝ)
  rw [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one,←ha,←hb,←hz]
  exact_mod_cast (Nat.div_lt_iff_lt_mul (by exact_mod_cast h)).mp (Nat.lt_succ_self _)

end Dom

-- Keep FVars out of numeric conversions in kernel: use raw key parameters.
lemma atomRaw (size base : Nat) (root : Nat → ℝ≥0) (i : Nat)
    (hi : decide (i<size)=true) (v : ℝ≥0) (h : root i = v) :
    Mon ⟨base,size,root⟩ v (base^i) 1 := by
  subst v; exact Mon.atom _ i hi

lemma jz (x : ℝ≥0) (l r : Nat → ℝ≥0) : joinVars x l r 0 = x := rfl
lemma jl (x : ℝ≥0) (l r : Nat → ℝ≥0) (i : Nat) (v : ℝ≥0) (h : l i = v) :
    joinVars x l r (2*i+1)=v := by
  have a : 2*i+1 ≠ 0 := by omega
  have b : (2*i+1)%2 = 1 := by omega
  have c : (2*i+1-1)/2 = i := by omega
  simp only [joinVars,c,b]
  simpa using h
lemma jr (x : ℝ≥0) (l r : Nat → ℝ≥0) (i : Nat) (v : ℝ≥0) (h : r i = v) :
    joinVars x l r (2*i+2)=v := by
  have b : (2*i+2)%2 = 0 := by omega
  have c : (2*i+2-1)/2 = i := by omega
  simp only [joinVars,c,b]
  simpa using h

lemma boomRaw (c : Ctx) (k d f base : Nat) (hb : c.base=base)
    (hd : decide (d<base)=true) (hf : decide (f<base)=true) :
    Cert c true k d k f → False := by
  subst base; exact Cert.boom _ _ _ _ hd hf

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop
