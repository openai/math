module

public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Nat.Cast.Basic

/-!
# Super-ring toolkit

* `Super`: the algebraic laws we'll use; `Parity` tracks even/odd elements.
* `Adj`: adjoin one exterior generator to a supercommutative ring.
* `RealForm`: conjugation; extend under adjunction, including the case
  of a pair of generators swapped by conjugation.
* `super_ring`: Horner tactic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Syz

set_option autoImplicit false
@[expose] public section
noncomputable section

/-! ## Supercommutative rings -/

section

/-- The deliberately small super-ring API used to verify polynomial
identities in exterior forms. `σ` is the grading automorphism. -/
class Super (S : Type) extends Ring S where
  σ : S → S
  σ_add (x y : S) : σ (x + y) = σ x + σ y
  σ_mul (x y : S) : σ (x * y) = σ x * σ y
  σ_one : σ (1 : S) = 1
  σσ (x : S) : σ (σ x) = x
  even_comm (x y : S) : σ x = x → y * x = x * y
  odd_comm (x y : S) : σ x = -x → y * x = x * σ y
  odd_sq (x : S) : σ x = -x → x * x = 0
export Super (σ σσ σ_add σ_mul σ_one)
attribute [simp] σσ

class Parity {S : Type} [Super S] (x : S) (b : outParam Bool) : Prop where
  eqn : σ x = if b then -x else x

variable {S : Type} [Super S]

theorem σ_zero : σ (0 : S) = 0 := by
  have h := σ_add (0 : S) 0
  rwa [add_zero, left_eq_add] at h

def grade (S) [Super S] : S →+* S where
  toFun := σ
  map_one' := σ_one
  map_zero' := σ_zero
  map_add' := σ_add
  map_mul' := σ_mul

theorem σ_neg (x : S) : σ (-x) = -σ x := map_neg (grade S) _
theorem σ_sub (x y : S) : σ (x - y) = σ x - σ y := map_sub (grade S) _ _

attribute [simp] σ_zero σ_one σ_add σ_mul σ_neg σ_sub

namespace Parity

variable (x y : S) {b c : Bool}

theorem even [h : Parity x false] : σ x = x := h.eqn
theorem odd [h : Parity x true] : σ x = -x := h.eqn

instance [h : Parity x b] [h' : Parity y b] : Parity (x + y) b := by
  constructor
  rw [σ_add, h.eqn, h'.eqn]
  cases b
  · rfl
  · exact (neg_add _ _).symm

instance [h : Parity x b] : Parity (-x) b := by
  constructor
  rw [σ_neg, h.eqn]
  cases b <;> rfl

instance [Parity x b] [Parity y b] : Parity (x - y) b := by
  rw [sub_eq_add_neg]
  infer_instance

instance [h : Parity x b] [h' : Parity y c] : Parity (x * y) (xor b c) := by
  constructor
  rw [σ_mul, h.eqn, h'.eqn]
  cases b <;> cases c <;> simp

instance : Parity (0 : S) false := ⟨σ_zero⟩
instance : Parity (1 : S) false := ⟨σ_one⟩
instance (n : ℕ) : Parity (n : S) false := ⟨map_natCast (grade S) n⟩
instance (n : ℤ) : Parity (n : S) false := ⟨map_intCast (grade S) n⟩
instance (n : ℕ) [n.AtLeastTwo] : Parity (ofNat(n) : S) false :=
  show Parity (n : S) false from inferInstance

instance [h : Parity x b] : Parity (σ x) b := by
  constructor
  rw [h.eqn]
  cases b
  · exact h.eqn
  · exact (σ_neg _).trans (congrArg Neg.neg h.eqn)

end Parity

end

/-! ## Adjoining an odd variable -/

/-- Adjoin one odd generator ε, writing elements as `v + ε*d`.
Thus the product resembles a graded Leibniz rule for `d`. -/
@[ext] structure Adj (S : Type) where
  v : S
  d : S

namespace Adj
variable {S : Type} [Super S]

instance : Zero (Adj S) := ⟨⟨0, 0⟩⟩
instance : One (Adj S) := ⟨⟨1, 0⟩⟩
instance : Add (Adj S) := ⟨fun x y => ⟨x.v + y.v, x.d + y.d⟩⟩
instance : Neg (Adj S) := ⟨fun x => ⟨-x.v, -x.d⟩⟩
instance : Sub (Adj S) := ⟨fun x y => ⟨x.v - y.v, x.d - y.d⟩⟩
instance : Mul (Adj S) := ⟨fun x y => ⟨x.v * y.v, x.d * y.v + σ x.v * y.d⟩⟩
instance : NatCast (Adj S) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (Adj S) := ⟨fun n => ⟨n, 0⟩⟩

@[simp] theorem v_zero : (0 : Adj S).v = 0 := rfl
@[simp] theorem d_zero : (0 : Adj S).d = 0 := rfl
@[simp] theorem v_one : (1 : Adj S).v = 1 := rfl
@[simp] theorem d_one : (1 : Adj S).d = 0 := rfl
@[simp] theorem v_add (x y : Adj S) : (x + y).v = x.v + y.v := rfl
@[simp] theorem d_add (x y : Adj S) : (x + y).d = x.d + y.d := rfl
@[simp] theorem v_neg (x : Adj S) : (-x).v = -x.v := rfl
@[simp] theorem d_neg (x : Adj S) : (-x).d = -x.d := rfl
@[simp] theorem v_sub (x y : Adj S) : (x - y).v = x.v - y.v := rfl
@[simp] theorem d_sub (x y : Adj S) : (x - y).d = x.d - y.d := rfl
@[simp] theorem v_mul (x y : Adj S) : (x * y).v = x.v * y.v := rfl
@[simp] theorem d_mul (x y : Adj S) : (x * y).d = x.d * y.v + σ x.v * y.d := rfl
@[simp] theorem v_natCast (n : ℕ) : (n : Adj S).v = n := rfl
@[simp] theorem d_natCast (n : ℕ) : (n : Adj S).d = 0 := rfl
@[simp] theorem v_intCast (n : ℤ) : (n : Adj S).v = n := rfl
@[simp] theorem d_intCast (n : ℤ) : (n : Adj S).d = 0 := rfl

instance : Ring (Adj S) where
  nsmul := nsmulRec
  zsmul := zsmulRec nsmulRec
  add_assoc x y z := Adj.ext (add_assoc ..) (add_assoc ..)
  zero_add x := Adj.ext (zero_add _) (zero_add _)
  add_zero x := Adj.ext (add_zero _) (add_zero _)
  add_comm x y := Adj.ext (add_comm ..) (add_comm ..)
  sub_eq_add_neg x y := Adj.ext (sub_eq_add_neg ..) (sub_eq_add_neg ..)
  neg_add_cancel x := Adj.ext (neg_add_cancel _) (neg_add_cancel _)
  natCast_zero := Adj.ext Nat.cast_zero rfl
  natCast_succ n := Adj.ext (Nat.cast_succ _) (zero_add _).symm
  intCast_ofNat n := Adj.ext (Int.cast_natCast _) rfl
  intCast_negSucc n := Adj.ext (Int.cast_negSucc _) (neg_zero.symm)
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp [mul_assoc, add_mul, mul_add, add_assoc]
  left_distrib x y z := by
    ext
    · exact mul_add ..
    · simp only [d_mul, d_add, v_add, mul_add]
      rw [add_add_add_comm]
  right_distrib x y z := by
    ext
    · exact add_mul ..
    · simp only [d_mul, d_add, v_add, add_mul, σ_add]
      rw [add_add_add_comm]

def invol (x : Adj S) : Adj S := ⟨σ x.v, -σ x.d⟩

private theorem even {x : Adj S} (h : invol x = x) :
    σ x.v = x.v ∧ σ x.d = -x.d :=
  ⟨congrArg v h, neg_eq_iff_eq_neg.mp (congrArg d h)⟩
private theorem odd {x : Adj S} (h : invol x = -x) :
    σ x.v = -x.v ∧ σ x.d = x.d :=
  ⟨congrArg v h, neg_injective (congrArg d h)⟩

instance : Super (Adj S) where
  σ := invol
  σ_one := by ext <;> simp [invol]
  σ_add x y := by ext <;> simp [invol, add_comm]
  σ_mul x y := by
    ext
    · exact σ_mul ..
    · simp [invol, add_comm]
  σσ x := by ext <;> simp [invol]
  even_comm x y h := by
    obtain ⟨hv, hd⟩ := even h
    ext
    · exact Super.even_comm _ _ hv
    · rw [d_mul, d_mul, hv, Super.even_comm _ _ hv, Super.odd_comm _ _ hd, σσ, add_comm]
  odd_comm x y h := by
    obtain ⟨hv, hd⟩ := odd h
    ext
    · exact Super.odd_comm _ _ hv
    · simp only [d_mul, invol]
      rw [hv, Super.odd_comm _ _ hv, Super.even_comm _ _ hd, neg_mul_neg, add_comm]
  odd_sq x h := by
    obtain ⟨hv, hd⟩ := odd h
    ext
    · exact Super.odd_sq _ hv
    · rw [d_zero, d_mul, Super.even_comm _ _ hd, hv, mul_neg, add_neg_cancel]

@[simp] theorem v_σ (x : Adj S) : (σ x).v = σ x.v := rfl
@[simp] theorem d_σ (x : Adj S) : (σ x).d = -σ x.d := rfl

@[simp] theorem v_ofNat (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Adj S).v = ofNat(n) := rfl
@[simp] theorem d_ofNat (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Adj S).d = 0 := rfl

instance (x : Adj S) {b : Bool} [h : Parity x b] : Parity x.v b := by
  constructor
  cases b
  · exact (even h.eqn).1
  · exact (odd h.eqn).1

instance (x : Adj S) {b : Bool} [h : Parity x b] : Parity x.d (!b) := by
  constructor
  cases b
  · exact (even h.eqn).2
  · exact (odd h.eqn).2

theorem parity {x : Adj S} {b : Bool} (hv : Parity x.v b) (hd : Parity x.d (!b)) :
    Parity x b := by
  constructor
  cases b
  · exact Adj.ext hv.eqn (neg_eq_iff_eq_neg.mpr hd.eqn)
  · exact Adj.ext hv.eqn (congrArg Neg.neg hd.eqn)

def eps : Adj S := ⟨0, 1⟩
instance : Parity (eps : Adj S) true := by
  constructor
  show σ eps = -(eps : Adj S)
  ext <;> simp [eps]

def inc (S) [Super S] : S →+* Adj S where
  toFun x := ⟨x, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := Adj.ext rfl (zero_add _).symm
  map_mul' _ _ := by ext <;> simp

@[simp] theorem v_inc (x : S) : (inc S x).v = x := rfl
@[simp] theorem d_inc (x : S) : (inc S x).d = 0 := rfl

theorem inc_σ (x : S) : inc S (σ x) = σ (inc S x) := by ext <;> simp

instance (x : S) (b) [h : Parity x b] : Parity (inc S x) b := by
  constructor
  rw [← inc_σ, h.eqn]
  cases b
  · rfl
  · exact map_neg _ _

/-- Transpose two adjacent exterior generators. -/
def swap (S) [Super S] : Adj (Adj S) →+* Adj (Adj S) where
  toFun x := ⟨⟨x.v.v, x.d.v⟩, ⟨x.v.d, -x.d.d⟩⟩
  map_zero' := Adj.ext rfl (Adj.ext rfl (neg_zero))
  map_one' := Adj.ext rfl (Adj.ext rfl (neg_zero))
  map_add' _ _ := Adj.ext rfl (Adj.ext rfl (neg_add ..))
  map_mul' x y := by
    ext
    · rfl
    · rfl
    · rfl
    · simp only [d_mul, d_add, v_σ, d_σ, σσ, neg_mul, mul_neg, neg_add, neg_neg]
      exact add_add_add_comm ..

end Adj

structure RealForm (S : Type) [Super S] where
  bar : S →+* S
  bar_bar (x) : bar (bar x) = x
  bar_σ (x) : bar (σ x) = σ (bar x)

namespace RealForm

attribute [simp] bar_bar
variable {S} [Super S] (r : RealForm S)

instance (x : S) (b) [h : Parity x b] : Parity (r.bar x) b := by
  constructor
  rw [← bar_σ, h.eqn]
  cases b
  · rfl
  · exact map_neg _ _

def adj : RealForm (Adj S) where
  bar := {
    toFun x := ⟨r.bar x.v, r.bar x.d⟩
    map_zero' := Adj.ext (map_zero _) (map_zero _)
    map_one' := Adj.ext (map_one _) (map_zero _)
    map_add' _ _ := Adj.ext (map_add ..) (map_add ..)
    map_mul' _ _ := by ext <;> simp [bar_σ]
  }
  bar_bar _ := Adj.ext (r.bar_bar _) (r.bar_bar _)
  bar_σ _ := Adj.ext (r.bar_σ _) ((map_neg ..).trans (congrArg Neg.neg (r.bar_σ _)))

@[simp] theorem v_adj (x : Adj S) : (r.adj.bar x).v = r.bar x.v := rfl
@[simp] theorem d_adj (x : Adj S) : (r.adj.bar x).d = r.bar x.d := rfl

@[simp] theorem adj_inc (x : S) : r.adj.bar (Adj.inc S x) = Adj.inc S (r.bar x) :=
  Adj.ext rfl (map_zero _)
@[simp] theorem adj_eps : r.adj.bar Adj.eps = Adj.eps := Adj.ext (map_zero _) (map_one _)

open Adj

/-- Extend by two exterior generators interchanged by conjugation. -/
def pair : RealForm (Adj (Adj S)) where
  bar := (swap S).comp r.adj.adj.bar
  bar_bar x := by
    refine Adj.ext (Adj.ext (r.bar_bar _) (r.bar_bar _)) (Adj.ext (r.bar_bar _) ?_)
    change -(r.bar (-r.bar x.d.d)) = _
    simp
  bar_σ x := by
    rw [RingHom.comp_apply, bar_σ, RingHom.comp_apply]
    exact Adj.ext rfl (Adj.ext rfl (by
      change - - -σ (r.bar x.d.d) = - -σ (-r.bar x.d.d)
      simp))

@[simp] theorem pair_inc (x : S) :
    r.pair.bar (inc _ (inc _ x)) = inc _ (inc _ (r.bar x)) := by
  change swap _ (r.adj.adj.bar _) = _
  rw [adj_inc, adj_inc]
  exact Adj.ext rfl (Adj.ext rfl neg_zero)

@[simp] theorem pair_eps : r.pair.bar eps = inc _ eps := by
  change swap _ (r.adj.adj.bar _) = _
  rw [adj_eps]
  exact Adj.ext rfl (Adj.ext rfl neg_zero)

@[simp] theorem pair_eps' : r.pair.bar (inc _ eps) = eps := by
  rw [← pair_eps r, bar_bar]

end RealForm

/-! ## Supercommutative ring normalization

A Horner tactic.
In addition to the usual integer polynomial operations we normalize
the grade involution; this appears also internally when pulling out
a common odd factor. -/

namespace Normalize

variable {S : Type} [Super S]

def H (x p q : S) := x * p + q
def C (n : ℤ) : S := (n : S)

omit [Super S] in
theorem finish (x y z : S) (a : x = z) (b : y = z) : x = y := a.trans b.symm

theorem plus (x y p q r : S) (a : x = p) (b : y = q) (e : p + q = r) : x + y = r := by
  rw [a, b, e]
theorem neg (x p r : S) (a : x = p) (e : -p = r) : -x = r := by rw [a, e]
theorem sub (x y p q u r : S) (a : x = p) (b : y = q) (c : -q = u) (e : p + u = r) :
    x - y = r := by rw [sub_eq_add_neg, a, b, c, e]
theorem times (x y p q r : S) (a : x = p) (b : y = q) (e : p * q = r) : x * y = r := by
  rw [a, b, e]
theorem sign (x p r : S) (a : x = p) (e : σ p = r) : σ x = r := by rw [a, e]

theorem zero : (0 : S) = C 0 := Int.cast_zero.symm
theorem one : (1 : S) = C 1 := Int.cast_one.symm
theorem nat (n : ℕ) : (n : S) = C n := (Int.cast_natCast n).symm
theorem int (n : ℤ) : (n : S) = C n := rfl

theorem atom (x : S) : x = H x (C 1) (C 0) := by rw [H, ← zero, ← one, mul_one, add_zero]

theorem drop (a x q : S) (h : a = H x (C 0) q) : a = q := by
  rw [h, H, ← zero, mul_zero, zero_add]

theorem za (x : S) : C 0 + x = x := by rw [← zero, zero_add]
theorem az (x : S) : x + C 0 = x := by rw [← zero, add_zero]
theorem zm (x : S) : C 0 * x = C 0 := by rw [← zero, zero_mul]
theorem mz (x : S) : x * C 0 = C 0 := by rw [← zero, mul_zero]
theorem om (x : S) : C 1 * x = x := by rw [← one, one_mul]
theorem mo (x : S) : x * C 1 = x := by rw [← one, mul_one]

theorem ca (m n : ℤ) : C m + C n = (C (m + n) : S) := (Int.cast_add m n).symm
theorem cn (m : ℤ) : -C m = (C (-m) : S) := (Int.cast_neg m).symm
theorem cm (m n : ℤ) : C m * C n = (C (m * n) : S) := (Int.cast_mul m n).symm
theorem cs (m : ℤ) : σ (C m) = (C m : S) := map_intCast (grade S) m

theorem hn (x p q u v : S) (e : -p = u) (f : -q = v) : -H x p q = H x u v := by
  rw [← e, ← f, H, H, neg_add, mul_neg]

theorem se (x : S) [Parity x false] (p q u v : S) (e : σ p = u) (f : σ q = v) :
    σ (H x p q) = H x u v := by rw [H, H, σ_add, σ_mul, Parity.even x, e, f]
theorem so (x : S) [Parity x true] (p q u v w : S) (e : σ p = u) (f : σ q = v) (g : -u = w) :
    σ (H x p q) = H x w v := by
  rw [H, H, σ_add, σ_mul, Parity.odd x, e, f, neg_mul, ← mul_neg, g]

theorem al (x p q b v : S) (h : q + b = v) : H x p q + b = H x p v := by
  rw [H, H, add_assoc, h]
theorem ar (a x r s v : S) (h : a + s = v) : a + H x r s = H x r v := by
  rw [H, H, add_left_comm, h]
theorem ah (x p q r s u v : S) (e : p + r = u) (f : q + s = v) :
    H x p q + H x r s = H x u v := by
  rw [H, H, H, add_add_add_comm, ← mul_add, e, f]

theorem ml (x p q b u v : S) (e : p * b = u) (f : q * b = v) :
    H x p q * b = H x u v := by
  rw [H, H, add_mul, mul_assoc, e, f]
theorem mre (a x : S) [Parity x false] (r s u v : S) (e : a * r = u) (f : a * s = v) :
    a * H x r s = H x u v := by
  rw [H, H, mul_add, ← mul_assoc, Super.even_comm x a (Parity.even x), mul_assoc, e, f]
theorem mro (a x : S) [Parity x true] (r s u v z : S) (e : σ a = z)
    (f : z * r = u) (g : a * s = v) :
    a * H x r s = H x u v := by
  rw [H, H, mul_add, ← mul_assoc, Super.odd_comm x a (Parity.odd x), mul_assoc, e, f, g]

theorem mhe (x : S) [Parity x false] (p q r s i j u v : S)
    (e : p * H x r s = i) (f : q * r = j) (g : i + j = u) (h : q * s = v) :
    H x p q * H x r s = H x u v := by
  rw [ml _ _ _ _ _ _ e (mre _ x _ _ _ _ f h), H, H, H, ← add_assoc, ← mul_add, g]

theorem mho (x : S) [Parity x true] (p q r s i j u v z : S) (k : σ q = z)
    (e : p * s = i) (f : z * r = j) (g : i + j = u) (h : q * s = v) :
    H x p q * H x r s = H x u v := by
  rw [H, add_mul, mro q x _ _ _ _ _ k f h, H, H, H, mul_add]
  have t : x * p * (x * r) = 0 := by
    rw [← mul_assoc, mul_assoc x p, Super.odd_comm x p (Parity.odd x),
      ← mul_assoc, Super.odd_sq x (Parity.odd x), zero_mul, zero_mul]
  rw [t, zero_add, mul_assoc, e, ← add_assoc, ← mul_add, g]

def addOp (a b : S) := a + b
def mulOp (a b : S) := a * b

open Lean Meta
meta section

structure Env where
  S : Expr
  inst : Expr

def Env.app (ρ : Env) (n : Name) (xs : Array Expr := #[]) : Expr :=
  mkAppN (mkApp2 (mkConst n) ρ.S ρ.inst) xs

structure Atom where
  rank : Nat
  x : Expr
  odd : Bool
  proof : Expr
  deriving Inhabited

/-- Normal form. Either an integer coefficient `C n` or a Horner
node `H x p q` (meaning `x * p + q`). Atom order is by rank: the
highest-ranked variable is pulled out first. If odd it also disappears
from the leading coefficient `p`. `e` is the corresponding term. -/
inductive Poly where
  | c (z : Int) (e : Expr)
  | h (x : Atom) (p q : Poly) (e : Expr)
  deriving Inhabited

def Poly.e : Poly → Expr
  | .c _ e | .h _ _ _ e => e

def Poly.rank : Poly → Nat
  | .c .. => 0
  | .h x .. => x.rank

def Poly.is (p : Poly) (z : Int) : Bool :=
  if let .c z' _ := p then z == z' else false

def intLit : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

def Env.c (ρ : Env) (z : Int) : Poly := .c z (ρ.app ``C #[intLit z])

def Env.h (ρ : Env) (x : Atom) (p q : Poly) : Poly :=
  .h x p q (ρ.app ``H #[x.x, p.e, q.e])

/-- Normal form and proof that the input equals it. -/
abbrev Result := Poly × Expr

def Env.close (ρ : Env) (op : Name) (a b : Poly) (x : Atom) (p q : Poly) (pf : Expr) : Result :=
  if p.is 0 then
    (q, ρ.app ``drop #[ρ.app op #[a.e, b.e], x.x, q.e, pf])
  else (ρ.h x p q, pf)

inductive Key where
  | expr (e : Expr)
  | neg (a : Expr)
  | sign (a : Expr)
  | add (a b : Expr)
  | mul (a b : Expr)
  deriving BEq, Hashable

structure Cache where
  results : Std.HashMap Key Result := ∅
  atoms : Array Atom := #[]

abbrev M := StateRefT Cache MetaM

@[inline] def memo (k : Key) (f : Unit → M Result) : M Result := do
  if let some r := (← get).results[k]? then return r
  checkSystem "super_ring"
  let r ← withIncRecDepth <| f ()
  modify fun s => { s with results := s.results.insert k r }
  return r

namespace Env

def coeff (ρ : Env) (z : Int) : M Poly := do
  if z.natAbs.log2 > 4096 then throwError "coefficient too large"
  return ρ.c z

partial def negP (ρ : Env) (a : Poly) : M Result := memo (.neg a.e) fun _ => do
  match a with
  | .c i _ => return (ρ.c (-i), ρ.app ``cn #[intLit i])
  | .h x p q _ =>
    let (u, e) ← ρ.negP p
    let (v, f) ← ρ.negP q
    return (ρ.h x u v, ρ.app ``hn #[x.x, p.e, q.e, u.e, v.e, e, f])

partial def signP (ρ : Env) (a : Poly) : M Result := memo (.sign a.e) fun _ => do
  match a with
  | .c i _ => return (a, ρ.app ``cs #[intLit i])
  | .h x p q _ =>
    let (u, e) ← ρ.signP p
    let (v, f) ← ρ.signP q
    if x.odd then
      let (w, g) ← ρ.negP u
      return (ρ.h x w v, ρ.app ``so #[x.x, x.proof, p.e, q.e, u.e, v.e, w.e, e, f, g])
    return (ρ.h x u v, ρ.app ``se #[x.x, x.proof, p.e, q.e, u.e, v.e, e, f])

partial def addP (ρ : Env) (a b : Poly) : M Result := do
  if a.is 0 then return (b, ρ.app ``za #[b.e])
  if b.is 0 then return (a, ρ.app ``az #[a.e])
  memo (.add a.e b.e) fun _ => do
    match compare a.rank b.rank, a, b with
    | _, .c i _, .c j _ => return (← ρ.coeff (i + j), ρ.app ``ca #[intLit i, intLit j])
    | .gt, .h x p q _, _ =>
      let (v, e) ← ρ.addP q b
      return (ρ.h x p v, ρ.app ``al #[x.x, p.e, q.e, b.e, v.e, e])
    | .lt, _, .h x r s _ =>
      let (v, e) ← ρ.addP a s
      return (ρ.h x r v, ρ.app ``ar #[a.e, x.x, r.e, s.e, v.e, e])
    | .eq, .h x p q _, .h _ r s _ =>
      let (u, e) ← ρ.addP p r
      let (v, f) ← ρ.addP q s
      return ρ.close ``addOp a b x u v (ρ.app ``ah #[x.x, p.e, q.e, r.e, s.e, u.e, v.e, e, f])
    | _, _, _ => throwError "bad ranks"

/-
To multiply, pull the leading atom x to the left. For instance in
`a * (x*r+s)`, x odd, we obtain leading coefficient `σ a * r` when
a doesn't involve x. In full, in (x*p+q)*(x*r+s), the new leading
coefficient is:
* x even: `p * (x*r+s) + q*r`;
* x odd:  `p*s + σ q*r`.

The recursions are on Horner tree size; sign application doesn't
grow it. We cache results so repeated subpolynomials needn't be
reprocessed.
-/

partial def mulP (ρ : Env) (a b : Poly) : M Result := do
  if a.is 0 then return (a, ρ.app ``zm #[b.e])
  if b.is 0 then return (b, ρ.app ``mz #[a.e])
  if a.is 1 then return (b, ρ.app ``om #[b.e])
  if b.is 1 then return (a, ρ.app ``mo #[a.e])
  memo (.mul a.e b.e) fun _ => do
    match compare a.rank b.rank, a, b with
    | _, .c i _, .c j _ => return (← ρ.coeff (i * j), ρ.app ``cm #[intLit i, intLit j])
    | .gt, .h x p q _, _ =>
      let (u, e) ← ρ.mulP p b
      let (v, f) ← ρ.mulP q b
      return ρ.close ``mulOp a b x u v (ρ.app ``ml #[x.x, p.e, q.e, b.e, u.e, v.e, e, f])
    | .lt, _, .h x r s _ =>
      let (v, g) ← ρ.mulP a s
      if x.odd then
        let (z, e) ← ρ.signP a
        let (u, f) ← ρ.mulP z r
        return ρ.close ``mulOp a b x u v <|
          ρ.app ``mro #[a.e, x.x, x.proof, r.e, s.e, u.e, v.e, z.e, e, f, g]
      let (u, f) ← ρ.mulP a r
      return ρ.close ``mulOp a b x u v (ρ.app ``mre #[a.e, x.x, x.proof, r.e, s.e, u.e, v.e, f, g])
    | .eq, .h x p q _, .h _ r s _ =>
      let (v, h) ← ρ.mulP q s
      if x.odd then
        let (z, k) ← ρ.signP q
        let (i, e) ← ρ.mulP p s
        let (j, f) ← ρ.mulP z r
        let (u, g) ← ρ.addP i j
        return ρ.close ``mulOp a b x u v <|
          ρ.app ``mho #[x.x, x.proof, p.e, q.e, r.e, s.e, i.e, j.e, u.e, v.e, z.e, k, e, f, g, h]
      let (i, e) ← ρ.mulP p b
      let (j, f) ← ρ.mulP q r
      let (u, g) ← ρ.addP i j
      return ρ.close ``mulOp a b x u v <|
        ρ.app ``mhe #[x.x, x.proof, p.e, q.e, r.e, s.e, i.e, j.e, u.e, v.e, e, f, g, h]
    | _, _, _ => throwError "bad ranks"

def atomOf (ρ : Env) (x : Expr) : M Atom := do
  for a in (← get).atoms do
    if ← isDefEq x a.x then return a
  let b ← mkFreshExprMVar (mkConst ``Bool)
  let pf ← synthInstance (ρ.app ``Parity #[x, b])
  let odd ← withTransparency .default do isDefEq b (mkConst ``Bool.true)
  let a := ⟨(← get).atoms.size + 1, x, odd, ← instantiateMVars pf⟩
  modify fun s => { s with atoms := s.atoms.push a }
  return a

def varP (ρ : Env) (x : Expr) : M Result := do
  let a ← ρ.atomOf x
  return (ρ.h a (ρ.c 1) (ρ.c 0), ρ.app ``atom #[a.x])

partial def parse (ρ : Env) (t : Expr) : M Result := memo (.expr t) fun _ => do
  match_expr t.headBeta.cleanupAnnotations with
  | HAdd.hAdd _ _ _ _ x y =>
    let (a, e) ← ρ.parse x
    let (b, f) ← ρ.parse y
    let (c, g) ← ρ.addP a b
    return (c, ρ.app ``plus #[x, y, a.e, b.e, c.e, e, f, g])
  | HSub.hSub _ _ _ _ x y =>
    let (a, e) ← ρ.parse x
    let (b, f) ← ρ.parse y
    let (c, g) ← ρ.negP b
    let (d, h) ← ρ.addP a c
    return (d, ρ.app ``sub #[x, y, a.e, b.e, c.e, d.e, e, f, g, h])
  | HMul.hMul _ _ _ _ x y =>
    let (a, e) ← ρ.parse x
    let (b, f) ← ρ.parse y
    let (c, g) ← ρ.mulP a b
    return (c, ρ.app ``times #[x, y, a.e, b.e, c.e, e, f, g])
  | Neg.neg _ _ x =>
    let (a, e) ← ρ.parse x
    let (b, f) ← ρ.negP a
    return (b, ρ.app ``neg #[x, a.e, b.e, e, f])
  | Super.σ _ _ x =>
    let (a, e) ← ρ.parse x
    let (b, f) ← ρ.signP a
    return (b, ρ.app ``sign #[x, a.e, b.e, e, f])
  | OfNat.ofNat _ n _ =>
    let some k ← getNatValue? n | ρ.varP t
    return (← ρ.coeff k,
      if k == 0 then ρ.app ``zero else if k == 1 then ρ.app ``one else ρ.app ``nat #[n])
  | Nat.cast _ _ n =>
    let some k ← getNatValue? n | ρ.varP t
    return (← ρ.coeff k, ρ.app ``nat #[n])
  | Int.cast _ _ n =>
    let some k ← getIntValue? n | ρ.varP t
    return (← ρ.coeff k, ρ.app ``int #[n])
  | _ => ρ.varP t

def prove (ρ : Env) (x y : Expr) : M Expr := do
  let (a, e) ← ρ.parse x
  let (b, f) ← ρ.parse y
  unless a.e == b.e do
    let (n, _) ← ρ.negP b
    let (d, _) ← ρ.addP a n
    throwError "super_ring failed, difference:\n{d.e}"
  return mkAppN (mkConst ``finish) #[ρ.S, x, y, a.e, e, f]

end Env

open Elab Tactic

/-- Solve polynomial identities in a `Super` ring with homogeneous atoms.
Recognizes syntactic `+`, `-`, `*`, `σ`, numerals and numeral casts
(assuming the usual notation); atoms compared at reducible transparency. -/
scoped elab "super_ring" : tactic => withMainContext do
  let g ← getMainGoal
  let some (S, x, y) := (← g.getType').eq? | throwError "expected equality"
  let ρ : Env := ⟨S, ← synthInstance (mkApp (mkConst ``Super) S)⟩
  let pf ← withReducible <| (ρ.prove x y).run' {}
  g.assign pf
  replaceMainGoal []

end
end Normalize

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Syz
