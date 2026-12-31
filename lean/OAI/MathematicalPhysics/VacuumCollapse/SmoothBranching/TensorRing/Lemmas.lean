module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-! Support lemmas for `tensor_ring`. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing

set_option autoImplicit false
@[expose] public section
noncomputable section

/-- Ambient algebra. -/
structure Scalars where
  K : Type
  [ring : CommRing K]
  F : Type
  [fld : Field F]
  [charZero : CharZero F]
  [alg : Algebra F K]

attribute [local instance] Scalars.fld Scalars.charZero Scalars.ring Scalars.alg

/-- Bundled index type. -/
structure Dom where
  I : Type
  [fin : Fintype I]

attribute [local instance] Dom.fin
def Dom.prod (D E : Dom) : Dom := { I := D.I × E.I }
def Dom.unit : Dom := { I := Unit }

variable (s : Scalars)
local notation "K" => s.K

-- Wrappers for term construction.

def minus (x : K) := -x
def zero : K := 0
def one : K := 1
def add (x y : K) := x + y
def mul (x y : K) := x * y
def alg (x : s.F) := algebraMap s.F K x
def pow (x : K) (n : ℕ) := x ^ n
def sum (D : Dom) (f : D.I → K) := ∑ i, f i
def card (D : Dom) : K := Fintype.card D.I

lemma refl' (x : K) : x = x := rfl
lemma chain (x y z : K) : x = y → y = z → x = z := Eq.trans

/-! AC rebracketing. -/

section
variable (m : Bool)
def op (x y : K) := if m then x * y else x + y
def emp := if m then (1 : K) else 0
local infixl:65 " ⋆ " => op s m

lemma join (x y a b : K) : x = a → y = b → x ⋆ y = a ⋆ b := congrArg₂ _
lemma empL (x : K) : emp s m ⋆ x = x := by cases m <;> simp [op, emp]
lemma empR (x : K) : x ⋆ emp s m = x := by cases m <;> simp [op, emp]

lemma splitRL (x y : K) : x ⋆ y = y ⋆ x := by cases m; exact add_comm ..; exact mul_comm ..
lemma splitLB (x y c d : K) (hy : y = c ⋆ d) :
    x ⋆ y = x ⋆ c ⋆ d := by subst y; cases m <;> simp [op] <;> ac_rfl
lemma splitRB (x y c d : K) (hy : y = c ⋆ d) :
    x ⋆ y = c ⋆ (x ⋆ d) := by subst y; cases m <;> simp [op] <;> ac_rfl
lemma splitBL (x y a b : K) (hx : x = a ⋆ b) :
    x ⋆ y = a ⋆ y ⋆ b := by subst x; cases m <;> simp [op] <;> ac_rfl
lemma splitBR (x y a b : K) (hx : x = a ⋆ b) :
    x ⋆ y = a ⋆ (b ⋆ y) := by subst x; cases m <;> simp [op] <;> ac_rfl
lemma splitBB (x y a b c d : K) (hx : x = a ⋆ b) (hy : y = c ⋆ d) :
    x ⋆ y = a ⋆ c ⋆ (b ⋆ d) := by subst x y; cases m <;> simp [op] <;> ac_rfl
end

/-! Monomial expansion. The coefficient is a rational; the factors are a tree
of products under a single sum over a tuple of indices. -/

def mon (D : Dom) (q : ℚ) (f : D.I → K) : K := algebraMap s.F K q * ∑ x, f x

lemma mon_atom (x : K) : x = mon s .unit 1 (fun _ => x) := by
  change x = _ * ∑ _ : Unit, x
  simp

def castMon (q : ℚ) := mon s .unit q (fun _ => 1)

@[local simp] lemma castMon_eq (q : ℚ) : castMon s q = algebraMap s.F K q := by
  change _ * (∑ _ : Unit, (1 : K)) = _
  simp

lemma mono1 : 1 = castMon s 1 := by simp
lemma monoN (n : ℕ) : Nat.cast n = castMon s n := by simp
def raw : ℕ → s.F
 | 0 => 0
 | 1 => 1
 | n + 2 => Nat.cast (n + 2)

lemma raw_eq (n : ℕ) : raw s n = n := by
  match n with
  | 0 => simp [raw]
  | 1 => simp [raw]
  | n + 2 => rfl

lemma algNat (n : ℕ) : alg s (raw s n) = castMon s n := by simp [alg, raw_eq]
lemma algInv (n : ℕ) : alg s (raw s n)⁻¹ = castMon s (n : ℚ)⁻¹ := by simp [alg, raw_eq]
lemma algDiv (n m : ℕ) : alg s (raw s n / raw s m) = castMon s ((n : ℚ) / m) := by simp [alg, raw_eq]
lemma algMul (x : s.F) (y : K) : x • y = alg s x * y := Algebra.smul_def ..

lemma neg_eq (x : K) : -x = castMon s (-1) * x := by simp
lemma sub_eq (x y : K) : x - y = x + -y := sub_eq_add_neg ..

lemma pow0 (x : K) : x ^ 0 = castMon s 1 := by simp
lemma pow1 (x : K) : x ^ 1 = x := pow_one _
lemma powN (x : K) (n : ℕ) : x ^ (n + 1) = x ^ n * x := pow_succ ..

lemma expandL (x y z a b : K) (h : x * z = a) (k : y * z = b) :
    (x + y) * z = a + b := by rw [add_mul, h, k]
lemma expandR (x y z a b : K) (h : x * y = a) (k : x * z = b) :
    x * (y + z) = a + b := by rw [mul_add, h, k]
lemma zeroL (x : K) : 0 * x = 0 := zero_mul _
lemma zeroR (x : K) : x * 0 = 0 := mul_zero _

lemma expandM (D : Dom) (p : ℚ) (f : D.I → K) (E : Dom) (q : ℚ) (g : E.I → K) :
    mon s D p f * mon s E q g =
      mon s (D.prod E) (p * q) (fun x => f x.1 * g x.2) := by
  unfold mon
  rw [mul_mul_mul_comm, Rat.cast_mul, map_mul]
  congr 1
  change _ = ∑ x : D.I × E.I, f x.1 * g x.2
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

lemma sumEq (D : Dom) (f g : D.I → K) (h : ∀ x, f x = g x) :
    ∑ x, f x = ∑ x, g x := by simp_rw [h]
lemma expandZero (D : Dom) : ∑ _ : D.I, (0 : K) = 0 := Finset.sum_const_zero
lemma expandSum (D : Dom) (f g : D.I → K) (a b : K)
    (h : ∑ x, f x = a) (k : ∑ x, g x = b) :
    ∑ x, (f x + g x) = a + b := by rw [Finset.sum_add_distrib, h, k]
lemma expandIndex (D E : Dom) (q : ℚ) (f : D.I → E.I → K) :
    ∑ x, mon s E q (f x) = mon s (D.prod E) q (fun x => f x.1 x.2) := by
  unfold mon
  rw [← Finset.mul_sum]
  congr 1
  exact (Fintype.sum_prod_type (fun x => f x.1 x.2)).symm

-- Variants where a monomial has no bound indices or is just a coefficient.

lemma mon_unit (q : ℚ) (x : K) :
    mon s .unit q (fun _ => x) = algebraMap s.F K q * x := by
  change _ * (∑ _ : Unit, x) = _
  simp

lemma expandIndex0 (D : Dom) (q : ℚ) (f : D.I → K) :
    ∑ x, mon s .unit q (fun _ => f x) = mon s D q f := by
  simp_rw [mon_unit, ← Finset.mul_sum]
  rfl

lemma expandML (p : ℚ) (x : K) (E : Dom) (q : ℚ) (g : E.I → K) :
    mon s .unit p (fun _ => x) * mon s E q g = mon s E (p * q) (fun y => x * g y) := by
  rw [mon_unit]
  simp [mon, ← Finset.mul_sum]; ac_rfl

lemma expandMR (D : Dom) (p : ℚ) (f : D.I → K) (q : ℚ) (y : K) :
    mon s D p f * mon s .unit q (fun _ => y) = mon s D (p * q) (fun x => f x * y) := by
  rw [mon_unit]
  simp [mon, ← Finset.sum_mul]; ac_rfl

lemma coeffL (p : ℚ) (E : Dom) (q : ℚ) (g : E.I → K) :
    castMon s p * mon s E q g = mon s E (p * q) g := by
  rw [castMon, expandML]
  simp

lemma coeffR (D : Dom) (p : ℚ) (f : D.I → K) (q : ℚ) :
    mon s D p f * castMon s q = mon s D (p * q) f := by
  rw [castMon, expandMR]
  simp

lemma combine (D : Dom) (p q : ℚ) (f : D.I → K) :
    mon s D p f + mon s D q f = mon s D (p + q) f := by simp [mon, add_mul]
lemma cancel (D : Dom) (f : D.I → K) : mon s D 0 f = 0 := by simp [mon]
lemma done (x y : K) : x + -y = 0 → x = y := by
  simpa [← sub_eq_add_neg] using (sub_eq_zero (a := x) (b := y)).mp

/-! Signed permutations. -/

def signed (b : Bool) (x : K) := if b then -x else x
def signQ (b : Bool) (q : ℚ) := if b then -q else q

lemma signJoin (x y a b : K) (i j : Bool) (h : x = signed s i a) (k : y = signed s j b) :
    x * y = signed s (i ^^ j) (a * b) := by
  rw [h, k]; cases i <;> cases j <;> simp [signed]

lemma signChain (x y z : K) (i j : Bool) (h : x = signed s i y) (k : y = signed s j z) :
    x = signed s (i ^^ j) z := by
  rw [h, k]; cases i <;> cases j <;> simp [signed]

lemma perm (D : Dom) (q : ℚ) (f : D.I → K) (E : Dom) (g : E.I → K)
    (e : E.I ≃ D.I) (b : Bool) (h : ∀ x, f (e x) = signed s b (g x)) :
    mon s D q f = mon s E (signQ b q) g := by
  unfold mon
  rw [← e.sum_comp f]
  cases b <;> simp [h, signed, signQ]

def equiv (E D : Dom) (e : E.I → D.I) (d : D.I → E.I)
    (h : Function.LeftInverse d e) (k : Function.LeftInverse e d) : E.I ≃ D.I :=
  ⟨e, d, h, k⟩

lemma reflD (D : Dom) (x : D.I) : x = x := rfl

lemma bothSigns (x : K) (D : Dom) (q : ℚ) (f : D.I → K)
    (h : x = mon s D q f) (k : x = mon s D (-q) f) : x = 0 := by
  have h' : (2 : s.F) • x = 0 := by
    rw [two_smul, congrArg₂ (· + ·) h k, combine, add_neg_cancel, cancel]
  have : (2 : s.F) ≠ 0 := by simp
  simpa [this] using congrArg ((2 : s.F)⁻¹ • ·) h'

/-! Contraction rewrites, delta elimination, unused-index summation. -/

lemma reduceIndex (D E : Dom) (q : ℚ) (f : D.I → E.I → K) (g : D.I → K)
    (h : ∀ x, ∑ y, f x y = g x) :
    mon s (D.prod E) q (fun z => f z.1 z.2) = mon s D q g := by
  unfold mon
  congr 1
  change (∑ z : D.I × E.I, f z.1 z.2) = _
  rw [Fintype.sum_prod_type]
  simp_rw [h]

lemma pullOut (D : Dom) (x : K) (f : D.I → K) (y : K) (h : ∑ i, f i = y) :
    ∑ i, (x * f i) = x * y := by rw [← Finset.mul_sum, h]

lemma toPair (D E : Dom) (f : D.I → E.I → K) :
    ∑ z : (D.prod E).I, f z.1 z.2 = ∑ i, ∑ j, f i j :=
  Fintype.sum_prod_type (fun z => f z.1 z.2)

lemma plug (D : Dom) (q : ℚ) (f g : D.I → K) :
    mon s D q (fun i => f i * g i) =
      ∑ i, mon s .unit q (fun _ => f i) * g i := by
  simp_rw [mon_unit, mul_assoc, ← Finset.mul_sum]
  rfl

lemma unit_sum (x : K) : ∑ _ : Unit, x = x := by simp

lemma flip (I : Type) [DecidableEq I] (i j : I) :
    (if i = j then (1 : K) else 0) = if j = i then 1 else 0 := by simp [eq_comm]

lemma deltaSub (D : Dom) [DecidableEq D.I] (f : D.I → K) (i : D.I) :
    ∑ j, (f j * if j = i then 1 else 0) = f i := by simp

lemma diag (D : Dom) (q : ℚ) (f : D.I → K) (I : Type) [DecidableEq I] (i : D.I → I) :
    mon s D q (fun x => f x * if i x = i x then 1 else 0) = mon s D q f := by simp

lemma constant (D : Dom) (x : K) : ∑ _ : D.I, x = x * card s D := by
  simp [card, mul_comm]

def ncast (n : ℕ) : K := n

lemma cardFin (n : ℕ) [i : Fintype (Fin n)] : Fintype.card (Fin n) = n := by
  rw [Subsingleton.elim i (Fin.fintype n)]
  exact Fintype.card_fin _

lemma unused (D E : Dom) (n : ℕ) (hc : Fintype.card E.I = n) (q : ℚ) (f : D.I → K) :
    mon s (D.prod E) q (fun z => f z.1) = mon s D q (fun x => f x * ncast s n) := by
  subst n
  exact reduceIndex s D E q (fun x _ => f x) _ (fun x => constant s E (f x))

lemma unusedFin (D E : Dom) (n : ℕ) (hc : Fintype.card E.I = n) (q : ℚ) (f : D.I → K) :
    mon s (D.prod E) q (fun z => f z.1) = mon s D (q * n) f := by
  rw [reduceIndex s D E q (fun x _ => f x) _ (fun x => constant s E (f x))]
  simp [mon, card, hc, ← Finset.sum_mul]
  ac_rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing
