module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Fast comparisons of Laurent price expressions

Short sparse certificates for arithmetic at a single menu.

Tactic `stamp_price`, optionally `stamp_price h` where `h : 0 < w` for an
atom such as the common weight. Goals comparison `≤ < ≥ > =` of reals.
No hints, no LP. Also convenient after e.g. `Price.mono` for
dominance by such weights.

* Terms built of real literals, menu slots (one menu; same syntax as
  `eprice` for the slot number), addition, subtraction, multiplication,
  exponentiation to small natural literals, division by monomials.
  Can parse casts of ordinary simple arithmetic in ℕ too.
  Abbreviations and `price_def` unfold at head.
* Can also have arbitrary real atoms, used as indeterminates (offsets).
  No positivity known **except** for the weight supplied as above. Don't
  invert unknowns.
* To decide the comparison, the normalized difference should be a
  Laurent polynomial **just in slots**, times a power of the weight if
  supplied. Then its sign follows by leading term. In particular,
  offsets have to cancel.
* Use modest expression sizes, degrees and coefficients. The intended
  use is in arithmetic on prices and in particular valuation estimates
  that reduce to this kind of arithmetic. E.g., comparing two sums of
  prices with ordinary small rational coefficients, involving a common
  slot scale and arbitrary positive weight, plus nominal valuations of
  inputs passed through (the offsets).

See examples at the end. Other automation such as `eprice`, `dprice`,
`ezprice` may be preferable in other situations, e.g. if you also need
to reason about ordering your indeterminates or if you want to work
directly on priced expressions rather than just the scales.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stamp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section

/-!
The object language is spare: a monomial is a product of factors, each
a real (e.g. a menu value or its inverse). Scale it by a rational, and
express a polynomial as a sum of such terms. No deep embedding; we work
directly on the values.
-/

public section
noncomputable section

-- No reductions needed in consumers except on closed Nat expressions.

/-- A rational spelled for speed of certificates (denominator given minus one). -/
def c (p n d : ℕ) : ℝ := (p - (n : ℝ)) / (d+1 : ℕ)

def mul (x y : ℝ) : ℝ := x * y
def inv (x : ℝ) : ℝ := x⁻¹
def one : ℝ := 1
def zero : ℝ := 0

/-- Input equals normal form. -/
def N (x y : ℝ) := x = y

def A (x y z : ℝ) := x + y = z
def M (x y z : ℝ) := x * y = z
def I (x y : ℝ) := x⁻¹ = y

/-- Extend a polynomial. -/
def node (a x t : ℝ) : ℝ := a * x + t

variable {x y z u v w : ℝ}

lemma endLT (h : N (y-x) z) (hz : 0 < z) : x < y := sub_pos.mp (h.symm ▸ hz)
lemma endLE (h : x < y) : x ≤ y := h.le
lemma endEQ (h : N (y-x) zero) : x = y := (sub_eq_zero.mp h).symm

lemma endLE' (h : x = y) : x ≤ y := le_of_eq h

/-! Normalization rules. -/

lemma nAdd (x y u v w : ℝ) (h : N x u) (k : N y v) (l : A u v w) :
    N (x+y) w := h.symm ▸ k.symm ▸ (show N (u+v) w from l)

lemma nSub (x y u v w : ℝ) (h : N x u) (k : N (-y) v) (l : A u v w) :
    N (x-y) w := by
  rw [sub_eq_add_neg]
  exact nAdd _ _ _ _ _ h k l

lemma nNeg (x u v : ℝ) (h : N x u) (k : A u v zero) : N (-x) v :=
  h.symm ▸ (show N (-u) v from neg_eq_of_add_eq_zero_right k)

lemma nMul (x y u v w : ℝ) (h : N x u) (k : N y v) (l : M u v w) :
    N (x*y) w := h.symm ▸ k.symm ▸ (show N (u*v) w from l)

lemma nDiv (x y u v w : ℝ) (h : N x u) (k : N y⁻¹ v) (l : M u v w) :
    N (x/y) w := by
  rw [div_eq_mul_inv]
  exact nMul _ _ _ _ _ h k l

lemma nInv (x u v : ℝ) (h : N x u) (k : I u v) : N x⁻¹ v :=
  h.symm ▸ (show N u⁻¹ v from k)

lemma nPowZero (x : ℝ) : N (x ^ (0:ℕ)) (node (c 1 0 0) one zero) := by
  simp [N,node,c,one,zero]

lemma nPowOne (x u : ℝ) (h : N x u) : N (x ^ (1:ℕ)) u := by rwa [pow_one]

lemma nPowAdd (x : ℝ) (m n : ℕ) (u v w : ℝ)
    (h : N (x^m) u) (k : N (x^n) v) (l : M u v w) : N (x^Nat.add m n) w := by
  change N (x^(m+n)) w
  rw [pow_add]
  exact nMul _ _ _ _ _ h k l

lemma nAtom (x : ℝ) : N x (node (c 1 0 0) (mul x one) zero) := by
  simp [N,node,c,mul,one,zero]

lemma nNat (n : ℕ) : N (n:ℝ) (node (c n 0 0) one zero) := by
  simp [N,node,c,one,zero]

lemma nNatZero : N ((0:ℕ):ℝ) zero := by simp [N,zero]
lemma nZero : N 0 zero := by unfold N zero; exact Eq.refl _
lemma nOne : N 1 (node (c 1 0 0) one zero) := by simpa using nNat 1

lemma nSci (n e : ℕ) (p d : ℕ)
    (h : Nat.beq (Nat.mul p (Nat.pow 10 e)) (Nat.mul n (Nat.add d 1)) = true) :
    N (OfScientific.ofScientific n true e) (node (c p 0 d) one zero) := by
  have g : p * 10^e = n * (d+1) := Nat.eq_of_beq_eq_true h
  simp [N,node,c,one,zero,NNRatCast.ofScientific_eq_ite,NNRat.cast_divNat]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast g.symm

lemma nSciZero (e : ℕ) : N (OfScientific.ofScientific 0 true e) zero := by
  simp [N,zero,NNRatCast.ofScientific_eq_ite,NNRat.cast_divNat]

-- Natural casts are parsed underneath top arithmetic too.

lemma natAdd (m n : ℕ) (u : ℝ) (h : N ((m:ℝ)+n) u) : N ((m+n:ℕ):ℝ) u := by
  rwa [Nat.cast_add]
lemma natMul (m n : ℕ) (u : ℝ) (h : N ((m:ℝ)*n) u) : N ((m*n:ℕ):ℝ) u := by
  rwa [Nat.cast_mul]
lemma natPow (m n : ℕ) (u : ℝ) (h : N ((m:ℝ)^n) u) : N ((m^n:ℕ):ℝ) u := by
  rwa [Nat.cast_pow]

/-! Adding and multiplying. -/

lemma aZ (x : ℝ) : A x zero x := add_zero x
lemma aZ' (x : ℝ) : A zero x x := zero_add x
lemma aL (a x u v w : ℝ) (h : A u v w) : A (node a x u) v (node a x w) :=
  (add_assoc _ _ _).trans (congrArg _ h)
lemma aR (a x u v w : ℝ) (h : A u v w) : A u (node a x v) (node a x w) :=
  (add_left_comm _ _ _).trans (congrArg _ h)

lemma aB (a b g x u v w : ℝ) (k : A a b g) (h : A u v w) :
    A (node a x u) (node b x v) (node g x w) := by
  unfold A node at *
  rw [add_add_add_comm, ← add_mul, k,h]

lemma aC (p n d : ℕ) (x u v w : ℝ) (h : A u v w) :
    A (node (c p n d) x u) (node (c n p d) x v) w := by
  have k : A (c p n d) (c n p d) zero := by
    unfold A c zero; rw [← add_div, sub_add_sub_cancel, sub_self, zero_div]
  have f := aB _ _ _ x _ _ _ k h
  have : node zero x w = w := by simp [node,zero]
  rwa [this] at f

lemma mZ (x : ℝ) : M x zero zero := mul_zero x
lemma mZ' (x : ℝ) : M zero x zero := zero_mul x

lemma mL (a x u v w r s : ℝ) (k : M (mul a x) v r) (l : M u v s) (m : A r s w) :
    M (node a x u) v w := by
  change (_+_)*_ = _
  change a*x*v = r at k
  rw [add_mul,k]
  exact (congrArg _ l).trans m

lemma mR (a x b y v g z w : ℝ) (h : M a b g) (k : M x y z) (l : M (mul a x) v w) :
    M (mul a x) (node b y v) (node g z w) := by
  unfold M node mul at *
  rw [mul_add, l, mul_mul_mul_comm,h,k]

lemma mOne (x : ℝ) : M x one x := mul_one x
lemma mOne' (x : ℝ) : M one x x := one_mul x

lemma mF (x u v w : ℝ) (h : M u v w) : M (mul x u) v (mul x w) :=
  (mul_assoc _ _ _).trans (congrArg _ h)
lemma mF' (x u v w : ℝ) (h : M u v w) : M u (mul x v) (mul x w) :=
  (mul_left_comm _ _ _).trans (congrArg _ h)

lemma mC (x u v w : ℝ) (p : 0 < x) (h : M u v w) :
    M (mul x u) (mul (inv x) v) w := by
  unfold M mul inv
  rw [mul_mul_mul_comm,mul_inv_cancel₀ p.ne',one_mul]
  exact h

lemma mC' (x u v w : ℝ) (p : 0 < x) (h : M u v w) :
    M (mul (inv x) u) (mul x v) w := by
  unfold M mul inv
  rw [mul_mul_mul_comm,inv_mul_cancel₀ p.ne',one_mul]
  exact h

lemma iOne : I one one := inv_one
lemma iZ : I zero zero := inv_zero
lemma iF (x u v : ℝ) (h : I u v) : I (mul x u) (mul (inv x) v) :=
  (mul_inv _ _).trans (congrArg _ h)
lemma iF' (x u v : ℝ) (h : I u v) : I (mul (inv x) u) (mul x v) := by
  unfold I mul inv at *
  rw [mul_inv,inv_inv,h]

lemma iB (a b x y : ℝ) (h : I a b) (k : I x y) :
    I (node a x zero) (node b y zero) := by
  unfold I node zero at *
  rw [add_zero,add_zero,mul_inv,h,k]

/-! Coefficient arithmetic. -/

local infixl:65 " ⊹ " => Nat.add
local infixl:70 " ⊗ " => Nat.mul

lemma cAdd (p n d q m e r t f : ℕ)
    (h : Nat.beq
      ((p ⊗ (e ⊹ 1) ⊹ q ⊗ (d ⊹ 1)) ⊗ (f ⊹ 1) ⊹ t ⊗ ((d ⊹ 1) ⊗ (e ⊹ 1)))
      ((n ⊗ (e ⊹ 1) ⊹ m ⊗ (d ⊹ 1)) ⊗ (f ⊹ 1) ⊹ r ⊗ ((d ⊹ 1) ⊗ (e ⊹ 1))) = true) :
    A (c p n d) (c q m e) (c r t f) := by
  let D : ℝ := (d+1:ℕ)
  let E : ℝ := (e+1:ℕ)
  let F : ℝ := (f+1:ℕ)
  have k : ((p:ℝ)*E+q*D)*F + t*(D*E) = ((n:ℝ)*E+m*D)*F + r*(D*E) := by
    dsimp [D,E,F]
    norm_cast
    exact Nat.eq_of_beq_eq_true h
  change ((p:ℝ) - n)/D + ((q:ℝ)-m)/E = ((r:ℝ)-t)/F
  rw [div_add_div _ _ (by positivity) (by positivity),
    div_eq_div_iff (by positivity) (by positivity), mul_comm D (_-_),
    sub_mul, sub_mul, sub_add_sub_comm, sub_mul, sub_mul]
  exact sub_eq_sub_iff_add_eq_add.mpr (k.trans (add_comm _ _))

lemma cMul (p n d q m e r t f : ℕ)
    (h : Nat.beq
      ((p ⊗ q ⊹ n ⊗ m) ⊗ (f ⊹ 1) ⊹ t ⊗ ((d ⊹ 1) ⊗ (e ⊹ 1)))
      ((p ⊗ m ⊹ n ⊗ q) ⊗ (f ⊹ 1) ⊹ r ⊗ ((d ⊹ 1) ⊗ (e ⊹ 1))) = true) :
    M (c p n d) (c q m e) (c r t f) := by
  let D : ℝ := (d+1:ℕ)
  let E : ℝ := (e+1:ℕ)
  let F : ℝ := (f+1:ℕ)
  have k : ((p:ℝ)*q+n*m)*F + t*(D*E) = ((p:ℝ)*m+n*q)*F + r*(D*E) := by
    dsimp [D,E,F]
    norm_cast
    exact Nat.eq_of_beq_eq_true h
  change ((p:ℝ) - n)/D * (((q:ℝ)-m)/E) = ((r:ℝ)-t)/F
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity),
    show ((p:ℝ)-n)*(q-m) = (p*q+n*m)-(p*m+n*q) by ring, sub_mul, sub_mul]
  exact sub_eq_sub_iff_add_eq_add.mpr (k.trans (add_comm _ _))

lemma cI (p d : ℕ) : I (c (p ⊹ 1) 0 d) (c (d ⊹ 1) 0 p) := by
  simp [I,c, ← Nat.add_eq]

lemma cI' (n d : ℕ) : I (c 0 (n ⊹ 1) d) (c 0 (d ⊹ 1) n) := by
  simp [I,c, ← Nat.add_eq, neg_div]

lemma cOne (x : ℝ) : M x (c 1 0 0) x := by simp [M,c]
lemma cOne' (x : ℝ) : M (c 1 0 0) x x := by simp [M,c]

/-! Positivity by monomial gaps. -/

lemma pOne : 0 < one := zero_lt_one
lemma pMul (x y : ℝ) (h : 0 < x) (k : 0 < y) : 0 < mul x y := mul_pos h k
lemma pInv (x : ℝ) (h : 0 < x) : 0 < inv x := inv_pos.mpr h

private def fence (a : ℝ) := a ^ (((8192:ℕ):ℝ)⁻¹)

def Cap (a x : ℝ) (d : ℕ) := 0 < x ∧ x ≤ fence a ^ d
def Floor (a x : ℝ) (d : ℕ) := Cap a x⁻¹ d

/-- All slots bigger than this also have room for a gap. -/
def Huge (a : ℝ) := 2^4096 < a

private theorem oneHuge (h : Huge x) : 1 < x :=
  (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans_lt h

lemma pHuge (x : ℝ) (h : Huge x) : 0 < x := zero_lt_one.trans (oneHuge h)

lemma capOne (a : ℝ) : Cap a one 0 := by simp [Cap,one]
lemma floorOne (a : ℝ) : Floor a one 0 := by simp [Floor,Cap,one]
lemma floorHuge (a x : ℝ) (h : Huge x) : Floor a x 0 := by
  refine ⟨(pInv x (pHuge x h) : 0 < inv x), ?_⟩
  rw [pow_zero]
  exact inv_le_one_of_one_le₀ (oneHuge h).le
lemma capInv (a x : ℝ) (d : ℕ) (h : Floor a x d) : Cap a (inv x) d := h
lemma floorInv (a x : ℝ) (d : ℕ) (h : Cap a x d) : Floor a (inv x) d := by
  rwa [Floor,inv, inv_inv]

lemma capMul (a x y : ℝ) (i j : ℕ) (h : Cap a x i) (k : Cap a y j) :
    Cap a (mul x y) (i ⊹ j) := by
  change 0 < x*y ∧ x*y ≤ fence _ ^ (i+j)
  rw [pow_add]
  exact ⟨mul_pos h.1 k.1,mul_le_mul h.2 k.2 k.1.le (h.1.le.trans h.2)⟩

lemma floorMul (a x y : ℝ) (i j : ℕ) (h : Floor a x i) (k : Floor a y j) :
    Floor a (mul x y) (i ⊹ j) := by
  rw [Floor,mul,mul_inv]
  exact capMul _ _ _ _ _ h k

def Gap (x y : ℝ) := 0 < y ∧ 2^2048 * y < x

private lemma fence_pow {a : ℝ} (h : 0 < a) : fence a ^ 8192 = a :=
  Real.rpow_inv_natCast_pow h.le (by decide)

private lemma gap_base {a : ℝ} (h : Huge a) {i : ℕ} (l : i ≤ 4096) :
    2^2048 * fence a ^ i < a := by
  have hp := pHuge a h
  have hp' : 1 ≤ fence a := Real.one_le_rpow (oneHuge h).le (by positivity)
  calc
    _ ≤ 2^2048 * fence a ^ 4096 := by gcongr
    _ < fence a ^ 4096 * fence a ^ 4096 := by
      gcongr
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      rw [← pow_mul, ← pow_mul, fence_pow hp]
      exact h
    _ = a := by rw [← pow_add, fence_pow hp]

lemma gapL (a x y : ℝ) (i j : ℕ) (h : Huge a)
    (f : Floor a x i) (g : Cap a y j)
    (l : Nat.ble (i ⊹ j) 4096 = true) : Gap (mul a x) y := by
  refine ⟨g.1, ?_⟩
  apply (div_lt_iff₀ (inv_pos.mp f.1)).mp
  rw [div_eq_mul_inv,mul_assoc,mul_comm y]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (capMul _ _ _ _ _ f g).2 (by positivity))
    (gap_base h (Nat.le_of_ble_eq_true l))

lemma gapR (a x y : ℝ) (i j : ℕ) (h : Huge a)
    (f : Floor a x i) (g : Cap a y j)
    (l : Nat.ble (i ⊹ j) 4096 = true) : Gap x (mul (inv a) y) := by
  refine ⟨pMul _ _ (pInv _ (pHuge a h)) g.1, ?_⟩
  rw [mul,inv, mul_comm a⁻¹, ← mul_assoc, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (pHuge a h)).mpr
  rw [mul_comm x]
  exact (gapL _ _ _ _ _ h f g l).2

lemma gapF (a x y : ℝ) (p : 0 < a) (h : Gap x y) : Gap (mul a x) (mul a y) := by
  refine ⟨pMul _ _ p h.1, ?_⟩
  rw [mul,mul_left_comm]
  exact mul_lt_mul_of_pos_left h.2 p

def Tail (x t : ℝ) := 2^1000 * |t| < x

lemma tailZero (x : ℝ) (p : 0 < x) : Tail x zero := by simpa [Tail,zero]

set_option exponentiation.threshold 4096 in
lemma tailNode (p n d : ℕ) (x y t : ℝ)
    (l : Nat.ble (p ⊹ n) (Nat.pow 2 1000) = true)
    (h : Gap x y) (k : Tail y t) : Tail x (node (c p n d) y t) := by
  have b : |c p n d| ≤ 2^1000 := by
    rw [c, abs_div, abs_of_pos (by positivity : (0:ℝ) < (d+1:ℕ))]
    have : (p:ℝ)+n ≤ 2^1000 := by exact_mod_cast (Nat.le_of_ble_eq_true l : p+n ≤ 2^1000)
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ |(p:ℝ)| + |(n:ℝ)| := abs_sub _ _
      _ ≤ 2^1000 := by simpa
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.le_add_left 1 d)
  calc
    _ ≤ 2^1000 * (|(c p n d)*y| + |t|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ < 2^1000 * (2^1000 * y) + y := by
      rw [abs_mul, abs_of_pos h.1, mul_add]
      exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b h.1.le) (by positivity)) k
    _ ≤ 2^2048 * y := by
      rw [← mul_assoc, ← pow_add, ← add_one_mul]
      apply mul_le_mul_of_nonneg_right _ h.1.le
      exact_mod_cast (show (2:ℕ)^2000 + 1 ≤ 2^2048 from by decide)
    _ < _ := h.2

set_option exponentiation.threshold 4096 in
lemma leading (p d : ℕ) (x t : ℝ)
    (l : Nat.ble (d ⊹ 1) (Nat.pow 2 1000) = true)
    (k : Tail x t) : 0 < node (c (p ⊹ 1) 0 d) x t := by
  have hx : 0 < x := lt_of_le_of_lt (by positivity) (k : _*|t| < _)
  have : |t| < c (p ⊹ 1) 0 d * x := by
    rw [c, Nat.cast_zero, sub_zero, div_mul_eq_mul_div]
    apply (lt_div_iff₀ (by positivity)).mpr
    rw [mul_comm |t|]
    have : ((d+1:ℕ):ℝ) ≤ 2^1000 := by exact_mod_cast (Nat.le_of_ble_eq_true l : d+1 ≤ 2^1000)
    exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_right this (abs_nonneg _)) k).trans_le
      (le_mul_of_one_le_left hx.le (by exact_mod_cast Nat.le_add_left 1 p))
  exact neg_lt_iff_pos_add.mp ((neg_le_abs _).trans_lt this)

/-! Slots -/

variable [Request] [Design] [Forecast]

lemma nSlot (m : Menu) (b e p d : ℕ) (ok)
    (h : Nat.beq (Nat.mul b (Nat.add d 1)) (Nat.mul p (Nat.pow 10 e)) = true) :
    N (m.v (OfScientific.ofScientific b true e))
      (node (c 1 0 0) (mul (m.v (Market.key p d ok)) one) zero) := by
  have k := Rat.num_div_den (Market.key p d ok)
  change (((p:ℤ):ℚ) / ((d+1:ℕ):ℚ)) = _ at k
  have w : b*(d+1) = p*10^e := Nat.eq_of_beq_eq_true h
  have : OfScientific.ofScientific b true e = Market.key p d ok := by
    rw [← k]
    simp [NNRatCast.ofScientific_eq_ite,NNRat.cast_divNat]
    exact (div_eq_div_iff (by positivity) (by positivity)).mpr (by exact_mod_cast w)
  rw [this]
  exact nAtom _

lemma huge (m : Menu) (q : ℚ)
    (h : Menu.Valid q) : Huge (m.v q) := by
  unfold Huge
  exact_mod_cast (Slot.base_step _).trans_le (m.start h)

set_option exponentiation.threshold 8192 in
lemma cap (m : Menu) (q r : ℚ)
    (h : Menu.Valid q) (g : Menu.Valid r)
    (l : decide (r < q) = true) : Cap (m.v q) (m.v r) 1 := by
  have hp := pHuge _ (huge m q h)
  refine ⟨pHuge _ (huge m r g),?_⟩
  rw [pow_one]
  apply le_of_pow_le_pow_left₀ (by decide : (8192:ℕ) ≠ 0) (by unfold fence; positivity)
  rw [fence_pow hp]
  norm_cast
  refine (Nat.pow_le_pow_right (m.pos g) ?_).trans <|
    (Slot.pow_step _).le.trans (m.step g h (of_decide_eq_true l))
  exact (show 8192 ≤ (2:ℕ)^4096 by decide).trans (Nat.le_add_left _ _)

end
end

/-! ## Certificate generation -/

-- Spell inputs canonically; tactic checks that final comparison type fits.

@[expose] public section
noncomputable section

abbrev sumR (x y : ℝ) := x+y
abbrev subR (x y : ℝ) := x-y
abbrev negR (x : ℝ) := -x
abbrev prodR (x y : ℝ) := x*y
abbrev divR (x y : ℝ) := x/y
abbrev invR (x : ℝ) := x⁻¹
abbrev powR (x : ℝ) (n : ℕ) := x^n
abbrev natR (n : ℕ) : ℝ := n
abbrev zeroR : ℝ := 0
abbrev oneR : ℝ := 1
abbrev sciR (n e : ℕ) : ℝ := OfScientific.ofScientific n true e
abbrev sciQ (n e : ℕ) : ℚ := OfScientific.ofScientific n true e
abbrev weightR (x : ℝ) := 0 < x

end
end

public meta section

open Lean Meta Ultra
open Ultra.Grow (call num)

def tru := mkConst ``Grow.rflTrue

structure SlotData where
  key : Expr
  valid : Expr
  menu : Array Expr
  deriving Inhabited

def SlotData.huge (d : SlotData) := call ``huge (d.menu ++ #[d.key,d.valid])

structure Factor where
  /-- Slot index, or a *larger* key for an arbitrary atom. -/
  k : Rat
  x : Expr
  slot : Option SlotData := none
  /-- Proof x positive (optional for atoms which must cancel additively). -/
  pos : Option Expr := none
  inv : Bool := false
  deriving Inhabited

def Factor.e (a : Factor) : Expr :=
  if a.inv then call ``Stamp.inv #[a.x] else a.x

def Factor.require (a : Factor) : MetaM Expr := do
  if let some p := a.pos then return p
  throwError "stamp: no positive sign for {a.x}"

def Factor.positive (a : Factor) : MetaM Expr := do
  let p ← a.require
  return if a.inv then call ``pInv #[a.x,p] else p

abbrev Mono := List Factor
def expr : Mono → Expr
  | [] => mkConst ``one
  | a :: t => call ``mul #[a.e,expr t]

partial def cmp : Mono → Mono → Ordering
  | [], [] => .eq
  | a :: _, [] => if a.inv then .lt else .gt
  | [], b :: _ => if b.inv then .gt else .lt
  | a :: s,b :: t =>
    if a.k > b.k then if a.inv then .lt else .gt
    else if a.k < b.k then if b.inv then .gt else .lt
    else if a.inv != b.inv then if a.inv then .lt else .gt
    else cmp s t

partial def merge (s t : Mono) : MetaM (Mono × Expr) := do
  let a :: s' := s | return (t,call ``mOne' #[expr t])
  let b :: t' := t | return (s,call ``mOne #[expr s])
  if a.k == b.k && a.inv != b.inv then
    let (u,h) ← merge s' t'
    return (u,call (if a.inv then ``mC' else ``mC) #[a.x,expr s',expr t',expr u,← a.require,h])
  if a.k ≥ b.k then
    let (u,h) ← merge s' t
    return (a::u,call ``mF #[a.e,expr s',expr t,expr u,h])
  let (u,h) ← merge s t'
  return (b::u,call ``mF' #[b.e,expr s,expr t',expr u,h])

def invert : Mono → Mono × Expr
  | [] => ([],mkConst ``iOne)
  | a :: t =>
    let (u,h) := invert t
    ({a with inv := !a.inv} :: u,call (if a.inv then ``iF' else ``iF) #[a.x,expr t,expr u,h])

def parts (q : Rat) := #[num q.num.toNat, num (-q.num).toNat, num (q.den-1)]
def rat (q : Rat) := call ``c (parts q)

/-- Sparse, decreasing expression with cached value. -/
inductive Form
  | nil
  | cons (coef : Rat) (mono : Mono) (tail : Form) (size : Nat) (e : Expr)
  deriving Inhabited

namespace Form

def e : Form → Expr
  | .nil => mkConst ``zero
  | .cons _ _ _ _ x => x

def size : Form → Nat
  | .nil => 0
  | .cons _ _ _ n _ => n

def put (a : Rat) (x : Mono) (t : Form) : Form :=
  .cons a x t (t.size + x.length + 1) (call ``node #[rat a,expr x,t.e])

def single (a : Rat) : Form := if a == 0 then .nil else put a [] .nil

partial def add (s t : Form) : Form × Expr := Id.run do
  let .cons a x u .. := s | return (t,call ``aZ' #[t.e])
  let .cons b y v .. := t | return (s,call ``aZ #[s.e])
  match cmp x y with
  | .gt =>
    let (w,h) := add u t
    return (put a x w,call ``aL #[rat a,expr x,u.e,t.e,w.e,h])
  | .lt =>
    let (w,h) := add s v
    return (put b y w,call ``aR #[rat b,expr y,s.e,v.e,w.e,h])
  | .eq =>
    let (w,h) := add u v
    let g := a+b
    if g == 0 then
      return (w,call ``aC (parts a ++ #[expr x,u.e,v.e,w.e,h]))
    let k := call ``cAdd (parts a ++ parts b ++ parts g ++ #[tru])
    return (put g x w,call ``aB #[rat a,rat b,rat g,expr x,u.e,v.e,w.e,k,h])

def neg : Form → Form
  | .nil => .nil
  | .cons a x t .. => put (-a) x (neg t)

def scale (a : Rat) (x : Mono) : Form → MetaM (Form × Expr)
  | .nil => return (.nil,call ``mZ #[call ``mul #[rat a,expr x]])
  | .cons b y v .. => do
    let (z,h) ← merge x y
    let (w,k) ← scale a x v
    let g := a*b
    let p :=
      if b == 1 then call ``cOne #[rat a]
      else if a == 1 then call ``cOne' #[rat b]
      else call ``cMul (parts a ++ parts b ++ parts g ++ #[tru])
    return (put g z w,call ``mR #[rat a,expr x,rat b,expr y,v.e,rat g,expr z,w.e,p,h,k])

def multiply : Form → Form → MetaM (Form × Expr)
  | .nil, v => return (.nil,call ``mZ' #[v.e])
  | .cons a x u .., v => do
    let (r,k) ← scale a x v
    let (s,l) ← multiply u v
    let (w,h) := add r s
    return (w,call ``mL #[rat a,expr x,u.e,v.e,w.e,r.e,s.e,k,l,h])

def inverse : Form → MetaM (Form × Expr)
  | .nil => return (.nil,mkConst ``iZ)
  | .cons a x .nil .. =>
    let (y,h) := invert x
    let p := call (if a < 0 then ``cI' else ``cI) #[num (a.num.natAbs-1),num (a.den-1)]
    return (put a⁻¹ y .nil,call ``iB #[rat a,rat a⁻¹,expr x,expr y,p,h])
  | _ => throwError "stamp: non-monomial denominator"

end Form

structure Normal where
  e : Expr
  f : Form
  h : Expr
  deriving Inhabited

namespace Normal

def nat (n : Nat) : Normal :=
  ⟨call ``natR #[num n],.single n,
    if n == 0 then mkConst ``nNatZero else call ``nNat #[num n]⟩

def literal : Nat → Normal
  | 0 => ⟨mkConst ``zeroR,.nil,mkConst ``nZero⟩
  | 1 => ⟨mkConst ``oneR,.single 1,mkConst ``nOne⟩
  | n => nat n

def sci (n e : Nat) : Normal :=
  let q : Rat := n / (Nat.pow 10 e : Nat)
  let h :=
    if n == 0 then call ``nSciZero #[num e]
    else call ``nSci #[num n,num e,num q.num.toNat,num (q.den-1),tru]
  ⟨call ``sciR #[num n,num e],.single q,h⟩

def atom (a : Factor) : Normal := ⟨a.e,.put 1 [a] .nil, call ``nAtom #[a.e]⟩

def neg (a : Normal) : Normal :=
  let g := a.f.neg
  let h := call ``nNeg #[a.e,a.f.e,g.e,a.h,(a.f.add g).2]
  ⟨call ``negR #[a.e],g,h⟩

def add (a b : Normal) : Normal :=
  let (g,k) := a.f.add b.f
  ⟨call ``sumR #[a.e,b.e],g,call ``nAdd #[a.e,b.e,a.f.e,b.f.e,g.e,a.h,b.h,k]⟩

def sub (a b : Normal) : Normal :=
  let n := b.neg
  let (g,k) := a.f.add n.f
  ⟨call ``subR #[a.e,b.e],g,call ``nSub #[a.e,b.e,a.f.e,n.f.e,g.e,a.h,n.h,k]⟩

def inv (a : Normal) : MetaM Normal := do
  let (g,k) ← a.f.inverse
  return ⟨call ``invR #[a.e],g,call ``nInv #[a.e,a.f.e,g.e,a.h,k]⟩

def times (a b : Normal) : MetaM (Form × Expr) := do
  if a.f.size * b.f.size > 512 then throwError "stamp: large product"
  a.f.multiply b.f

def mul (a b : Normal) : MetaM Normal := do
  let (g,k) ← times a b
  return ⟨call ``prodR #[a.e,b.e],g,call ``nMul #[a.e,b.e,a.f.e,b.f.e,g.e,a.h,b.h,k]⟩

def div (a b : Normal) : MetaM Normal := do
  let n ← b.inv
  let (g,k) ← times a n
  return ⟨call ``divR #[a.e,b.e],g,call ``nDiv #[a.e,b.e,a.f.e,n.f.e,g.e,a.h,n.h,k]⟩

def checkSize (a : Normal) : MetaM Unit := do
  if a.f.size > 512 || big a.f then throwError "stamp: size limit"
where
  big : Form → Bool
    | .nil => false
    | .cons q _ u .. => q.num.natAbs.log2 > 8192 || q.den.log2 > 8192 || big u

def pow (a : Normal) (n : Nat) : MetaM Normal := do
  let p := fun i => call ``powR #[a.e,num i]
  if n == 0 then return ⟨p 0,.single 1,call ``nPowZero #[a.e]⟩
  if n > 32 then throwError "stamp: large power"
  let first : Normal := ⟨p 1,a.f,call ``nPowOne #[a.e,a.f.e,a.h]⟩
  let mut b := first
  for i in [1:n] do
    let (g,k) ← times b a
    let h := call ``nPowAdd #[a.e,num i,num 1,b.f.e,a.f.e,g.e,b.h,first.h,k]
    b := ⟨p (i+1),g,h⟩
    b.checkSize
  return b

end Normal

/-! Parser. Follow DPrice for head reduction. -/

structure NatNormal where
  x : Expr
  n : Normal
  deriving Inhabited

structure State where
  nat : Std.HashMap Expr NatNormal := {}
  real : Std.HashMap Expr Normal := {}
  atoms : Array Factor := #[]
  menu : Option (Array Expr) := none
  deriving Inhabited

abbrev Parse := StateT State MetaM

def step {α} (f : Parse α) : Parse α :=
  fun s => withIncRecDepth (f s)

open Ultra.Auction

partial def head (e : Expr) : MetaM Expr := withIncRecDepth do
  let e := Build.head e
  let some n := e.getAppFn.constName? | return e
  let env ← getEnv
  let unfold := match env.find? n with
    | some (.defnInfo d) => d.hints.isAbbrev && !env.isProjectionFn n
    | _ => false
  if unfold || (unfoldExt.getState env).contains n then
    if let some e' ← delta? e then return ← head e'
  return e

def requireType (e : Expr) (t : Name) : MetaM Unit := do
  unless ← isDefEq (← inferType e) (mkConst t) do throwError "stamp: expected {t} expression"

def atom (x : Expr) : Parse Normal := do
  let t := (← get).atoms
  for a in t do
    if ← withTransparency .implicit (isDefEq a.x x) then return .atom a
  let a : Factor := { x, k := 1000 + t.size }
  modify fun s => { s with atoms := t.push a }
  return .atom a

def slot (menu : Array Expr) (key : Rat) (sci? : Option (Nat × Nat)) : Parse NatNormal := do
  let m := (← get).menu.getD menu
  modify fun s => { s with menu := some m }
  let k := Market.keyExpr key
  let d : SlotData := ⟨k,call ``Bazaar.menu_valid #[k,Market.validProof key,tru],m⟩
  let x := call ``Menu.v (m.push k)
  let y := call ``natR #[x]
  let a : Factor := { k := key, x := y, slot := some d, pos := some (call ``pHuge #[y,d.huge]) }
  if let some (b,e) := sci? then
    let x' := call ``Menu.v (m.push (call ``sciQ #[num b, num e]))
    let h := call ``nSlot (m ++ #[num b,num e,num key.num.toNat,num (key.den-1),tru,tru])
    return ⟨x',call ``natR #[x'], (Normal.atom a).f,h⟩
  return ⟨x,.atom a⟩

partial def parseNat (e : Expr) : Parse NatNormal := step do
  let e ← head e
  if let some x := (← get).nat[e]? then return x
  let x ← parse e
  x.n.checkSize
  modify fun s => { s with nat := s.nat.insert e x }
  return x
where
  comb (op rule : Name) (x y : Expr) (b : Normal) : NatNormal :=
    let t := call op #[x,y]
    let h := call rule #[x,y,b.f.e,b.h]
    ⟨t,call ``natR #[t],b.f,h⟩
  other (e : Expr) : Parse NatNormal := do
    requireType e ``Nat
    return ⟨e, ← atom (call ``natR #[e])⟩
  parse (e : Expr) : Parse NatNormal := do
    if let some k := e.rawNatLit? <|> e.nat? then return ⟨num k,.nat k⟩
    match_expr (meta := false) e with
    | HAdd.hAdd _ _ _ _ x y =>
      let a ← parseNat x; let b ← parseNat y
      return comb ``Nat.add ``natAdd a.x b.x (a.n.add b.n)
    | HMul.hMul _ _ _ _ x y =>
      let a ← parseNat x; let b ← parseNat y
      return comb ``Nat.mul ``natMul a.x b.x (← a.n.mul b.n)
    | HPow.hPow _ _ _ _ x n =>
      let some k := n.nat? | return ← other e
      let a ← parseNat x
      return comb ``Nat.pow ``natPow a.x (num k) (← a.n.pow k)
    | Menu.v r d f m q =>
      if let some (k,sci?) ← key q then
        if k ≤ 245 then return ← slot #[r,d,f,m] k sci?
      other e
    | _ => other e
  key (e : Expr) : MetaM (Option (Rat × Option (Nat × Nat))) := do
    match_expr (meta := false) e with
    | OfNat.ofNat _ n _ =>
      if let some k := n.rawNatLit? then return some (k, none)
    | OfScientific.ofScientific _ _ n b d =>
      if let (some k, some j) := (n.rawNatLit?,d.rawNatLit?) then
        if b.isConstOf ``Bool.true && j ≤ 256 then
          return some (OfScientific.ofScientific k true j,some (k,j))
    | _ => pure ()
    return (← Market.readKey? e).map (·,none)

partial def parse (e : Expr) : Parse Normal := step do
  if let some x := (← get).real[e]? then return x
  requireType e ``Real
  let e' ← head e
  let x ← visit e'
  unless x.e == e' do
    let ok ← withTransparency .all <| isDefEq x.e e'
    unless ok do throwError "stamp: spelling mismatch; multiple menus?"
  let x := {x with e}
  x.checkSize
  modify fun s => { s with real := s.real.insert e x }
  return x
where
  visit (e : Expr) : Parse Normal := do
    match_expr (meta := false) e with
    | HAdd.hAdd _ _ _ _ x y => return (← parse x).add (← parse y)
    | HSub.hSub _ _ _ _ x y => return (← parse x).sub (← parse y)
    | HMul.hMul _ _ _ _ x y => (← parse x).mul (← parse y)
    | HDiv.hDiv _ _ _ _ x y => (← parse x).div (← parse y)
    | Neg.neg _ _ x => return (← parse x).neg
    | Inv.inv _ _ x => (← parse x).inv
    | HPow.hPow _ _ _ _ x n =>
      if let some k := n.nat? then (← parse x).pow k else atom e
    | OfNat.ofNat _ n _ =>
      if let some k := n.rawNatLit? then return .literal k
      atom e
    | OfScientific.ofScientific _ _ n b d =>
      if let (some k, some j) := (n.rawNatLit?,d.rawNatLit?) then
        if b.isConstOf ``Bool.true && j ≤ 256 then return .sci k j
      atom e
    | Nat.cast _ _ x => return (← parseNat x).n
    | _ => atom e

/-! Sign. -/

def positive : Mono → MetaM Expr
  | [] => return mkConst ``pOne
  | a :: t => return call ``pMul #[a.e,expr t,← a.positive,← positive t]

def Factor.data (a : Factor) : MetaM SlotData := do
  if let some d := a.slot then return d
  throwError "stamp: non-menu atom {a.x} did not cancel"

/-- Bound the product from above or below using the indicated top slot. -/
def bound (lower : Bool) (a : Factor) : Mono → MetaM (Nat × Expr)
  | [] => return (0,call (if lower then ``floorOne else ``capOne) #[a.x])
  | b :: t => do
    let (j,g) ← bound lower a t
    let d ← b.data
    let u ← a.data
    let (i,f) ←
      if b.inv == lower then do
        unless a.k > b.k do throwError "stamp: factor order"
        pure (1,call ``cap (u.menu ++ #[u.key,d.key,u.valid,d.valid,tru]))
      else pure (0,call ``floorHuge #[a.x,b.x,d.huge])
    let h :=
      if b.inv then call (if lower then ``floorInv else ``capInv) #[a.x,b.x,num i,f]
      else f
    return (i+j,call (if lower then ``floorMul else ``capMul)
      #[a.x,b.e,expr t,num i,num j,h,g])

def strictGap (left : Bool) (a : Factor) (s t : Mono) : MetaM Expr := do
  if left == a.inv then throwError "stamp: order"
  let d ← a.data
  let (i,f) ← bound true a s
  let (j,g) ← bound false a t
  if i+j > 4096 then throwError "stamp: degree"
  return call (if left then ``gapL else ``gapR)
    #[a.x,expr s,expr t,num i,num j,d.huge,f,g,tru]

def gap : Mono → Mono → MetaM Expr
  | a :: s, b :: t => do
    if a.k == b.k && a.inv == b.inv then
      return call ``gapF #[a.e,expr s,expr t, ← a.positive, ← gap s t]
    if a.k ≥ b.k then strictGap true a s (b::t)
    else strictGap false b (a::s) t
  | [], b :: t => strictGap false b [] t
  | a :: s, [] => strictGap true a s []
  | [], [] => throwError "stamp: order"

def tail (s : Mono) : Form → MetaM Expr
  | .nil => return call ``tailZero #[expr s, ← positive s]
  | .cons q t v .. => do
    if q.num.natAbs.log2 ≥ 1000 then throwError "stamp: huge coefficient"
    return call ``tailNode (parts q ++ #[expr s,expr t,v.e,tru,← gap s t, ← tail t v])

def pos : Form → MetaM Expr
  | .nil => throwError "stamp: zero"
  | .cons q t v .. => do
    unless q > 0 do throwError "stamp: negative leading term {rat q} times {expr t}"
    if q.den.log2 ≥ 1000 then throwError "stamp: huge denominator"
    return call ``leading #[num (q.num.toNat-1),num (q.den-1),expr t,v.e,tru, ← tail t v]

/-! ## Comparing -/

def proveLT (x y : Normal) : MetaM Expr := do
  let d := y.sub x
  return call ``endLT #[x.e,y.e,d.f.e,d.h,← pos d.f]

def proveLE (x y : Normal) : MetaM Expr := do
  let d := y.sub x
  if let .nil := d.f then
    return call ``endLE' #[x.e,y.e,call ``endEQ #[x.e,y.e,d.h]]
  return call ``endLE #[x.e,y.e,call ``endLT #[x.e,y.e,d.f.e,d.h,← pos d.f]]

def proveEQ (x y : Normal) : MetaM Expr := do
  let d := y.sub x
  let .nil := d.f | throwError "stamp: nonzero polynomial"
  return call ``endEQ #[x.e,y.e,d.h]

def start (h? : Option Expr) : MetaM State := do
  let some h := h? | return {}
  let t ← inferType h >>= instantiateMVars
  if h.hasMVar || t.hasMVar || !t.isAppOfArity ``LT.lt 4 then
    throwError "stamp: expected weight positive"
  let x := t.appArg!
  requireType x ``Real
  unless ← isDefEq t (call ``weightR #[x]) do throwError "stamp: expected weight positive"
  return { atoms := #[{x,k:=1000,pos:=some h}] }

/-- Solve a comparison, optionally with a proof that some particular
atom (the weight) is positive. -/
def prove (target : Expr) (h? : Option Expr := none) : MetaM Expr := do
  if target.hasMVar then throwError "stamp: goal has metavariables"
  let s ← start h?
  let p ← (go target).run' s
  let ok ← withTransparency .all <| isDefEq (← inferType p) target
  unless ok do throwError "stamp: type mismatch; different menus?"
  return p
where
  go (t : Expr) : Parse Expr := do
    match_expr (meta := false) t with
    | Eq _ x y => proveEQ (← parse x) (← parse y)
    | LT.lt _ _ x y => proveLT (← parse x) (← parse y)
    | LE.le _ _ x y => proveLE (← parse x) (← parse y)
    | GT.gt _ _ y x => proveLT (← parse x) (← parse y)
    | GE.ge _ _ y x => proveLE (← parse x) (← parse y)
    | _ => throwError "stamp: expected a real comparison"

open Elab Tactic in
scoped elab &"stamp_price" w:(ppSpace colGt term:max)? : tactic =>
  closeMainGoalUsing `stamp_price fun goal _ => do
    let h ← w.mapM fun t => elabTerm t none >>= instantiateMVars
    prove (← instantiateMVars goal) h

end

end

open ADS ADS.Ext

variable [Request] [Design] [Forecast]

example (m : Menu) (x w : ℝ) (h : 0 < w) :
    x - w / m.v 230.4 < x - 3 * w / m.v 230.45 := by
  stamp_price h

example (m : Menu) :
    (1.3*(m.v 2:ℝ)^5+(3^2-3^0))/(0.3-1) + (m.v 20:ℝ) > ((5*m.v 3:ℕ):ℝ) := by
  stamp_price

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stamp
