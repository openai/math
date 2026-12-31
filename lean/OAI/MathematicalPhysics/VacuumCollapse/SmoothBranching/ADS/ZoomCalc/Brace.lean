module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Multiscale interval arithmetic

We use a lot of concrete bounds for our cap estimates (including
differences). Often rough interval propagation suffices. Here is a tactic
for that, with intervals bounded by **monomials** in a few scales.

See the `brace` docstring.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Brace

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open Ultra

@[expose] public section
noncomputable section
variable [Zoom]

/-- First scale, bounded by 10⁻ⁿ. -/
def Initial (n : ℕ) (x : K) := 0 < x ∧ x ≤ ((10:K)^n)⁻¹

/-- Next scale, at most the nth power of the previous. -/
def Below (n : ℕ) (x y : K) := 0 < y ∧ y ≤ x^n
namespace Engine

/-! ### Monomials

Use as bases x, y/x^m, z/y^k (each ≤ 1).
For exponents we use naturals with an offset; for the rational
multiplier, KArith's Code. The certificates will only need natural
arithmetic. -/

structure Basis where
  n : ℕ
  x : K
  y : K
  z : K
  hx : Initial n x
  hy : y ∈ Set.Ioc (0 : K) 1
  hz : z ∈ Set.Ioc (0 : K) 1

def basis (n m k : ℕ) (x y z : K)
    (hx : Initial n x) (hy : Below m x y) (hz : Below k y z) : Basis :=
  ⟨n, x, y / x ^ m, z / y ^ k, hx,
    ⟨div_pos hy.1 (pow_pos hx.1 _), (div_le_one (pow_pos hx.1 _)).mpr hy.2⟩,
    ⟨div_pos hz.1 (pow_pos hy.1 _), (div_le_one (pow_pos hy.1 _)).mpr hz.2⟩⟩

theorem fillX : Initial 0 (1:K) := by simp [Initial]

theorem fillY (x : K) : Below 0 x (1:K) := by simp [Below]

open KArith (Code)

abbrev ground : KArith.Ground := .mk K
abbrev q (c : Code) : K := @Code.val ground c

def offset : ℕ := 2 ^ 128

def ex (i : ℕ) : ℤ := i - (offset : ℤ)

variable (B : Basis)

def unit (i j k : ℕ) : K :=
  B.x ^ ex i * B.y ^ ex j * B.z ^ ex k

def val (i j k : ℕ) (c : Code) : K :=
  q c * unit B i j k

variable (i j k : ℕ)

theorem unit_pos : 0 < unit B i j k :=
  mul_pos (mul_pos (zpow_pos B.hx.1 _) (zpow_pos B.hy.1 _)) (zpow_pos B.hz.1 _)

theorem unit0 : unit B offset offset offset = 1 := by
  simp only [unit, ex, sub_self, zpow_zero, mul_one]

/-! ### Certificate lemmas

Some checks spelled with direct Nat operations, for speed. -/

theorem v_neg (p n d : ℕ) :
    -val B i j k ⟨p, n, d⟩ = val B i j k ⟨n, p, d⟩ := by
  rw [val, val, ← neg_mul]
  exact congrArg (· * unit B i j k) (@Code.neg ground p n d)

theorem q_nat (n : ℕ) : (n : K) = q ⟨n, 0, 0⟩ := @Code.ofNat ground n

theorem v_zero : 0 = val B i j k ⟨0, 0, 0⟩ := by rw [val, ← q_nat, Nat.cast_zero, zero_mul]

theorem v_nat (n : ℕ) :
    (n : K) = val B offset offset offset ⟨n, 0, 0⟩ := by rw [val, unit0, mul_one, ← q_nat]

theorem v_one :
    1 = val B offset offset offset ⟨1, 0, 0⟩ := by rw [← v_nat, Nat.cast_one]

theorem v_sci (m e p d : ℕ) (h : Nat.beq (m * (d+1)) (p * 10^e) = true) :
    OfScientific.ofScientific m true e = val B offset offset offset ⟨p, 0, d⟩ := by
  rw [val, unit0, mul_one]; exact @Code.sciTrue ground m e p d h

theorem v_fl (m e : ℕ) :
    OfScientific.ofScientific m false e = val B offset offset offset ⟨m*10^e, 0, 0⟩ := by
  rw [val, unit0, mul_one]; exact @Code.sciFalse ground m e

section Setup
variable (n m t : ℕ) (x y z : K)
variable (hx : Initial n x) (hy : Below m x y) (hz : Below t y z)

theorem v_x :
    x = val (basis n m t x y z hx hy hz) (offset+1) offset offset ⟨1, 0, 0⟩ := by
  rw [val, ← q_nat, Nat.cast_one, one_mul, unit, show ex offset = 0 from sub_self _,
    zpow_zero, zpow_zero, mul_one, mul_one,
    show ex (offset + 1) = 1 by decide, zpow_one]
  rfl

omit [Zoom] in
theorem ex_plus (n : ℕ) : ex (offset + n) = n := by unfold ex; omega

theorem v_y :
    y = val (basis n m t x y z hx hy hz) (offset+m) (offset+1) offset ⟨1, 0, 0⟩ := by
  rw [val, ← q_nat, Nat.cast_one, one_mul, unit, show ex offset = 0 from sub_self _,
    zpow_zero, mul_one, ex_plus, ex_plus, zpow_natCast, zpow_natCast, pow_one]
  exact (mul_div_cancel₀ y (pow_pos hx.1 m).ne').symm

theorem v_z :
    z = val (basis n m t x y z hx hy hz) (offset+m*t) (offset+t) (offset+1) ⟨1, 0, 0⟩ := by
  rw [val, ← q_nat, Nat.cast_one, one_mul, unit, ex_plus, ex_plus, ex_plus,
    zpow_natCast, zpow_natCast, zpow_natCast, pow_one, pow_mul, ← mul_pow]
  change z = (x^m * (y / x^m)) ^ t * (z / y^t)
  rw [mul_div_cancel₀ y (pow_pos hx.1 m).ne', mul_div_cancel₀ z (pow_pos hy.1 t).ne']

end Setup

local infixl:65 " +ₙ " => Nat.add
local infixl:70 " *ₙ " => Nat.mul

def dn (x : Code) := x.d +ₙ 1

theorem v_add (x y z : Code) (h :
    Nat.beq ((x.p *ₙ dn y +ₙ y.p *ₙ dn x) *ₙ dn z +ₙ z.n *ₙ (dn x *ₙ dn y))
      ((x.n *ₙ dn y +ₙ y.n *ₙ dn x) *ₙ dn z +ₙ z.p *ₙ (dn x *ₙ dn y)) = true) :
    val B i j k x + val B i j k y = val B i j k z := by
  have hm : q x + q y = q z := @Code.add ground x y z h
  unfold val
  rw [← add_mul, hm]

omit [Zoom] in
theorem ex_add (i j k : ℕ) (h : Nat.beq (i+j) (k+offset) = true) : ex k = ex i + ex j := by
  have := Nat.eq_of_beq_eq_true h
  unfold ex; omega

theorem v_mul (i' j' k' l m n : ℕ) (x y z : Code)
    (a : Nat.beq (i +ₙ i') (l +ₙ offset) = true)
    (b : Nat.beq (j +ₙ j') (m +ₙ offset) = true)
    (c : Nat.beq (k +ₙ k') (n +ₙ offset) = true) (h :
    Nat.beq ((x.p *ₙ y.p +ₙ x.n *ₙ y.n) *ₙ dn z +ₙ z.n *ₙ (dn x *ₙ dn y))
      ((x.p *ₙ y.n +ₙ x.n *ₙ y.p) *ₙ dn z +ₙ z.p *ₙ (dn x *ₙ dn y)) = true) :
    val B i j k x * val B i' j' k' y = val B l m n z := by
  have hm : q x * q y = q z := @Code.mul ground x y z h
  unfold val unit
  rw [← hm, ex_add i i' l a, ex_add j j' m b, ex_add k k' n c,
    zpow_add₀ B.hx.1.ne', zpow_add₀ B.hy.1.ne', zpow_add₀ B.hz.1.ne']
  ac_rfl

theorem pay (l m n t : ℕ)
    (hi : l ≤ i) (hj : m ≤ j) (hk : n ≤ k) (ht : t ≤ B.n * (i-l)) :
    unit B i j k ≤ ((10:K)^t)⁻¹ * unit B l m n := by
  have h : ex i = ((i-l : ℕ) : ℤ) + ex l := by unfold ex; omega
  have u : B.x ^ (i-l) ≤ ((10:K)^t)⁻¹ := by
    refine (pow_le_pow_left₀ B.hx.1.le B.hx.2 _).trans ?_
    rw [inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) ht)
  unfold unit
  rw [h, zpow_add₀ B.hx.1.ne', zpow_natCast]
  simp only [mul_assoc]
  have hx := B.hx.1
  have hy := B.hy.1
  have hz := B.hz.1
  refine mul_le_mul u ?_ (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul
    (zpow_le_zpow_right_of_le_one₀ hy B.hy.2 (by unfold ex; omega))
    (zpow_le_zpow_right_of_le_one₀ hz B.hz.2 (by unfold ex; omega))
    (by positivity) (by positivity)

theorem v_frac (p d : ℕ) :
    val B i j k ⟨p, 0, d⟩ = ((p : K) / ((d+1 : ℕ) : K)) * unit B i j k := by
  unfold val
  change ((p : K) - (0 : ℕ)) / _ * _ = _
  rw [Nat.cast_zero, sub_zero]
  rfl

theorem v_pos (p d : ℕ) (hp : Nat.ble 1 p = true) : 0 < val B i j k ⟨p, 0, d⟩ := by
  have : 0 < p := Nat.le_of_ble_eq_true hp
  rw [v_frac]
  exact mul_pos (by positivity) (unit_pos ..)

theorem v_negative (p d : ℕ) (hp : Nat.ble 1 p = true) : val B i j k ⟨0, p, d⟩ < 0 := by
  rw [← v_neg]
  exact neg_neg_of_pos (v_pos _ _ _ _ _ _ hp)

theorem v_le (l m n p d r e t : ℕ)
    (hi : Nat.ble l i = true) (hj : Nat.ble m j = true) (hk : Nat.ble n k = true)
    (ht : Nat.ble t (B.n *ₙ (Nat.sub i l)) = true)
    (hc : Nat.ble (p *ₙ (e +ₙ 1)) ((r *ₙ (d +ₙ 1)) *ₙ (Nat.pow 10 t)) = true) :
    val B i j k ⟨p, 0, d⟩ ≤ val B l m n ⟨r, 0, e⟩ := by
  rw [v_frac, v_frac]
  have hu := pay B i j k l m n t (Nat.le_of_ble_eq_true hi) (Nat.le_of_ble_eq_true hj)
    (Nat.le_of_ble_eq_true hk) (Nat.le_of_ble_eq_true ht)
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  rw [← mul_assoc, ← div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (unit_pos ..).le
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
  have : p * (e+1) ≤ r * (d+1) * (10^t) := Nat.le_of_ble_eq_true hc
  exact_mod_cast this

/-! ### Rules for intervals -/

variable (x y z a b c : K)

-- Operation heads to unfold in the tactic

def fzero : K := 0
def fone : K := 1
def fneg := -x
def fadd := x+y
def fpow (n : ℕ) := x ^ n
def fmul := x*y
def fmax := max x y
def finv := x⁻¹
def fsub := x-y
def fdiv := x/y
def fmin := min x y
def fabs := |x|
def fsci (m : ℕ) (s : Bool) (e : ℕ) : K := OfScientific.ofScientific m s e
def fcast (m : ℕ) : K := m
def fle := x ≤ y
def flt := x < y

theorem refl : x ≤ x := le_rfl
theorem path : x ≤ y → y ≤ z → x ≤ z := le_trans
theorem weak : x < y → x ≤ y := le_of_lt
theorem via_zero : x ≤ 0 → 0 ≤ y → x ≤ y := le_trans
theorem ge_eq (h : x = y) : y ≤ x := h.ge
theorem le_eq (h : x = y) : x ≤ y := h.le

theorem neg_cmp : a ≤ b → -a = x → -b = y → y ≤ x := by
  rintro h rfl rfl; exact neg_le_neg h
theorem neg_hi : a ≤ x → -a = b → -x ≤ b := by
  rintro h rfl; exact neg_le_neg h
theorem neg_lo : x ≤ a → -a = b → b ≤ -x := by
  rintro h rfl; exact neg_le_neg h

theorem add_hi : x ≤ a → y ≤ b → a+b = c → x+y ≤ c := by
  rintro h H rfl; exact add_le_add h H
theorem add_lo : a ≤ x → b ≤ y → a+b = c → c ≤ x+y := by
  rintro h H rfl; exact add_le_add h H

theorem max_hi : x ≤ a → y ≤ a → max x y ≤ a := max_le
theorem max1 : x ≤ max x y := le_max_left _ _
theorem max2 : y ≤ max x y := le_max_right _ _

theorem mul_lp : 0 ≤ x → y ≤ z → x*y ≤ x*z := fun h e => mul_le_mul_of_nonneg_left e h
theorem mul_ln : x ≤ 0 → y ≤ z → x*z ≤ x*y := fun h e => mul_le_mul_of_nonpos_left e h
theorem mul_rp : 0 ≤ x → y ≤ z → y*x ≤ z*x := fun h e => mul_le_mul_of_nonneg_right e h
theorem mul_rn : x ≤ 0 → y ≤ z → z*x ≤ y*x := fun h e => mul_le_mul_of_nonpos_right e h
theorem mul_comm_eq : x*y = y*x := mul_comm _ _
theorem mul_zero_left : x ≤ 0 → 0 ≤ x → x*y = 0 :=
  fun h e => by rw [le_antisymm h e, zero_mul]
theorem mul_zero_right : 0 = y → x*y = 0 := fun h => by rw [← h, mul_zero]
theorem square_nn : 0 ≤ x*x := mul_self_nonneg _

theorem mul_outer_hi (d : K) (ax : a ≤ x) (bx : x ≤ b)
    (ay : c ≤ y) (by' : y ≤ d) (ca : c ≤ 0) (da : 0 ≤ d)
    (le₁ : a*c ≤ z) (le₂ : b*d ≤ z) : x*y ≤ z := by
  rcases le_total x 0 with h | h
  · exact (mul_ln _ _ _ h ay).trans ((mul_rn _ _ _ ca ax).trans le₁)
  · exact (mul_lp _ _ _ h by').trans ((mul_rp _ _ _ da bx).trans le₂)

theorem mul_outer_lo (d : K) (ax : a ≤ x) (bx : x ≤ b)
    (ay : c ≤ y) (by' : y ≤ d) (ca : c ≤ 0) (da : 0 ≤ d)
    (le₁ : z ≤ a*d) (le₂ : z ≤ b*c) : z ≤ x*y := by
  rcases le_total x 0 with h | h
  · exact (le₁.trans (mul_rp _ _ _ da ax)).trans (mul_ln _ _ _ h by')
  · exact (le₂.trans (mul_rn _ _ _ ca bx)).trans (mul_lp _ _ _ h ay)

theorem pos_via : 0 < a → a ≤ x → 0 < x := lt_of_lt_of_le
theorem neg_via : x ≤ a → a < 0 → x < 0 := lt_of_le_of_lt
theorem inv_nn : 0 ≤ x → 0 ≤ x⁻¹ := inv_nonneg_of_nonneg
theorem inv_np : x ≤ 0 → x⁻¹ ≤ 0 := inv_nonpos.mpr
theorem inv_pos_cmp : 0 < x → x ≤ y → y⁻¹ ≤ x⁻¹ := inv_anti₀
theorem inv_neg_cmp (h : y < 0) (e : x ≤ y) : y⁻¹ ≤ x⁻¹ := by
  have p := inv_anti₀ (neg_pos.mpr h) (neg_le_neg e)
  simpa only [inv_neg, neg_le_neg_iff] using p

theorem inv_eq (p : a*b = c) (u : 1 = c) : a⁻¹ = b :=
  inv_eq_of_mul_eq_one_right (p.trans u.symm)

theorem sqrt_hi (p : 0 ≤ b) (h : x ≤ a) (e : a ≤ c) (m : b*b = c) :
    K.sqrt x ≤ b := by
  rw [K.sqrt_le_left p, sq, m]
  exact h.trans e
theorem sqrt_lo (p : 0 ≤ b) (h : a ≤ x) (e : c ≤ a) (m : b*b = c) :
    b ≤ K.sqrt x := by
  rw [← K.sqrt_sq p, sq, m]
  exact K.sqrt_mono (e.trans h)

theorem back_neg : x = - -x := (neg_neg _).symm
theorem back_add1 : x = (x+y) + -y := by simp
theorem back_add2 : y = (x+y) + -x := by rw [add_comm x, ← back_add1]
theorem abs_root : K.sqrt (x*x) = |x| := by
  rw [← sq, ← sq_abs, K.sqrt_sq (abs_nonneg _)]
theorem back_sq_hi : x ≤ K.sqrt (x*x) := by rw [abs_root]; exact le_abs_self _
theorem back_sq_lo : -K.sqrt (x*x) ≤ x := by rw [abs_root]; exact neg_abs_le _
theorem back_root (p : 0 ≤ x) : x = K.sqrt x * K.sqrt x := by rw [← sq, K.sq_sqrt p]

theorem abs_nn : 0 ≤ |x| := abs_nonneg _
theorem abs_eq : |x| = max x (-x) := rfl
theorem min_eq : min x y = -(max (-x) (-y)) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
  · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
theorem sub_eq : x-y = x + -y := sub_eq_add_neg _ _
theorem div_eq : x/y = x * y⁻¹ := div_eq_mul_inv _ _
theorem pow0 : x ^ 0 = 1 := pow_zero _
theorem pow1 : x ^ 1 = x := pow_one _
theorem pow2 : x ^ 2 = x*x := sq x
theorem pow_even (n : ℕ) : x ^ (n+n) = x^n * x^n := pow_add ..
theorem pow_next (n : ℕ) : x ^ (n+1) = x^n * x := pow_succ ..

theorem d_self : x + -x = 0 := add_neg_cancel _
theorem d_rev : x + -y = -(y + -x) := by abel

theorem d_eq_left (e : x = a) : x + -y = a + -y := by rw [e]
theorem d_eq_right (e : y = b) : x + -y = x + -b := by rw [e]

theorem d_neg : -x + -(-y) = y + -x := by abel
theorem d_add : (x+y) + -(a+b) = (x + -a) + (y + -b) := by abel

theorem d_mul : x*y + -(a*b) = (x + -a)*y + a*(y + -b) := by ring
theorem d_max : max x y + -max a b ≤ max (x + -a) (y + -b) := by
  rw [← max_add_add_right]
  exact max_le_max (add_le_add le_rfl (neg_le_neg (le_max_left ..)))
    (add_le_add le_rfl (neg_le_neg (le_max_right ..)))

theorem d_inv (hx : x ≠ 0) (hy : y ≠ 0) :
    x⁻¹ + -(y⁻¹) = (y + -x) * (x⁻¹*y⁻¹) := by field_simp

theorem d_sqrt (hx : 0 ≤ x) (hy : 0 ≤ y) (h : K.sqrt x + K.sqrt y ≠ 0) :
    K.sqrt x + -K.sqrt y = (x + -y) * (K.sqrt x + K.sqrt y)⁻¹ := by
  rw [← div_eq_mul_inv, eq_div_iff h, ← K.sq_sqrt hx, ← K.sq_sqrt hy,
    K.sqrt_sq (K.sqrt_nonneg _), K.sqrt_sq (K.sqrt_nonneg _)]
  ring

theorem d_assoc1 : (x+y) + -a = (x + -a) + y := by abel
theorem d_assoc2 : (x+y) + -a = (y + -a) + x := by abel

theorem nz_pos : 0 < x → x ≠ 0 := ne_of_gt
theorem nz_neg : x < 0 → x ≠ 0 := ne_of_lt
theorem done_le : x + -y ≤ 0 → x ≤ y := by rw [← sub_eq_add_neg, sub_nonpos]; exact id
theorem done_lt : x + -y < 0 → x < y := by rw [← sub_eq_add_neg, sub_neg]; exact id
theorem done_eq : x ≤ y → y ≤ x → x = y := le_antisymm
theorem done_ne : x < y → x ≠ y := ne_of_lt
theorem done_gt : y < x → x ≠ y := ne_of_gt

end Engine
end
end

meta section
namespace Engine
open Lean Meta

class Ctx where
  zoom : Expr
  base : Expr
  digits : Nat
  zero : Expr
  one : Expr
  neg : Expr
  add : Expr
  mul : Expr
  inv : Expr
  maximum : Expr
  pow : Expr
  sub : Expr
  div : Expr
  minimum : Expr
  abs : Expr
  sci : Expr
  cast : Expr
  le : Expr
  lt : Expr

def ops (zoom : Expr) : MetaM Ctx := do
  return { zoom, base := default, digits := 0
           zero := ← f ``fzero, one := ← f ``fone
           neg := ← f ``fneg 1, add := ← f ``fadd 2
           mul := ← f ``fmul 2, inv := ← f ``finv 1
           maximum := ← f ``fmax 2, pow := ← f ``fpow 2
           sub := ← f ``fsub 2, div := ← f ``fdiv 2
           minimum := ← f ``fmin 2, abs := ← f ``fabs 1
           sci := ← f ``fsci 3, cast := ← f ``fcast 1
           le := ← f ``fle 2, lt := ← f ``flt 2 }
where
  f (n : Name) (k := 0) : MetaM Expr := do
    let body := ((← getConstInfo n).value?.get!.beta #[zoom])
    let mut b := body
    for _ in [:k] do b := b.bindingBody!
    for _ in [:k] do b := b.appFn!
    return b

abbrev Proof := Thunk Expr
abbrev eZero [Ctx] := Ctx.zero
abbrev eOne [Ctx] := Ctx.one

def lit := mkRawNatLit
def yes := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)

section
variable [Ctx]

def eNeg := mkApp Ctx.neg
def eAdd := mkApp2 Ctx.add
def eMul := mkApp2 Ctx.mul
def eInv := mkApp Ctx.inv
def eMax := mkApp2 Ctx.maximum

def rule (n : Name) (args : Array Expr) := mkAppN (mkApp (mkConst n) Ctx.zoom) args
def eSqrt (x : Expr) := rule ``K.sqrt #[x]

-- In direction `up`, x before y means x ≤ y when up, y ≤ x otherwise.

def orient (up : Bool) (x y eq : Expr) :=
  rule (if up then ``le_eq else ``ge_eq) #[x, y, eq]

def chain (up : Bool) (x y z p q : Expr) :=
  rule ``path (if up then #[x, y, z, p, q] else #[z, y, x, q, p])

end

/-! ### Monomial arithmetic -/

structure Key where
  i : Int
  j : Int
  k : Int
  deriving BEq, Repr, Inhabited

instance : Zero Key := ⟨⟨0, 0, 0⟩⟩
instance : Add Key := ⟨fun x y => ⟨x.i+y.i, x.j+y.j, x.k+y.k⟩⟩
instance : Neg Key := ⟨fun x => ⟨-x.i, -x.j, -x.k⟩⟩

def Key.e (x : Key) : Array Expr := #[shift x.i, shift x.j, shift x.k]
where
  shift a := lit (Int.toNat (a + 2^128))

def Key.le (x y : Key) : Bool := x.i ≤ y.i && x.j ≤ y.j && x.k ≤ y.k
def Key.meet (x y : Key) : Key := ⟨min x.i y.i, min x.j y.j, min x.k y.k⟩

-- payment exponent when raising x to y

def Key.tax [Ctx] (x y : Key) : Nat :=
  min 200 (Ctx.digits * (x.i - y.i).toNat)

structure Mark where
  key : Key
  q : Rat
  deriving BEq, Repr, Inhabited

def Mark.num (q : Rat) : Mark := ⟨0, q⟩

instance : Zero Mark := ⟨.num 0⟩
instance : One Mark := ⟨.num 1⟩
instance : Neg Mark := ⟨fun x => ⟨x.key, -x.q⟩⟩

instance : Mul Mark := ⟨fun x y => ⟨x.key+y.key, x.q*y.q⟩⟩
instance : Inv Mark := ⟨fun x => ⟨-x.key, x.q⁻¹⟩⟩

-- Drop excessive bounds at graph insertion. Thus intermediate
-- arithmetic and key exponents stay small.

def Mark.fits (x : Mark) : Bool :=
  x.q.num.natAbs.log2 < 2048 && x.q.den.log2 < 2048 &&
  x.key.i.natAbs.log2 < 120 && x.key.j.natAbs.log2 < 120 && x.key.k.natAbs.log2 < 120

namespace Mark
variable [Ctx]

def head (x : Mark) := #[Ctx.base] ++ x.key.e
def p (x : Mark) := lit x.q.num.toNat
def n (x : Mark) := lit (-x.q.num).toNat
def d (x : Mark) := lit (x.q.den-1)
def parts (x : Mark) := #[x.p, x.n, x.d]
def code (x : Mark) := mkAppN (mkConst ``KArith.Code.mk) x.parts
def e (x : Mark) := rule ``val (x.head.push x.code)

def negEq (x : Mark) := rule ``v_neg (x.head ++ x.parts)
def zeroEq (x : Mark) := rule ``v_zero x.head
def oneEq := rule ``v_one #[Ctx.base]

def addEq (x y z : Mark) :=
  rule ``v_add (x.head ++ #[x.code, y.code, z.code, yes])

def mulEq (x y : Mark) :=
  let z := x*y
  rule ``v_mul (x.head ++ y.key.e ++ z.key.e ++ #[x.code, y.code, z.code, yes, yes, yes, yes])

def invEq (x : Mark) :=
  rule ``inv_eq #[x.e, x⁻¹.e, (1:Mark).e, x.mulEq x⁻¹, oneEq]

def pos (x : Mark) := rule ``v_pos (x.head ++ #[x.p, x.d, yes])

def neg (x : Mark) := rule ``v_negative (x.head ++ #[x.n, x.d, yes])
def nonneg (x : Mark) :=
  if x.q == 0 then orient true eZero x.e x.zeroEq else rule ``weak #[eZero, x.e, x.pos]
def nonpos (x : Mark) :=
  if x.q == 0 then orient false eZero x.e x.zeroEq else rule ``weak #[x.e, eZero, x.neg]

def ten (d : Nat) : Rat := (Nat.pow 10 d : Nat)

/-- Partial comparison. -/
def le (x y : Mark) : Bool :=
  if x.key == y.key then x.q ≤ y.q
  else if x.q > 0 then
    y.key.le x.key && (x.q ≤ y.q || (y.q > 0 && x.q ≤ y.q * ten (x.key.tax y.key)))
  else if y.q < 0 then
    x.key.le y.key && (x.q ≤ y.q || x.q * ten (y.key.tax x.key) ≤ y.q)
  else true

def lePositive (x y : Mark) :=
  let t := if x.q ≤ y.q then 0 else x.key.tax y.key
  rule ``v_le (x.head ++ y.key.e ++ #[x.p, x.d, y.p, y.d, lit t, yes, yes, yes, yes, yes])

/-- When the partial comparison tested true. -/
def leProof (x y : Mark) :=
  if x == y then rule ``refl #[x.e]
  else if x.q > 0 then lePositive x y
  else if y.q < 0 then
    let u := -y
    let v := -x
    rule ``neg_cmp #[y.e, x.e, u.e, v.e, lePositive u v, u.negEq, v.negEq]
  else rule ``via_zero #[x.e, y.e, x.nonpos, y.nonneg]

/-- Heuristic total preference order (as if bases successively tiny). -/
def smaller (x y : Mark) : Bool :=
  if x.key == y.key || x.q == 0 || y.q == 0 then x.q < y.q
  else if lex x.key y.key then x.q < 0
  else y.q > 0
where
  lex (u v : Key) : Bool :=
    if u.k != v.k then u.k < v.k else if u.j != v.j then u.j < v.j else u.i < v.i

/-- Weaken summands to a common key. If one is positive and the
other nonpositive, we can always forget the latter; but don't do
that when we can conclude the sum is nonpositive. -/
def raiseTo (x : Mark) (k : Key) : Mark :=
  if x.key == k then x else ⟨k, x.q / ten (x.key.tax k)⟩

def alignUpper (x y : Mark) : Mark × Mark :=
  if x.key == y.key then (x, y)
  else if x.q ≤ 0 then oneNeg x y
  else if y.q ≤ 0 then (oneNeg y x).swap
  else
    let k := x.key.meet y.key
    (x.raiseTo k, y.raiseTo k)
where
  oneNeg (n p : Mark) : Mark × Mark :=
    if p.q ≤ 0 then
      if n.smaller p then (n, ⟨n.key, 0⟩) else (⟨p.key, 0⟩, p)
    else if p.le (-n) then (n, p.raiseTo n.key)
    else (⟨p.key, 0⟩, p)

def align (up : Bool) (x y : Mark) : Mark × Mark :=
  if x.key == y.key then (x, y)
  else if up then alignUpper x y
  else
    let (a, b) := alignUpper (-x) (-y)
    (-a, -b)

-- A common upper bound

def cup (x y : Mark) : Mark :=
  if x.le y then y
  else if y.le x then x
  else if x.q < 0 then 0
  else
    let k := x.key.meet y.key
    ⟨k, max (x.raiseTo k).q (y.raiseTo k).q⟩

def merge (up : Bool) (x y : Mark) : Mark :=
  if up then cup x y else -cup (-x) (-y)

-- √q by integer square root after scaling

def sqrtRat (up : Bool) (q : Rat) : Rat :=
  let d : Nat := q.den * 2^128
  let n : Nat := q.num.natAbs * d * 2^128
  let s := n.sqrt
  Rat.divInt (if up && s*s != n then s+1 else (s : Int)) d

def sqrt (up : Bool) (x : Mark) : Mark :=
  if x.q ≤ 0 then 0 else
  let half (n : Int) := if up then n/2 else -((-n)/2)
  let k : Key := ⟨half x.key.i, half x.key.j, half x.key.k⟩
  let coeff := if up then x.q / ten (x.key.tax (k+k)) else x.q * ten ((k+k).tax x.key)
  ⟨k, sqrtRat up coeff⟩

/-- Round to dyadic, about 128 bits of mantissa. -/
def round (up : Bool) (x : Mark) : Mark :=
  let n : Int := Int.ofNat x.q.num.natAbs.log2 - x.q.den.log2 - 128
  let scale := Rat.divInt (Int.ofNat (2 ^ n.toNat)) (Int.ofNat (2 ^ (-n).toNat))
  let y := x.q / scale
  let m := if up then Rat.ceil y else Rat.floor y
  ⟨x.key, m * scale⟩

end Mark

/-! ### Interval propagation

Keep a certificate with each bound. Delay proof production. -/

/-- One interval endpoint (lower or upper by context), and a proof. -/
structure Bound where
  m : Mark
  pf : Proof
  deriving Inhabited

structure Box where
  e : Expr
  lo : Option Bound := none
  hi : Option Bound := none
  deriving Inhabited

def Box.get (x : Box) (up : Bool) := if up then x.hi else x.lo

local notation:max "delay(" e ")" => Thunk.mk fun _ => e
section Interval
variable [Ctx]

def byEq (up : Bool) (x : Expr) (m : Mark) (eq : Proof) : Bound :=
  ⟨m, Thunk.mk fun _ => orient up x m.e eq.get⟩

-- Extend a bound on y using x before y (in direction up)

def along (up : Bool) (x y : Expr) (cmp : Proof) (b : Bound) : Bound :=
  ⟨b.m, Thunk.mk fun _ => chain up x y b.m.e cmp.get b.pf.get⟩

def viaEq (up : Bool) (x y : Expr) (eq : Proof) (b : Bound) : Bound :=
  along up x y delay(orient up x y eq.get) b

def viaZero (up : Bool) (x : Expr) (cmp : Proof) : Bound :=
  along up x eZero cmp (byEq up eZero 0 delay((0 : Mark).zeroEq))

def widen (up : Bool) (x : Expr) (b : Bound) (m : Mark) : Expr :=
  if b.m == m then b.pf.get
  else chain up x b.m.e m.e b.pf.get
    (if up then b.m.leProof m else m.leProof b.m)

def negBound (up : Bool) (x : Expr) (a : Bound) : Bound :=
  let m := -a.m
  ⟨m, Thunk.mk fun _ => rule (if up then ``neg_hi else ``neg_lo)
    #[x, a.m.e, m.e, a.pf.get, a.m.negEq]⟩

def sumBound (up : Bool) (x y : Expr) (u v : Bound) : Bound :=
  let (a, b) := Mark.align up u.m v.m
  let m : Mark := ⟨a.key, a.q + b.q⟩
  ⟨m, Thunk.mk fun _ => rule (if up then ``add_hi else ``add_lo)
    #[x, y, a.e, b.e, m.e, widen up x u a, widen up y v b, a.addEq b m]⟩

namespace Box

def maxHi (x y : Box) : Option Bound := do
  let a ← x.hi
  let b ← y.hi
  let m := a.m.cup b.m
  some ⟨m, delay(rule ``max_hi #[x.e, y.e, m.e, widen true x.e a m, widen true y.e b m])⟩

def nonneg (x : Box) : Option Proof := do
  let a ← x.lo
  guard (a.m.q ≥ 0)
  some delay(chain true eZero a.m.e x.e a.m.nonneg a.pf.get)

def nonpos (x : Box) : Option Proof := do
  let a ← x.hi
  guard (a.m.q ≤ 0)
  some delay(chain true x.e a.m.e eZero a.pf.get a.m.nonpos)

def pos (x : Box) : Option Proof := do
  let a ← x.lo
  guard (a.m.q > 0)
  some delay(rule ``pos_via #[x.e, a.m.e, a.m.pos, a.pf.get])

def neg (x : Box) : Option Proof := do
  let a ← x.hi
  guard (a.m.q < 0)
  some delay(rule ``neg_via #[x.e, a.m.e, a.pf.get, a.m.neg])

def nz (x : Box) : Option Proof :=
  if let some p := x.pos then some delay(rule ``nz_pos #[x.e, p.get])
  else x.neg.map fun p => delay(rule ``nz_neg #[x.e, p.get])

/-- Mark product as endpoint for its own value. -/
def prod (up : Bool) (a b : Mark) :=
  byEq up (eMul a.e b.e) (a*b) delay(a.mulEq b)

/-- Multiply when we know x has one sign. Reduce x*y to x*b to a*b. -/
def mulSigned (up : Bool) (x y : Box) : Option Bound := do
  let (positive, px) ← if let some p := x.nonneg then
      if let some q := x.nonpos then
        return viaZero up (eMul x.e y.e) delay(orient up (eMul x.e y.e) eZero
          (rule ``mul_zero_left #[x.e, y.e, q.get, p.get]))
      else pure (true, p)
    else x.nonpos.map (false, ·)
  let uy := positive == up
  let yb ← y.get uy
  let b := yb.m
  let left := delay(
    let (u, v) := if uy then (y.e, b.e) else (b.e, y.e)
    rule (if positive then ``mul_lp else ``mul_ln) #[x.e, u, v, px.get, yb.pf.get])
  if b.q == 0 then
    return viaZero up (eMul x.e y.e) delay(
      let xb := eMul x.e b.e
      chain up (eMul x.e y.e) xb eZero left.get
        (orient up xb eZero (rule ``mul_zero_right #[x.e, b.e, b.zeroEq])))
  let pb : Bool := b.q > 0
  let ux := pb == up
  let xa ← x.get ux
  let a := xa.m
  some ⟨a*b, delay(
    let (i, j) := if ux then (x.e, a.e) else (a.e, x.e)
    let pm := if pb then b.nonneg else b.nonpos
    let right := delay(rule (if pb then ``mul_rp else ``mul_rn) #[b.e, i, j, pm, xa.pf.get])
    (along up (eMul x.e y.e) (eMul x.e b.e) left
      (along up (eMul x.e b.e) (eMul a.e b.e) right (prod up a b))).pf.get)⟩

-- For intervals straddling zero.

def mulOuter (up : Bool) (x y : Box) : Option Bound := do
  let xa ← x.lo
  let xb ← x.hi
  let yc ← y.lo
  let yd ← y.hi
  let (a, b, c, d) := (xa.m, xb.m, yc.m, yd.m)
  guard (c.q ≤ 0 && 0 ≤ d.q)
  let (s, t) := if up then (c, d) else (d, c)
  let z := Mark.merge up (a*s) (b*t)
  some ⟨z, delay(rule (if up then ``mul_outer_hi else ``mul_outer_lo)
    #[x.e, y.e, z.e, a.e, b.e, c.e, d.e, xa.pf.get, xb.pf.get, yc.pf.get, yd.pf.get,
      c.nonpos, d.nonneg, widen up (eMul a.e s.e) (prod up a s) z,
      widen up (eMul b.e t.e) (prod up b t) z])⟩

def mul (up : Bool) (x y : Box) : Option Bound :=
  if let some b := mulSigned up x y then some b
  else if let some b := mulSigned up y x then
    some (viaEq up (eMul x.e y.e) (eMul y.e x.e) delay(rule ``mul_comm_eq #[x.e, y.e]) b)
  else mulOuter up x y

def sqrt (up : Bool) (x : Box) : Option Bound := do
  let xa ← x.get up
  let a := xa.m
  guard (up || a.q > 0) -- already have nonnegativity
  let b := Mark.sqrt up a
  some ⟨b, delay(
    let c := b * b
    let h := if up then a.leProof c else c.leProof a
    rule (if up then ``sqrt_hi else ``sqrt_lo)
      #[x.e, a.e, b.e, c.e, b.nonneg, xa.pf.get, h, b.mulEq b])⟩

def invBound (up : Bool) (x : Box) : Option Bound := do
  let xa ← x.get (!up)
  let a := xa.m
  guard (a.q != 0)
  let positive : Bool := a.q > 0
  let h ← if up then (if positive then some delay(a.pos) else x.neg)
    else (if positive then x.pos else some delay(a.neg))
  some ⟨a⁻¹, delay(
    let (i, j) := if up then (a.e, x.e) else (x.e, a.e)
    let cmp := rule (if positive then ``inv_pos_cmp else ``inv_neg_cmp) #[i, j, h.get, xa.pf.get]
    chain up (eInv x.e) (eInv a.e) a⁻¹.e cmp (orient up (eInv a.e) a⁻¹.e a.invEq))⟩

def inv (up : Bool) (x : Box) : Option Bound := do
  if let some b := invBound up x then return b
  let h ← if up then x.nonpos else x.nonneg
  some (viaZero up (eInv x.e) delay(rule (if up then ``inv_np else ``inv_nn) #[x.e, h.get]))

end Box

end Interval

/-! ### Graph

Each distinct expression node tracks one lower and one upper bound.
Use the interval operations, and inequality edges such as hints, to
propagate. Include backwards rules for additive operations.
-/

structure Cell where
  box : Box
  last : Nat := 0
  depth : Nat := 0
  deriving Inhabited

abbrev Row := Array Cell

structure Var where
  i : Nat
  e : Expr
  deriving Inhabited

def Var.get (x : Var) (r : Row) := r[x.i]!.box

structure Job where
  dst : Var
  src : List Var
  fire : Row → Bool → Option Bound
  deriving Inhabited

def tighten [Ctx] (box : Box) (up : Bool) (new? : Option Bound) : Option Bound := do
  let new ← new?
  let b ← if new.m.fits then some new else
    let m := Mark.round up new.m
    if m.fits then some ⟨m, delay(widen up box.e new m)⟩ else none
  if let some old := box.get up then
    guard (if up then b.m.smaller old.m else old.m.smaller b.m)
  some b

/-- One sweep goes through job indices in increasing order with a timestamp.
After the first sweep we can skip a job unless one of its sources
changed since the previous visit. Also generally skip if the
heuristic interval looks already fully tight. -/
def tryJob [Ctx] (job : Job) (r : Row) (time count : Nat) : Option Cell := do
  if time > count then
    guard (job.src.any fun x => r[x.i]!.last > time-count)
  let c := r[job.dst.i]!
  if let some lo := c.box.lo then
    if let some hi := c.box.hi then
      guard (lo.m.smaller hi.m)
  let depth := job.src.foldl (fun d x => max d r[x.i]!.depth) 0 + 1
  guard (depth ≤ 96)
  let lo := tighten c.box false (job.fire r false)
  let hi := tighten c.box true (job.fire r true)
  guard (lo.isSome || hi.isSome)
  some ⟨⟨c.box.e, lo.or c.box.lo, hi.or c.box.hi⟩, time, max c.depth depth⟩

inductive Op where
  | atom
  | neg (x : Var)
  | add (x y : Var)
  | mul (x y : Var)
  | max (x y : Var)
  | inv (x : Var)
  | sqrt (x : Var)
  | aliasOf (x : Var) (pf : Proof) -- node = x
  deriving Inhabited

structure Net where
  vars : Array (Var × Op) := #[]
  memo : Std.HashMap Expr Var := {}
  jobs : Array Job := #[]
  atoms : Std.HashMap Expr (List Var) := {}
  deltas : Array (Var × Var) := #[]
  seen : Std.HashSet (Nat × Nat) := {}
  deriving Inhabited

/-- Also supports extending the graph: if we already propagated
through a prefix (`old`), can start the first sweep at the new jobs. -/
def propagate [Ctx] (net : Net) (skip : Nat) (old : Row) : MetaM Row := do
  let mut r : Row := net.vars.map fun (x, _) =>
    match old[x.i]? with
    | some c => { c with last := 0 }
    | none => { box := { e := x.e } }
  let mut time := skip
  let mut first := skip
  for _ in [:24] do
    checkSystem "brace"
    let mut changed := false
    for job in net.jobs[first:] do
      time := time + 1
      if let some c := tryJob job r time net.jobs.size then
        r := r.set! job.dst.i c
        changed := true
    unless changed do break
    first := 0
  return r

abbrev Build := StateRefT Net MetaM

def job (dst : Var) (src : List Var) (fire : Row → Bool → Option Bound) : Build Unit :=
  modify fun s => { s with jobs := s.jobs.push ⟨dst, src, fire⟩ }

section
variable [Ctx]

def post (x : Var) (m : Mark) (eq : Proof) : Build Unit :=
  job x [] fun _ up => some (byEq up x.e m eq)

def postNN (x : Var) (p : Proof) : Build Unit :=
  job x [] fun _ up => if up then none else some (viaZero false x.e p)

def edge (x y : Var) (le : Proof) : Build Unit := do
  job x [y] fun r up => do
    guard up
    some (along true x.e y.e le (← (y.get r).hi))
  job y [x] fun r up => do
    guard (!up)
    some (along false y.e x.e le (← (x.get r).lo))

def tieWhen (x y : Var) (deps : List Var) (eq : Row → Option Proof) : Build Unit := do
  job x (y::deps) fun r up => do
    let b ← (y.get r).get up
    some (viaEq up x.e y.e (← eq r) b)
  job y (x::deps) fun r up => do
    let b ← (x.get r).get up
    let p ← eq r
    some (along up y.e x.e delay(orient (!up) x.e y.e p.get) b)

def tie (x y : Var) (eq : Proof) := tieWhen x y [] fun _ => some eq

def schedule (z : Var) (op : Op) : Build Unit := do
  match op with
  | .atom => pure ()
  | .neg x =>
    job z [x] fun r up => ((x.get r).get (!up)).map (negBound up x.e)
    job x [z] fun r up => do
      let b ← (z.get r).get (!up)
      some (viaEq up x.e (eNeg z.e) delay(rule ``back_neg #[x.e]) (negBound up z.e b))
  | .add x y =>
    job z [x, y] fun r up => do
      some (sumBound up x.e y.e (← (x.get r).get up) (← (y.get r).get up))
    back z x y delay(rule ``back_add1 #[x.e, y.e])
    back z y x delay(rule ``back_add2 #[x.e, y.e])
  | .mul x y =>
    job z [x, y] fun r up => Box.mul up (x.get r) (y.get r)
    if x.i == y.i then
      postNN z delay(rule ``square_nn #[x.e])
      job x [z] fun r up => do
        let b ← Box.sqrt true (z.get r)
        let a := eSqrt z.e
        some <| if up then along true x.e a delay(rule ``back_sq_hi #[x.e]) b
          else along false x.e (eNeg a) delay(rule ``back_sq_lo #[x.e]) (negBound false a b)
  | .max x y =>
    job z [x, y] fun r up => if up then Box.maxHi (x.get r) (y.get r) else none
    edge x z delay(rule ``max1 #[x.e, y.e])
    edge y z delay(rule ``max2 #[x.e, y.e])
  | .inv x => job z [x] fun r up => Box.inv up (x.get r)
  | .sqrt x =>
    job z [x] fun r up => Box.sqrt up (x.get r)
    postNN z delay(rule ``K.sqrt_nonneg #[x.e])
    job x [x, z] fun r up => do
      let p ← (x.get r).nonneg
      let b ← Box.mul up (z.get r) (z.get r)
      some (viaEq up x.e (eMul z.e z.e) delay(rule ``back_root #[x.e, p.get]) b)
  | .aliasOf x pf => tie z x pf
where
  back (z x y : Var) (eq : Proof) :=
    job x [z, y] fun r up => do
      let u ← (z.get r).get up
      let v ← (y.get r).get (!up)
      some (viaEq up x.e (eAdd z.e (eNeg y.e)) eq
        (sumBound up z.e (eNeg y.e) u (negBound up y.e v)))

def lookup (e : Expr) : Build (Option Var) := modifyGet fun s => (s.memo[e]?, s)

def node (e : Expr) (op : Op) : Build Var := do
  if let some x ← lookup e then return x
  let x ← modifyGet fun s =>
    let x := ⟨s.vars.size, e⟩
    (x, { s with vars := s.vars.push (x, op), memo := s.memo.insert e x })
  schedule x op
  return x

def neg (x : Var) := node (eNeg x.e) (.neg x)
def add (x y : Var) := node (eAdd x.e y.e) (.add x y)
def mul (x y : Var) := node (eMul x.e y.e) (.mul x y)
def mx (x y : Var) := node (eMax x.e y.e) (.max x y)
def inv (x : Var) := node (eInv x.e) (.inv x)
def sqrt (x : Var) := node (eSqrt x.e) (.sqrt x)

def zero := node eZero .atom
def one := node eOne .atom
def start : Build Unit := do
  post (← zero) 0 delay((0 : Mark).zeroEq)
  post (← one) 1 delay(Mark.oneEq)

/-! ### Differences

Some of the addition nodes, of form x + -y, are flagged as differences.
Add a small second layer of the graph, matching pairs of operations
structurally to help estimate the difference. -/

def sub (x y : Var) : Build Var := do add x (← neg y)

def delta (x y : Var) : Build Var := do
  let key := (min x.i y.i, max x.i y.i)
  modify fun s =>
    if s.seen.contains key then s else
    { s with seen := s.seen.insert key, deltas := s.deltas.push (x, y) }
  sub x y

def op (x : Var) : Build Op := do return (← get).vars[x.i]!.2

def expand (x y : Var) : Build Unit := do
  let d ← sub x y
  if x.i == y.i then
    tie d (← zero) delay(rule ``d_self #[x.e])
    return
  let r ← sub y x
  tie r (← neg d) delay(rule ``d_rev #[y.e, x.e])
  if x.e == eZero || y.e == eZero then return
  match ← op x, ← op y with
  | .aliasOf a pf, _ =>
    tie d (← delta a y) delay(rule ``d_eq_left #[x.e, y.e, a.e, pf.get])
  | _, .aliasOf b pf =>
    tie d (← delta x b) delay(rule ``d_eq_right #[x.e, y.e, b.e, pf.get])
  | .neg a, .neg b => tie d (← delta b a) delay(rule ``d_neg #[a.e, b.e])
  | .add a b, .add u v =>
    tie d (← add (← delta a u) (← delta b v))
      delay(rule ``d_add #[a.e, b.e, u.e, v.e])
  | .add a b, _ => shift d a b y
  | _, .add a b => shift r a b x
  | .mul a b, .mul u v =>
    product d a b u v
    if a.i != u.i && b.i != v.i then product r u v a b
  | .max a b, .max u v =>
    lattice d a b u v
    lattice r u v a b
  | .inv a, .inv b =>
    let m ← mul (← delta b a) (← mul x y)
    tieWhen d m [a, b] fun row => do
      let p ← (a.get row).nz
      let q ← (b.get row).nz
      some delay(rule ``d_inv #[a.e, b.e, p.get, q.get])
  | .sqrt a, .sqrt b =>
    let s ← add x y
    let m ← mul (← delta a b) (← inv s)
    tieWhen d m [a, b, s] fun row => do
      let p ← (a.get row).nonneg
      let q ← (b.get row).nonneg
      let h ← (s.get row).nz
      some delay(rule ``d_sqrt #[a.e, b.e, p.get, q.get, h.get])
  | _, _ => pure ()
where
  shift (d a b u : Var) : Build Unit := do
    tie d (← add (← delta a u) b) delay(rule ``d_assoc1 #[a.e, b.e, u.e])
    tie d (← add (← delta b u) a) delay(rule ``d_assoc2 #[a.e, b.e, u.e])
  product (d a b u v : Var) : Build Unit := do
    tie d (← add (← mul (← delta a u) b) (← mul u (← delta b v)))
      delay(rule ``d_mul #[a.e, b.e, u.e, v.e])
  lattice (d a b u v : Var) : Build Unit := do
    edge d (← mx (← delta a u) (← delta b v))
      delay(rule ``d_max #[a.e, b.e, u.e, v.e])

def differences : Build Unit := do
  let mut i := 0
  repeat
    let some (x, y) := (← get).deltas[i]? | break
    checkSystem "brace"
    expand x y
    i := i+1

end

/-! ### Parsing -/

/-- For extending the set of operations recognized. Input is an
expression `e` at type K. Optionally return an expression to use
in place of `e`, with a proof of equality (or no proof if defeq).
Avoid loops. -/
public abbrev Hook := Expr → MetaM (Option (Expr × Option Expr))

section
variable [Ctx]

def atom (e : Expr) : Build Var := do
  let head := e.getAppFn
  for x in (← get).atoms.getD head [] do
    if ← isDefEq e x.e then return x
  let x ← node e .atom
  modify fun s => { s with atoms := s.atoms.insert head (x :: s.atoms.getD head []) }
  return x

def aliasNode (e : Expr) (x : Var) (pf : Proof) :=
  node e (.aliasOf x pf)

partial def power (x : Var) (n : Nat) : Build Var := do
  let e := mkApp2 Ctx.pow x.e (lit n)
  if let some z ← lookup e then return z
  if n == 0 then aliasNode e (← one) delay(rule ``pow0 #[x.e])
  else if n == 1 then aliasNode e x delay(rule ``pow1 #[x.e])
  else if n == 2 then aliasNode e (← mul x x) delay(rule ``pow2 #[x.e])
  else if n % 2 == 0 then
    let y ← power x (n/2)
    aliasNode e (← mul y y) delay(rule ``pow_even #[x.e, lit (n/2)])
  else
    let y ← power x (n-1)
    aliasNode e (← mul y x) delay(rule ``pow_next #[x.e, lit (n-1)])

def nat? (x : Expr) : MetaM (Option Nat) := do
  let some n := x.rawNatLit? <|> x.nat? | return none
  return if ← isDefEq x (lit n) then some n else none

def cast? (e : Expr) (n : Nat) : Build (Option Var) := do
  if n.log2 ≥ 2048 then return none
  let a := mkApp Ctx.cast (lit n)
  unless ← isDefEq e a do return none
  let x ← node a .atom
  post x (.num n) delay(rule ``v_nat #[Ctx.base, lit n])
  return some x

def numeral? (e : Expr) (n : Nat) : Build (Option Var) := do
  match n with
  | 0 => if ← isDefEq e eZero then return some (← zero) else return none
  | 1 => if ← isDefEq e eOne then return some (← one) else return none
  | _ => cast? e n

def sci? (m s e : Expr) : Build (Option Var) := do
  let some n ← nat? m | return none
  let some k ← nat? e | return none
  if n.log2 ≥ 2048 || k > 200 then return none
  let a := mkApp3 Ctx.sci (lit n) s (lit k)
  if s.isConstOf ``Bool.true then
    let x ← node a .atom
    let c := Mark.num (n / Mark.ten k)
    post x c delay(rule ``v_sci #[Ctx.base, lit n, lit k, c.p, c.d, yes])
    return some x
  if s.isConstOf ``Bool.false then
    let x ← node a .atom
    post x (.num (n * Mark.ten k)) delay(rule ``v_fl #[Ctx.base, lit n, lit k])
    return some x
  return none

/-- Convert the syntax into an operation on node IDs. -/
def primitive? (recurs : Expr → Build Var) (e : Expr) : Build (Option Var) := do
  let .app f b := e | return none
  let n := f.getAppFn.constName?.getD .anonymous
  let arity := e.getAppNumArgs
  let is (f : Name) (k : Nat) := f == n && arity == k
  if is ``Neg.neg 3 && (← isDefEq f Ctx.neg) then
    return some (← neg (← recurs b))
  if is ``Inv.inv 3 && (← isDefEq f Ctx.inv) then
    return some (← inv (← recurs b))
  if is ``abs 4 && (← isDefEq f Ctx.abs) then
    let y ← recurs b
    let z ← aliasNode (mkApp Ctx.abs y.e) (← mx y (← neg y)) delay(rule ``abs_eq #[y.e])
    postNN z delay(rule ``abs_nn #[y.e])
    return some z
  if is ``K.sqrt 2 && (← isDefEq f (rule ``K.sqrt #[])) then
    return some (← sqrt (← recurs b))
  if is ``Nat.cast 3 then
    let some k ← nat? b | return none
    return ← cast? e k
  let .app g a := f | return none
  if (is ``HAdd.hAdd 6 || is ``Add.add 4) && (← isDefEq g Ctx.add) then
    let x ← recurs a
    let y ← recurs b
    if let .neg y' ← op y then discard <| delta x y'
    return some (← add x y)
  if (is ``HMul.hMul 6 || is ``Mul.mul 4) && (← isDefEq g Ctx.mul) then
    return some (← mul (← recurs a) (← recurs b))
  if is ``Max.max 4 && (← isDefEq g Ctx.maximum) then
    return some (← mx (← recurs a) (← recurs b))
  if (is ``HPow.hPow 6 || is ``Pow.pow 5) && (← isDefEq g Ctx.pow) then
    let some k ← nat? b | return none
    if k ≤ 10000 then return some (← power (← recurs a) k)
  if (is ``HSub.hSub 6 || is ``Sub.sub 4) && (← isDefEq g Ctx.sub) then
    let x ← recurs a
    let y ← recurs b
    return some (← aliasNode (mkApp2 Ctx.sub x.e y.e)
      (← delta x y) delay(rule ``sub_eq #[x.e, y.e]))
  if (is ``HDiv.hDiv 6 || is ``Div.div 4) && (← isDefEq g Ctx.div) then
    let x ← recurs a
    let y ← recurs b
    return some (← aliasNode (mkApp2 Ctx.div x.e y.e)
      (← mul x (← inv y)) delay(rule ``div_eq #[x.e, y.e]))
  if is ``Min.min 4 && (← isDefEq g Ctx.minimum) then
    let x ← recurs a
    let y ← recurs b
    let z ← neg (← mx (← neg x) (← neg y))
    return some (← aliasNode (mkApp2 Ctx.minimum x.e y.e)
      z delay(rule ``min_eq #[x.e, y.e]))
  if is ``OfNat.ofNat 3 then
    if let some k := a.rawNatLit? then return ← numeral? e k
  if is ``OfScientific.ofScientific 5 then
    if let .app hd m := g then
      if ← isDefEq hd Ctx.sci then return ← sci? m a b
  return none

partial def parse (hook : Hook) (x : Expr) : Build Var := withIncRecDepth do
  checkSystem "brace"
  let e := x.headBeta.consumeMData
  if let some x ← lookup e then return x
  let y ← visit e
  modify fun s => { s with memo := s.memo.insert e y }
  return y
where
  visit (e : Expr) : Build Var := do
    if let some v ← primitive? (parse hook) e then return v
    if let .letE _ _ v b _ := e.getAppFn then
      return ← parse hook (mkAppN (b.instantiate1 v) e.getAppArgs)
    if let some (next, pf?) ← hook e then
      let y ← parse hook next
      if let some pf := pf? then aliasNode e y (Thunk.pure pf) else pure y
    else atom e

inductive Rel | le | lt | eq | ne

inductive Clause where
  | both (p q : Expr)
  | rel (r : Rel) (x y : Var)

def clause (hook : Hook) (p : Expr) : Build Clause := do
  let p := p.headBeta.consumeMData
  let view : Option (Rel × Expr × Expr × Expr) :=
    p.le?.map (.le, ·) <|> p.lt?.map (.lt, ·) <|> p.eq?.map (.eq, ·) <|> p.ne?.map (.ne, ·)
    <|> ((p.app4? ``GE.ge).map fun (t, _, x, y) => (.le, t, y, x))
    <|> ((p.app4? ``GT.gt).map fun (t, _, x, y) => (.lt, t, y, x))
  if let some (r, t, x, y) := view then
    unless ← isDefEq t (rule ``K #[]) do throwError "brace expects K, got {t}"
    let cmp := match r with
      | .le => mkApp2 Ctx.le x y
      | .lt => mkApp2 Ctx.lt x y
      | _ => p
    unless ← withDefault <| isDefEq p cmp do throwError "unexpected comparison: {p}"
    return .rel r (← parse hook x) (← parse hook y)
  if let some (a, b) := p.and? then return .both a b
  if let some (a, b) := (← withDefault <| whnf p).and? then return .both a b
  throwError "brace: unsupported proposition {p}"

partial def hint (hook : Hook) (p pf : Expr) : Build Unit := withIncRecDepth do
  checkSystem "brace"
  match ← clause hook p with
  | .both p q =>
    hint hook p (.proj ``And 0 pf)
    hint hook q (.proj ``And 1 pf)
  | .rel .le x y => edge x y (Thunk.pure pf)
  | .rel .lt x y => edge x y delay(rule ``weak #[x.e, y.e, pf])
  | .rel .ne .. => throwError "brace doesn't use ≠ hints"
  | .rel .eq x y =>
    tie x y (Thunk.pure pf)
    -- Also let differences on an atom follow this alias
    if let .atom ← op x then
      let bucket := (← get).atoms.getD x.e.getAppFn []
      if bucket.any (fun u => u.i == x.i) then
        modify fun s => { s with vars := s.vars.set! x.i (x, .aliasOf y (Thunk.pure pf)) }

def direct (x y : Box) : Option Proof := do
  let a ← x.hi
  let b ← y.lo
  guard (a.m.le b.m)
  some delay(chain true x.e b.m.e y.e (widen true x.e a b.m) b.pf.get)

def proveLe (x y d : Box) : Option Proof :=
  direct x y <|> d.nonpos.map fun pf => delay(rule ``done_le #[x.e, y.e, pf.get])

def proveLt (x y d : Box) : Option Proof :=
  d.neg.map fun pf => delay(rule ``done_lt #[x.e, y.e, pf.get])

def proveRel (r : Rel) (x y d : Box) (rev : Unit → Box) : Option Proof := do
  match r with
  | .le => proveLe x y d
  | .lt => proveLt x y d
  | .eq =>
    let a ← proveLe x y d
    let b ← proveLe y x (rev ())
    some delay(rule ``done_eq #[x.e, y.e, a.get, b.get])
  | .ne =>
    if let some a := proveLt x y d then some delay(rule ``done_ne #[x.e, y.e, a.get])
    else
      let b ← proveLt y x (rev ())
      some delay(rule ``done_gt #[x.e, y.e, b.get])

def interval (x : Box) : String := "[" ++ side x.lo ++ ", " ++ side x.hi ++ "]"
where
  side : Option Bound → String
    | none => "?"
    | some b =>
      let k := b.m.key
      let q := toString b.m.q
      if b.m.q == 0 || k == 0 then q else s!"{q}·({k.i}, {k.j}, {k.k})"

abbrev Claim := Row → Except MessageData Proof

partial def want (hook : Hook) (p : Expr) : Build Claim := withIncRecDepth do
  checkSystem "brace"
  match ← clause hook p with
  | .both p q =>
    let a ← want hook p
    let b ← want hook q
    return fun r => do
      let u ← a r
      let v ← b r
      return delay(mkApp4 (mkConst ``And.intro) p q u.get v.get)
  | .rel rel x y =>
    let d ← delta x y
    let d' ← match rel with
      | .le | .lt => pure d
      | .eq | .ne => delta y x
    return fun r =>
      let x := x.get r
      let y := y.get r
      let d := d.get r
      match proveRel rel x y d (fun _ => d'.get r) with
      | some pf => .ok pf
      | none => .error
          m!"brace failed on {p}\n  lhs: {interval x}\n  rhs: {interval y}\n  difference: {interval d}"

end

/-! ### Invocation -/

structure Seed where
  n : Nat
  e : Expr
  pf : Expr

section
variable [Ctx]

def seed (p? : Option Expr) (prev? : Option Expr) : MetaM Seed := do
  let some p := p?
    | return ⟨0, eOne, (prev?.map fun x => rule ``fillY #[x]).getD (rule ``fillX #[])⟩
  let type ← instantiateMVars (← inferType p)
  let head := if prev?.isSome then ``Below else ``Initial
  let some view ← withDefault <| whnfUntil type head | err type
  let a := view.getAppArgs
  unless a.size == (if prev?.isSome then 4 else 3) do err type
  unless ← isDefEq a[0]! Ctx.zoom do err type
  let some k ← nat? a[1]! | err type
  unless k.log2 < 40 do err type
  if let some prev := prev? then
    unless ← isDefEq a[2]! prev do err type
  return ⟨k, a.back!, p⟩
where
  err {α} (type : Expr) : MetaM α := throwError "brace: unexpected scale hypothesis {type}"

def buildNet (hook : Hook) (s : Array (Expr × Mark × Proof))
    (goal : Expr) (hs : Array Expr) : Build Claim := do
  start
  for (e, m, pf) in s do post (← parse hook e) m pf
  for h in hs do hint hook (← instantiateMVars (← inferType h)) h
  want hook goal

end

def solveCore (hook : Hook) (verbose : Bool)
    (goal : Expr) (seeds hints : Array Expr) : MetaM Expr := do
  if seeds.size > 3 then throwError "brace: at most three scales"
  let env ← ops (← synthInstance (mkConst ``Zoom))
  let x ← seed seeds[0]? none
  let y ← seed seeds[1]? (some x.e)
  let z ← seed seeds[2]? (some y.e)
  let args := #[lit x.n, lit y.n, lit z.n, x.e, y.e, z.e, x.pf, y.pf, z.pf]
  let ctx := { env with digits := x.n, base := rule ``basis args }
  let data := #[
    (x.e, ⟨⟨1, 0, 0⟩, 1⟩, delay(rule ``v_x args)),
    (y.e, ⟨⟨y.n, 1, 0⟩, 1⟩, delay(rule ``v_y args)),
    (z.e, ⟨⟨y.n*z.n, z.n, 1⟩, 1⟩, delay(rule ``v_z args))]
  let (claim, net) ← (@buildNet ctx hook (data.take seeds.size) goal hints).run {}
  -- Try without difference matching first
  let row ← @propagate ctx net 0 #[]
  if let .ok pf := claim row then return pf.get
  let n := net.jobs.size
  let (_, net) ← (@differences ctx).run net
  let row ← @propagate ctx net n row
  match claim row with
  | .ok pf => return pf.get
  | .error e =>
    unless verbose do throwError e
    let rows := row.toList.map fun c => m!"{interval c.box} : {c.box.e}"
    throwError "{MessageData.joinSep rows m!"\n"}\n{e}"

end Engine

open Lean Meta Elab Tactic

/-- Interface to the `brace` solver for extending its parser.
As with `brace`, `seeds` specify the scales and `hints` are proofs of premises.
See `Engine.Hook`. -/
public def solve (hook : Engine.Hook) (verbose : Bool)
    (goal : Expr) (seeds hints : Array Expr) : MetaM Expr :=
  withNewMCtxDepth <| withImplicit do
    let pf ← Engine.solveCore hook verbose (← instantiateMVars goal)
      (← seeds.mapM instantiateMVars) (← hints.mapM instantiateMVars)
    unless (← getPostponed).isEmpty do throwError "unsolved universe constraint"
    instantiateMVars pf

/-- Solve comparisons in K using interval bounds.

Syntax `brace [hints] hx hy hz`. Hints optional; no hypotheses used
automatically. Zero to three scale specifications, in order:

* `hx : Brace.Initial n x` (`0 < x ≤ 10⁻ⁿ`)
* `hy : Brace.Below m x y` (`0 < y ≤ x^m`)
* `hz : Brace.Below k y z` (`0 < z ≤ y^k`)

with natural-number literals n, m, k. `brace !` (space before `!`)
for more verbose bounds on failure; triples there represent exponents in
the bases x, y/x^m, z/y^k.

The goal and hints can use equality, inequalities and conjunctions
(including `Icc`). Strict inequalities in hints treated as non-strict.
As goals also `≠`.

```lean
open ADS.ZoomCalc
variable [Zoom] (x y a b c d : K)

example (h : x ∈ Set.Icc 0.1 2.5) :
    -x^2 ∈ Set.Icc (-6.25) (-0.01) := by
  brace [h]

example (hx : Brace.Initial 10 x) (hy : Brace.Below 2 x y)
    (h : |a-c| ≤ x^8 ∧ |c| ≤ x^3)
    (g : |b-d| ≤ 2/y ∧ 2 ≤ d ∧ d ≤ 3) :
    |a*b-c*d| ≤ 1e-15*x/y := by
  brace [h, g] hx hy
```

Processes basic arithmetic, powers by natural literals up to 10000,
min/max/abs and K.sqrt. Other atoms identified by head and defeq with
instances transparency. Tries to propagate bounds on differences along
structurally similar expressions; can use an equality with atomic left side
as a definition for this purpose.

Heuristic. Best with bounds phrased using monomials, or expressions
already enclosed in intervals with such endpoints. May miss useful
comparisons or cancellations; doesn't do LP, algebraic normalization
or general tracking of correlations. Only tracks one interval per node,
even in the presence of incomparable bounds (ties broken heuristically,
favoring higher powers of the last scale, etc.). Limits propagation depth,
size of exponents, digits of coefficients, etc. -/
scoped syntax &"brace" (" !")? (" [" term,* "]")? (ppSpace colGt term:max)* : tactic

elab_rules : tactic
| `(tactic| brace $[!%$verbose]? $[[$hs,*]]? $seeds*) => do
  closeMainGoalUsing `brace fun goal _ => do
    let seeds ← seeds.mapM (elabTerm · none)
    let hints ← (hs.map (·.getElems) |>.getD #[]).mapM (elabTerm · none)
    solve (fun _ => pure none) verbose.isSome goal seeds hints

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Brace
