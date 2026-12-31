module

public import OAI.Analysis.Langlands.Growth.World.TacticRules
public import OAI.Analysis.Langlands.Approx
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.NumberTheory.Langlands.UFrame.Real
public import OAI.NumberTheory.Langlands.UFrame.Round
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Normalization lemmas for different source types

We lift scalars to the ordered exponential field (`World`) before doing
any comparisons.
-/

@[expose] public section

namespace OAI.Analysis.Langlands.Growth

universe u v

structure SemiLift (w : World.{u}) where
  K : Type v
  [alg : CommSemiring K]
  [ord : LinearOrder K]
  [ordered : IsStrictOrderedRing K]
  f : K →+* w.K
  strict : StrictMono f

attribute [scoped instance] SemiLift.alg SemiLift.ord SemiLift.ordered

structure RingLift (w : World.{u}) where
  K : Type v
  [alg : CommRing K]
  [ord : LinearOrder K]
  [ordered : IsStrictOrderedRing K]
  f : K →+* w.K
  strict : StrictMono f

attribute [scoped instance] RingLift.alg RingLift.ord RingLift.ordered

structure FieldLift (w : World.{u}) where
  K : Type v
  [alg : Field K]
  [ord : LinearOrder K]
  [ordered : IsStrictOrderedRing K]
  f : K →+* w.K
  strict : StrictMono f

attribute [scoped instance] FieldLift.alg FieldLift.ord FieldLift.ordered

variable {w : World.{u}}

abbrev RingLift.semi (e : RingLift.{u, v} w) : SemiLift w := ⟨e.K, e.f, e.strict⟩

abbrev FieldLift.ring (e : FieldLift.{u, v} w) : RingLift w := ⟨e.K, e.f, e.strict⟩

def SemiLift.val (e : SemiLift.{u, v} w) (x : e.K) := e.f x

def natLift (w : World) : SemiLift w :=
  ⟨ℕ, Nat.castRingHom _, Nat.strictMono_cast⟩

def intLift (w : World) : RingLift w :=
  ⟨ℤ, Int.castRingHom _, Int.cast_strictMono⟩

def ratLift (w : World) : FieldLift w :=
  ⟨ℚ, Rat.castHom _, Rat.cast_strictMono⟩

/-!
Operation lemma binder convention:

* Instantiation parameters (world, lift).
* Source operands.
* Normalized operands.
* Proofs they match.

The RHS of the conclusion is the new normalized expression.
-/

namespace SemiLift

variable (e : SemiLift.{u, v} w)

lemma leaf (x : e.K) : e.val x = w.atom (e.val x) := rfl

lemma zero : e.val 0 = w.zro := map_zero e.f
lemma one : e.val 1 = w.one := map_one e.f

-- For numerals ≥ 2; ofNat is defeq to natCast.
lemma numeral (n : ℕ) : e.val (n : e.K) = w.nat n := map_natCast e.f _

lemma natCast (n : ℕ) (z : w.K) (h : (natLift w).val n = z) : e.val (n : e.K) = z :=
  (map_natCast e.f n).trans h

lemma add (x y : e.K) (a b : w.K) (hx : e.val x = a) (hy : e.val y = b) :
    e.val (x + y) = w.add a b := by
  subst a b
  exact map_add e.f x y

lemma mul (x y : e.K) (a b : w.K) (hx : e.val x = a) (hy : e.val y = b) :
    e.val (x * y) = w.mul a b := by
  subst a b
  exact map_mul e.f x y

lemma max' (x y : e.K) (a b : w.K) (hx : e.val x = a) (hy : e.val y = b) :
    e.val (max x y) = w.mx a b := by
  subst a b
  exact e.strict.monotone.map_max

lemma min' (x y : e.K) (a b : w.K) (hx : e.val x = a) (hy : e.val y = b) :
    e.val (min x y) = w.mn a b := by
  subst a b
  exact e.strict.monotone.map_min

lemma pow (x : e.K) (n : ℕ) (a b : w.K) (hx : e.val x = a) (hn : (natLift w).val n = b) :
    e.val (x ^ n) = w.rpow a b := by
  subst a b
  exact (map_pow e.f x n).trans (w.rpow_nat _ n).symm

lemma nsmul (n : ℕ) (x : e.K) (a b : w.K) (hn : (natLift w).val n = a) (hx : e.val x = b) :
    e.val (n • x) = w.mul a b := by
  rw [nsmul_eq_mul]
  exact e.mul _ _ _ _ (e.natCast n a hn) hx

end SemiLift

namespace RingLift

variable (e : RingLift.{u, v} w)

local notation "V" => e.semi.val

lemma intCast (n : ℤ) (z : w.K) (h : (intLift w).semi.val n = z) :
    V (n : e.K) = z :=
  (map_intCast e.f n).trans h

lemma neg (x : e.K) (a : w.K) (hx : V x = a) : V (-x) = w.neg a := by
  subst a
  exact map_neg e.f x

lemma sub (x y : e.K) (a b : w.K) (hx : V x = a) (hy : V y = b) :
    V (x - y) = w.sub a b := by
  subst a b
  exact map_sub e.f x y

lemma absVal (x : e.K) : V |x| = |V x| := by
  change e.f (max x (-x)) = max (e.f x) (-(e.f x))
  rw [e.strict.monotone.map_max, map_neg]

lemma abs' (x : e.K) (a : w.K) (hx : V x = a) : V |x| = w.mag a := by
  subst a
  exact e.absVal x

lemma zsmul (n : ℤ) (x : e.K) (a b : w.K) (hn : (intLift w).semi.val n = a) (hx : V x = b) :
    V (n • x) = w.mul a b := by
  rw [zsmul_eq_mul]
  exact e.semi.mul _ _ _ _ (e.intCast n a hn) hx

end RingLift

namespace FieldLift

variable (e : FieldLift.{u, v} w)
local notation "V" => e.ring.semi.val

lemma ratCast (q : ℚ) (z : w.K) (h : (ratLift w).ring.semi.val q = z) :
    V (q : e.K) = z :=
  (map_ratCast e.f q).trans h

lemma sci (m : ℕ) (s : Bool) (d : ℕ) :
    V (OfScientific.ofScientific m s d) = w.sci m s d :=
  map_nnratCast e.f (OfScientific.ofScientific m s d)

lemma inv (x : e.K) (a : w.K) (hx : V x = a) : V x⁻¹ = w.inv a := by
  subst a
  exact map_inv₀ e.f x

lemma div (x y : e.K) (a b : w.K) (hx : V x = a) (hy : V y = b) :
    V (x / y) = w.div a b := by
  subst a b
  exact map_div₀ e.f x y

lemma ipow (x : e.K) (n : ℤ) (a b : w.K) (hx : V x = a) (hn : (intLift w).semi.val n = b) :
    V (x ^ n) = w.rpow a b := by
  subst a b
  exact (map_zpow₀ e.f x n).trans (w.rpow_int _ n).symm

lemma qsmul (q : ℚ) (x : e.K) (a b : w.K) (hq : (ratLift w).ring.semi.val q = a)
    (hx : V x = b) : V (q • x) = w.mul a b := by
  rw [Rat.smul_def]
  exact e.ring.semi.mul _ _ _ _ (e.ratCast q a hq) hx

end FieldLift

namespace Plain

variable (w : World)

local notation "N" => SemiLift.val (natLift w)
local notation "Z" => SemiLift.val (RingLift.semi (intLift w))

lemma succ (n : ℕ) (a : w.K) (h : N n = a) : N n.succ = w.add a w.one := by
  subst a
  exact Nat.cast_succ n

lemma natSub (n m : ℕ) (a b : w.K) (h : N n = a) (g : N m = b) :
    N (n - m : ℕ) = w.mx (w.sub a b) w.zro := by
  subst a b
  change ((n - m : ℕ) : w.K) = max (n - (m : w.K)) 0
  rcases le_total m n with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]

lemma toNat (n : ℤ) (a : w.K) (h : Z n = a) :
    N n.toNat = w.mx a w.zro := by
  subst a
  change (n.toNat : w.K) = max (n : w.K) 0
  rw [← Int.cast_natCast, Int.toNat_eq_max, Int.cast_max, Int.cast_zero]

lemma natAbs (n : ℤ) (a : w.K) (h : Z n = a) :
    N n.natAbs = w.mag a := by
  subst a
  change (n.natAbs : w.K) = |(n : w.K)|
  simp

lemma negSucc (n : ℕ) (a : w.K) (h : N n = a) :
    Z (.negSucc n) = w.neg (w.add a w.one) := by
  subst a
  change (Int.negSucc n : w.K) = -(n + 1)
  simp

end Plain

/-! Lifting comparisons; extra hints about particular lifts. -/

lemma forward {p q : Prop} (e : p ↔ q) (h : p) : q := e.mp h

lemma forwardNot {p q : Prop} (e : p ↔ q) (h : ¬ p) : ¬ q := e.not.mp h

namespace SemiLift

variable (e : SemiLift.{u, v} w)
variable (x y : e.K) (a b : w.K) (hx : e.val x = a) (hy : e.val y = b)
include hx hy

lemma le : x ≤ y ↔ a ≤ b := by
  subst a b
  exact e.strict.le_iff_le.symm

lemma lt : x < y ↔ a < b := by
  subst a b
  exact e.strict.lt_iff_lt.symm

lemma eq : x = y ↔ a = b := by
  subst a b
  exact e.strict.injective.eq_iff.symm

end SemiLift

namespace RingLift

variable (e : RingLift.{u, v} w)

lemma leO_iff' (x y : e.K) : e.f x ≼ₙ e.f y ↔ x ≼ₙ y := by
  rw [leO_iff, leO_iff]
  refine exists_congr fun n => ?_
  have ab (x : e.K) : |e.f x| = e.f |x| := (e.absVal x).symm
  rw [← e.strict.le_iff_le (a := |x|), map_mul, map_natCast, ab, ab]

lemma ltO_iff' (x y : e.K) : e.f x ≺ₙ e.f y ↔ x ≺ₙ y := by
  rw [← not_leO, e.leO_iff', not_leO]

lemma limited_iff' (x : e.K) : Limited (e.f x) ↔ Limited x := by
  rw [Limited, ← map_one e.f, e.leO_iff']
  rfl

lemma inf_iff' (x : e.K) : Infinitesimal (e.f x) ↔ Infinitesimal x := by
  rw [Infinitesimal, ← map_one e.f, e.ltO_iff']
  rfl

lemma moderate_iff' (x y : e.K) : Moderate (e.f x) (e.f y) ↔ Moderate x y :=
  exists_congr fun n => by rw [← map_pow, e.leO_iff']

lemma powerGap_iff' (x y : e.K) : PowerGap (e.f x) (e.f y) ↔ PowerGap x y := by
  rw [← not_moderate, e.moderate_iff', not_moderate]

variable (x y : e.K) (a b : w.K) (hx : e.semi.val x = a) (hy : e.semi.val y = b)
include hx

lemma limited : Limited x ↔ Limited a := by
  subst a
  exact (e.limited_iff' x).symm

lemma infinitesimal : Infinitesimal x ↔ Infinitesimal a := by
  subst a
  exact (e.inf_iff' x).symm

lemma huge : Huge x ↔ Huge a := by
  have h : a = e.f x := hx.symm
  rw [Huge, Huge, h, ← map_one e.f, e.ltO_iff', ← map_zero e.f, e.strict.lt_iff_lt]

include hy

lemma leO : x ≼ₙ y ↔ a ≼ₙ b := by
  subst a b
  exact (e.leO_iff' x y).symm

lemma ltO : x ≺ₙ y ↔ a ≺ₙ b := by
  subst a b
  exact (e.ltO_iff' x y).symm

lemma moderate : Moderate x y ↔ Moderate a b := by
  subst a b
  exact (e.moderate_iff' x y).symm

lemma powerGap : PowerGap x y ↔ PowerGap a b := by
  subst a b
  exact (e.powerGap_iff' x y).symm

lemma negligible : Negligible x y ↔ Negligible a b := by
  subst a b
  change _ ↔ Negligible (e.f x) (e.f y)
  exact forall_congr' fun n => by rw [← map_pow, ← map_mul, e.inf_iff']

lemma subpower : Subpower x y ↔ Subpower a b := by
  subst a b
  exact (or_congr (e.limited_iff' _) (e.powerGap_iff' _ _)).symm

lemma nearEq : x ≈ₙ y ↔ w.Near a b := by
  subst a b
  change _ ↔ Infinitesimal (e.f x - e.f y)
  rw [← map_sub, e.inf_iff']
  rfl

lemma nearLE : x ≦ₙ y ↔ w.Faint a b := by
  subst a b
  change _ ↔ Infinitesimal (max (e.f x - e.f y) 0)
  rw [← map_sub, ← map_zero e.f, ← e.strict.monotone.map_max, e.inf_iff']
  rfl

end RingLift

namespace SemiLift

variable (e : SemiLift.{u, v} w)

def Bounded := ∀ x, Limited (e.val x)
def Separated := ∀ x y, e.val x < e.val y → w.Sep (e.val x) (e.val y)
def Discrete := ∀ x y : e.K, x < y → x + 1 ≤ y
def Nonnegative := ∀ x : e.K, 0 ≤ x
def Integral := ∀ x, w.Full (e.val x)

lemma boundedHint (h : e.Bounded) (x : e.K) (a : w.K) (hx : e.val x = a) :
    w.Loose 0 a ∧ w.Loose a 0 := by
  subst a
  exact (w.limited_cmp.mp (h x)).symm

lemma sepHint (h : e.Separated) (x y : e.K) (a b : w.K)
    (hx : e.val x = a) (hy : e.val y = b) :
    (a < b → w.Sep a b) ∧ (b < a → w.Sep b a) := by
  subst a b
  exact ⟨h x y, h y x⟩

lemma sepZeroHint (h : e.Separated) (x : e.K) (a : w.K) (hx : e.val x = a) :
    (a < 0 → w.Sep a 0) ∧ (0 < a → w.Sep 0 a) :=
  e.sepHint h x 0 a 0 hx e.zero

lemma stepHint (h : e.Discrete) (x y : e.K) (a b : w.K)
    (hx : e.val x = a) (hy : e.val y = b) :
    (a < b → w.plus a w.one ≤ b) ∧ (b < a → w.plus b w.one ≤ a) := by
  have main (x y) (g : e.f x < e.f y) : e.f x + 1 ≤ e.f y := by
    rw [← map_one e.f, ← map_add]
    exact e.strict.monotone (h _ _ (e.strict.lt_iff_lt.mp g))
  subst a b
  exact ⟨main x y, main y x⟩

lemma stepZeroHint (h : e.Discrete) (x : e.K) (a : w.K) (hx : e.val x = a) :
    (a < 0 → w.plus a w.one ≤ 0) ∧ (0 < a → w.one ≤ a) := by
  simpa only [World.plus, zero_add] using e.stepHint h x 0 a 0 hx e.zero

lemma nonnegativeHint (h : e.Nonnegative) (x : e.K) (a : w.K) (hx : e.val x = a) :
    0 ≤ a :=
  (e.le _ _ _ _ e.zero hx).mp (h x)

lemma fullHint (h : e.Integral) (x : e.K) (a : w.K) (hx : e.val x = a) :
    w.Full a := hx ▸ h x

end SemiLift

namespace RingLift

variable (e : RingLift.{u, v} w)

lemma bounded (h : Archimedean e.K) : e.semi.Bounded :=
  fun x => (e.limited_iff' x).mpr (limited_iff.mpr (exists_nat_ge |x|))

lemma separated (h : Archimedean e.K) : e.semi.Separated := by
  intro x y hxy bad
  have hp : 0 < y - x := sub_pos.mpr (e.strict.lt_iff_lt.mp hxy)
  have g := (e.nearLE y x _ _ rfl rfl).mpr bad
  rw [NearLE, max_eq_left hp.le, infinitesimal_iff, abs_of_pos hp] at g
  obtain ⟨n, hn⟩ := Archimedean.arch 1 hp
  rw [nsmul_eq_mul] at hn
  exact (g n).not_ge hn

end RingLift

namespace Plain

variable (w : World)

lemma natBounded : (natLift w).Bounded := fun n => limited_natCast n
lemma natDiscrete : (natLift w).Discrete := fun _ _ h => h
lemma natNonnegative : (natLift w).Nonnegative := Nat.zero_le
lemma natIntegral : (natLift w).Integral := fun n =>
  w.fullInt _ (show ℕ from n) (Int.cast_natCast n).symm

lemma intBounded : (intLift w).semi.Bounded := fun n => limited_intCast n
lemma intDiscrete : (intLift w).semi.Discrete := fun _ _ => Int.add_one_le_iff.mpr
lemma intIntegral : (intLift w).semi.Integral := fun n => w.fullInt _ n rfl

lemma ratBounded : (ratLift w).ring.semi.Bounded := fun n => limited_ratCast n
lemma ratSeparated : (ratLift w).ring.semi.Separated :=
  (ratLift w).ring.separated (show Archimedean ℚ by infer_instance)

end Plain

end OAI.Analysis.Langlands.Growth

/-! Standard-real inputs. -/

noncomputable section

namespace OAI.Analysis.Langlands.Growth

lemma exp_one_lt : Real.exp 1 < 3 := Real.exp_one_lt_three

lemma ln2_bounds : 9 < 13 * Real.log 2 ∧ 10 * Real.log 2 < 7 := by
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

def reals : World where
  K := ℝ
  exp := Real.exp
  log := Real.log
  rpow x y := x ^ y
  sqrt := Real.sqrt
  floor x := ⌊x⌋
  ceil x := ⌈x⌉
  exp_add := Real.exp_add
  exp_pos := Real.exp_pos
  exp_lt_exp := Real.exp_lt_exp
  tangent := Real.add_one_le_exp
  exp_one_lt := exp_one_lt
  log_zero := Real.log_zero
  exp_log := Real.exp_log_eq_abs
  rpow_def y h := Real.rpow_def_of_pos h y
  rpow_zero := Real.rpow_zero
  zero_rpow := Real.zero_rpow
  sq_sqrt _ := Real.sq_sqrt'
  ln2_bounds := ln2_bounds
  sqrt_nonneg := Real.sqrt_nonneg
  rpow_int := Real.rpow_intCast
  floor_bounds x := ⟨Int.floor_le x, Int.lt_floor_add_one x⟩
  ceil_bounds x := ⟨Int.le_ceil x, Int.ceil_lt_add_one x⟩

structure StdReal (w : World) where
  f : ℝ →+* w.K
  strict : StrictMono f
  exp_eq x : f (Real.exp x) = w.exp (f x)
  log_eq x : f (Real.log x) = w.log (f x)
  sqrt_eq x : f (Real.sqrt x) = w.sqrt (f x)
  rpow_eq x y : f (x ^ y) = w.rpow (f x) (f y)
  floor_eq x : (⌊x⌋ : w.K) = w.floor (f x)
  ceil_eq x : (⌈x⌉ : w.K) = w.ceil (f x)

def realStd : StdReal reals where
  f := RingHom.id ℝ
  strict := strictMono_id
  exp_eq _ := rfl
  log_eq _ := rfl
  sqrt_eq _ := rfl
  rpow_eq _ _ := rfl
  floor_eq _ := rfl
  ceil_eq _ := rfl

namespace StdReal

variable {w : World} (e : StdReal w)

abbrev field : FieldLift w := ⟨ℝ, e.f, e.strict⟩

local notation "V" => e.field.ring.semi.val

lemma bounded : e.field.ring.semi.Bounded := e.field.ring.bounded (inferInstanceAs (Archimedean ℝ))
lemma separated : e.field.ring.semi.Separated :=
  e.field.ring.separated (inferInstanceAs (Archimedean ℝ))

lemma exp (x : ℝ) (a : w.K) (h : V x = a) :
    V (Real.exp x) = w.exp a := by
  subst a
  exact e.exp_eq x

lemma log (x : ℝ) (a : w.K) (h : V x = a) :
    V (Real.log x) = w.log a := by
  subst a
  exact e.log_eq x

lemma sqrt (x : ℝ) (a : w.K) (h : V x = a) :
    V (Real.sqrt x) = w.sqrt a := by
  subst a
  exact e.sqrt_eq x

lemma rpow (x y : ℝ) (a b : w.K) (h : V x = a) (g : V y = b) :
    V (x ^ y) = w.rpow a b := by
  subst a b
  exact e.rpow_eq x y

lemma normReal (x : ℝ) (a : w.K) (h : V x = a) :
    V ‖x‖ = w.mag a := by
  rw [Real.norm_eq_abs]
  exact e.field.ring.abs' x a h

lemma floor (x : ℝ) (a : w.K) (h : V x = a) :
    (intLift w).semi.val ⌊x⌋ = w.floor a := by
  subst a
  exact e.floor_eq x

lemma nfloor (x : ℝ) (a : w.K) (h : V x = a) :
    (natLift w).val ⌊x⌋₊ = w.mx (w.floor a) w.zro :=
  Plain.toNat w _ _ (e.floor x a h)

lemma ceil (x : ℝ) (a : w.K) (h : V x = a) :
    (intLift w).semi.val ⌈x⌉ = w.ceil a := by
  subst a
  exact e.ceil_eq x

lemma nceil (x : ℝ) (a : w.K) (h : V x = a) :
    (natLift w).val ⌈x⌉₊ = w.mx (w.ceil a) w.zro :=
  Plain.toNat w _ _ (e.ceil x a h)

include e in
lemma natDiv (x y : ℕ) (a b : w.K) (h : (natLift w).val x = a) (g : (natLift w).val y = b) :
    (natLift w).val (x / y : ℕ) = w.floor (w.div a b) := by
  subst a b
  have q := e.floor_eq ((x : ℝ) / y)
  rw [Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv, Int.cast_natCast,
    map_div₀, map_natCast, map_natCast] at q
  exact q

end StdReal
end OAI.Analysis.Langlands.Growth

/-! The hyperreal setting for the tactic, and lifted source types. -/

namespace OAI.Analysis.Langlands.Growth.Hyper

open NumberTheory.Langlands

open Filter

universe u
variable {I : Type u} (U : UFrame I)

abbrev world : World where
  K := U.H ℝ
  exp := UFrame.Germ.exp
  log := UFrame.Germ.log
  rpow x y := x ^ y
  sqrt := UFrame.Germ.sqrt
  floor x := x.floor.intReal
  ceil x := x.ceil.intReal
  exp_add x y := by ultra with i; exact Real.exp_add _ _
  exp_pos x := by ultra with i; exact Real.exp_pos _
  exp_lt_exp := by ultra with i; exact fun _ _ => Real.exp_lt_exp
  tangent x := by ultra with i; exact Real.add_one_le_exp _
  exp_one_lt := by ultra with i; exact exp_one_lt
  log_zero := by ultra with i; exact Real.log_zero
  exp_log h := by ultra [h] with i hi; exact Real.exp_log_eq_abs hi
  rpow_def y h := by ultra [h] with i hi; exact Real.rpow_def_of_pos hi _
  rpow_zero x := by ultra with i; exact Real.rpow_zero _
  zero_rpow h := by ultra [h] with i hi; exact Real.zero_rpow hi
  sq_sqrt x := by ultra with i; exact Real.sq_sqrt'
  ln2_bounds := by ultra with i; exact ln2_bounds
  sqrt_nonneg x := by ultra with i; exact Real.sqrt_nonneg _
  rpow_int x n := by ultra with i; exact Real.rpow_intCast _ _
  floor_bounds x := by ultra with i; exact reals.floor_bounds _
  ceil_bounds x := by ultra with i; exact reals.ceil_bounds _

def stdReal : StdReal (world U) where
  f := U.stdHom
  strict := fun _ _ => U.std_lt.mpr
  exp_eq _ := rfl
  log_eq _ := rfl
  sqrt_eq _ := rfl
  rpow_eq _ _ := rfl
  floor_eq _ := rfl
  ceil_eq _ := rfl

abbrev extend (e : SemiLift.{0, 0} reals) : SemiLift (world U) where
  K := U.H e.K
  f := {
    toFun := U.map fun _ => e.f
    map_zero' := U.cls_eq.mpr (Eventually.of_forall fun _ => map_zero e.f)
    map_one' := U.cls_eq.mpr (Eventually.of_forall fun _ => map_one e.f)
    map_add' x y := by
      induction x using UFrame.Germ.ind; induction y using UFrame.Germ.ind
      exact U.cls_eq.mpr (Eventually.of_forall fun _ => map_add e.f _ _)
    map_mul' x y := by
      induction x using UFrame.Germ.ind; induction y using UFrame.Germ.ind
      exact U.cls_eq.mpr (Eventually.of_forall fun _ => map_mul e.f _ _) }
  strict := by
    intro x y
    induction x using UFrame.Germ.ind; induction y using UFrame.Germ.ind
    intro h
    exact (U.cls_lt _ _).mpr (((U.cls_lt _ _).mp h).mono fun _ hi => e.strict hi)

abbrev extendRing (e : RingLift.{0, 0} reals) : RingLift (world U) :=
  ⟨U.H e.K, (extend U e.semi).f, (extend U e.semi).strict⟩

abbrev extendField (e : FieldLift.{0, 0} reals) : FieldLift (world U) :=
  ⟨U.H e.K, (extendRing U e.ring).f, (extendRing U e.ring).strict⟩

lemma discrete (e : SemiLift.{0, 0} reals) (h : e.Discrete) : (extend U e).Discrete := by
  change ∀ x y : U.H e.K, x < y → x + 1 ≤ y
  ultra with i
  exact h

lemma nonnegative (e : SemiLift.{0, 0} reals) (h : e.Nonnegative) : (extend U e).Nonnegative := by
  change ∀ x : U.H e.K, 0 ≤ x
  ultra with i
  exact h

lemma integral (e : SemiLift.{0, 0} reals) (h : e.Integral) : (extend U e).Integral := by
  intro y x
  change U.H e.K at y
  change U.H ℝ at x
  induction y using UFrame.Germ.ind; induction x using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => h _ _)

/-- Inside `cls`, use a normalized external germ instead of taking its
representative as atomic. -/
lemma rep (e : SemiLift.{0, 0} reals) (x : U.H e.K) (a : (world U).K)
    (h : (extend U e).val x = a) :
    (extend U e).val (U.cls x.rep) = a := by rw [x.cls_rep]; exact h

/-! The eventual comparison is a germ comparison. -/

section
variable (e : SemiLift.{0, 0} reals) (x y : I → e.K)

lemma eventuallyEq :
    (∀ᶠ i in U.f, x i = y i) ↔ U.cls x = U.cls y := U.cls_eq.symm
lemma eventuallyLe :
    (∀ᶠ i in U.f, x i ≤ y i) ↔ U.cls x ≤ U.cls y := (U.cls_le _ _).symm
lemma eventuallyLt :
    (∀ᶠ i in U.f, x i < y i) ↔ U.cls x < U.cls y := (U.cls_lt _ _).symm
end

/-! Operation lemmas specific to the hyperreal setting. -/

-- Keep `world U` explicit, especially for the normalized expressions.
local notation "W" => world U
local notation "K" => World.K (world U)
local notation "N" => SemiLift.val (extend U (natLift reals))
local notation "Z" => SemiLift.val (extend U (RingLift.semi (intLift reals)))
local notation "Q" => SemiLift.val (extend U (RingLift.semi (FieldLift.ring (ratLift reals))))
local notation "V" => SemiLift.val
  (extend U (RingLift.semi (FieldLift.ring (StdReal.field realStd))))
local notation "S" => SemiLift.val
  (RingLift.semi (FieldLift.ring (StdReal.field (stdReal U))))

lemma stdNat (n : ℕ) (a : K) (h : (natLift W).val n = a) : N (U.std n) = a := h
lemma stdInt (n : ℤ) (a : K) (h : (intLift W).semi.val n = a) : Z (U.std n) = a := h
lemma stdRat (q : ℚ) (a : K) (h : (ratLift W).ring.semi.val q = a) : Q (U.std q) = a := h
lemma stdRealOp (x : ℝ) (a : K) (h : S x = a) : V (U.std x) = a := h

lemma natCast (e : SemiLift.{0, 0} reals) (n : U.H ℕ) (a : K) (h : N n = a) :
    (extend U e).val (U.map (fun _ => Nat.cast) n) = a := by
  subst a
  induction n using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => map_natCast e.f _)

lemma intCast (e : RingLift.{0, 0} reals) (n : U.H ℤ) (a : K) (h : Z n = a) :
    (extend U e.semi).val (U.map (fun _ => Int.cast) n) = a := by
  subst a
  induction n using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => map_intCast e.f _)

lemma ratCast (e : FieldLift.{0, 0} reals) (q : U.H ℚ) (a : K) (h : Q q = a) :
    (extend U e.ring.semi).val (U.map (fun _ => Rat.cast) q) = a := by
  subst a
  induction q using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => map_ratCast e.f _)

/-! Internal powers and scalar actions -/

lemma npow (e : SemiLift.{0, 0} reals) (x : U.H e.K) (n : U.H ℕ) (a b : K)
    (h : (extend U e).val x = a) (g : N n = b) :
    (extend U e).val (x ^ n) = (W).rpow a b := by
  subst a b
  induction x using UFrame.Germ.ind; induction n using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => e.pow _ _ _ _ rfl rfl)

lemma ipow (e : FieldLift.{0, 0} reals) (x : U.H e.K) (n : U.H ℤ) (a b : K)
    (h : (extend U e.ring.semi).val x = a) (g : Z n = b) :
    (extend U e.ring.semi).val (x ^ n) = (W).rpow a b := by
  subst a b
  induction x using UFrame.Germ.ind; induction n using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => e.ipow _ _ _ _ rfl rfl)

lemma nsmul (e : SemiLift.{0, 0} reals) (n : U.H ℕ) (x : U.H e.K) (a b : K)
    (g : N n = a) (h : (extend U e).val x = b) :
    (extend U e).val (n • x) = (W).mul a b := by
  subst a b
  induction n using UFrame.Germ.ind; induction x using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => e.nsmul _ _ _ _ rfl rfl)

lemma zsmul (e : RingLift.{0, 0} reals) (n : U.H ℤ) (x : U.H e.K) (a b : K)
    (g : Z n = a) (h : (extend U e.semi).val x = b) :
    (extend U e.semi).val (n • x) = (W).mul a b := by
  subst a b
  induction n using UFrame.Germ.ind; induction x using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => e.zsmul _ _ _ _ rfl rfl)

lemma qsmul (e : FieldLift.{0, 0} reals) (n : U.H ℚ) (x : U.H e.K) (a b : K)
    (g : Q n = a) (h : (extend U e.ring.semi).val x = b) :
    (extend U e.ring.semi).val (n • x) = (W).mul a b := by
  subst a b
  induction n using UFrame.Germ.ind; induction x using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => e.qsmul _ _ _ _ rfl rfl)

lemma realVal (x : U.H ℝ) : V x = x := by
  induction x using UFrame.Germ.ind
  rfl

lemma rpow (x y : U.H ℝ) (a b : K) (h : V x = a) (g : V y = b) :
    V (x ^ y) = (W).rpow a b := by
  subst a b
  rw [realVal, realVal, realVal]

lemma rpowStd (x : U.H ℝ) (y : ℝ) (a b : K) (h : V x = a) (g : S y = b) :
    V (x ^ y) = (W).rpow a b := by
  rw [← U.pow_std_eq]
  exact rpow U x (U.std y) a b h (stdRealOp U _ _ g)

lemma smulStd (x : ℝ) (y : U.H ℝ) (a b : K) (h : S x = a) (g : V y = b) :
    V (x • y) = (W).mul a b := by
  subst a b
  rw [realVal, realVal, U.real_smul_eq]
  rfl

lemma exp (x : U.H ℝ) (a : K) (h : V x = a) :
    V x.exp = (W).exp a := by
  subst a
  rw [realVal, realVal]

lemma log (x : U.H ℝ) (a : K) (h : V x = a) :
    V x.log = (W).log a := by
  subst a
  rw [realVal, realVal]

lemma sqrt (x : U.H ℝ) (a : K) (h : V x = a) :
    V x.sqrt = (W).sqrt a := by
  subst a
  rw [realVal, realVal]

-- The pointwise norm (not a norm on the hyperreals).
lemma normReal (x : U.H ℝ) (a : K) (h : V x = a) :
    V (U.map (fun _ => norm) x) = (W).mag a := by
  subst a
  rw [realVal, realVal]
  induction x using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => Real.norm_eq_abs _)

lemma natSub (x y : U.H ℕ) (a b : K) (h : N x = a) (g : N y = b) :
    N (x - y) = (W).mx ((W).sub a b) (W).zro := by
  subst a b
  induction x using UFrame.Germ.ind; induction y using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => Plain.natSub reals _ _ _ _ rfl rfl)

lemma natDiv (x y : U.H ℕ) (a b : K) (h : N x = a) (g : N y = b) :
    N (x / y) = (W).floor ((W).div a b) := by
  subst a b
  induction x using UFrame.Germ.ind; induction y using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => realStd.natDiv _ _ _ _ rfl rfl)

lemma succ (x : U.H ℕ) (a : K) (h : N x = a) :
    N (U.map (fun _ => Nat.succ) x) = (W).add a (W).one := by
  subst a
  induction x using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => Plain.succ reals _ _ rfl)

lemma toNat (x : U.H ℤ) (a : K) (h : Z x = a) :
    N (U.map (fun _ => Int.toNat) x) = (W).mx a (W).zro := by
  subst a
  induction x using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => Plain.toNat reals _ _ rfl)

lemma natAbs (x : U.H ℤ) (a : K) (h : Z x = a) :
    N (U.map (fun _ => Int.natAbs) x) = (W).mag a := by
  subst a
  induction x using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => Plain.natAbs reals _ _ rfl)

lemma negSucc (x : U.H ℕ) (a : K) (h : N x = a) :
    Z (U.map (fun _ => Int.negSucc) x) = (W).neg ((W).add a (W).one) := by
  subst a
  induction x using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => Plain.negSucc reals _ _ rfl)

lemma floor (x : U.H ℝ) (a : K) (h : V x = a) :
    Z x.floor = (W).floor a := by
  subst a
  induction x using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => realStd.floor _ _ rfl)

lemma nfloor (x : U.H ℝ) (a : K) (h : V x = a) :
    N x.nfloor = (W).mx ((W).floor a) (W).zro := by
  subst a
  induction x using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => realStd.nfloor _ _ rfl)

lemma ceil (x : U.H ℝ) (a : K) (h : V x = a) :
    Z x.ceil = (W).ceil a := by
  subst a
  induction x using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => realStd.ceil _ _ rfl)

lemma nceil (x : U.H ℝ) (a : K) (h : V x = a) :
    N x.nceil = (W).mx ((W).ceil a) (W).zro := by
  subst a
  induction x using UFrame.Germ.ind
  exact U.cls_eq.mpr (Eventually.of_forall fun _ => realStd.nceil _ _ rfl)

end OAI.Analysis.Langlands.Growth.Hyper

end
end
