module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Embroidery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Lie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Core

/-!
# Cusp transfers

A `Pin` is a rational tangent scaling all cusp values of the Eichler
integral into periods. A `Comb` adds an integral functional on those
periods, with a prescribed sign.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param

open Common Modular Modular.Auto
open Filter _root_.Matrix Matrix
open Nat (Primes)
open scoped Topology UpperHalfPlane Real ComplexConjugate OnePoint

structure Pin (E : EC ℚ) where
  v : E.Lie
  nonzero : v ≠ 0
  period (u) : E.bob u • E.lieExtend ℂ v ∈ E.betti

namespace Pin

theorem nonempty (E : EC ℚ) : Nonempty (Pin E) := by
  obtain ⟨v, hv, p⟩ := E.spindle
  exact ⟨v, hv, p⟩

variable {E : EC ℚ} (c : Pin E)

def purl : ℂ →ₗ[ℂ] E.LieOver ℂ :=
  LinearMap.toSpanSingleton _ _ (E.lieExtend ℂ c.v)

theorem purl_apply (z) : c.purl z = z • E.lieExtend ℂ c.v := rfl

theorem purl_surjective : Function.Surjective c.purl := by
  have hv : E.lieExtend ℂ c.v ≠ 0 := fun h => c.nonzero (E.lieExtend_injective ℂ
    (h.trans (map_zero _).symm))
  exact (finrank_eq_one_iff_of_nonzero' _ hv).mp
    (E.finrank_lieOver_eq.trans E.dim_eq_one)

theorem exp_purl (r : ℚ →+* ℂ) (u) : E.expB r (c.purl (E.bob u)) = 0 := by
  rw [Subsingleton.elim r (algebraMap ℚ ℂ), E.expB_algebraMap]
  exact c.period u

/-- Period displacement, oriented from the cusp to infinity. -/
def shockVec (u : OnePoint ℚ) : E.cofShape → ℤ :=
  -(E.exists_perZ _ (c.exp_purl (algebraMap ℚ ℂ) u)).choose

theorem shockVec_per (u) : E.perZ (c.shockVec u) = -c.purl (E.bob u) := by
  rw [shockVec, map_neg, (E.exists_perZ _ (c.exp_purl (algebraMap ℚ ℂ) u)).choose_spec]

def drumVec (γ : Mob) : E.cofShape → ℤ :=
  c.shockVec (GQ.int γ • ↑(0 : ℚ)) - c.shockVec (GQ.int γ • ∞)

def strokeVec {R : ℕ} (x : ZMod R) : E.cofShape → ℤ :=
  c.shockVec (x.val / R : ℚ)

end Pin

structure Comb (E : EC ℚ) extends Pin E where
  y : E.cofShape → ℤ
  good : y ≠ 0
  e : ℤ
  sign : e ^ 2 = 1
  law : E.cof.conj *ᵥ y = e • y

namespace Comb

variable {E : EC ℚ} (c : Comb E)

def tone : ℂ →ₗ[ℝ] ℝ :=
  (E.sheer c.y).comp (c.purl.restrictScalars ℝ)

theorem tone_apply (z) : c.tone z = E.sheer c.y (c.purl z) := rfl

theorem tone_nonzero : c.tone ≠ 0 := by
  intro h
  apply E.sheer_ne_zero c.good
  ext x
  obtain ⟨z, rfl⟩ := c.purl_surjective x
  rw [← tone_apply, h]
  rfl

/-- Opposite to input sign. -/
def η := -c.e

theorem η_sq : c.η ^ 2 = 1 := by rw [η, even_two.neg_pow, c.sign]

theorem tone_reflect (z : ℂ) :
    c.tone (conj z) = c.η * c.tone z := by
  have h := E.sheer_conj c.y (c.purl z)
  rw [Pin.purl_apply, GS.smul_smul_lie, GS.smul_lieExtend, c.law, map_zsmul,
    LinearMap.smul_apply, zsmul_eq_mul] at h
  rw [η, Int.cast_neg, neg_mul]
  exact h

def shock (u : OnePoint ℚ) : ℤ := c.y ⬝ᵥ (E.luff *ᵥ c.shockVec u)

theorem shock_pair (u) : c.y ⬝ᵥ (E.luff *ᵥ c.shockVec u) = c.shock u := rfl

theorem shock_cast (u) : (c.shock u : ℝ) = -c.tone (E.bob u) := by
  rw [tone_apply, shock, ← E.sheer_perZ, Pin.shockVec_per, map_neg]

theorem tone_bob (u) : c.tone (E.bob u) = ((-c.shock u : ℤ) : ℝ) := by
  rw [Int.cast_neg, shock_cast, neg_neg]

@[simp] theorem shock_infty : c.shock ∞ = 0 := by
  apply Int.cast_injective (α := ℝ)
  simp [shock_cast, E.bob_infty]

theorem shock_reflect (u : ℚ) : c.shock (-u : ℚ) = c.η * c.shock u := by
  apply Int.cast_injective (α := ℝ)
  simp [shock_cast, E.bob_reflect, tone_reflect]

def stroke {R : ℕ} (x : ZMod R) : ℤ :=
  c.shock (x.val / R : ℚ)

variable {R : ℕ} [NeZero R]

theorem stroke_val (k : ℤ) (x : ZMod R) (h : (k : ZMod R) = x) :
    c.stroke x = c.shock (k / R : ℚ) := by
  apply Int.cast_injective (α := ℝ)
  rw [stroke, shock_cast, shock_cast, E.bob_val k x h]

theorem stroke_neg (x : ZMod R) :
    c.stroke (-x) = c.η * c.stroke x := by
  rw [c.stroke_val (-x.val) (-x) (by simp), Int.cast_neg, Int.cast_natCast,
    neg_div, c.shock_reflect]
  rfl

theorem shock_gamma {γ : Mob} (h : γ ∈ CongruenceSubgroup.Gamma0 E.conductor)
    (u : OnePoint ℚ) :
    c.shock (GQ.int γ • u) = c.shock u + c.shock (GQ.int γ • ∞) := by
  apply Int.cast_injective (α := ℝ)
  rw [shock_cast, Int.cast_add, shock_cast, shock_cast, E.bob_gamma h, map_add,
    neg_add]

theorem shock_period (u : ℚ) (k : ℤ) :
    c.shock (u + k : ℚ) = c.shock u := by
  apply Int.cast_injective (α := ℝ)
  rw [shock_cast, shock_cast, E.bob_period]

def drum (γ : Mob) : ℤ :=
  c.shock (GQ.int γ • ↑(0 : ℚ)) - c.shock (GQ.int γ • ∞)

theorem drum_pair (γ) : c.y ⬝ᵥ (E.luff *ᵥ c.drumVec γ) = c.drum γ := by
  rw [Pin.drumVec, mulVec_sub, dotProduct_sub, shock_pair, shock_pair]
  rfl

omit [NeZero R] in
theorem stroke_pair (a : ZMod R) : c.y ⬝ᵥ (E.luff *ᵥ c.strokeVec a) = c.stroke a := rfl

end Comb

/-! ### Recipes -/

/-- Style of parametrization. -/
inductive Style
  | square (γ : Mob)
  | plus {R : ℕ} [NeZero R] (a : ZMod R)

def Style.level : Style → ℕ
  | square _ => 1
  | @plus R _ _ => R

instance (t : Style) : NeZero t.level := by cases t <;> simp [Style.level] <;> infer_instance

def Style.Square : Style → Prop
  | square _ => True
  | plus _ => False

theorem Style.Square.level {t : Style} (h : t.Square) : t.level = 1 := by
  cases t
  · rfl
  · exact False.elim h

/-- Input to critical multiplier. -/
def Comb.tip {E} (c : Comb E) (t : Style) (u v : ℕ) : ℤ :=
  match t with
  | .square γ => c.drum γ
  | @Style.plus R _ a => c.stroke (a * (u : ZMod R) * (v : ZMod R)⁻¹)

def Pin.tipVec {E} (c : Pin E) (t : Style) (u v : ℕ) : E.cofShape → ℤ :=
  match t with
  | .square γ => c.drumVec γ
  | @Style.plus R _ a => c.strokeVec (a * (u : ZMod R) * (v : ZMod R)⁻¹)

theorem Comb.tip_pair {E} (c : Comb E) (t : Style) (u v : ℕ) :
    c.y ⬝ᵥ (E.luff *ᵥ c.tipVec t u v) = c.tip t u v := by
  cases t <;> simp [Pin.tipVec, tip, drum_pair, stroke_pair]

/-- Multiplicity of passage from rectangular basis to full level. -/
def knots (B : ℕ) : ℤ := Nat.card ((ZMod B)ˣ × ZMod B)

theorem knots_ne (B : ℕ) [NeZero B] : knots B ≠ 0 :=
  Int.natCast_ne_zero.mpr (Nat.card_pos.ne')

@[simp] theorem knots_one : knots 1 = 1 := by simp [knots]

namespace Comb
variable {E : EC ℚ} (c : Comb E)
variable {A : Type*} [CommRing A] (B : ℕ) (t : Style) (u v : ℕ)

/-- Critical multiplier, with inputs the two inverse character values. -/
def cross (x y : A) : A :=
  -(knots B : A) * (u ^ 2 * v ^ 2 * c.tip t 1 1 - u * x * v ^ 2 * c.tip t u 1 -
    u ^ 2 * v * y * c.tip t 1 v + u * x * v * y * c.tip t u v)

theorem map_cross {A' : Type*} [CommRing A'] (f : A →+* A') (x y : A) :
    f (c.cross B t u v x y) = c.cross B t u v (f x) (f y) := by simp [cross]

theorem tip_clean (hu : u ≡ 1 [MOD t.level]) (hv : v ≡ 1 [MOD t.level]) :
    c.tip t u v = c.tip t 1 1 := by
  cases t with
  | square => rfl
  | @plus R _ a =>
    rw [Style.level, ← ZMod.natCast_eq_natCast_iff] at hu hv
    simp [tip, hu, hv]

theorem cross_clean (hu : u ≡ 1 [MOD t.level]) (hv : v ≡ 1 [MOD t.level]) (x y : A) :
    c.cross B t u v x y = -(knots B : A) * c.tip t 1 1 * ((u ^ 2 - u * x) * (v ^ 2 - v * y)) := by
  rw [cross, c.tip_clean _ _ _ hu hv, c.tip_clean _ _ _ hu rfl, c.tip_clean _ _ _ rfl hv]
  ring

end Comb

/-! ### Level restrictions -/

structure Band (N R D : ℕ) : Prop where
  base : N ∣ D
  extra : R ∣ D

structure Split (B H D : ℕ) : Prop where
  level : D = B * H
  coprime : B.Coprime H

namespace Split
variable {B H D : ℕ} (s : Split B H D)

include s
theorem left : B ∣ D := ⟨_, s.level⟩
theorem right : H ∣ D := ⟨_, s.level.trans (mul_comm ..)⟩

end Split

structure Yard (N : ℕ) (t : Style) (B M D : ℕ) : Prop extends Split B M D where
  base : N ∣ D
  leftBase : B ∣ N
  rightExtra : t.level ∣ M
  small : t.Square → B = 1
  large : 1 < M

namespace Yard
variable {N B M D : ℕ} {t : Style} (s : Yard N t B M D)

include s in
theorem band : Band N t.level D := ⟨s.base, s.rightExtra.trans s.right⟩

theorem square (γ : Mob) (h : N ∣ D) (hd : 1 < D) :
    Yard N (.square γ) 1 D D :=
  ⟨⟨(one_mul D).symm, Nat.coprime_one_left _⟩, h, one_dvd _, one_dvd _, fun _ => rfl, hd⟩

include s in
theorem mul (k : ℕ) (hk : 0 < k) (h : B.Coprime k) :
    Yard N t B (M * k) (D * k) :=
  ⟨⟨by rw [s.level, mul_assoc], s.coprime.mul_right h⟩, dvd_mul_of_dvd_left s.base _,
    s.leftBase, dvd_mul_of_dvd_left s.rightExtra _, s.small,
    s.large.trans_le (Nat.le_mul_of_pos_right _ hk)⟩

end Yard

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param
