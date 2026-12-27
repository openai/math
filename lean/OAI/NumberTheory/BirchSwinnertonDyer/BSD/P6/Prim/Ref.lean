module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Curve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.StarTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpMap

/-!
# The reference palette
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open Complex (I)
open scoped ComplexConjugate Analytic
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
variable (d d' : ℕ) [NeZero d] [NeZero d'] {K : Type} [RCLike K] in
theorem twist_flatExp (u : K) (h) (z : K) :
    twist d d' u h (flatExp (W d) K z) = flatExp (W d') K (u⁻¹ * z) := by
  rw [twist_apply, flatExp_def, flatExp_def]
  refine ((twistIso d d' u h).hom.app_exp _).trans ?_
  congr 1
  apply (dtOver (W d') K).injective
  rw [dtOver_twist]
  simp

section

variable {K : Type} [Field K] [Algebra ℚ K]

theorem dup_D : D 1 K + D 1 K = 0 := (dup_zero_E _).mpr (y_D ..)

variable {i : K} (hi : i ^ 2 = -1)

include hi in
omit [Algebra ℚ K] in
theorem fourth : (-i)^4 * (↑(1:ℕ):K)^2 = (↑(1:ℕ):K)^2 := by
  simp [show (-i)^4 = 1 from by rw [show 4=2*2 from rfl, pow_mul, neg_sq, hi]; ring]

def turn (hi : i ^ 2 = -1) : (E 1).pts K ≃+ (E 1).pts K :=
  twist 1 1 (-i) (fourth hi)

variable (P : (E 1).pts K)

@[simp] theorem x_turn : x (turn hi P) = -x P := by simp [turn, hi]

end

section
attribute [local instance] westPlate

theorem turn_flatExp (z : ℂ) :
    turn Complex.I_sq (flatExp (W 1) ℂ z) = flatExp (W 1) ℂ (I * z) := by
  rw [turn, twist_flatExp]; simp

theorem exists_flat_square :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, flatExp (W 1) ℂ (r * z) = 0 ↔ ∃ a, gArch a = z := by
  apply square_periods _ (continuous_flatExp ..) (flatExp_surjective _) _ _ _
    (D_ne _ _) dup_D
  · intro z h
    rw [← turn_flatExp, h, map_zero]
  · intro z h
    change flatExp (W 1) ℂ (waveConj z) = _
    rw [← map_flatExp _ _ Complex.continuous_conj]
    rcases (two_E _).mp h with h|h|h|h <;> simp [h]

end

namespace West

abbrev refPalette : Palette where
  toPlate := westPlate
  eqn := W 1
  eqn_a₁ := rfl
  eqn_a₂ := rfl
  eqn_a₃ := rfl
  Omega := exists_flat_square.choose
  Omega_pos := exists_flat_square.choose_spec.1
  periods := exists_flat_square.choose_spec.2

attribute [scoped instance] refPalette

@[scoped simp] theorem gA_ref : gA = -1 := rfl

@[scoped simp] theorem gB_ref : gB = 0 := rfl

@[scoped simp] theorem gRoot_ref : gRoot = I := gRoot_west

end West

open scoped West

theorem gQa_ref : gQa = iQbar := rfl

theorem gField_ref : gField = gaussian := rfl

theorem gSub_ref : gSub = gaussSub := rfl

theorem gChar_ref : gChar = gaussChar := by
  apply MonoidHom.ext; intro g
  by_cases hg : g ∈ gaussSub
  · exact ((gChar_eq_one _).mpr hg).trans ((gaussChar_eq_one _).mpr hg).symm
  · rw [(gChar_eq_neg _).mpr hg]
    exact ((Int.units_eq_one_or _).resolve_left ((gaussChar_eq_one g).not.mpr hg)).symm

theorem eqn_ref : eqn = W 1 := rfl

theorem turn_wave (z : ℂ) : turn Complex.I_sq (wave z) = wave (I * z) := by
  rw [wave_def, wave_def, turn_flatExp, mul_left_comm]

theorem wave_D : wave ((1 + I) / 2) = D 1 ℂ := by
  let z := (1 + I) / 2
  change wave z = _
  have h : turn Complex.I_sq (wave z) = wave z := by
    have : I * z = z - gArch 1 := by
      dsimp [z]; rw [map_one]; linear_combination Complex.I_sq / 2
    rw [turn_wave, this, map_sub, wave_gArch, sub_zero]
  have he := congrArg x h
  rw [x_turn] at he
  have hx : x (wave z) = 0 := by linear_combination -he / 2
  refine ((x_eq_zero _).mp hx).resolve_left ?_
  intro hw
  obtain ⟨a, ha⟩ := (wave_eq_zero _).mp hw
  have hb := congrArg Complex.re ha
  simp [z] at hb
  have : a.re * 2 = 1 := by
    exact_mod_cast (show (a.re : ℝ) * 2 = 1 by linarith)
  omega

variable {R : Type*} [CommRing R]

@[simp] theorem star_gI_ref : star (gI : Gauss R) = -gI := by simp [star_gI]

@[simp] theorem gI_sq_ref : (gI : Gauss R) ^ 2 = -1 := by simp [gI_sq]

theorem gNorm_ref (z : Gauss ℤ) : (gNorm z : ℤ) = z.re ^ 2 + z.im ^ 2 := by
  simp [gNorm_formula]

def gIU : (Gauss R)ˣ :=
  ⟨gI, -gI, by simp [← sq], by simp [← sq]⟩

@[simp] theorem val_gIU : (gIU : (Gauss R)ˣ).val = gI := rfl

@[simp] theorem gIU_sq : (gIU : (Gauss R)ˣ)^2 = -1 := Units.ext (by simp)

@[simp] theorem star_gIU : star (gIU : (Gauss R)ˣ) = -gIU := Units.ext (by simp)

@[simp] theorem inv_gIU : (gIU : (Gauss R)ˣ)⁻¹ = -gIU := Units.ext rfl

@[simp] theorem norm_gI : (gI : Gauss R).norm = 1 := by simp [gN_formula]

@[simp] theorem gN_gIU : gN (gIU : (Gauss R)ˣ) = 1 := Units.ext norm_gI

theorem gIU_ne_one [Nontrivial R] : (gIU : (Gauss R)ˣ) ≠ 1 := by
  intro e
  apply (one_ne_zero (α := R))
  simpa using congrArg QuadraticAlgebra.im (congrArg Units.val e)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
