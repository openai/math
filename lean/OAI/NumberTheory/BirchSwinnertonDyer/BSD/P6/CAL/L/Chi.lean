module
public import OAI.NumberTheory.BirchSwinnertonDyer.MulChar.Dirichlet
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.GaussSum

/-!
# The character modulo 7

For twisting the congruent curve and CM Galois action.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common

scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def chi : DirichletCharacter ℤ 7 := quadraticChar (ZMod 7)

theorem chi_isQuadratic : chi.IsQuadratic := quadraticChar_isQuadratic _

private theorem ne_two : ringChar (ZMod 7) ≠ 2 := by simp [ZMod.ringChar_zmod_n]

theorem chi_ne_one : chi ≠ 1 := quadraticChar_ne_one ne_two

theorem chi_prim : chi.IsPrimitive :=
  ((Fact.out : Nat.Prime 7).eq_one_or_self_of_dvd _ chi.conductor_dvd_level).resolve_left
    (fun h => chi_ne_one (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h))

theorem chi_sign {a : ZMod 7} (ha : a ≠ 0) : chi a = 1 ∨ chi a = -1 :=
  quadraticChar_dichotomy ha

@[simp] theorem chi_zero : chi 0 = 0 := quadraticChar_zero

@[simp] theorem chi_neg_one : chi (-1) = -1 := by
  rw [chi, quadraticChar_neg_one ne_two, ZMod.card]
  decide

theorem chi_neg (a : ZMod 7) : chi (-a) = -chi a := by
  rw [← neg_one_mul, map_mul, chi_neg_one, neg_one_mul]

@[simp] theorem chi_two : chi 2 = 1 :=
  (quadraticChar_one_iff_isSquare (by decide)).2 ⟨3,by decide⟩

@[simp] theorem chi_four : chi 4 = 1 :=
  (quadraticChar_one_iff_isSquare (by decide)).2 ⟨2,by decide⟩

@[simp] theorem chi_three : chi 3 = -1 := by
  rw [show (3:ZMod 7) = -4 by decide, chi_neg, chi_four]

@[simp] theorem chi_five : chi 5 = -1 := by
  rw [show (5:ZMod 7) = -2 by decide, chi_neg, chi_two]

@[simp] theorem chi_six : chi 6 = -1 := by
  rw [show (6:ZMod 7) = -1 by decide, chi_neg_one]

theorem chi_val (a : ZMod 7) :
    chi a = if a = 0 then 0 else if a = 1 ∨ a = 2 ∨ a = 4 then 1 else -1 := by
  have e : ∀ a : ZMod 7, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by decide
  rcases e a with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp +decide

local notation "Ω" => AlgebraicClosure ℚ

attribute [local instance high] AlgebraicClosure.instAlgebra

theorem exists_delta : ∃ d : Ω, d^2 = -7 ∧
    ∀ g : Gal(Ω/ℚ), g d = chi.geo g * d := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω 7
  let ψ := AddChar.zmodChar 7 hζ.pow_eq_one
  let i := Int.castRingHom Ω
  let χ := chi.ringHomComp i
  have hχ : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr chi_ne_one
  refine ⟨gaussSum χ ψ, ?_, fun g => ?_⟩
  · rw [gaussSum_sq hχ (chi_isQuadratic.comp i)
      (AddChar.zmodChar_primitive_of_primitive_root _ hζ)]
    simp [χ, ZMod.card]
  · let a := cycMod ℚ 7 g
    have eg : g (gaussSum χ ψ) = gaussSum χ (ψ.mulShift a) := by
      rw [gaussSum, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx : (ψ x)^7 = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        simp
      rw [map_mul, cycMod_spec g hx, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
        ZMod.natCast_zmod_val, AddChar.mulShift_apply]
      simp [χ, i, a]
    rw [eg, gaussSum_mulShift_eq, MulChar.inv_apply', MulChar.geo_apply]
    rw [Units.val_inv_eq_inv_val]
    rfl

/-- √(−7) in the algebraic closure. -/
def delta : Ω := (Classical.choose exists_delta)

theorem delta_sq : delta ^ 2 = -7 :=
  (Classical.choose_spec exists_delta).1

theorem delta_gal (g : Gal(Ω/ℚ)) : g delta = chi.geo g * delta :=
  (Classical.choose_spec exists_delta).2 g

theorem delta_eq_or (x : Ω) (hx : x ^ 2 = -7) : x = delta ∨ x = -delta :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans delta_sq.symm)

theorem delta_gal_of_sq (x : Ω) (hx : x ^ 2 = -7)
    (g : Gal(Ω/ℚ)) : g x = chi.geo g * x := by
  rcases delta_eq_or x hx with rfl|rfl <;> simp [delta_gal]

theorem delta_ne_zero : delta ≠ 0 := by
  intro e; have := delta_sq; rw [e] at this; norm_num at this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L
