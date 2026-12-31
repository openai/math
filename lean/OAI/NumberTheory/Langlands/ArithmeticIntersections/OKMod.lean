module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Tape cells over number rings

One finite cell of the ordinary tape in Paper 1, Part 5.
-/

@[expose] public section

noncomputable section

open NumberField Module

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable (K : Type) [Field K]

/-- The ring of integers modulo a rational modulus. -/
def OKMod (n : ℕ+) := 𝓞 K ⧸ Ideal.span {((n : ℕ) : 𝓞 K)}

namespace OKMod

variable (n : ℕ+)

instance : CommRing (OKMod K n) := by unfold OKMod; infer_instance

/-- Reduction map. -/
def mk : 𝓞 K →+* OKMod K n := Ideal.Quotient.mk _

theorem surjective_mk : Function.Surjective (mk K n) :=
  Ideal.Quotient.mk_surjective

variable {K n}

theorem mk_eq_zero {x : 𝓞 K} : mk K n x = 0 ↔ ((n : ℕ) : 𝓞 K) ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem mk_eq_mk {x y : 𝓞 K} : mk K n x = mk K n y ↔ ((n : ℕ) : 𝓞 K) ∣ x - y := by
  rw [← mk_eq_zero, map_sub, sub_eq_zero]

variable (K n) {A : Type*} [Semiring A]

/-- Descent. -/
def lift (f : 𝓞 K →+* A) (hn : (n : ℕ) = (0 : A)) : OKMod K n →+* A :=
  Ideal.Quotient.lift _ f (by
    intro x hx
    rcases Ideal.mem_span_singleton.mp hx with ⟨y, rfl⟩
    rw [map_mul, map_natCast, hn, zero_mul])

@[simp]
theorem lift_mk (f : 𝓞 K →+* A) (hn) (x) : lift K n f hn (mk K n x) = f x := rfl

@[simp]
theorem natCast_self : ((n : ℕ) : OKMod K n) = 0 := by
  rw [← map_natCast (mk K n), mk_eq_zero]

variable [NumberField K]

abbrev Index := Free.ChooseBasisIndex ℤ (𝓞 K)

/-- Coordinates with respect to the fixed integral basis. -/
def coord : 𝓞 K ≃ₗ[ℤ] (Index K → ℤ) := (RingOfIntegers.basis K).equivFun

theorem card_index : Nat.card (Index K) = finrank ℚ K := by
  rw [← RingOfIntegers.rank K, finrank_eq_card_basis (RingOfIntegers.basis K),
    Nat.card_eq_fintype_card]

variable {K}

theorem dvd_iff (x : 𝓞 K) : ((n : ℕ) : 𝓞 K) ∣ x ↔
    ∀ i, ((n : ℕ) : ℤ) ∣ coord K x i := by
  simp only [dvd_def, ← nsmul_eq_mul]
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [map_nsmul, Pi.smul_apply]
    exact ⟨_, rfl⟩
  · intro h
    choose y hy using h
    refine ⟨(coord K).symm y, (coord K).injective ?_⟩
    rw [map_nsmul, LinearEquiv.apply_symm_apply]
    exact funext hy

theorem mk_eq_iff (x y : 𝓞 K) : mk K n x = mk K n y ↔
    ∀ i, (coord K x i : ZMod n) = (coord K y i : ZMod n) := by
  simp only [mk_eq_mk, dvd_iff, map_sub, Pi.sub_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_sub, sub_eq_zero]

variable {n}

def reducedCoord (x : OKMod K n) (i : Index K) : ZMod n :=
  (coord K ((surjective_mk K n x).choose) i : ℤ)

theorem reducedCoord_mk (x : 𝓞 K) (i) :
    reducedCoord (mk K n x) i = coord K x i :=
  (mk_eq_iff n _ _).mp (surjective_mk K n (mk K n x)).choose_spec i

def assemble (a : Index K → ZMod n) : 𝓞 K :=
  (coord K).symm fun i => (a i).valMinAbs

variable (K n)

/-- Modulo-`n` coordinates. -/
def coordEquiv : OKMod K n ≃+ (Index K → ZMod n) where
  toFun := reducedCoord
  invFun := mk K n ∘ assemble
  left_inv x := by
    rcases surjective_mk K n x with ⟨x, rfl⟩
    rw [Function.comp_apply, mk_eq_iff]
    intro i
    rw [assemble, LinearEquiv.apply_symm_apply, ZMod.coe_valMinAbs, reducedCoord_mk]
  right_inv a := by
    funext i
    rw [Function.comp_apply, reducedCoord_mk, assemble, LinearEquiv.apply_symm_apply,
      ZMod.coe_valMinAbs]
  map_add' x y := by
    rcases surjective_mk K n x with ⟨x, rfl⟩
    rcases surjective_mk K n y with ⟨y, rfl⟩
    funext i
    rw [← map_add, Pi.add_apply, reducedCoord_mk, reducedCoord_mk, reducedCoord_mk,
      map_add, Pi.add_apply, Int.cast_add]

instance : Finite (OKMod K n) :=
  Finite.of_equiv _ (coordEquiv K n).symm.toEquiv

theorem card : Nat.card (OKMod K n) = (n : ℕ) ^ finrank ℚ K := by
  rw [Nat.card_congr (coordEquiv K n).toEquiv, Nat.card_fun, Nat.card_zmod, card_index]

@[simp] theorem coordEquiv_mk (x : 𝓞 K) (i) :
    coordEquiv K n (mk K n x) i = coord K x i :=
  reducedCoord_mk x i

variable {K n}

/-- Centered integer representative. -/
def rep (x : OKMod K n) : 𝓞 K := assemble (coordEquiv K n x)

@[simp]
theorem mk_rep (x : OKMod K n) : mk K n x.rep = x :=
  (coordEquiv K n).left_inv x

theorem coord_rep (x : OKMod K n) (i) :
    coord K x.rep i = (coordEquiv K n x i).valMinAbs := by
  rw [rep, assemble, LinearEquiv.apply_symm_apply]

theorem rep_bound (x : OKMod K n) (i) :
    coord K x.rep i * 2 ∈ Set.Ioc (-((n : ℕ) : ℤ)) ↑(n : ℕ) := by
  rw [coord_rep]
  exact ZMod.valMinAbs_mem_Ioc _

theorem rep_mk (x : 𝓞 K)
    (h : ∀ i, coord K x i * 2 ∈ Set.Ioc (-((n : ℕ) : ℤ)) ↑(n : ℕ)) :
    (mk K n x).rep = x := by
  apply (coord K).injective
  funext i
  rw [coord_rep, coordEquiv_mk, ZMod.valMinAbs_spec]
  exact ⟨rfl, h i⟩

@[simp]
theorem rep_zero : (0 : OKMod K n).rep = 0 := by
  apply (coord K).injective
  funext i
  rw [coord_rep, map_zero, map_zero, Pi.zero_apply, Pi.zero_apply, ZMod.valMinAbs_zero]

theorem rep_injective : Function.Injective (rep (K := K) (n := n)) :=
  Function.LeftInverse.injective mk_rep

end OKMod
end OAI.NumberTheory.Langlands.ArithmeticIntersections
