module
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor

open IntermediateField
open Nat (Primes)

variable (q : Primes)

local instance : Fact q.val.Prime := ⟨q.prop⟩

def fullRoot : ℂ := Complex.exp (2 * Real.pi * Complex.I / q.val)

def fullField : IntermediateField ℚ ℂ := ℚ⟮fullRoot q⟯

theorem fullRoot_primitive : IsPrimitiveRoot (fullRoot q) q.val :=
  Complex.isPrimitiveRoot_exp _ q.prop.ne_zero

instance : IsCyclotomicExtension {q.val} ℚ (fullField q) := by
  -- As in Mathlib's IsPrimitiveRoot.intermediateField_adjoin_isCyclotomicExtension
  have h : IsIntegral ℚ (fullRoot q) := ((fullRoot_primitive q).isIntegral q.prop.pos).tower_top
  show IsCyclotomicExtension {q.val} ℚ ℚ⟮fullRoot q⟯.toSubalgebra
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic h.isAlgebraic]
  exact (fullRoot_primitive q).adjoin_isCyclotomicExtension ℚ

instance : IsGalois ℚ (fullField q) := IsCyclotomicExtension.isGalois {q.val} ..

instance : NumberField (fullField q) := by
  have := IsCyclotomicExtension.finiteDimensional {q.val} ℚ (fullField q)
  exact NumberField.of_module_finite ℚ _

/-- Automorphism to its exponent on the roots. -/
def fullAction : Gal(fullField q/ℚ) ≃* (ZMod q.val)ˣ :=
  IsCyclotomicExtension.autEquivPow _ (Polynomial.cyclotomic.irreducible_rat q.prop.pos)

def powers (n : ℕ) : Subgroup Gal(fullField q/ℚ) :=
  (powMonoidHom n).range.comap (fullAction q).toMonoidHom

instance (n : ℕ) : (powers q n).Normal := Subgroup.Normal.comap inferInstance _

def K (n : ℕ) : IntermediateField ℚ ℂ :=
  (fixedField (powers q n)).map (fullField q).val

instance (n : ℕ) : IsGalois ℚ (K q n) :=
  IsGalois.of_algEquiv ((fixedField (powers q n)).equivMap _)

def flatten (n : ℕ) : fixedField (powers q n) ≃ₐ[ℚ] K q n :=
  (fixedField (powers q n)).equivMap _

instance (n : ℕ) : NumberField (K q n) :=
  NumberField.of_ringEquiv _ _ (flatten q n).toRingEquiv

theorem K_mono {m n : ℕ} (h : m ∣ n) : K q m ≤ K q n := by
  obtain ⟨d, rfl⟩ := h
  apply map_mono
  apply fixedField_le
  rintro g ⟨a, ha⟩
  exact ⟨a ^ d, by simpa [← pow_mul, mul_comm d] using ha⟩

/-- Galois correspondence: quotient identified with the Galois group by restriction. -/
def identify (n : ℕ) :
    Gal(fullField q/ℚ) ⧸ powers q n ≃* Gal(K q n/ℚ) :=
  (IsGalois.normalAutEquivQuotient (powers q n)).trans (flatten q n).autCongr

/-- An even character of order `n`. `χ a` is the value at `a` in ℤ/`n`.
`χ.hom a` uses multiplicative notation for the target. -/
structure Character (n : ℕ) where
  hom : (ZMod q.val)ˣ →* Multiplicative (ZMod n)
  onto : Function.Surjective hom
  even : hom (-1) = 1

def cyclo (F : Type*) [Field F] [CharZero F] (n : ℕ) [NeZero n] :
    Gal(AlgebraicClosure F/F) →* (ZMod n)ˣ :=
  (modularCyclotomicCharacter (AlgebraicClosure F)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ n)).comp (MulSemiringAction.toRingAut _ _)

namespace Character
variable {q} {n : ℕ} (χ : Character q n)

instance : CoeFun (Character q n) fun _ => (ZMod q.val)ˣ → ZMod n :=
  ⟨fun χ a => (χ.hom a).toAdd⟩

/-- Reduction of a character. -/
def lower {m : ℕ} (h : m ∣ n) : Character q m where
  hom := (ZMod.castHom h (ZMod m)).toAddMonoidHom.toMultiplicative.comp χ.hom
  onto := by
    rw [MonoidHom.coe_comp]
    exact (show Function.Surjective _ from ZMod.castHom_surjective h).comp χ.onto
  even := by rw [MonoidHom.comp_apply, χ.even, map_one]

/-- The corresponding character on the absolute Galois group. -/
def abs : Gal(AlgebraicClosure ℚ/ℚ) →* Multiplicative (ZMod n) :=
  χ.hom.comp (cyclo ℚ q.val)

theorem hom_ker :
    χ.hom.ker = (powMonoidHom n).range := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_monoid_generator (α := (ZMod q.val)ˣ)
  have h : orderOf (χ.hom x) = n := by
    refine (orderOf_eq_card_of_forall_mem_zpowers ?_).trans (Nat.card_zmod n)
    intro y
    obtain ⟨u, rfl⟩ := χ.onto y
    obtain ⟨i, rfl⟩ := hx u
    exact ⟨(i : ℤ), by simp⟩
  apply le_antisymm
  · intro u hu
    obtain ⟨i, rfl⟩ := hx u
    rw [MonoidHom.mem_ker, map_pow, ← orderOf_dvd_iff_pow_eq_one, h] at hu
    obtain ⟨j, rfl⟩ := hu
    exact ⟨x ^ j, by rw [powMonoidHom_apply, ← pow_mul, mul_comm]⟩
  · rintro _ ⟨a, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow]
    change n • χ a = 0
    simp [nsmul_eq_mul]

theorem exists_κ :
    ∃ k : Gal(K q n/ℚ) ≃* Multiplicative (ZMod n),
      ∀ g : Gal(fullField q/ℚ), k (identify q n g) = χ.hom (fullAction q g) := by
  let f := χ.hom.comp (fullAction q).toMonoidHom
  have h : powers q n = f.ker := by
    unfold f powers
    rw [← χ.hom_ker]; rfl
  have hf : Function.Surjective f := by
    unfold f
    rw [MonoidHom.coe_comp]
    exact χ.onto.comp (fullAction q).surjective
  let e := (QuotientGroup.quotientMulEquivOfEq h).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)
  refine ⟨(identify q n).symm.trans e, fun g => ?_⟩
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rfl

/-- The identification induced by `χ` (chosen from the preceding existence
statement, which specifies all of its values). -/
def κ : Gal(K q n/ℚ) ≃* Multiplicative (ZMod n) := χ.exists_κ.choose

end Character

/-- Least positive p-th power nonresidue mod q (zero is a power). -/
def LeastNr (p : Primes) (b : ℕ) : Prop :=
  (∀ x : ZMod q.val, x ^ p.val ≠ b) ∧
    ∀ m : ℕ, m < b → ∃ x : ZMod q.val, x ^ p.val = m

def Character.Oriented {q p : Primes} (χ : Character q p.val) : Prop :=
  ∃ b u, LeastNr q p b ∧ (u.val : ZMod q.val) = b ∧ χ u = 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor
