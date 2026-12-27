module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gaussian
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor

/-!
# The real circular field for simultaneous calibration

Its characters cover both the even Tate and odd Gaussian branches.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Glass

open NumberField BSD.Common

variable (p : Nat.Primes)

/-- Our finite quotient. -/
abbrev G := (ZMod p.val)ˣ

/-- Cyclotomic mod p times Gaussian. -/
def cut : GalAbs ℚ →* G p :=
  cycMod ℚ p.val *
    (Units.map (Int.castRingHom _).toMonoidHom).comp gaussChar

theorem cut_apply (g : GalAbs ℚ) :
    cut p g = if gaussChar g = 1 then cycMod ℚ p.val g else -cycMod ℚ p.val g := by
  rcases Int.units_eq_one_or (gaussChar g) with h|h
  · simp [cut, h]
  · simp only [cut, MonoidHom.mul_apply, MonoidHom.comp_apply, h,
      show (-1 : ℤˣ) ≠ 1 from by decide, ↓reduceIte]
    apply Units.ext
    simp

theorem card : Fintype.card (G p) = p.val - 1 := by
  rw [Fintype.card_units, ZMod.card]

theorem subsingleton (hp : p.val = 2) : Subsingleton (G p) := by
  rw [← Fintype.card_le_one_iff_subsingleton, card, hp]

theorem cut_isLocallyConstant : IsLocallyConstant (cut p) := by
  let f := cycMod ℚ p.val
  have h : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro g
    have h : IsOpen {σ | f (σ * g⁻¹) = 1} :=
      (cycMod_open_ker ℚ p.val).preimage (continuous_id.mul continuous_const)
    simpa only [map_mul, map_inv, mul_inv_eq_one] using! h
  let c : ℤˣ →* G p := Units.map (Int.castRingHom _).toMonoidHom
  exact h.mul (gaussChar_isLocallyConstant.comp c)

theorem cut_continuous [TopologicalSpace (G p)] : Continuous (cut p) :=
  (cut_isLocallyConstant p).continuous

theorem cut_openKer : IsOpen ((cut p).ker : Set (GalAbs ℚ)) :=
  (cut_isLocallyConstant p).isOpen_fiber 1

theorem cut_conj : cut p qbarConj = 1 := by
  rw [cut_apply, gaussChar_qbarConj, _root_.ite_eq_right (by decide), cycMod_qbarConj, neg_neg]

theorem cut_inertia (a : G p) : ∃ g ∈ (ratPlace p).inertia, cut p g = a := by
  by_cases hp : p.val = 2
  · have := subsingleton p hp
    exact ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩
  have h : (ratPlace p).inertia.map (cycMod ℚ p.val) = ⊤ := by
    suffices ∀ n : ℕ, ∀ [NeZero n], n = p.val ^ 1 →
        (ratPlace p).inertia.map (cycMod ℚ n) = ⊤ from this _ (pow_one _).symm
    rintro n _ rfl
    exact inertia_cycMod_prime_pow (ratPlace p) 1
  obtain ⟨g, hg, hga⟩ := (show a ∈ _ from h.symm ▸ Subgroup.mem_top a)
  exact ⟨g, hg, by rw [cut_apply, _root_.ite_eq_left (gaussChar_inertia (ratPlace p) hp hg), hga]⟩

theorem cut_surjective : Function.Surjective (cut p) := by
  intro a
  obtain ⟨g, -, h⟩ := cut_inertia p a
  exact ⟨g, h⟩

def K : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.fixedField (cut p).ker

theorem mem_K {p : Nat.Primes} {x : AlgebraicClosure ℚ} :
    x ∈ K p ↔ ∀ g, cut p g = 1 → g x = x :=
  IntermediateField.mem_fixedField_iff _ _

instance : NumberField (K p) :=
  have : FiniteDimensional ℚ (K p) := GalAbs.finite_fixedField _ (cut_openKer p)
  {}

instance : IsGalois ℚ (K p) :=
  IsGalois.of_fixedField_normal_subgroup (cut p).ker

/-- Val, with standard rational algebras. -/
@[expose] def incl : K p →ₐ[ℚ] AlgebraicClosure ℚ := (K p).val

theorem ker_eq : (GalAbs.quotient (incl p)).ker = (cut p).ker := by
  refine Eq.trans (b := (K p).fixingSubgroup) ?_
    (GalAbs.fixingSubgroup_fixedField _ (cut_openKer p))
  ext g
  rw [GalAbs.mem_quotient_ker, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.property⟩

private theorem exists_spin :
    ∃ e : G p ≃* Gal(K p/ℚ), ∀ g, e (cut p g) = GalAbs.quotient (incl p) g := by
  let q := (GalAbs.quotient (incl p)).toMonoidHom
  obtain ⟨e, he⟩ := BSD.exists_factor_of_surjective _ (cut_surjective p) q (ker_eq p).ge
  have h (g) : e (cut p g) = q g := DFunLike.congr_fun he.symm g
  have h₁ : Function.Injective e := by
    rw [injective_iff_map_eq_one e]
    intro a
    obtain ⟨g, rfl⟩ := cut_surjective p a
    rw [h]
    exact fun hg ↦ (ker_eq p).le hg
  have h₂ : Function.Surjective e := by
    intro σ
    obtain ⟨g, rfl⟩ := GalAbs.quotient_surjective (incl p) σ
    exact ⟨_, h g⟩
  exact ⟨MulEquiv.ofBijective e ⟨h₁, h₂⟩, h⟩

def spin : G p ≃* Gal(K p/ℚ) := (exists_spin p).choose

theorem spin_eq_quotient (g : GalAbs ℚ) :
    spin p (cut p g) = GalAbs.quotient (incl p) g :=
  (exists_spin p).choose_spec g

theorem spin_cut (g : GalAbs ℚ) (x : K p) :
    (spin p (cut p g) x : AlgebraicClosure ℚ) = g x := by
  rw [spin_eq_quotient]
  exact GalAbs.quotient_apply (incl p) g x

theorem finrank : Module.finrank ℚ (K p) = p.val - 1 := by
  rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_congr (spin p).toEquiv,
    Nat.card_eq_fintype_card, card]

open InfinitePlace

def arch : InfinitePlace (K p) := InfinitePlace.mk (qbarComplex.comp (incl p)).toRingHom

theorem arch_apply (x : K p) : arch p x = ‖qbarComplex x‖ := by rfl

instance : IsTotallyReal (K p) where
  isReal v := by
    obtain ⟨σ, rfl⟩ := exists_smul_eq_of_comap_eq (k := ℚ) (w := arch p) (w' := v)
      (Subsingleton.elim _ _)
    rw [isReal_smul_iff, arch, isReal_mk_iff]
    apply RingHom.ext
    intro x
    exact (qbarComplex_qbarConj x).symm.trans
      (congrArg qbarComplex (mem_K.mp x.property _ (cut_conj p)))

private theorem torsion_aux (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    Units.torsionOrder F = 2 := by
  have le : 2 ≤ Units.torsionOrder F :=
    Nat.le_of_dvd (Units.torsionOrder_pos F) (Units.even_torsionOrder F).two_dvd
  by_contra h
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Units.torsion F)
  have hu' : IsPrimitiveRoot ((u.val.val : 𝓞 F) : F) (Units.torsionOrder F) := by
    rw [IsPrimitiveRoot.iff_orderOf]
    refine (orderOf_injective (algebraMap (𝓞 F) F).toMonoidHom
      RingOfIntegers.coe_injective u.val.val).trans ?_
    rw [orderOf_units]
    exact (orderOf_injective (Units.torsion F).subtype Subtype.val_injective u).trans hu
  have := IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (lt_of_le_of_ne le (Ne.symm h)) hu'
  rw [← IsTotallyReal.finrank] at this
  exact (Module.finrank_pos (R := ℚ) (M := F)).ne' this

theorem torsionOrder : Units.torsionOrder (K p) = 2 := torsion_aux _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Glass
