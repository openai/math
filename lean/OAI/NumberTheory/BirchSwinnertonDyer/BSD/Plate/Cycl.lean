module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Conj

/-!
Changing embedded algebraic closure. Cyclotomic character for GalTag
coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Common

section Between

variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsAlgClosed Ω] [IsAlgClosed Ω']

theorem matchQbar (j : AlgebraicClosure ℚ →+* ℂ) :
    ∃ g : GalAbs ℚ, ∀ x, qbarComplex (g x) = j x := by
  let := qbarComplex.toRingHom.toAlgebra
  exact ⟨j.toRatAlgHom.restrictNormal' _, j.toRatAlgHom.restrictNormal_commutes _⟩

theorem exists_liftQbar (σ : Ω →+* ℂ) :
    ∃ i : AlgebraicClosure ℚ →+* Ω, ∀ x, σ (i x) = qbarComplex x := by
  have := σ.charZero
  let i : AlgebraicClosure ℚ →ₐ[ℚ] Ω := IsAlgClosed.lift
  obtain ⟨g,h⟩ := matchQbar (σ.comp i.toRingHom)
  exact ⟨(i.comp g.symm.toAlgHom).toRingHom, fun x ↦ (h _).symm.trans
    (congrArg qbarComplex (g.apply_symm_apply x))⟩

/-- Lift of the fixed algebraic numbers through any embedding. -/
def liftQbar (σ : Ω →+* ℂ) : AlgebraicClosure ℚ →+* Ω :=
  (exists_liftQbar σ).choose

theorem apply_liftQbar (σ : Ω →+* ℂ) (x) :
    σ (liftQbar σ x) = qbarComplex x :=
  (exists_liftQbar σ).choose_spec x

/-- Change between embeddings, on the fixed copy of algebraic numbers. -/
def swapGal (σ τ : Ω →+* ℂ) : GalAbs ℚ :=
  (matchQbar (τ.comp (liftQbar σ))).choose

theorem swapGal_spec (σ τ : Ω →+* ℂ) (x) :
    qbarComplex (swapGal σ τ x) = τ (liftQbar σ x) :=
  (matchQbar _).choose_spec x

theorem swapGal_apply (σ τ : Ω →+* ℂ) {x : AlgebraicClosure ℚ} {y : Ω}
    (h : σ y = qbarComplex x) : qbarComplex (swapGal σ τ x) = τ y := by
  rw [swapGal_spec, σ.injective (h.trans (apply_liftQbar σ x).symm)]

theorem liftQbar_swapGal (σ τ : Ω →+* ℂ) (x) :
    liftQbar τ (swapGal σ τ x) = liftQbar σ x :=
  τ.injective ((apply_liftQbar ..).trans (swapGal_spec ..))

@[simp]
theorem swapGal_self (σ : Ω →+* ℂ) : swapGal σ σ = 1 := by
  ext x
  exact qbarComplex.injective ((swapGal_spec ..).trans (apply_liftQbar ..))

theorem swapGal_mul (σ τ υ : Ω →+* ℂ) :
    swapGal τ υ * swapGal σ τ = swapGal σ υ := by
  ext x
  apply qbarComplex.injective
  change qbarComplex _ = qbarComplex _
  rw [AlgEquiv.mul_apply, swapGal_spec, liftQbar_swapGal, swapGal_spec]

@[simp] theorem inv_swapGal (σ τ : Ω →+* ℂ) : (swapGal σ τ)⁻¹ = swapGal τ σ :=
  inv_eq_of_mul_eq_one_right ((swapGal_mul ..).trans (swapGal_self ..))

theorem swapGal_comp (i : Ω →+* Ω') (σ τ : Ω' →+* ℂ) :
    swapGal (σ.comp i) (τ.comp i) = swapGal σ τ := by
  ext x
  apply qbarComplex.injective
  change qbarComplex _ = qbarComplex _
  rw [swapGal_spec]
  exact (swapGal_apply _ _ (y := i (liftQbar (σ.comp i) x)) (apply_liftQbar (σ.comp i) x)).symm

theorem swapGal_qbar (g : GalAbs ℚ) :
    swapGal qbarComplex.toRingHom (qbarComplex.toRingHom.comp g.toAlgHom.toRingHom) = g := by
  ext x
  exact qbarComplex.injective (swapGal_apply _ _ (y := x) rfl)

theorem swapGal_conj (σ : Ω →+* ℂ) :
    swapGal σ ((starRingEnd ℂ).comp σ) = qbarConj := by
  ext x
  apply qbarComplex.injective
  change qbarComplex _ = qbarComplex _
  rw [swapGal_spec, RingHom.comp_apply, apply_liftQbar, qbarComplex_qbarConj]

theorem cycMod_swapGal (σ τ : Ω →+* ℂ) {n : ℕ} [NeZero n] {ζ : Ω}
    (h : ζ ^ n = 1) :
    τ ζ = σ ζ ^ (cycMod ℚ n (swapGal σ τ)).val.val := by
  obtain ⟨x,hx,he⟩ : ∃ x, x^n = 1 ∧ σ ζ = qbarComplex x := by
    obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) n
    obtain ⟨m,-,hm⟩ := (hw.map_of_injective qbarComplex.injective).eq_pow_of_pow_eq_one
      (show σ ζ ^ n = 1 by rw [← map_pow, h, map_one])
    exact ⟨w^m, by rw [pow_right_comm, hw.pow_eq_one, one_pow], by rw [map_pow]; exact hm.symm⟩
  rw [← swapGal_apply σ τ he, cycMod_spec _ hx, map_pow, he]

end Between


variable {A B : Type} [CommRing A] [CommRing B] {p : ℕ} [Fact p.Prime]

theorem neZero_ringChar (A : Type) [CommRing A] [Finite A] : NeZero (ringChar A) := by
  constructor
  intro h
  have : CharP A 0 := h ▸ inferInstanceAs (CharP A (ringChar A))
  have := CharP.charP_to_charZero A
  exact Infinite.not_finite (Finite.of_injective _ (Nat.cast_injective (R := A)))

attribute [local instance] neZero_ringChar

/-- Cyclotomic character with coefficients. -/
def cycl (A : Type) [CommRing A] [t : GalTag A] : GalAbs ℚ →* Aˣ := by
  cases t with
  | fin =>
    rename_i A _ _
    exact (Units.map (ZMod.castHom (dvd_refl (ringChar A)) A).toMonoidHom).comp (cycMod ℚ _)
  | z p => exact cyc ℚ ⟨p,Fact.out⟩
  | q p => exact (Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom).comp (cyc ℚ ⟨p,Fact.out⟩)

theorem cycl_padicInt :
    cycl ℤ_[p] = cyc ℚ ⟨p,Fact.out⟩ := rfl

theorem cycl_padic (g : GalAbs ℚ) :
    (cycl ℚ_[p] g).val = ((cycl ℤ_[p] g).val : ℚ_[p]) := rfl

theorem cycl_of_zmod [Finite A] {n : ℕ} [NeZero n]
    (f : ZMod n →+* A) (g : GalAbs ℚ) :
    (cycl A g).val = f (cycMod ℚ n g).val := by
  have h : ringChar A ∣ n := ringChar.dvd (by rw [← map_natCast f, CharP.cast_eq_zero, map_zero])
  change (ZMod.castHom (dvd_refl (ringChar A)) A) (cycMod ℚ _ g).val = _
  rw [cycMod_cast g h, ← RingHom.comp_apply]
  exact DFunLike.congr_fun (Subsingleton.elim _ f) _


theorem cycl_zmod (n : ℕ) [NeZero n] :
    cycl (ZMod n) = cycMod ℚ n :=
  MonoidHom.ext fun _ ↦ Units.ext (cycl_of_zmod (.id _) _)

private theorem map_cycl_aux (g : GalAbs ℚ) :
    ∀ (A B : Type) [CommRing A] [CommRing B] [GalTag A] [GalTag B] (f : A →+* B),
      f (cycl A g).val = (cycl B g).val := by
  apply GalTag.maps
  · intros; rename_i h₁ h₂; rw [RingHom.comp_apply, h₁, h₂]
  · intros; rfl
  · intro A B _ _ _ _ f
    let z := ZMod.castHom (dvd_refl (ringChar A)) A
    rw [cycl_of_zmod z g, cycl_of_zmod (f.comp z) g]
    rfl
  · intro p _ n
    rw [cycl_zmod]
    exact cyc_toZModPow _ ⟨p,Fact.out⟩ _
  · intros; rfl
  · intros; exact Subsingleton.elim ..

variable [GalTag A] [GalTag B]

@[simp] theorem map_cycl (f : A →+* B) (g : GalAbs ℚ) :
    f (cycl A g).val = (cycl B g).val :=
  map_cycl_aux g _ _ f


theorem unitsMap_cycl (f : A →+* B) (g : GalAbs ℚ) :
    Units.map f.toMonoidHom (cycl A g) = cycl B g :=
  Units.ext (map_cycl f g)

@[simp] theorem map_cycl_inv (f : A →+* B) (g : GalAbs ℚ) :
    f ((cycl A g)⁻¹).val = ((cycl B g)⁻¹).val := by
  rw [← map_inv, ← map_inv, map_cycl]

theorem map_cycl_pow (f : A →+* B) (g : GalAbs ℚ) (n : ℕ) :
    f ((cycl A g) ^ n).val = ((cycl B g) ^ n).val := by
  rw [← map_pow (cycl A), ← map_pow (cycl B), map_cycl]

theorem map_cycl_zpow (f : A →+* B) (g : GalAbs ℚ) (n : ℤ) :
    f ((cycl A g) ^ n).val = ((cycl B g) ^ n).val := by
  rw [← map_zpow, ← map_zpow, map_cycl]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
