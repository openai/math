module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor

/-!
# The Gaussian ray field
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open scoped West

attribute [local instance 2000] AlgebraicClosure.instAlgebra
variable (p : Primes)

private abbrev basisField := IntermediateField.fixedField (ray p).ker

private theorem op : IsOpen ((ray p).ker : Set (GalAbs gField)) :=
  (lc_ray p).isOpen_fiber 1

/-- Extension of the Gaussian field (inside ℚbar) cut out by the mod p label character. -/
def rayField : IntermediateField gField Qa :=
  IntermediateField.comap gaussClosure (basisField p)

def rayEmb : rayField p →ₐ[gField] AlgebraicClosure gField :=
  gaussClosure.toAlgHom.comp (rayField p).val

theorem rayEmb_apply (x : rayField p) : rayEmb p x = gaussClosure x := by rfl

private def eqBasis : rayField p ≃ₐ[gField] basisField p :=
  let f : rayField p →ₐ[gField] basisField p :=
    (rayEmb p).codRestrict _ fun x => x.property
  AlgEquiv.ofBijective f ⟨f.injective, fun x => by
    obtain ⟨x, hx⟩ := x
    obtain ⟨x, rfl⟩ := gaussClosure.surjective x
    exact ⟨⟨x, hx⟩, rfl⟩⟩

instance : FiniteDimensional gField (rayField p) := by
  have : FiniteDimensional gField (basisField p) := GalAbs.finite_fixedField _ (op p)
  exact FiniteDimensional.of_injective (eqBasis p).toLinearMap (eqBasis p).injective

instance : IsGalois gField (rayField p) :=
  IsGalois.of_equiv_equiv (f := .refl _) (g := (eqBasis p).symm.toRingEquiv)
    (RingHom.ext fun x => ((eqBasis p).symm.commutes x).symm)

instance : NumberField (rayField p) where
  to_charZero := inferInstance
  to_finiteDimensional := FiniteDimensional.trans ℚ gField _

private theorem kernel : (GalAbs.quotient (rayEmb p)).ker = (ray p).ker := by
  ext σ
  rw [GalAbs.mem_quotient_ker]
  have e : (basisField p).fixingSubgroup = (ray p).ker :=
    GalAbs.fixingSubgroup_fixedField _ (op p)
  rw [← e, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x hx => by
    obtain ⟨x, rfl⟩ := gaussClosure.surjective x
    exact h ⟨x, hx⟩, fun h x => h _ x.property⟩

variable {p}

private theorem exists_spin (hp : p.val ≠ 2) :
    ∃ s : Gal(rayField p / gField) ≃* GLabel p,
      ∀ σ, s (GalAbs.quotient (rayEmb p) σ) = ray p σ := by
  obtain ⟨f, h⟩ := exists_factor_of_surjective _
    (GalAbs.quotient_surjective (rayEmb p)) (ray p) (kernel p).le
  have e σ : f (GalAbs.quotient (rayEmb p) σ) = ray p σ :=
    DFunLike.congr_fun h.symm σ
  refine ⟨MulEquiv.ofBijective f ⟨?_, ?_⟩, e⟩
  · refine (injective_iff_map_eq_one _).mpr fun x hx => ?_
    obtain ⟨σ, rfl⟩ := GalAbs.quotient_surjective (rayEmb p) x
    rw [e] at hx
    exact (kernel p).ge hx
  · intro x
    obtain ⟨σ, rfl⟩ := ray_surjective hp x
    exact ⟨_, e σ⟩

def spin (hp : p.val ≠ 2) : Gal(rayField p / gField) ≃* GLabel p :=
  (exists_spin hp).choose

theorem spin_quotient (hp : p.val ≠ 2) (σ) :
    spin hp (GalAbs.quotient (rayEmb p) σ) = ray p σ :=
  (exists_spin hp).choose_spec σ

theorem val_spin_symm (hp : p.val ≠ 2) {g : GalAbs ℚ} (hg : g ∈ gSub)
    (x : rayField p) :
    ((spin hp).symm (betaMod p g) x : Qa) = g x := by
  obtain ⟨g, rfl⟩ : ∃ σ, gaussGal σ = g := by
      change g ∈ gaussGal.range; rw [gaussGal_range]; exact hg
  apply gaussClosure.injective
  rw [← ray_apply, ← spin_quotient hp, MulEquiv.symm_apply_apply, gaussGal_apply]
  exact GalAbs.quotient_apply (rayEmb p) g x

variable (p)

theorem mem_rayField (x : Qa) :
    x ∈ rayField p ↔ ∀ g ∈ gSub, betaMod p g = 1 → g x = x := by
  change (∀ σ : (ray p).ker, σ.val (gaussClosure x) = gaussClosure x) ↔ _
  constructor
  · intro h g hg
    obtain ⟨σ, rfl⟩ : ∃ σ, gaussGal σ = g := by
      change g ∈ gaussGal.range; rw [gaussGal_range]; exact hg
    intro hs
    apply gaussClosure.injective
    rw [gaussGal_apply]
    exact h ⟨σ, hs⟩
  · rintro h ⟨σ, hσ⟩
    exact (gaussGal_apply σ x).symm.trans (congrArg gaussClosure (h _ (gaussGal_mem σ) hσ))

private theorem gal_mem (σ : GalAbs ℚ) (x : rayField p) :
    σ x ∈ rayField p := by
  rw [mem_rayField]
  intro g hg hb
  have h : (σ⁻¹ * g * (σ⁻¹)⁻¹) x = (x : Qa) := ((mem_rayField _ _).mp x.property) _
    ((gChar_eq_one _).mp (by simp [(gChar_eq_one _).mpr hg]))
    (by rw [betaMod_conjugate _ _ hg, hb, map_one])
  rw [inv_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h
  exact ((σ.apply_symm_apply _).symm.trans (congrArg σ h))

def rayGal (σ : GalAbs ℚ) : rayField p ≃+* rayField p where
  toFun x := ⟨σ x, gal_mem _ σ x⟩
  invFun x := ⟨σ⁻¹ x, gal_mem _ σ⁻¹ x⟩
  left_inv _ := Subtype.ext (σ.symm_apply_apply _)
  right_inv _ := Subtype.ext (σ.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul σ _ _)
  map_add' _ _ := Subtype.ext (map_add σ _ _)

theorem val_rayGal (σ : GalAbs ℚ) (x : rayField p) : (rayGal p σ x : Qa) = σ x := by rfl

def rayArch : rayField p →+* ℂ := qbarComplex.toRingHom.comp (rayField p).val.toRingHom

theorem rayArch_apply (x : rayField p) : rayArch p x = qbarComplex x := by rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
