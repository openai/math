module

public import OAI.Analysis.Nonarchimedean.MvBoundedSeries.Basic
public import OAI.Analysis.Nonarchimedean.IsometricRingEquiv

/-!
# Coefficient maps on bounded power series

The constant embedding, the constant coefficient and the action of a contractive
map on coefficients are all contractive ring homomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.MvBoundedSeries

open Filter
open scoped Topology

variable {σ R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

instance [NormOneLeOne R] : NormOneLeOne (MvBoundedSeries σ R) := ⟨norm_one_eq.trans_le norm_one_le⟩

theorem norm_X_le [NormOneLeOne R] (i : σ) :
    ‖(X i : MvBoundedSeries σ R)‖ ≤ 1 :=
  (norm_X_eq _).trans_le norm_one_le

/-- Constant embedding. -/
def C : R →+*₁ MvBoundedSeries σ R :=
  ⟨constantHom, fun a => (norm_constantHom a).le⟩

theorem constantHom_eq_C : (constantHom : R →+* MvBoundedSeries σ R) = C.toRingHom := rfl

theorem algebraMap_eq_C {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    algebraMap A (MvBoundedSeries σ R) a = C (algebraMap A R a) := rfl

theorem C_mul (a : R) (f : MvBoundedSeries σ R) : C a * f = a • f :=
  (Algebra.smul_def a f).symm

@[simp] theorem norm_C (a : R) : ‖(C a : MvBoundedSeries σ R)‖ = ‖a‖ := norm_constantHom a

theorem isometry_C : Isometry (C : R →+*₁ MvBoundedSeries σ R) :=
  (AddMonoidHomClass.isometry_iff_norm _).mpr norm_C

theorem C_injective : Function.Injective (C : R →+*₁ MvBoundedSeries σ R) := constantHom_injective

@[simp] theorem toSeries_C (a : R) :
    (C a : MvBoundedSeries σ R).toSeries = MvPowerSeries.C a := rfl

theorem coeff_C [DecidableEq σ] (d : σ →₀ ℕ) (a : R) :
    coeff d (C a : MvBoundedSeries σ R) = if d = 0 then a else 0 := coeff_constantHom d a

@[simp] theorem coeff_C_mul (d : σ →₀ ℕ) (a : R) (f : MvBoundedSeries σ R) :
    coeff d (C a * f) = a * coeff d f := by rw [C_mul, coeff_smul, smul_eq_mul]

@[simp] theorem coeff_mul_C (d : σ →₀ ℕ) (a : R) (f : MvBoundedSeries σ R) :
    coeff d (f * C a) = coeff d f * a := by rw [mul_comm, coeff_C_mul, mul_comm]

/-- Projection to the constant term. -/
def constantCoeff : MvBoundedSeries σ R →+*₁ R :=
  ⟨MvPowerSeries.constantCoeff.comp toSeriesHom, fun f =>
    norm_coeff_le f 0⟩

theorem coeff_zero_eq (f : MvBoundedSeries σ R) :
    coeff 0 f = constantCoeff f := rfl

@[simp] theorem constantCoeff_toSeries (f : MvBoundedSeries σ R) :
    MvPowerSeries.constantCoeff f.toSeries = constantCoeff f := rfl

@[simp] theorem constantCoeff_C (a : R) :
    constantCoeff (C a : MvBoundedSeries σ R) = a := by
  classical
  rw [← coeff_zero_eq, coeff_C, ite_eq_left rfl]

@[simp] theorem constantCoeff_comp_C :
    constantCoeff.comp (C : R →+*₁ MvBoundedSeries σ R) =
      .id R := ContractiveHom.ext (constantCoeff_C (σ := σ))

@[simp] theorem constantCoeff_X (i : σ) :
    constantCoeff (X i : MvBoundedSeries σ R) = 0 := by
  classical
  rw [← coeff_zero_eq, coeff_X, ite_eq_right (Ne.symm (by simp))]

@[simp] theorem constantCoeff_smul {A : Type*} [CommSemiring A] [Algebra A R]
    (a : A) (f : MvBoundedSeries σ R) :
    constantCoeff (a • f) = a • constantCoeff f := rfl

@[simp] theorem constantCoeff_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    constantCoeff (algebraMap A (MvBoundedSeries σ R) a) = algebraMap A R a :=
  constantCoeff_C _

/-- Build a contracting homomorphism into the BoundedSeries algebra, from series data. -/
def mkHom {D : Type*} [SeminormedRing D] (f : D →+* MvPowerSeries σ R)
    (hb : ∀ a d, ‖MvPowerSeries.coeff d (f a)‖ ≤ ‖a‖)
    : D →+*₁ MvBoundedSeries σ R where
  toFun a := ⟨f a, ⟨_, hb a⟩⟩
  map_zero' := toSeries_injective (map_zero f)
  map_one' := toSeries_injective (map_one f)
  map_add' a b := toSeries_injective (map_add f a b)
  map_mul' a b := toSeries_injective (map_mul f a b)
  norm_le' a := norm_le_iff.mpr (hb a)

@[simp] theorem toSeries_mkHom {D : Type*} [SeminormedRing D]
    (f : D →+* MvPowerSeries σ R) (hb) (a) :
    (mkHom (σ := σ) f hb a).toSeries = f a := rfl

variable (φ : R →+*₁ S)

/-- Map coefficients. -/
def map : MvBoundedSeries σ R →+*₁ MvBoundedSeries σ S :=
  mkHom ((MvPowerSeries.map φ.toRingHom).comp toSeriesHom)
    fun f d => (φ.norm_le (coeff d f)).trans (norm_coeff_le f d)

@[simp] theorem toSeries_map (f : MvBoundedSeries σ R) :
    (map φ f).toSeries = MvPowerSeries.map φ.toRingHom f.toSeries := rfl

@[simp] theorem coeff_map (f : MvBoundedSeries σ R) (d) :
    coeff d (map φ f) = φ (coeff d f) := rfl

@[simp] theorem constantCoeff_map (f : MvBoundedSeries σ R) :
    constantCoeff (map φ f) = φ (constantCoeff f) := rfl

@[simp] theorem map_C (a : R) :
    map (σ := σ) φ (C a) = C (φ a) :=
  toSeries_injective (MvPowerSeries.map_C ..)

@[simp] theorem map_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    map (σ := σ) φ (algebraMap _ _ a) = C (φ (algebraMap _ _ a)) := map_C φ _

@[simp] theorem map_monomial (d) (a : R) :
    map (σ := σ) φ (monomial d a) = monomial d (φ a) :=
  toSeries_injective (MvPowerSeries.map_monomial ..)

@[simp] theorem map_X (i : σ) :
    map (σ := σ) φ (X i) = X i :=
  toSeries_injective (MvPowerSeries.map_X ..)

@[simp] theorem map_smulₛₗ (a : R) (f : MvBoundedSeries σ R) :
    map φ (a • f) = φ a • map φ f := by rw [← C_mul, map_mul, map_C, C_mul]

@[simp] theorem map_id : map (σ := σ) (ContractiveHom.id R) = .id _ := rfl

theorem map_comp (ψ : S →+*₁ T) :
    map (σ := σ) (ψ.comp φ) = (map ψ).comp (map φ) := rfl

variable {φ}

theorem map_injective (h : Function.Injective φ) :
    Function.Injective (map (σ := σ) φ) := by
  intro f g he
  ext d
  apply h
  rw [← coeff_map, ← coeff_map, he]

theorem isometry_map (h : Isometry φ) :
    Isometry (map (σ := σ) φ) := by
  rw [AddMonoidHomClass.isometry_iff_norm] at h ⊢
  intro f
  simp only [norm_eq, coeff_map, h]

/-- Map an isometric isomorphism. -/
def mapEquiv (φ : R ≃+*₁ S) : MvBoundedSeries σ R ≃+*₁ MvBoundedSeries σ S :=
  .ofHomInv (map φ.hom) (map φ.symm.hom)
    (by rw [← map_comp]; simp) (by rw [← map_comp]; simp)

@[simp] theorem mapEquiv_apply (φ : R ≃+*₁ S) (f : MvBoundedSeries σ R) :
    mapEquiv φ f = map φ.hom f := rfl

@[simp] theorem mapEquiv_symm (φ : R ≃+*₁ S) :
    (mapEquiv (σ := σ) φ).symm = mapEquiv φ.symm := rfl

end OAI.Analysis.Nonarchimedean.MvBoundedSeries
