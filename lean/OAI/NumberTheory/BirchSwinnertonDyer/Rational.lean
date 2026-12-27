module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Rationalizing p-adic modules

Interface using semilinear maps from ℤp to ℚp modules. This avoids
choosing or providing a ℤp action on the target.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

section

variable {R S A B : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommMonoid A] [AddCommMonoid B] [Module R A] [Module S B]
    [Module R B] [IsScalarTower R S B]

/-- Bundled as an ordinary linear map. -/
def LinearMap.overBase (f : A →ₛₗ[algebraMap R S] B) : A →ₗ[R] B where
  __ := f
  map_smul' r x := (f.map_smulₛₗ r x).trans (algebraMap_smul S r _)

@[simp] lemma LinearMap.overBase_apply (f : A →ₛₗ[algebraMap R S] B) (x : A) :
    f.overBase x = f x := rfl

end

namespace BSD.Common

variable {p : Nat.Primes} {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℤ_[p] A] [Module ℚ_[p] B]

/-- The target is obtained by inverting p. -/
structure InvertsP (f : A →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] B) : Prop where
  surj (y : B) : ∃ (n : ℕ) (x : A), f x = (p.val ^ n : ℕ) • y
  ker {x : A} : f x = 0 → ∃ n : ℕ, (p.val ^ n : ℕ) • x = 0

namespace InvertsP

open Module TensorProduct

variable {f : A →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] B}

lemma scalar_surj (c : ℚ_[p]) :
    ∃ (n : ℕ) (z : ℤ_[p]), algebraMap ℤ_[p] ℚ_[p] z = (p.val ^ n : ℕ) • c := by
  by_cases h : c = 0
  · exact ⟨0, 0, by simp [h]⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / ‖c‖ by positivity)
    (show ‖(p.val : ℚ_[p])‖ < 1 from Padic.norm_p_lt_one)
  refine ⟨n, ⟨(p.val ^ n : ℕ) • c, ?_⟩, rfl⟩
  rw [nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow]
  exact ((lt_div_iff₀ (by positivity)).mp hn).le

lemma surj_of_span (h : Submodule.span ℚ_[p] (Set.range f) = ⊤) (y : B) :
    ∃ (n : ℕ) (x : A), f x = (p.val ^ n : ℕ) • y := by
  have hy : y ∈ Submodule.span ℚ_[p] (Set.range f) := by rw [h]; trivial
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨x,rfl⟩ := hy; exact ⟨0,x,by simp⟩
  | zero => exact ⟨0,0,by simp⟩
  | add _ _ _ _ i j =>
    obtain ⟨n,x,hx⟩ := i
    obtain ⟨m,t,ht⟩ := j
    refine ⟨n+m, p.val^m • x + p.val^n • t, ?_⟩

    rw [map_add, map_nsmul, map_nsmul, hx, ht, pow_add, smul_add, smul_comm, mul_smul, mul_smul]
  | smul c _ _ i =>
    obtain ⟨n,x,hx⟩ := i
    obtain ⟨m,z,hz⟩ := scalar_surj c
    refine ⟨m+n, z • x, ?_⟩
    rw [map_smulₛₗ, hx, hz, smul_assoc, smul_comm c, pow_add, mul_smul]

lemma of_injective (hi : Function.Injective f)
    (hs : Submodule.span ℚ_[p] (Set.range f) = ⊤) : InvertsP f :=
  ⟨surj_of_span hs, fun hx => ⟨0, by rw [(map_eq_zero_iff _ hi).mp hx, smul_zero]⟩⟩

lemma p_pow_ne_zero (p : Nat.Primes) (n : ℕ) :
    (↑(p.val ^ n) : ℚ_[p]) ≠ 0 := by exact_mod_cast pow_ne_zero n p.prop.ne_zero

variable (h : InvertsP f)

include h

lemma span : Submodule.span ℚ_[p] (Set.range f) = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨n, x, hx⟩ := h.surj y
  rw [← inv_smul_smul₀ (p_pow_ne_zero p n) y, Nat.cast_smul_eq_nsmul, ← hx]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self x))

lemma injective [IsTorsionFree ℤ_[p] A] : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n,hn⟩ := h.ker hx
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p]] at hn
  exact (smul_eq_zero.mp hn).resolve_left (by exact_mod_cast pow_ne_zero n p.prop.ne_zero)

section
variable [Module ℤ_[p] B] [IsScalarTower ℤ_[p] ℚ_[p] B]

lemma localized : IsLocalizedModule (nonZeroDivisors ℤ_[p]) f.overBase := by
  let u (n : ℕ) : nonZeroDivisors ℤ_[p] := ⟨↑(p.val ^ n),
    mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast pow_ne_zero n p.prop.ne_zero)⟩
  constructor
  · intro x
    rw [Module.End.isUnit_iff]
    change Function.Bijective (fun y : B => x.val • y)
    simp only [← algebraMap_smul ℚ_[p] x.val]
    exact (IsLocalization.map_units ℚ_[p] x).smul_bijective
  · intro y
    obtain ⟨n,x,hx⟩ := h.surj y
    exact ⟨(x,u n), (Nat.cast_smul_eq_nsmul ℤ_[p] _ _).trans hx.symm⟩
  · intro x y he
    obtain ⟨n,hn⟩ := h.ker (x := x-y) (by rw [map_sub]; exact sub_eq_zero.mpr he)
    use u n
    rw [← sub_eq_zero, ← smul_sub]
    exact (Nat.cast_smul_eq_nsmul ℤ_[p] _ _).trans hn

lemma baseChange : IsBaseChange ℚ_[p] f.overBase :=
  (isLocalizedModule_iff_isBaseChange _ _ _).mp h.localized

end

lemma finrank : Module.finrank ℚ_[p] B = Module.finrank ℤ_[p] A :=
  letI := Module.compHom B (algebraMap ℤ_[p] ℚ_[p])
  letI : IsScalarTower ℤ_[p] ℚ_[p] B := IsScalarTower.of_compHom _ _ _
  h.baseChange.finrank_eq

def equiv (h : InvertsP f) : (ℚ_[p] ⊗[ℤ_[p]] A) ≃ₗ[ℚ_[p]] B :=
  letI := Module.compHom B (algebraMap ℤ_[p] ℚ_[p])
  letI : IsScalarTower ℤ_[p] ℚ_[p] B := IsScalarTower.of_compHom _ _ _
  h.baseChange.equiv

@[simp] lemma equiv_tmul (c : ℚ_[p]) (x : A) :
    h.equiv (c ⊗ₜ x) = c • f x :=
  letI := Module.compHom B (algebraMap ℤ_[p] ℚ_[p])
  letI : IsScalarTower ℤ_[p] ℚ_[p] B := IsScalarTower.of_compHom _ _ _
  h.baseChange.equiv_tmul _ _

lemma finite [Module.Finite ℤ_[p] A] : Module.Finite ℚ_[p] B :=
  Module.Finite.equiv h.equiv

def basis (h : InvertsP f) {ι : Type*} (b : Basis ι ℤ_[p] A) : Basis ι ℚ_[p] B :=
  (b.baseChange ℚ_[p]).map h.equiv

@[simp] lemma basis_apply {ι : Type*} (b : Basis ι ℤ_[p] A) (i : ι) :
    h.basis b i = f (b i) := by simp [basis]

@[simp] lemma basis_repr {ι : Type*} (b : Basis ι ℤ_[p] A) (x : A) (i : ι) :
    (h.basis b).repr (f x) i = algebraMap ℤ_[p] ℚ_[p] (b.repr x i) := by
  rw [basis, Basis.map_repr, LinearEquiv.trans_apply,
    show h.equiv.symm (f x) = 1 ⊗ₜ x by apply h.equiv.injective; simp]
  simp [Algebra.smul_def]

variable {D : Type*} [AddCommGroup D] [Module ℚ_[p] D]

def lift (h : InvertsP f) (g : A →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] D) : B →ₗ[ℚ_[p]] D :=
  letI := Module.compHom B (algebraMap ℤ_[p] ℚ_[p])
  letI : IsScalarTower ℤ_[p] ℚ_[p] B := IsScalarTower.of_compHom _ _ _
  letI := Module.compHom D (algebraMap ℤ_[p] ℚ_[p])
  letI : IsScalarTower ℤ_[p] ℚ_[p] D := IsScalarTower.of_compHom _ _ _
  h.baseChange.lift g.overBase

@[simp] lemma lift_eq (g : A →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] D) (x : A) :
    h.lift g (f x) = g x :=
  letI := Module.compHom B (algebraMap ℤ_[p] ℚ_[p])
  letI : IsScalarTower ℤ_[p] ℚ_[p] B := IsScalarTower.of_compHom _ _ _
  letI := Module.compHom D (algebraMap ℤ_[p] ℚ_[p])
  letI : IsScalarTower ℤ_[p] ℚ_[p] D := IsScalarTower.of_compHom _ _ _
  h.baseChange.lift_eq g.overBase x

lemma ext {g₁ g₂ : B →ₗ[ℚ_[p]] D} (e : ∀ x, g₁ (f x) = g₂ (f x)) : g₁ = g₂ :=
  LinearMap.ext_on h.span (by rintro _ ⟨x,rfl⟩; exact e x)

def congr (h : InvertsP f) {g : A →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] D} (k : InvertsP g) :
    B ≃ₗ[ℚ_[p]] D :=
  h.equiv.symm.trans k.equiv

@[simp] lemma congr_apply {g : A →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] D} (k : InvertsP g)
    (x : A) : h.congr k (f x) = g x := by
  rw [congr, LinearEquiv.trans_apply,
    show h.equiv.symm (f x) = 1 ⊗ₜ x by apply h.equiv.injective; simp, equiv_tmul, one_smul]

@[simp] lemma congr_symm {g : A →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] D} (k : InvertsP g) :
    (h.congr k).symm = k.congr h := rfl

variable {A' : Type*} [AddCommGroup A'] [Module ℤ_[p] A']

lemma transport {g : A' →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] D}
    (e : A ≃ₗ[ℤ_[p]] A') (d : B ≃ₗ[ℚ_[p]] D)
    (he : ∀ x, g (e x) = d (f x)) : InvertsP g where
  surj y := by
    obtain ⟨z,rfl⟩ := d.surjective y
    obtain ⟨n,x,hx⟩ := h.surj z
    exact ⟨n,e x,by rw [he,hx,map_nsmul]⟩
  ker {x} hx := by
    obtain ⟨w,rfl⟩ := e.surjective x
    rw [he, EmbeddingLike.map_eq_zero_iff] at hx
    obtain ⟨n,hn⟩ := h.ker hx
    exact ⟨n, by rw [← map_nsmul,hn,map_zero]⟩

omit h

lemma of_localized [Module ℤ_[p] B] [IsScalarTower ℤ_[p] ℚ_[p] B]
    (hf : IsLocalizedModule (nonZeroDivisors ℤ_[p]) f.overBase) : InvertsP f := by
  constructor
  · intro y
    obtain ⟨⟨x,z⟩,hx⟩ := hf.surj y
    let u := PadicInt.unitCoeff (nonZeroDivisors.ne_zero z.prop)
    refine ⟨z.val.valuation, (↑u⁻¹ : ℤ_[p]) • x, ?_⟩
    rw [map_smulₛₗ, algebraMap_smul, ← LinearMap.overBase_apply, ← hx]
    change _ • z.val • y = _
    have hz : z.val = ↑u * p.val ^ z.val.valuation := PadicInt.unitCoeff_spec _
    nth_rw 1 [hz]
    rw [← mul_smul, Units.inv_mul_cancel_left, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  · intro x hx
    obtain ⟨z,hz⟩ := hf.exists_of_eq (x₁ := x) (x₂ := 0) (by simp [hx])
    change z.val • x = z.val • (0:A) at hz
    rw [smul_zero, PadicInt.unitCoeff_spec (nonZeroDivisors.ne_zero z.prop),
      mul_smul, IsUnit.smul_eq_zero (Units.isUnit _), ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hz
    exact ⟨_,hz⟩

lemma of_baseChange [Module ℤ_[p] B] [IsScalarTower ℤ_[p] ℚ_[p] B]
    (hf : IsBaseChange ℚ_[p] f.overBase) : InvertsP f :=
  of_localized ((isLocalizedModule_iff_isBaseChange _ _ _).mpr hf)

end InvertsP
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
