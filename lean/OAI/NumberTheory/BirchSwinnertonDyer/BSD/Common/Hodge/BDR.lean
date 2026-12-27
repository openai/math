module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRModel.DRModelExists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.LogJet

/-!
# The de Rham period ring

* `BDR p`: B_dR, a field with action of G_{ℚ_p}.
* `BDR.plus p`: B_dR^+, as a subalgebra of `BDR p`; `BDRPlus p` the corresponding type.
* `BDR.t p`, `BDR.lambda p`: Fontaine's t and log([p]/p).
* `BDR.fil p i`: i-th filtration submodule (decreasing indexing).

Use `algebraMap` to map from A_inf or ℚ_p-bar.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

variable (p : Nat.Primes)

@[no_expose] def drModel : DRModel p :=
  Classical.choice (DRModel.nonempty p)

/-- The de Rham period field. -/
abbrev BDR := (drModel p).F

/-- The DVR B_dR^+. -/
abbrev BDRPlus := (drModel p).P.R

def BDR.plus : Subalgebra (PadicAlgCl p) (BDR p) :=
  (IsScalarTower.toAlgHom _ (BDRPlus p) _).range

lemma BDR.mem_plus (x : BDR p) :
    x ∈ plus p ↔ ∃ y : BDRPlus p, algebraMap _ _ y = x :=
  Iff.rfl

lemma BDRPlus.inj : Function.Injective (algebraMap (BDRPlus p) (BDR p)) :=
  (drModel p).P.inj

instance : Algebra ℚ_[p] (BDR p) :=
  Algebra.compHom _ (algebraMap _ (PadicAlgCl p))

instance : Algebra ℤ_[p] (BDR p) :=
  Algebra.compHom _ (algebraMap _ (PadicAlgCl p))

instance : IsScalarTower ℚ_[p] (PadicAlgCl p) (BDR p) :=
  .of_algebraMap_eq (fun _ => rfl)

instance : IsScalarTower ℤ_[p] (PadicAlgCl p) (BDR p) :=
  .of_algebraMap_eq (fun _ => rfl)

instance : IsScalarTower ℤ_[p] ℚ_[p] (BDR p) :=
  .to₁₂₄ _ _ (PadicAlgCl p) _

instance : CharZero (BDR p) :=
  charZero_of_injective_ringHom (algebraMap ℚ_[p] (BDR p)).injective

instance : Algebra ℚ_[p] (BDRPlus p) :=
  Algebra.compHom _ (algebraMap _ (PadicAlgCl p))

instance : IsScalarTower ℚ_[p] (PadicAlgCl p) (BDRPlus p) :=
  .of_algebraMap_eq (fun _ => rfl)

instance : IsScalarTower ℚ_[p] (BDRPlus p) (BDR p) :=
  .to₁₃₄ _ (PadicAlgCl p) _ _

instance : Algebra ℤ_[p] (BDRPlus p) :=
  Algebra.compHom _ (algebraMap _ (PadicAlgCl p))

instance : IsScalarTower ℤ_[p] (PadicAlgCl p) (BDRPlus p) :=
  .of_algebraMap_eq (fun _ => rfl)

instance : IsScalarTower ℤ_[p] (BDRPlus p) (BDR p) :=
  .to₁₃₄ _ (PadicAlgCl p) _ _

instance : Algebra (AInf p) (BDRPlus p) := (drModel p).i.toAlgebra

instance : Algebra (AInf p) (BDR p) :=
  Algebra.compHom _ (algebraMap _ (BDRPlus p))

instance : IsScalarTower (AInf p) (BDRPlus p) (BDR p) :=
  .of_algebraMap_eq (fun _ => rfl)

instance : IsScalarTower ℤ_[p] (AInf p) (BDRPlus p) :=
  .of_algebraMap_eq (fun x => ((drModel p).i_algebraMap x).symm)

instance : IsScalarTower ℤ_[p] (AInf p) (BDR p) :=
  .to₁₂₄ _ _ (BDRPlus p) _

lemma BDRPlus.ainf_injective : Function.Injective (algebraMap (AInf p) (BDRPlus p)) :=
  (drModel p).i_injective

lemma BDR.ainf_injective : Function.Injective (algebraMap (AInf p) (BDR p)) :=
  (BDRPlus.inj p).comp (BDRPlus.ainf_injective p)

instance : FaithfulSMul (AInf p) (BDR p) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (BDR.ainf_injective p)

lemma BDR.ainf_mem_plus (x : AInf p) : algebraMap _ (BDR p) x ∈ plus p :=
  ⟨algebraMap _ (BDRPlus p) x,rfl⟩

variable {p}

lemma BDR.smul_algebraMap (g : Gp p) (x : PadicAlgCl p) :
    g • algebraMap _ (BDR p) x = algebraMap _ (BDR p) (g x) :=
  (drModel p).smul_algebraMap g x

lemma BDRPlus.algebraMap_smul (g : Gp p) (x : BDRPlus p) :
    algebraMap _ (BDR p) (g • x) = g • algebraMap _ (BDR p) x :=
  (drModel p).algebraMap_smul g x

lemma BDR.smul_mem_plus (g : Gp p) {x : BDR p} (hx : x ∈ plus p) :
    g • x ∈ plus p := by
  rw [mem_plus] at hx ⊢
  obtain ⟨x,rfl⟩ := hx
  exact ⟨_, BDRPlus.algebraMap_smul g x⟩

lemma BDRPlus.smul_ainf (g : Gp p) (x : AInf p) :
    g • algebraMap _ (BDRPlus p) x = algebraMap _ (BDRPlus p) (g • x) :=
  (drModel p).smul_i g x

lemma BDR.smul_ainf (g : Gp p) (x : AInf p) :
    g • algebraMap _ (BDR p) x = algebraMap _ (BDR p) (g • x) := by
  rw [IsScalarTower.algebraMap_apply (AInf p) (BDRPlus p),
    ← BDRPlus.algebraMap_smul, BDRPlus.smul_ainf]
  rfl

instance : SMulCommClass (Gp p) ℚ_[p] (BDR p) where
  smul_comm g c x := by
    rw [Algebra.smul_def, Algebra.smul_def c, smul_mul',
      IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) (BDR p),
      BDR.smul_algebraMap, g.commutes]

instance : SMulCommClass (Gp p) ℚ_[p] (BDRPlus p) where
  smul_comm g c x := by
    apply BDRPlus.inj p
    rw [BDRPlus.algebraMap_smul, algebraMap.smul, smul_comm, algebraMap.smul,
      BDRPlus.algebraMap_smul]

instance : SMulCommClass ℚ_[p] (Gp p) (BDR p) := .symm ..
instance : SMulCommClass ℚ_[p] (Gp p) (BDRPlus p) := .symm ..

open IsLocalRing
namespace BDRPlus

abbrev θ : BDRPlus p →ₐ[PadicAlgCl p] Cp p := (drModel p).θ

lemma θ_smul (g : Gp p) (x : BDRPlus p) : θ (g • x) = g • θ x :=
  ((drModel p).smul_θ _ _).symm

variable (p)

lemma θ_surjective : Function.Surjective (θ (p := p)) :=
  (drModel p).θ_surjective

lemma ker_θ : RingHom.ker θ = maximalIdeal (BDRPlus p) :=
  (drModel p).ker_θ

lemma span_xi :
    Ideal.span {algebraMap _ (BDRPlus p) (AInf.xi p 0)} =
      maximalIdeal (BDRPlus p) :=
  (drModel p).uniformizer_eq

lemma irreducible_xi : Irreducible (algebraMap _ (BDRPlus p) (AInf.xi p 0)) :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (span_xi p).symm

lemma xi_pow_dvd (n : ℕ) (x : AInf p) :
    algebraMap _ (BDRPlus p) (AInf.xi p 0) ^ n ∣ algebraMap _ (BDRPlus p) x ↔
      AInf.xi p 0 ^ n ∣ x :=
  (drModel p).xi_pow_dvd_i n x

variable {p}

lemma approx (x : BDRPlus p) (n : ℕ) :
    ∃ (m : ℕ) (y : AInf p), algebraMap _ (BDRPlus p) (AInf.xi p 0) ^ n ∣
      (p : BDRPlus p)^m * x - algebraMap _ _ y :=
  (drModel p).approx x n

lemma mem_maximalIdeal_iff (x : BDRPlus p) :
    x ∈ maximalIdeal (BDRPlus p) ↔ θ x = 0 :=
  ker_θ p ▸ RingHom.mem_ker (f := θ)

lemma isUnit_iff (x : BDRPlus p) : IsUnit x ↔ θ x ≠ 0 := by
  rw [Ne, ← mem_maximalIdeal_iff, mem_maximalIdeal]
  exact not_not.symm

private lemma smul_top' {R : Type*} [CommRing R] (I : Ideal R) :
    I • (⊤ : Ideal R) = I :=
  I.mul_top

private lemma exists_log (x : BDRPlus p) :
    ∃ y, θ x = 1 → ∀ n : ℕ, y - logJet n x ∈ maximalIdeal (BDRPlus p) ^ n := by
  by_cases hx : θ x = 1
  · have hx' : x - 1 ∈ maximalIdeal (BDRPlus p) := by
      rw [mem_maximalIdeal_iff, map_sub, map_one, hx, sub_self]
    obtain ⟨y, hy⟩ := IsPrecomplete.prec' (I := maximalIdeal (BDRPlus p))
      (fun n => logJet n x) (by
        intro m n h
        apply SModEq.symm
        rw [smul_top', SModEq.sub_mem]
        exact Ideal.mem_of_dvd _ (dvd_logJet_sub h x) (Ideal.pow_mem_pow hx' m))
    exact ⟨y, fun _ n => by simpa only [smul_top'] using SModEq.sub_mem.mp (hy n).symm⟩
  · exact ⟨0, fun h => (hx h).elim⟩

/-- Power-series logarithm on the principal units of B_dR^+ (else unspecified). -/
@[no_expose] def log (x : BDRPlus p) := (exists_log x).choose

lemma log_spec {x : BDRPlus p} (h : θ x = 1) (n : ℕ) :
    log x - logJet n x ∈ maximalIdeal (BDRPlus p) ^ n :=
  (exists_log x).choose_spec h n

lemma θ_log {x : BDRPlus p} (h : θ x = 1) : θ (log x) = 0 := by
  rw [← mem_maximalIdeal_iff]
  simpa using log_spec h 1

variable (p)

/-- Fontaine's t in B_dR^+. -/
def t : BDRPlus p := log (algebraMap _ _ (AInf.u p))

/-- Argument [p]/p for λ. -/
def lambdaArg : BDRPlus p :=
  algebraMap _ _ (AInf.z p) * algebraMap _ _ ((p : ℚ_[p])⁻¹)

/-- Log([p]/p). -/
def lambda : BDRPlus p := log (lambdaArg p)

lemma θ_teich (x : TiltInt p) :
    θ (algebraMap _ (BDRPlus p) (AInf.teich x)) = TiltInt.sharp x :=
  (drModel p).θ_i_teich x

lemma θ_u : θ (algebraMap _ (BDRPlus p) (AInf.u p)) = 1 := by
  rw [AInf.u, θ_teich, epsilon, sharp_epsPow]
  rfl

lemma θ_z : θ (algebraMap _ (BDRPlus p) (AInf.z p)) = (p : ℕ) := by
  rw [AInf.z, θ_teich, sharp_pFlat]
  simp

lemma θ_lambdaArg : θ (lambdaArg p) = 1 := by
  rw [lambdaArg, map_mul, θ_z, IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p),
    AlgHom.commutes, map_inv₀, map_natCast, map_inv₀, map_natCast]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr p.2.ne_zero)

lemma θ_t : θ (t p) = 0 := θ_log (θ_u p)
lemma θ_lambda : θ (lambda p) = 0 := θ_log (θ_lambdaArg p)

lemma θ_xi : θ (algebraMap _ (BDRPlus p) (AInf.xi p 0)) = 0 := by
  rw [← mem_maximalIdeal_iff, ← span_xi]
  exact Ideal.mem_span_singleton_self _

lemma θ_d_zero_ne : θ (algebraMap _ (BDRPlus p) (AInf.d p 0)) ≠ 0 := by
  intro h
  rw [AInf.d, map_sub, map_sub, map_one, map_one, sub_eq_zero] at h
  apply (Nat.cast_ne_zero (R := Cp p)).mpr p.2.ne_zero
  simpa only [AInf.xi, map_sum, map_pow, h, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] using θ_xi p

lemma t_associated_xi : Associated (t p) (algebraMap _ (BDRPlus p) (AInf.xi p 0)) := by
  have h := log_spec (θ_u p) 2
  have hd := AInf.d_mul_xi p 0
  rw [zero_add, AInf.d_one] at hd
  rw [logJet_two, ← t, ← span_xi, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← map_one (algebraMap (AInf p) (BDRPlus p)), ← map_sub, ← hd, map_mul] at h
  obtain ⟨a, ha⟩ := h
  rw [sub_eq_iff_eq_add.mp ha, sq, mul_assoc,
    mul_comm (algebraMap _ (BDRPlus p) (AInf.d p 0)), ← mul_add]
  apply associated_mul_unit_left
  rw [isUnit_iff, map_add, map_mul, θ_xi, zero_mul, zero_add]
  exact θ_d_zero_ne p

lemma irreducible_t : Irreducible (t p) :=
  (t_associated_xi p).irreducible_iff.mpr (irreducible_xi p)

lemma span_t : Ideal.span {t p} = maximalIdeal (BDRPlus p) :=
  ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (irreducible_t p)).symm

end BDRPlus

namespace BDR

variable (p)

/-- Fontaine's t. -/
def t : BDR p := algebraMap _ _ (BDRPlus.t p)

/-- Log([p]/p). -/
def lambda : BDR p := algebraMap _ _ (BDRPlus.lambda p)

lemma t_ne_zero : t p ≠ 0 := by
  rw [t, Ne, map_eq_zero_iff _ (BDRPlus.inj p)]
  exact (BDRPlus.irreducible_t p).ne_zero

/-- Decreasing filtration. -/
def fil (i : ℤ) : Submodule (PadicAlgCl p) (BDR p) where
  carrier := {x | x / t p ^ i ∈ plus p}
  zero_mem' := by
    change (0 : BDR p) / _ ∈ plus p
    rw [zero_div]
    exact (plus p).zero_mem
  add_mem' {x y} hx hy := by
    change (x+y) / _ ∈ plus p
    rw [add_div]
    exact (plus p).add_mem hx hy
  smul_mem' c x hx := by
    change (c • x) / _ ∈ plus p
    rw [smul_div_assoc]
    exact (plus p).smul_mem hx c

variable {p}

lemma mem_fil (i : ℤ) (x : BDR p) :
    x ∈ fil p i ↔ x / t p ^ i ∈ plus p := Iff.rfl

lemma mem_fil_zero (x : BDR p) : x ∈ fil p 0 ↔ x ∈ plus p := by
  rw [mem_fil, zpow_zero, div_one]

lemma mul_mem_fil {i j : ℤ} {x y : BDR p} (hx : x ∈ fil p i) (hy : y ∈ fil p j) :
    x * y ∈ fil p (i+j) := by
  rw [mem_fil, zpow_add₀ (t_ne_zero p), ← div_mul_div_comm]
  exact (plus p).mul_mem hx hy

lemma mem_fil_nat (n : ℕ) (x : BDRPlus p) :
    algebraMap _ (BDR p) x ∈ fil p n ↔ BDRPlus.t p ^ n ∣ x := by
  rw [mem_fil, zpow_natCast, mem_plus]
  have h := pow_ne_zero n (t_ne_zero p)
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, BDRPlus.inj p ?_⟩
    rw [map_mul, map_pow, ← t, hy, mul_div_cancel₀ _ h]
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_pow, ← t, mul_div_cancel_left₀ _ h]
    exact ⟨_,rfl⟩

variable (p)

lemma t_mem_plus : t p ∈ plus p := ⟨_,rfl⟩
lemma lambda_mem_plus : lambda p ∈ plus p := ⟨_,rfl⟩

lemma fil_anti : Antitone (fil p) := by
  intro i j hij x hx
  have h : t p ^ (j-i) ∈ plus p := by
    lift (j-i) to ℕ using sub_nonneg_of_le hij with n
    rw [zpow_natCast]
    exact (plus p).pow_mem (t_mem_plus p) _
  have h' := (plus p).mul_mem ((mem_fil _ _).mp hx) h
  rw [zpow_sub₀ (t_ne_zero _), ← mul_div_assoc,
    div_mul_cancel₀ _ (zpow_ne_zero _ (t_ne_zero _))] at h'
  exact h'

lemma t_zpow_mem_fil (i : ℤ) : t p ^ i ∈ fil p i := by
  rw [mem_fil, div_self (zpow_ne_zero _ (t_ne_zero _))]
  exact (plus p).one_mem

end BDR
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
