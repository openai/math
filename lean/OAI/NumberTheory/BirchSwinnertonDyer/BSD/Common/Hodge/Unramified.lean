module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ACrisCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Residue
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Smooth.AdicCompletion

/-!
# Unramified constants

Given a base K, we lift the integers of its unramified part to A_inf by
étaleness. The lift is Frobenius compatible and agrees with the canonical
embedding in B_dR. Hence this embedding lands in B_cris⁺ (even A_inf[1/p]).
Also define Frobenius on `K.unr`.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open scoped TensorProduct

/-- Uniqueness of lifted unramified values. -/
lemma unramified_ext {R S A T : Type*} [CommRing R] [CommRing S] [CommRing A]
    [CommRing T] [Nontrivial T] [Algebra R S] [Algebra R A]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] [IsDomain A]
    (f g : S →ₐ[R] A) (q : A →+* T) (h : ∀ x, q (f x) = q (g x)) : f = g := by
  let u : S ⊗[R] S →ₐ[R] A :=
    Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  have e (x) : q (u x) = q (g (Algebra.TensorProduct.lmul' R x)) := by
    induction x with
    | add _ _ h₁ h₂ => simp [h₁,h₂]
    | tmul _ _ => simp [u, h]
  obtain ⟨t,h₁,h₂⟩ :=
    (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := R) (S := S)).mp inferInstance
  have ht : u t ≠ 0 := by
    intro he
    have := e t
    rw [he, map_zero, h₂, map_one, map_one] at this
    exact zero_ne_one this
  ext x
  have := congrArg u (h₁ x)
  rw [map_mul, map_zero, mul_eq_zero_iff_right ht, map_sub, sub_eq_zero] at this
  simpa [u] using this.symm

open scoped LocalNorm LocalIntAlgebra
open IsLocalRing

variable {p : Nat.Primes}

namespace UnrAlgebra
scoped instance (priority := 100) (E : Embedded p) :
    Algebra ℤ_[p] (LocalInt E) :=
  LocalInt.alg ℚ_[p] E
end UnrAlgebra

open scoped UnrAlgebra

lemma CpInt.res_θ (x : AInf p) :
    res (AInf.θ x) = TiltInt.res (AInf.red x) := by
  have h := map_dvd res (AInf.θ_mod x)
  rwa [map_natCast, CharP.cast_eq_zero, zero_dvd_iff, map_sub, sub_eq_zero] at h

namespace Base
variable (K : Base p)

instance : Algebra.Etale ℤ_[p] (LocalInt K.unr) :=
  LocalFld.etale ℚ_[p] K.unr K.unr_unramified

private def target : LocalInt K.unr →+* TiltInt p :=
  (algebraMap (k0 p) _).comp (CpInt.res.comp (algebraMap _ (CpInt p)))

private lemma exists_unrLift :
    ∃ f : LocalInt K.unr →ₐ[ℤ_[p]] AInf p, ∀ x, AInf.red (f x) = K.target x := by
  let : Algebra ℤ_[p] (TiltInt p) :=
    (AInf.red.comp (algebraMap _ _)).toAlgebra
  let π : AInf p →ₐ[ℤ_[p]] TiltInt p := { AInf.red with commutes' := fun _ => rfl }
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := π) (AInf.red_surjective p)
  have : IsHausdorff (Ideal.span {(p : TiltInt p)}) (TiltInt p) := by
    rw [CharP.cast_eq_zero, Ideal.span_singleton_eq_bot.mpr rfl]
    infer_instance
  let f₀ : LocalInt K.unr →ₐ[ℤ_[p]] TiltInt p :=
    { K.target with commutes' := commutes_padic K.target }
  have : IsAdicComplete (RingHom.ker π) (AInf p) := by
    have : RingHom.ker π = Ideal.span {(p : AInf p)} := by
      ext x
      rw [Ideal.mem_span_singleton]
      exact AInf.red_eq_zero x
    rw [this]
    infer_instance
  obtain ⟨f,hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (e.symm.toAlgHom.comp f₀)
  exact ⟨f,fun x => (congrArg e (DFunLike.congr_fun hf x)).trans (e.apply_symm_apply _)⟩

/-- Canonical inclusion into A_inf. Uses the algebra instance on
`LocalInt K.unr` via `open scoped UnrAlgebra`. -/
def unrLift : LocalInt K.unr →ₐ[ℤ_[p]] AInf p :=
  K.exists_unrLift.choose

lemma red_unrLift (x : LocalInt K.unr) :
    AInf.red (K.unrLift x) =
      algebraMap _ _ (CpInt.res (algebraMap _ (CpInt p) x)) :=
  K.exists_unrLift.choose_spec x

lemma θ_unrLift (x : LocalInt K.unr) :
    AInf.θ (K.unrLift x) = algebraMap _ _ x := by
  let θ : AInf p →ₐ[ℤ_[p]] CpInt p :=
    { AInf.θ with commutes' := AInf.θ_algebraMap }
  let i : LocalInt K.unr →ₐ[ℤ_[p]] CpInt p :=
    { (algebraMap _ _) with commutes' := commutes_padic (algebraMap _ _) }
  refine DFunLike.congr_fun (unramified_ext (θ.comp K.unrLift) i CpInt.res ?_) x
  intro y
  change CpInt.res (AInf.θ (K.unrLift y)) = _
  rw [CpInt.res_θ, red_unrLift, TiltInt.res_algebraMap]
  rfl

lemma plus_unrLift (x : LocalInt K.unr) :
    algebraMap _ (BDRPlus p) (K.unrLift x) = algebraMap _ _ (x : K.unr) := by
  let j := IsScalarTower.toAlgHom ℤ_[p] (AInf p) (BDRPlus p)
  let i : LocalInt K.unr →ₐ[ℤ_[p]] BDRPlus p :=
    { ((algebraMap K.unr _).comp (algebraMap _ _)) with
      commutes' := fun z => by
        change algebraMap _ (BDRPlus p) (algebraMap ℚ_[p] K.unr z) = _
        rw [IsScalarTower.algebraMap_apply K.unr (PadicAlgCl p),
          ← IsScalarTower.algebraMap_apply ℚ_[p] K.unr, IsScalarTower.algebraMap_apply ℤ_[p] (PadicAlgCl p)]
        rfl }
  refine DFunLike.congr_fun (unramified_ext (j.comp K.unrLift) i BDRPlus.θ.toRingHom ?_) x
  intro y
  change BDRPlus.θ (algebraMap _ _ (K.unrLift y)) =
    BDRPlus.θ (algebraMap _ _ (y : K.unr))
  rw [BDRPlus.θ_ainf, θ_unrLift, IsScalarTower.algebraMap_apply K.unr (PadicAlgCl p),
    AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  rfl

lemma bdr_unrLift (x : LocalInt K.unr) :
    algebraMap _ (BDR p) (K.unrLift x) = algebraMap _ _ (x : K.unr) := by
  rw [IsScalarTower.algebraMap_apply _ (BDRPlus p), plus_unrLift,
    ← IsScalarTower.algebraMap_apply]

lemma phi_unrLift_eq_smul (x : LocalInt K.unr) :
    AInf.phi (K.unrLift x) = localFrob ℚ_[p] • K.unrLift x := by
  let f : AInf p →ₐ[ℤ_[p]] AInf p :=
    { AInf.phi.toRingHom with commutes' := AInf.phi_algebraMap }
  let g : AInf p →ₐ[ℤ_[p]] AInf p :=
    { (MulSemiringAction.toRingHom _ _ (localFrob ℚ_[p])) with
      commutes' := AInf.smul_algebraMap _ }
  refine DFunLike.congr_fun
    (unramified_ext (f.comp K.unrLift) (g.comp K.unrLift) AInf.red ?_) x
  intro y
  change AInf.red (AInf.phi (K.unrLift y)) =
    AInf.red (localFrob ℚ_[p] • K.unrLift y)
  rw [AInf.red_phi, AInf.red_smul, red_unrLift, TiltInt.phi_apply, TiltInt.smul_algebraMap,
    k0.smul_localFrob, map_pow]

/-- Arithmetic Frobenius of the unramified part. -/
def sigma : Gal(K.unr/ℚ_[p]) :=
  (localFrob ℚ_[p]).restrictNormal K.unr

lemma algebraMap_sigma (x : K.unr) :
    algebraMap _ (PadicAlgCl p) (K.sigma x) = localFrob ℚ_[p] (algebraMap _ _ x) :=
  AlgEquiv.restrictNormal_commutes _ _ _

lemma sigma_pow_eq_one_iff (n : ℕ) :
    K.sigma ^ n = 1 ↔ localDeg ℚ_[p] K ∣ n := by
  change (AlgEquiv.restrictNormalHom K.unr) _ ^ n = 1 ↔ _
  rw [← map_pow]
  refine Iff.trans (b := localFrob ℚ_[p] ^ n ∈ K.unr.range.fixingSubgroup) ?_ ?_
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · rintro h _ ⟨x,rfl⟩
      have hx : (localFrob ℚ_[p] ^ n).restrictNormal K.unr x = x :=
        DFunLike.congr_fun h x
      change (localFrob ℚ_[p] ^ n) (algebraMap _ (PadicAlgCl p) x) = algebraMap _ _ x
      rw [← AlgEquiv.restrictNormal_commutes, hx]
    · intro h
      ext x
      change (localFrob ℚ_[p] ^ n).restrictNormal K.unr x = x
      apply (algebraMap _ (PadicAlgCl p)).injective
      rw [AlgEquiv.restrictNormal_commutes]
      exact h _ ⟨x,rfl⟩
  · rw [unr_range_eq_ur, LocalFld.fixing_ur]
    change Multiplicative.toAdd ((ZHat.evalMul K.residueDegree)
      ((localDegreeMap ℚ_[p]) (localFrob ℚ_[p] ^ n))) = 0 ↔ _
    rw [evalMul_localDegreeMap_frob_pow, ZMod.natCast_eq_zero_iff]
    rfl

lemma sigma_pow : K.sigma ^ localDeg ℚ_[p] K = 1 :=
  (K.sigma_pow_eq_one_iff _).mpr dvd_rfl

lemma norm_sigma (x : K.unr) : ‖K.sigma x‖ = ‖x‖ :=
  norm_algHom_of_finite K.sigma.toAlgHom x

@[expose] def sigmaInt : LocalInt K.unr →+* LocalInt K.unr :=
  LocalInt.map K.sigma.toRingEquiv.toRingHom K.norm_sigma

lemma sigmaInt_val (x : LocalInt K.unr) : (K.sigmaInt x : K.unr) = K.sigma x := rfl

lemma phi_unrLift (x : LocalInt K.unr) :
    AInf.phi (K.unrLift x) = K.unrLift (K.sigmaInt x) := by
  apply BDR.ainf_injective
  rw [phi_unrLift_eq_smul, ← BDR.smul_ainf, bdr_unrLift, bdr_unrLift, sigmaInt_val]
  simp only [IsScalarTower.algebraMap_apply K.unr (PadicAlgCl p) (BDR p),
    BDR.smul_algebraMap, algebraMap_sigma]

lemma exists_integral_unr (x : K.unr) :
    ∃ (c : ℚ_[p]) (y : LocalInt K.unr), c • (y : K.unr) = x := by
  obtain ⟨c,hc⟩ := NormedField.exists_lt_norm ℚ_[p] ‖x‖
  have hp := (norm_nonneg x).trans_lt hc
  have hy : ‖c⁻¹ • x‖ ≤ 1 := by rw [norm_smul, norm_inv, inv_mul_le_one₀ hp]; exact hc.le
  exact ⟨c,⟨_,hy⟩,smul_inv_smul₀ (norm_pos_iff.mp hp) x⟩

end Base

lemma exists_unr {x : PadicAlgCl p} (hx : x ∈ maxUnr p) :
    ∃ (K : Base p) (y : K.unr), algebraMap _ _ y = x := by
  let E := IntermediateField.adjoin ℚ_[p] {x}
  have : FiniteDimensional ℚ_[p] E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  refine ⟨Base.ofField E, ?_⟩
  rw [← Embedded.mem_range, Base.unr_range, Base.range_ofField]
  exact ⟨IntermediateField.mem_adjoin_simple_self _ _, hx⟩

lemma BDR.maxUnr_lift {x : PadicAlgCl p} (hx : x ∈ maxUnr p) (hi : ‖x‖ ≤ 1) :
    ∃ y : AInf p, algebraMap _ (BDR p) y = algebraMap _ _ x := by
  obtain ⟨K,z,rfl⟩ := exists_unr hx
  rw [norm_algebraMap'] at hi
  exact ⟨K.unrLift ⟨z,hi⟩,(K.bdr_unrLift _).trans
    (IsScalarTower.algebraMap_apply _ _ _ z)⟩

lemma BDR.maxUnr_crisPlus {x : PadicAlgCl p} (hx : x ∈ maxUnr p) :
    algebraMap _ (BDR p) x ∈ crisPlus p := by
  obtain ⟨K,z,rfl⟩ := exists_unr hx
  obtain ⟨c,y,rfl⟩ := K.exists_integral_unr z
  rw [← IsScalarTower.algebraMap_apply, algebraMap.smul, ← K.bdr_unrLift]
  exact (crisPlus p).smul_mem (acris_crisPlus p ((acris p).algebraMap_mem _)) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
