module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalPoly
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalFactors.Dvr
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalFactors.Residue
import Mathlib.FieldTheory.Finite.Basic
import OAI.NumberTheory.Transcendence.Deep.Et.Integral

/-!
# Unramified extension by all constants

Construct a DVR and fraction field by scalar extension from the residue
subfield to its algebraic closure. Geometric Frobenius on constants
extends to such a DVR, to the fraction field and to the algebraic closure.
-/

@[expose] public section
noncomputable section

open IsLocalRing

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly

section
variable {O k : Type} [CommRing O] [IsLocalRing O] [Field k] (Kv : Type) [Field Kv]
  [Algebra O Kv]

structure Unram (r : O →+* k) where
  R : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [dvr : IsDiscreteValuationRing R]
  [hen : HenselianLocalRing R]
  i : O →+* R
  max : (maximalIdeal O).map i = maximalIdeal R
  res : R →+* AlgebraicClosure k
  surj : Function.Surjective res
  res_i : res.comp i = (algebraMap k _).comp r
  F : Type
  [field : Field F]
  [algRF : Algebra R F]
  [frac : IsFractionRing R F]
  [algKF : Algebra Kv F]
  [algFC : Algebra F (AlgebraicClosure Kv)]
  [tower : IsScalarTower Kv F (AlgebraicClosure Kv)]
  iF : (algebraMap R F).comp i = (algebraMap Kv F).comp (algebraMap O Kv)
  φ : R →+* R
  φi : φ.comp i = i
  fr : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k
  qpow (x) : (fr x)^(Nat.card k) = x
  fr_res : (fr : _ →+* _).comp res = res.comp φ
  τ : F →ₐ[Kv] F
  τφ : τ.toRingHom.comp (algebraMap R F) = (algebraMap R F).comp φ
  inertia_iff (σ : Gal Kv) : inertia σ ↔
    σ.toAlgHom.toRingHom.comp (algebraMap F _) = algebraMap F _
  geomFrob_iff (σ : Gal Kv) : geomFrob (Nat.card k) σ ↔
    σ.toAlgHom.toRingHom.comp (algebraMap F _) = (algebraMap F _).comp τ.toRingHom

attribute [instance] Unram.ring Unram.dom Unram.dvr Unram.hen Unram.field Unram.algRF
  Unram.frac Unram.algKF Unram.algFC Unram.tower

lemma Unram.exists_geom {Kv : Type} [Field Kv] [Algebra O Kv] {r : O →+* k}
    (u : Unram Kv r) : ∃ σ : Gal Kv, geomFrob (Nat.card k) σ := by
  refine ⟨AlgEquiv.ofBijective (u.τ.liftNormal _) (AlgHom.normal_bijective ..),
    (u.geomFrob_iff _).mpr ?_⟩
  exact RingHom.ext (u.τ.liftNormal_commutes _)

private lemma fraction_step {R L : Type} [CommRing R] [Field L]
    (F : Type) [Field F] [Algebra R F] [IsFractionRing R F]
    {i : R →+* L} (hi : Function.Injective i) :
    ∃ f : F →+* L, f.comp (algebraMap R F) = i :=
  ⟨IsFractionRing.lift hi, RingHom.ext (IsFractionRing.lift_algebraMap (K := F) hi)⟩

private lemma frac_lift [IsFractionRing O Kv] (r : O →+* k)
    {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    (i : O →+* R) (max : (maximalIdeal O).map i = maximalIdeal R)
    (res : R →+* AlgebraicClosure k) (surj : Function.Surjective res)
    (res_i : res.comp i = (algebraMap k _).comp r)
    (φ : R →+* R) (φinj : Function.Injective φ) (φi : φ.comp i = i)
    (fr : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (qpow : ∀ x, (fr x)^(Nat.card k) = x)
    (fr_res : fr.toAlgHom.toRingHom.comp res = res.comp φ)
    (j : R →+* AlgebraicClosure Kv) (jinj : Function.Injective j)
    (ji : j.comp i = (algebraMap Kv _).comp (algebraMap O Kv))
    (wi : ∀ σ : Gal Kv, inertia σ ↔ σ.toAlgHom.toRingHom.comp j = j)
    (wf : ∀ σ : Gal Kv, geomFrob (Nat.card k) σ ↔
      σ.toAlgHom.toRingHom.comp j = j.comp φ) :
    ∀ F : Type, [Field F] → [Algebra R F] → [IsFractionRing R F] →
      Nonempty (Unram Kv r) := by
  intro F _ _ _
  have inj : Function.Injective i := by
    have h : Function.Injective (j.comp i) := by
      rw [ji]
      exact (algebraMap Kv _).injective.comp (IsFractionRing.injective O Kv)
    exact fun _ _ e => h (congrArg j e)
  have ii : Function.Injective ((algebraMap R F).comp i) :=
    (IsFractionRing.injective ..).comp inj
  obtain ⟨f, hf⟩ := fraction_step Kv ii
  let := f.toAlgebra
  have iF : (algebraMap R F).comp i = (algebraMap Kv F).comp (algebraMap O Kv) :=
    hf.symm
  obtain ⟨g, hg⟩ := fraction_step F jinj
  let := g.toAlgebra
  have jF : (algebraMap F _).comp (algebraMap R F) = j :=
    hg
  have : IsScalarTower Kv F (AlgebraicClosure Kv) := .of_algebraMap_eq' (by
    refine IsFractionRing.ringHom_ext (A := O) ?_
    have e : (algebraMap Kv _).comp (algebraMap O Kv) =
        ((algebraMap F (AlgebraicClosure Kv)).comp (algebraMap Kv F)).comp (algebraMap O Kv) := by
      rw [RingHom.comp_assoc, ← iF, ← RingHom.comp_assoc, jF, ji]
    exact DFunLike.congr_fun e)
  have inj' : Function.Injective ((algebraMap R F).comp φ) :=
    (IsFractionRing.injective ..).comp φinj
  obtain ⟨ψ,wψ⟩ := fraction_step F inj'
  have comm : ψ.comp (algebraMap Kv F) = algebraMap Kv F := by
    apply IsFractionRing.ringHom_ext (A := O)
    have e : (ψ.comp (algebraMap Kv F)).comp (algebraMap O Kv) =
        (algebraMap Kv F).comp (algebraMap O Kv) := by
      rw [RingHom.comp_assoc, ← iF, ← RingHom.comp_assoc, wψ, RingHom.comp_assoc, φi]
    exact DFunLike.congr_fun e
  let τ : F →ₐ[Kv] F := ⟨ψ, DFunLike.congr_fun comm⟩
  have test {f g : F →+* AlgebraicClosure Kv} :
      f = g ↔ f.comp (algebraMap R F) = g.comp (algebraMap R F) :=
    ⟨fun h => by rw [h], fun h =>
      IsFractionRing.ringHom_ext (A := R) (DFunLike.congr_fun h)⟩
  exact ⟨{
    R, i, max, res, surj, res_i, F, iF, φ, φi, fr, qpow, fr_res, τ
    τφ := wψ
    inertia_iff σ := by rw [wi, test, RingHom.comp_assoc, jF]
    geomFrob_iff σ := by
      rw [wf]
      change _ ↔ _ = (algebraMap F _).comp ψ
      rw [test, RingHom.comp_assoc, RingHom.comp_assoc, wψ,
        ← RingHom.comp_assoc φ (algebraMap R F) _, jF]
  }⟩

lemma geomFrob_one (σ : Gal Kv) : geomFrob 1 σ ↔ inertia σ := by
  simp [geomFrob, inertia]

private lemma geom_test [Finite k] (σ : Gal Kv) (n : ℕ)
    (f : AlgebraicClosure k →+* AlgebraicClosure Kv)
    (g : AlgebraicClosure k →+* AlgebraicClosure Kv)
    (h : ∀ y, (g y)^n = f y) :
    geomFrob n σ ↔ ∀ y, σ (f y) = g y := by
  constructor
  · intro w y
    rcases eq_or_ne y 0 with rfl|hy
    · simp
    rw [← h, map_pow]
    exact w _ ((root_of_algebraic k hy).map g)
  · intro w x hx
    obtain ⟨y,rfl⟩ := Root.mem f hx
    rw [w,h]

open scoped TensorProduct

open Algebra.TensorProduct

omit [IsLocalRing O] [Algebra O Kv] in
private lemma geom_tensor [Algebra k O] [Finite k] (σ : Gal Kv) (n : ℕ)
    (f g : O ⊗[k] AlgebraicClosure k →+* AlgebraicClosure Kv)
    (h₁ : ∀ x, σ (f (x ⊗ₜ 1)) = g (x ⊗ₜ 1))
    (h₂ : ∀ y, g (1 ⊗ₜ y)^n = f (1 ⊗ₜ y)) :
    geomFrob n σ ↔ σ.toAlgHom.toRingHom.comp f = g := by
  rw [geom_test Kv σ n (f.comp includeRight.toRingHom) (g.comp includeRight.toRingHom) h₂]
  exact ⟨fun h => ringHom_ext (RingHom.ext h₁) (RingHom.ext h),
    fun h y => DFunLike.congr_fun h (1 ⊗ₜ y)⟩

omit [IsLocalRing O] [Algebra O Kv] in
private lemma tensor_map [Algebra k O] (p : O →+* AlgebraicClosure Kv) :
    ∃ j : O ⊗[k] AlgebraicClosure k →+* AlgebraicClosure Kv, ∀ x, j (x ⊗ₜ 1) = p x := by
  let := (p.comp (algebraMap k O)).toAlgebra
  let f : O →ₐ[k] AlgebraicClosure Kv := ⟨p, fun _ => rfl⟩
  let g : AlgebraicClosure k →ₐ[k] AlgebraicClosure Kv := IsAlgClosed.lift
  refine ⟨(lift f g (fun _ _ => .all ..)).toRingHom, fun x => ?_⟩
  simp
  rfl

end

open scoped TensorProduct
open Algebra.TensorProduct

variable {O k : Type} [CommRing O] [Field k] (Kv : Type) [Field Kv] [Algebra O Kv]

lemma unram_nonempty [Algebra k O] [Finite k] [IsDomain O] [IsDiscreteValuationRing O]
    [HenselianLocalRing O] [IsFractionRing O Kv] (r : O →ₐ[k] k) :
    Nonempty (Unram Kv r.toRingHom) := by
  let R := O ⊗[k] AlgebraicClosure k
  let p := (algebraMap Kv (AlgebraicClosure Kv)).comp (algebraMap O Kv)
  obtain ⟨j, ji⟩ := tensor_map (k := k) Kv p
  have jp : j.comp (algebraMap O R) = p := RingHom.ext ji
  obtain ⟨jinj,dom,dvr⟩ := constDVR r j (by
    rw [jp]
    exact (algebraMap Kv _).injective.comp (IsFractionRing.injective O Kv))
  have : HenselianLocalRing R := OAI.NumberTheory.Transcendence.Hensel.henselian_of_integral O
  let := Fintype.ofFinite k
  let fr := (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)).symm
  have qpow (y) : (fr y)^(Nat.card k) = y := by
    rw [Nat.card_eq_fintype_card]
    exact fr.symm_apply_apply _
  let φ : R ≃ₐ[k] R := congr (AlgEquiv.refl : O ≃ₐ[k] O) fr
  have φt (x) (y) : φ (x ⊗ₜ y) = x ⊗ₜ fr y :=
    map_tmul (AlgHom.id k O) fr.toAlgHom x y
  have hj (σ : Gal Kv) (x : O) : σ (j (x ⊗ₜ 1)) = j (x ⊗ₜ 1) := by
    rw [ji]
    exact σ.commutes _
  refine frac_lift Kv _ (algebraMap O R) ?_ (constEv r).toRingHom (constEv_surj r)
    ?_ φ.toAlgHom.toRingHom φ.injective ?_ fr qpow ?_ j jinj jp ?_ ?_ (FractionRing R)
  · exact (constEv_ker r).symm.trans (ker_eq_maximalIdeal (constEv r).toRingHom (constEv_surj r))
  · exact RingHom.ext fun x => (constEv_tmul r x 1).trans (mul_one _)
  · refine RingHom.ext fun x => ?_
    change φ (x ⊗ₜ 1) = x ⊗ₜ 1
    rw [φt, map_one]
  · refine RingHom.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul x y =>
      change fr (constEv r _) = constEv r (φ _)
      rw [φt, constEv_tmul, constEv_tmul, map_mul, AlgEquiv.commutes]
  · intro σ
    rw [← geomFrob_one]
    exact geom_tensor Kv σ _ _ _ (hj σ) (fun _ => pow_one _)
  · intro σ
    apply geom_tensor
    · intro x
      change _ = j (φ _)
      rw [φt, map_one, hj]
    · intro y
      change j (φ _)^_ = _
      rw [φt, ← map_pow, tmul_pow, one_pow, qpow]

end OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly
