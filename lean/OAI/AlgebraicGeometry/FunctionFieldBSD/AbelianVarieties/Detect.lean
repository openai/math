module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Character
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.CoordRank
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import Mathlib.RingTheory.Flat.LocallyFree
import Mathlib.Algebra.Algebra.Epi
import Mathlib.RingTheory.Spectrum.Prime.Module

/-!
# Detecting monomorphisms on finite flat schemes
-/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Function
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.AGp

variable {S X Y : Scheme.{0}}

/-- w is injective on noetherian points lying over u. -/
@[expose] public def Sep (π : X ⟶ S) (w : X ⟶ Y) {U : Scheme} (u : U ⟶ S) : Prop :=
  ∀ {B : Type} [CommRing B] [IsNoetherianRing B] (v : U.pt B) (x y : X.pt B),
    π.pt x = u.pt v → w.pt x = w.pt y → x = y

open Covector

namespace Sep

section

variable {R M N B : Type} [CommRing R] [CommRing M] [CommRing N] [CommRing B]
  [Algebra R M] [Algebra R N]

def Test (g : M →ₐ[R] N) (B : Type) [CommRing B] [Algebra R B] : Prop :=
  ∀ a b : N →ₐ[R] B, a.comp g = b.comp g → a = b

lemma test_of_surj (g : M →ₐ[R] N) (h : Surjective g) [Algebra R B] : Test g B := by
  intro a b e
  ext n
  obtain ⟨m,rfl⟩ := h n
  exact DFunLike.congr_fun e m

open Algebra.TensorProduct in
lemma test_surj [IsNoetherianRing R] [Module.Finite R N] (g : M →ₐ[R] N)
    (h : ∀ (D : Type) [CommRing D] [Algebra R D] [IsNoetherianRing D], Test g D) :
    Surjective g := by
  let := g.toAlgebra
  have : IsScalarTower R M N := .of_algebraMap_eq fun x => (g.commutes x).symm
  have := Module.Finite.of_restrictScalars_finite R M N
  have := IsNoetherianRing.of_finite R N
  have := IsNoetherianRing.of_finite N (N ⊗[M] N)
  change Surjective (algebraMap M N)
  rw [← Algebra.isEpi_iff_surjective_algebraMap_of_finite, Algebra.isEpi_iff_forall_one_tmul_eq]
  intro x
  let a : N →ₐ[M] N ⊗[M] N := includeRight
  let b : N →ₐ[M] N ⊗[M] N := includeLeft
  exact DFunLike.congr_fun (h _ (a.restrictScalars R) (b.restrictScalars R)
    (AlgHom.ext fun m => (a.commutes m).trans (b.commutes m).symm)) x

variable (K : Type) [CommRing K] [Algebra R K]

abbrev tensor (g : M →ₐ[R] N) := Algebra.TensorProduct.map (AlgHom.id K K) g

lemma test_tensor [Algebra R B] [Algebra K B] [IsScalarTower R K B] (g : M →ₐ[R] N) :
    Test (tensor K g) B ↔ Test g B := by
  unfold Test
  have e (a : K ⊗[R] N →ₐ[K] B) :
      ((AlgHom.liftEquiv R K N B).symm a).comp g =
        (AlgHom.liftEquiv R K M B).symm (a.comp (tensor K g)) :=
    AlgHom.ext fun x => by simp [AlgHom.liftEquiv_symm_apply,tensor]
  refine (AlgHom.liftEquiv R K N B).symm.forall_congr fun a =>
    (AlgHom.liftEquiv R K N B).symm.forall_congr fun b => ?_
  rw [e,e, EmbeddingLike.apply_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq]

end

variable {π : X ⟶ S} {σ : Y ⟶ S} {w : X ⟶ Y}

section

variable [IsAffine S] [IsAffine X] [IsAffine Y]

lemma test_map (e : w ≫ σ = π) (B : Type) [CommRing B] [Algebra (Reg S) B] :
    Test (Covector.map w e) B ↔ ∀ x y : X.pt B, π.pt x = sp S B → w.pt x = w.pt y → x = y := by
  constructor
  · intro h x y hx hy
    have h' : π.pt y = sp S B := by rw [← hx,← e]; exact congrArg σ.pt hy.symm
    exact congrArg Subtype.val (evalAlg_bijective.injective
      (h (evalAlg ⟨x,hx⟩) (evalAlg ⟨y,h'⟩) (AlgHom.coe_ringHom_injective
        (congrArg Scheme.pt.evalΓ hy))))
  · intro h a b hab
    obtain ⟨x,rfl⟩ := evalAlg_bijective.surjective a
    obtain ⟨y,rfl⟩ := evalAlg_bijective.surjective b
    exact congrArg evalAlg (Subtype.ext (h _ _ x.prop (eval_bijective.injective
      (congrArg AlgHom.toRingHom hab))))

lemma sep_sp [IsFinite π] (e : w ≫ σ = π) (K : Type) [CommRing K] [Algebra (Reg S) K]
    [IsNoetherianRing K] :
    Sep π w (sp S K).hom ↔ Surjective (tensor K (Covector.map w e)) := by
  constructor
  · intro h
    apply test_surj
    intro B _ _ _
    let := Algebra.compHom B (algebraMap (Reg S) K)
    have : IsScalarTower (Reg S) K B := .of_algebraMap_eq fun _ => rfl
    rw [test_tensor,test_map]
    intro x y hx
    apply h (Sp.pt (algebraMap K B))
    exact hx.trans (sp_map (IsScalarTower.toAlgHom (Reg S) K B)).symm
  · intro h B _ _ v x y hx
    obtain ⟨f,rfl⟩ := Sp.ptEquiv.symm.surjective v
    let := f.toAlgebra
    let := Algebra.compHom B (algebraMap (Reg S) K)
    have : IsScalarTower (Reg S) K B := .of_algebraMap_eq fun _ => rfl
    have := test_of_surj (B := B) _ h
    rw [test_tensor,test_map] at this
    exact this _ _ (hx.trans (sp_map (IsScalarTower.toAlgHom (Reg S) K B)))

end

section

variable {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  (K : Type) [Field K] [Algebra R K]

lemma nonmem [Module.Finite R M] (p : PrimeSpectrum R)
    (hp : p.asIdeal = RingHom.ker (algebraMap R K)) :
    p ∉ Module.support R M ↔ Subsingleton (K ⊗[R] M) := by
  let := (Ideal.ResidueField.lift _ _ hp.le (fun _ h => isUnit_iff_ne_zero.mpr fun h' =>
    h (hp.ge h'))).toAlgebra
  have : IsScalarTower R p.asIdeal.ResidueField K := .of_algebraMap_eq fun x =>
    (Ideal.ResidueField.lift_algebraMap ..).symm
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton,
    ← (TensorProduct.AlgebraTensorModule.cancelBaseChange R p.asIdeal.ResidueField K K M).subsingleton_congr]
  constructor
  · intro; infer_instance
  · intro; exact Module.FaithfullyFlat.lTensor_reflects_triviality p.asIdeal.ResidueField K _

lemma nonmem_coker (g : M →ₗ[R] N) [Module.Finite R N] (p : PrimeSpectrum R)
    (hp : p.asIdeal = RingHom.ker (algebraMap R K)) :
    p ∉ Module.support R (N ⧸ g.range) ↔ Surjective (LinearMap.lTensor K g) := by
  rw [nonmem K p hp,
    ← (lTensor.equiv K g.exact_map_mkQ_range g.range.mkQ_surjective).subsingleton_congr,
    Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]

end

def bad (e : w ≫ σ = π) := Module.support (Reg S) (Coord π ⧸ (Covector.map w e).toLinearMap.range)

abbrev spec (S : Scheme) : S → PrimeSpectrum (Reg S) := S.toSpecΓ

variable [IsAffine S] [IsFinite π] [IsFinite σ]

lemma bad_field (e : w ≫ σ = π) {K : Type} [Field K] (u : S.pt K) :
    Sep π w u.hom ↔ spec S u.support ∉ bad e := by
  have := isAffine_of_isAffineHom π
  have := isAffine_of_isAffineHom σ
  let := u.evalΓ.toAlgebra
  have eu : sp S K = u := eval_bijective.injective sp_evalΓ
  rw [bad, nonmem_coker K]
  · conv_lhs => rw [← eu, sep_sp e]
    rfl
  · exact (Sp.support_asIdeal_field (S.toSpecΓ.pt u)).trans
      (congrArg RingHom.ker u.toRingHom_pt_toSpecΓ)

public lemma exists_open (e : w ≫ σ = π) :
    ∃ U : Set S, _root_.IsOpen U ∧ ∀ {K : Type} [Field K] (u : S.pt K),
      Sep π w u.hom ↔ u.support ∈ U := by
  have h : IsClosed (bad e) := Module.isClosed_support ..
  exact ⟨_,h.isOpen_compl.preimage S.toSpecΓ.continuous,bad_field e⟩

lemma surj (e : w ≫ σ = π)
    (h : ∀ {K : Type} [Field K] (u : S.pt K), Sep π w u.hom) :
    Surjective (Covector.map w e).toLinearMap := by
  rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff,
    ← Module.support_eq_empty_iff (R := Reg S), Set.eq_empty_iff_forall_notMem]
  have hs : Surjective (spec S) := S.toSpecΓ.surjective
  intro p
  obtain ⟨x,rfl⟩ := hs p
  have h' := (bad_field e _).mp (h (S.ptRes x))
  simpa [bad] using h'

variable [Flat π] [LocallyOfFinitePresentation π] [Flat σ] [LocallyOfFinitePresentation σ]

public lemma finite (e : w ≫ σ = π)
    (h : ∀ {K : Type} [Field K] (u : S.pt K), Sep π w u.hom) :
    π.finrank ≤ σ.finrank ∧ (π.finrank = σ.finrank → IsIso w) := by
  have := isAffine_of_isAffineHom π
  have := isAffine_of_isAffineHom σ
  have hs : Surjective (spec S) := S.toSpecΓ.surjective
  constructor
  · intro x
    rw [coord_rank π, coord_rank σ]
    change Module.rankAtStalk _ (spec S x) ≤ Module.rankAtStalk _ (spec S x)
    rw [Module.rankAtStalk_eq_finrank_tensorProduct, Module.rankAtStalk_eq_finrank_tensorProduct]
    exact LinearMap.finrank_le_finrank_of_surjective (LinearMap.baseChange_surjective _ (surj e h))
  · intro r
    have rank (p : PrimeSpectrum (Reg S)) :
        Module.rankAtStalk (Coord σ) p = Module.rankAtStalk (Coord π) p := by
      obtain ⟨x,rfl⟩ := hs p
      rw [← coord_rank σ, ← coord_rank π, r]
    have : IsIso w.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr
      (Module.bijective_of_surjective_of_rankAtStalk_eq (surj e h) (fun _ _ => rank _))
    have : IsIso (w ≫ Y.toSpecΓ) := by rw [Scheme.toSpecΓ_naturality]; infer_instance
    exact IsIso.of_isIso_comp_right w Y.toSpecΓ

end Sep
end OAI.NumberTheory.Transcendence.AGp
