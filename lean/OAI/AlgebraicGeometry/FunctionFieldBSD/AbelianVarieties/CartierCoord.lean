module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart
public import Mathlib.RingTheory.Bialgebra.Convolution

/-!
# Coordinate bialgebra of an affine group scheme
-/

@[expose] public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry WithConv
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.AGp.Covector

variable {S T X Y : Scheme.{0}} {π : X ⟶ S} {σ : Y ⟶ S}

def Coord (_π : X ⟶ S) : Type := Γ(X, ⊤)
  deriving CommRing

instance : Algebra Γ(S, ⊤) (Coord π) := π.appTop.hom.toAlgebra

def map (f : X ⟶ Y) (h : f ≫ σ = π) : Coord σ →ₐ[Γ(S, ⊤)] Coord π where
  toRingHom := f.appTop.hom
  commutes' a := by subst π; rfl

variable {D E : Type} [CommRing D] [CommRing E]

lemma eval_bijective [IsAffine X] :
    Function.Bijective (Scheme.pt.evalΓ (X := X) (A := D)) := by
  rw [← funext fun x : X.pt D => x.toRingHom_pt_toSpecΓ]
  exact Sp.ptEquiv.bijective.comp X.toSpecΓ.pt_bijective

variable [IsAffine S] [Algebra Γ(S, ⊤) D] [Algebra Γ(S, ⊤) E]

def sp (S : Scheme) [IsAffine S] (D : Type) [CommRing D] [Algebra Γ(S, ⊤) D] : S.pt D :=
  (eval_bijective.surjective (algebraMap Γ(S, ⊤) D)).choose

lemma sp_evalΓ : (sp S D).evalΓ = algebraMap Γ(S, ⊤) D :=
  (eval_bijective.surjective _).choose_spec

lemma sp_map (φ : D →ₐ[Γ(S, ⊤)] E) : (sp S D).map φ.toRingHom = sp S E := by
  apply eval_bijective.injective
  ext a
  rw [Scheme.pt.evalΓ_map, sp_evalΓ, sp_evalΓ]
  exact φ.commutes a

def evalAlg (x : π.fiberPt (sp S D)) : Coord π →ₐ[Γ(S, ⊤)] D where
  toRingHom := x.val.evalΓ
  commutes' a := by
    change (π.pt x.val).evalΓ a = _
    rw [x.prop, sp_evalΓ]

lemma evalAlg_bijective [IsAffine X] :
    Function.Bijective (evalAlg (π := π) (D := D)) := by
  constructor
  · intro x y h
    exact Subtype.ext (eval_bijective.injective (congrArg AlgHom.toRingHom h))
  intro f
  obtain ⟨x,h⟩ := (eval_bijective (X := X)).surjective f.toRingHom
  refine ⟨⟨x,eval_bijective.injective ?_⟩, AlgHom.coe_ringHom_injective h⟩
  ext a
  rw [sp_evalΓ, Scheme.pt.evalΓ_pt, h]
  exact f.commutes a

variable (K : AGp S) [IsAffine K.alg.X]

abbrev O (K : AGp S) := Coord K.alg.π

def evalPoint : K.pt (sp S D) ≃ (O K →ₐ[Γ(S, ⊤)] D) :=
  Equiv.ofBijective _ evalAlg_bijective

abbrev P := (evalPoint (D := D) K).symm

private lemma comp (f : O K →ₐ[Γ(S, ⊤)] D) (g : D →ₐ[Γ(S, ⊤)] E) :
    P K (g.comp f) = K.map g.toRingHom (sp_map g) (P K f) := by
  obtain ⟨x,rfl⟩ := (evalPoint K).surjective f
  apply (evalPoint K).injective
  simp only [P, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  exact AlgHom.ext fun a => (x.val.evalΓ_map g.toRingHom a).symm

abbrev Reg (S : Scheme) : Type := Γ(S, ⊤)
local notation "R" => Reg S

open Algebra.TensorProduct

def δ : O K →ₐ[R] O K ⊗[R] O K :=
  evalPoint K (P K includeLeft + P K includeRight)

def ε : O K →ₐ[R] R := evalPoint K 0

private lemma mul (g : O K ⊗[R] O K →ₐ[R] D) :
    P K (g.comp (δ K)) = P K (g.comp includeLeft) + P K (g.comp includeRight) := by
  rw [comp, comp, comp, δ, P, Equiv.symm_apply_apply, map_add]

private lemma one (g : R →ₐ[R] D) : P K (g.comp (ε K)) = 0 := by
  rw [comp, ε, P, Equiv.symm_apply_apply, map_zero]

/-- Coordinate bialgebra over affine base. Use as local instance;
make sure to keep the syntax `O K` so the group structure is remembered. -/
abbrev bialg : Bialgebra R (O K) := .ofAlgHom (δ K) (ε K)
  (by
    apply (P K).injective
    rw [← AlgHom.comp_assoc, mul, mul, AlgHom.comp_assoc, map_comp_includeLeft, AlgHom.comp_assoc,
      map_comp_includeRight, map_comp_includeLeft, map_comp_includeRight,
      ← AlgHom.comp_assoc, mul, mul, add_assoc]
    refine congrArg₂ _ (congrArg _ ?_) (congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_)) <;>
      ext <;> simp [Algebra.TensorProduct.one_def])
  (by
    apply (P K).injective
    rw [mul, map_comp_includeLeft, map_comp_includeRight, one, zero_add]
    refine congrArg _ (AlgHom.ext fun x => ?_)
    simp)
  (by
    apply (P K).injective
    rw [mul, map_comp_includeLeft, map_comp_includeRight, one, add_zero]
    refine congrArg _ (AlgHom.ext fun x => ?_)
    simp)

attribute [local instance] bialg

lemma cocomm : Coalgebra.IsCocomm R (O K) where
  comm_comp_comul := by
    have h : ((Algebra.TensorProduct.comm ..).toAlgHom).comp (δ K) = δ K := by
      apply (P K).injective
      rw [mul, δ, add_comm, show P K (evalPoint K _) = _ from (evalPoint K).symm_apply_apply _]
      exact congrArg₂ _ (congrArg _ (by ext; simp)) (congrArg _ (by ext; simp))
    exact congrArg AlgHom.toLinearMap h

def evalMul : K.pt (sp S D) ≃ WithConv (O K →ₐ[R] D) :=
  (evalPoint K).trans (WithConv.equiv _).symm

lemma evalMul_zero : evalMul (D := D) K 0 = 1 := by
  apply (evalMul K).symm.injective
  rw [Equiv.symm_apply_apply]
  exact (one K _).symm

lemma evalMul_add (x y : K.pt (sp S D)) :
    evalMul K (x+y) = evalMul K x * evalMul K y := by
  apply (evalMul K).symm.injective
  rw [Equiv.symm_apply_apply]
  symm
  change P K ((evalMul K x * evalMul K y).ofConv) = _
  have : (evalMul K x * evalMul K y).ofConv =
      (lift (evalPoint K x) (evalPoint K y) (fun _ _ => Commute.all ..)).comp (δ K) :=
    AlgHom.ext fun _ => AlgHom.convMul_apply ..
  rw [this, mul, lift_comp_includeLeft, lift_comp_includeRight']
  simp [P]

end OAI.NumberTheory.Transcendence.AGp.Covector
