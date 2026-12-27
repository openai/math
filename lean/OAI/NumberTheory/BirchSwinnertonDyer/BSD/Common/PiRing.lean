module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points
public import Mathlib.AlgebraicGeometry.Limits

/-! Points on a finite product of rings. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {K : Type} [CommRing K] {ι : Type} [Finite ι]
variable {R : ι → Type} [∀ i, CommRing (R i)]
variable (f : ∀ i, K →+* R i)

namespace Sch

set_option backward.isDefEq.respectTransparency false in
lemma ptPi_bijective (X : Sch K) :
    Function.Bijective (fun (x : X.pt (.pi f)) i =>
      X.map (g := f i) (Pi.evalRingHom R i) rfl x) := by
  let S i := CommRingCat.of (R i)
  constructor
  · intro x y h
    apply (X.model.equiv _).injective
    ext1
    apply (cancel_epi (sigmaSpec S)).mp
    refine Sigma.hom_ext _ _ (fun i => ?_)
    rw [ι_sigmaSpec_assoc, ι_sigmaSpec_assoc]
    have hi := congrArg (X.model.equiv _) (congrFun h i)
    rw [X.model.naturality, X.model.naturality] at hi
    exact congrArg (fun g => g.left) hi
  · intro x
    let u i := X.model.equiv (f i) (x i)
    let g := inv (sigmaSpec S) ≫ Sigma.desc (fun i => (u i).left)
    have hg : g ≫ X.scheme.hom = (spOver (.pi f)).hom := by
      apply (cancel_epi (sigmaSpec S)).mp
      refine Sigma.hom_ext _ _ (fun i => ?_)
      rw [ι_sigmaSpec_assoc S i (spOver _).hom]
      dsimp only [g]
      rw [Category.assoc, IsIso.hom_inv_id_assoc, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc]
      exact (Over.w (u i)).trans (Over.w
        (spOverMap (f := .pi f) (g := f i) (Pi.evalRingHom R i) rfl)).symm
    refine ⟨(X.model.equiv _).symm (Over.homMk g hg), ?_⟩
    funext i
    apply (X.model.equiv _).injective
    rw [X.model.naturality, Equiv.apply_symm_apply]
    ext1
    exact (ι_sigmaSpec_assoc S i g).symm.trans (by simp [g, u])

@[instance_reducible]
def ptPi (X : Sch K) : X.pt (.pi f) ≃ (∀ i, X.pt (f i)) :=
  Equiv.ofBijective _ (X.ptPi_bijective f)

lemma ptPi_apply (X : Sch K) (x : X.pt (.pi f)) (i : ι) :
    X.ptPi f x i = X.map (Pi.evalRingHom R i) rfl x := rfl

end Sch

namespace GS

@[instance_reducible]
def ptPi (X : GS K) : X.pt (.pi f) ≃+ (∀ i, X.pt (f i)) where
  toEquiv := X.space.ptPi f
  map_add' _ _ := funext fun i => (X.map (Pi.evalRingHom R i) rfl).map_add _ _

lemma ptPi_apply (X : GS K) (x : X.pt (.pi f)) (i : ι) :
    X.ptPi f x i = X.map (Pi.evalRingHom R i) rfl x := rfl

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
