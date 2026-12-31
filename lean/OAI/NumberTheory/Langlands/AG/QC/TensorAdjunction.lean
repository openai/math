module

public import OAI.NumberTheory.Langlands.AG.QC.DualIso
public import OAI.NumberTheory.Langlands.AG.QC.ProjectionMap

/-!
# Bundle tensor adjunction and projection formula

The contraction identifies morphisms into `N ⊗ E` with morphisms into
`N` after tensoring the source by `dual E`. The projection map is
invertible when tensoring with a bundle, by a chain of adjunctions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

open scoped TensorProduct

variable {k : Type} [CommRing k] {X Y : Space k}

section
variable (E : Bund X) {M M' N N' : QC X} {A : CommAlgCat.{0} k} {x : X A}

/-- Tensor with a bundle as internal Hom from its dual. -/
def contractionIso (N : QC X) :
    N.tensor E.obj ≅ homObj E.dual N :=
  tensorComm _ _ ≪≫ tensorIso (bidualIso E) (Iso.refl N) ≪≫ dualTensorIso _ _

@[simp] lemma happ_contractionIso (n : N.obj x) (e : E.obj.obj x) (v : (dual E).obj x) :
    happ ((contractionIso E N).hom.app x (n ⊗ₜ e)) v =
      (happ v e : A) • n := by simp [contractionIso]

/-- Adjunction by contraction. -/
def contraction (M N : QC X) :
    (M ⟶ N.tensor E.obj) ≃ (M.tensor (dual E) ⟶ N) :=
  ((Iso.refl M).homCongr (contractionIso E N)).trans (curryEquiv M E.dual N).symm

lemma contraction_apply (u : M ⟶ N.tensor E.obj) :
    contraction E M N u = uncurry (u ≫ (contractionIso E N).hom) := by
  simp [contraction,Iso.homCongr_apply,curryEquiv]

lemma contraction_left (a : M' ⟶ M) (u : M ⟶ N.tensor E.obj) :
    contraction E _ _ (a ≫ u) =
      tensorHom a (𝟙 _) ≫ contraction E _ _ u := by
  apply tensor_hom_ext
  intro A x m v
  simp [contraction_apply]
  rw [uncurry_tmul,uncurry_tmul]
  rfl

lemma contractionIso_natural (b : N ⟶ N') :
    tensorHom b (𝟙 _) ≫ (contractionIso E N').hom =
      (contractionIso E N).hom ≫ homObjMap _ _ (𝟙 _) b := by
  apply tensor_hom_ext
  intro A x n e
  apply happ_ext
  intro v
  simp

lemma contraction_right (u : M ⟶ N.tensor E.obj) (b : N ⟶ N') :
    contraction E _ _ (u ≫ tensorHom b (𝟙 _)) =
      contraction E _ _ u ≫ b := by
  rw [contraction_apply,contraction_apply,Category.assoc,contractionIso_natural]
  apply tensor_hom_ext
  intro A x m v
  simp

lemma pull_contraction (f : Y ⟶ X) (u : M ⟶ N.tensor E.obj) :
    (QC.pull f).map (contraction E _ _ u) =
      contraction ((Bund.pull f).obj E) ((QC.pull f).obj M) ((QC.pull f).obj N)
        ((QC.pull f).map u) := rfl

/-- Tensor adjunction. -/
def tensorDualAdjunction :
    tensorRight (dual E) ⊣ tensorRight E.obj :=
  Adjunction.mkOfHomEquiv {
    homEquiv M N := (contraction E M N).symm
    homEquiv_naturality_left_symm := contraction_left E
    homEquiv_naturality_right := by
      intro M N N' u b
      apply (contraction E M N').injective
      simp [contraction_right] }

end

lemma tensorDualAdjunction_symm (E : Bund X) (M N : QC X) :
    ((tensorDualAdjunction E).homEquiv M N).symm = contraction E M N := by
  rw [tensorDualAdjunction,Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- Projection formula for bundles. -/
lemma IsBundle.projection (f : X ⟶ Y) [HasPush f] (M : QC X) {N : QC Y}
    (h : N.IsBundle) : IsIso (projectionMap f M N) := by
  rw [isIso_iff_yoneda_map_bijective]
  intro T
  let E : Bund Y := ⟨N,h⟩
  let F := (Bund.pull f).obj E
  let c := contraction E T ((push f).obj M)
  let d := contraction F ((QC.pull f).obj T) M
  let p := (pushHomEquiv f (T.tensor (dual E)) M).symm
  let q := (pushHomEquiv f T (M.tensor ((QC.pull f).obj N))).symm
  let e := c.trans (p.toEquiv.trans (d.symm.trans q.toEquiv.symm))
  suffices hh : (fun u => u ≫ projectionMap f M N) = (e : _ → _) by
    exact hh.symm ▸ e.bijective
  funext u
  change _ = q.symm (d.symm (p (c u)))
  erw [LinearEquiv.eq_symm_apply, Equiv.eq_symm_apply]
  dsimp only [p,q,c]
  rw [pushHomEquiv_symm, pushHomEquiv_symm,Functor.map_comp,Category.assoc,
    projectionMap_counit,pull_contraction]
  exact contraction_right F _ _

end QC
end OAI.NumberTheory.Langlands.AG
