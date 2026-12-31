module

public import OAI.NumberTheory.Langlands.AG.QC.PushMate
public import OAI.NumberTheory.Langlands.AG.QC.Sec.TensorSec
public import OAI.NumberTheory.Langlands.AG.QC.TensorFunctor

/-!
# Projection formula map
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

variable {k : Type} [CommRing k] {X Y : Space k} (f : X ⟶ Y) [HasPush f]
  {M M' : QC X} {N N' : QC Y}

/-- Projection formula map `f_* M ⊗ N ⟶ f_* (M ⊗ f^* N)`. -/
def projectionMap (M : QC X) (N : QC Y) :
    ((push f).obj M).tensor N ⟶ (push f).obj (M.tensor ((pull f).obj N)) :=
  pushHomEquiv f _ _ (tensorHom (pushCounit f M) (𝟙 ((pull f).obj N)))

lemma projectionMap_counit (M : QC X) (N : QC Y) :
    (pull f).map (projectionMap f M N) ≫ pushCounit f (M.tensor ((pull f).obj N)) =
      tensorHom (pushCounit f M) (𝟙 ((pull f).obj N)) :=
  pushHomEquiv_counit _

@[reassoc] lemma projectionMap_naturality (u : M ⟶ M') (v : N ⟶ N') :
    tensorHom ((push f).map u) v ≫ projectionMap f M' N' =
      projectionMap f M N ≫ (push f).map (tensorHom u ((pull f).map v)) := by
  apply push_ext
  rw [Functor.map_comp, Category.assoc, projectionMap_counit,
    Functor.map_comp, Category.assoc, pushCounit_naturality,
    ← Category.assoc _ (pushCounit ..) _, projectionMap_counit,
    pull_tensorHom]
  change tensorHom ((pull f).map ((push f).map u)) ((pull f).map v) ≫
    tensorHom (pushCounit f M') (𝟙 _) =
      tensorHom (pushCounit f M) (𝟙 _) ≫ tensorHom u ((pull f).map v)
  rw [← tensorHom_comp, ← tensorHom_comp,
    pushCounit_naturality, Category.id_comp, Category.comp_id]

@[reassoc] lemma projectionMap_naturality_left (u : M ⟶ M') (N : QC Y) :
    tensorHom ((push f).map u) (𝟙 N) ≫ projectionMap f M' N =
      projectionMap f M N ≫ (push f).map (tensorHom u (𝟙 ((pull f).obj N))) :=
  projectionMap_naturality f u (𝟙 N)

@[reassoc] lemma projectionMap_naturality_right (M : QC X) (v : N ⟶ N') :
    tensorHom (𝟙 ((push f).obj M)) v ≫ projectionMap f M N' =
      projectionMap f M N ≫ (push f).map (tensorHom (𝟙 M) ((pull f).map v)) := by
  rw [← (push f).map_id M, projectionMap_naturality]

/-- Projection formula as natural in the first variable. -/
def projectionNat (N : QC Y) :
    push f ⋙ tensorRight N ⟶ tensorRight ((pull f).obj N) ⋙ push f where
  app M := projectionMap f M N
  naturality _ _ u := projectionMap_naturality_left f u N

lemma projectionNat_app (N : QC Y) (M : QC X) :
    (projectionNat f N).app M = projectionMap f M N := rfl

lemma pushSecEquiv_projectionMap (s : ((push f).obj M).Sec) (t : N.Sec) :
    pushSecEquiv f _ ((s.tensor t).map (projectionMap f M N)) =
      (pushSecEquiv f M s).tensor (t.pull f) := by
  rw [pushSecEquiv_apply, Sec.pull_map, ← Sec.map_comp,
    projectionMap_counit, pushSecEquiv_apply]
  rfl

lemma right_projectionMap (M : QC X) (t : N.Sec) :
    t.right ((push f).obj M) ≫ projectionMap f M N =
      (push f).map ((t.pull f).right M) := by
  apply push_ext
  rw [Functor.map_comp, Category.assoc, projectionMap_counit, pushCounit_naturality]
  rfl

end QC
end OAI.NumberTheory.Langlands.AG
