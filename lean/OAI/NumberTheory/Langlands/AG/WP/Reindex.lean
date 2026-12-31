module

public import OAI.NumberTheory.Langlands.AG.WP.Arrow.ArrowIso
public import OAI.NumberTheory.Langlands.AG.WP.Action
public import OAI.NumberTheory.Langlands.AG.Reindex

import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-! # Reindex WP -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.WP
open _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y}
  {A B : CommAlgCat.{0} k}
  {I : Type} [Finite I]
  (w : Weights I) {f : X ⟶ Y} {g : Y ⟶ Z}

namespace Arrow
variable {E : I → QC X} {F : I → QC Y} {N : I → QC Z}
    (e : ∀ i, (QC.pull f).obj (F i) ≅ E i)

def reindex : Arrow f E F :=
  linear (fun i => QC.Surjective.of_isIso (e i).hom)

omit [Finite I] in
lemma reindex_isIso (i) : IsIso ((reindex e).part i) := by
  apply QC.isIso_of_app_bijective
  intro A x
  exact Function.bijective_id.prodMap (QC.appEquiv (e i) x).bijective

lemma reindex_pb : IsPullback ((reindex e).map w) (π w E) (π w F) f :=
  (reindex e).isPullback w (reindex_isIso e)

omit [Finite I] in
lemma reindex_comp (j : ∀ i, (QC.pull g).obj (N i) ≅ F i)
    (l : ∀ i, (QC.pull (f ≫ g)).obj (N i) ≅ E i)
    (h : ∀ i, (l i).hom = (QC.pull f).map (j i).hom ≫ (e i).hom) :
    reindex l = (reindex e).comp (reindex j) := by
  apply Arrow.ext
  funext i
  change QC.prodHom _ (l i).hom = _
  rw [h]
  rfl


omit [Finite I] in
lemma reindex_id (l : ∀ i, (QC.pull (𝟙 X)).obj (E i) ≅ E i)
    (h : ∀ i, (l i).hom = 𝟙 _) :
    reindex l = refl _ := by
  apply Arrow.ext
  funext i
  change QC.prodHom _ (l i).hom = _
  rw [h]
  rfl

omit [Finite I] in
lemma reindex_refl (f : X ⟶ Y) (F : I → QC Y) :
    reindex (fun _ => Iso.refl _) = base f F := rfl

end Arrow

variable {E : I → EQC G} {F : I → EQC H} {u : GD.Map G H f}
    (e : ∀ i, (EQC.pull u).obj (F i) ≅ E i)

def eArrow : Arrow f (family E) (family F) :=
  Arrow.reindex (fun i => EQC.under (e i))

lemma eArrow_pb :
    IsPullback ((eArrow e).map w) (π w (family E)) (π w (family F)) f :=
  Arrow.reindex_pb w _

def ePart (i) : (EQC.pull u).obj (eblock (F i)) ⟶ eblock (E i) :=
  EQC.prodHom (𝟙 (EQC.unit G)) (e i).hom

def eCoeff : (EQC.pull u).obj (eforms w F) ⟶ eforms w E :=
  EQC.qsumHom (fun t : w.Word => EQC.wordHom (ePart e) t.val)

def ePay :
    (EQC.pull ((action w E).map.trans u)).obj (eforms w F) ⟶ (eLine w E).sheaf :=
  (EQC.pull (action w E).map).map (eCoeff w e) ≫ eqForm w E

lemma eMotion :
    (action w F).Motion ((eArrow e).map w) ((action w E).map.trans u) :=
  motion (ePay w e) _ ((eArrow e).left_lineIso w)

lemma exists_eIso :
    ∃ i : ((eLine w F).pull (eMotion w e).map).sheaf ≅ (eLine w E).sheaf,
      i.hom.hom = ((eArrow e).lineIso w).hom :=
  motion_iso (t:= (eArrow e).map w) (u:= (action w E).map.trans u)
    (ePay w e) _ ((eArrow e).left_lineIso w)

def eIso : ((eLine w F).pull (eMotion w e).map).sheaf ≅ (eLine w E).sheaf :=
  EQC.forceIso ((eArrow e).lineIso w) (exists_eIso w e)

lemma eIso_hom : (eIso w e).hom.hom = ((eArrow e).lineIso w).hom :=
  rfl

end OAI.NumberTheory.Langlands.AG.WP
