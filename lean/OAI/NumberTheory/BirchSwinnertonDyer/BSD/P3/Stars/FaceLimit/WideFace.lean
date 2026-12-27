module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sample
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Gluing

/-!
# Viewing a formal face as receiving evaluations on long stars
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

variable {X Y : Subtype p ⥤ C}

namespace FaceLimit

variable (F : FaceLimit X) (G' : FaceLimit Y)
variable (hp : Domain b p) (E : Extension X hp.valid) (H : Extension Y hp.valid)

section
variable [HasZeroMorphisms C]

/-- Extend the cone uniquely to long stars, keeping the same objects. -/
def wideCone : FaceCone E.wide F.diagram :=
  (FaceCone.exists_enlarge hp (.long b) hp.valid E.subdiv rfl
    (F.toFaceCone.map E.iso.inv)).choose

lemma wideCone_reduce :
    (F.wideCone hp E).reduce hp.valid = F.toFaceCone.map E.iso.inv :=
  (FaceCone.exists_enlarge hp (.long b) hp.valid E.subdiv rfl
    (F.toFaceCone.map E.iso.inv)).choose_spec

lemma wideCone_complete : (F.wideCone hp E).Complete := by
  rw [← FaceCone.complete_reduce_iff _ hp (.long b) hp.valid E.subdiv rfl, wideCone_reduce]
  exact F.complete.transport E.iso.symm

/-- The same formal objects, now exhibiting the limit on long stars. -/
def wide : FaceLimit E.wide := (F.wideCone_complete hp E).toFaceLimit

lemma wide_proj {s} (A : Subtype p) (h : s ⊆ A.val.face) :
    (F.wide hp E).proj (widen hp.valid A) h = F.proj A h ≫ E.iso.inv.app A :=
  congrArg (fun c => c.proj A h) (F.wideCone_reduce hp E)


@[reassoc]
lemma wide_proj_hom {s} (A : Subtype p) (h : s ⊆ A.val.face) :
    (F.wide hp E).proj (widen hp.valid A) h ≫ E.iso.hom.app A = F.proj A h :=
  by
    erw [F.wide_proj hp E A h, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

lemma map_wide (f : X ⟶ Y) :
    (F.wide hp E).map (G'.wide hp H) (E.map hp H f) = F.map G' f := by
  ext s
  apply G'.hom_ext
  intro A e
  have k :
      (E.map hp H f).app (widen hp.valid A) ≫ H.iso.hom.app A =
        E.iso.hom.app A ≫ f.app A :=
    congrArg (fun g => g.app A) (E.map_iso_hom hp H f)
  erw [map_app_proj F, ← wide_proj_hom G' hp H, map_app_proj_assoc, k, wide_proj_hom_assoc]

end

-- Separate section: derive zero morphisms from preadditive.

variable [LinearOrder ι] [Preadditive C] [HasFiniteBiproducts C]

open SharedCat

@[reassoc]
lemma wide_eval (A : Sample p) (d : ℤ) :
    (F.wide hp E).eval d (A.relax hp.valid) ≫ (A.cochain d).map E.iso.hom = F.eval d A := by
  let T := ((simplex A.block).offset d).cochainFunctor (C:=C)
  have h : (F.wide hp E).atSample (A.relax hp.valid) ≫
      Functor.whiskerLeft A.stars E.iso.hom = F.atSample A := by
    ext s
    exact F.wide_proj_hom hp E (A.stars.obj s) (A.test.val.face s).ge
  exact (T.map_comp _ _).symm.trans (congrArg T.map h)

end FaceLimit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
