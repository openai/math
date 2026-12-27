module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sample

/-!
# Comparison to fewer axes or a smaller base
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

namespace FaceLimit

variable {X Y : Subtype q ⥤ C} (F : FaceLimit X)
variable (le : p ≤ q) (H : FaceLimit ((restrict le).obj X))

section
variable [HasZeroMorphisms C]

def reduceHom : F.diagram ⟶ H.diagram :=
  H.liftMap (F.toFaceCone.reduce le)

@[reassoc (attr := simp)]
lemma reduceHom_proj (s A h) :
    (F.reduceHom le H).app s ≫ H.proj A h = F.proj (widen le A) h :=
  H.liftMap_proj _ s A h

@[reassoc]
lemma reduceHom_naturality (G' : FaceLimit Y) (K : FaceLimit ((restrict le).obj Y))
    (η : X ⟶ Y) :
    F.reduceHom le H ≫ H.map K ((restrict le).map η) =
      F.map G' η ≫ G'.reduceHom le K := by
  ext s
  apply K.hom_ext
  intro A h
  simp only [NatTrans.comp_app, Category.assoc, map_app_proj, reduceHom_proj_assoc,
    reduceHom_proj]
  simp only [restrict, Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app]
  rfl


lemma isIso_liftMap_app {D : Finset ι ⥤ C} (c : FaceCone X D) (s)
    (h : (c.here s).Represents) : IsIso ((F.liftMap c).app s) := by
  obtain ⟨f,e⟩ := h.liftExists (F.toFaceCone.here s)
  have k (A) (a : A.val.face = s) : f ≫ c.proj A a.ge = F.proj A a.ge := e A a
  refine ⟨f,h.hom_ext ?_,F.hom_ext ?_⟩
  · intro A a
    change (_ ≫ _) ≫ c.proj _ _ = _
    rw [Category.assoc,k A a,liftMap_proj, Category.id_comp]
    rfl
  · intro A a
    rw [Category.assoc,liftMap_proj,k A a, Category.id_comp]

lemma isIso_reduceHom_app (hp : Domain b p) (hq : Domain b' q)
    (hx : Subdivision X) (s : Finset ι) (hs : (↑s : Set ι) ⊆ b.axes) :
    IsIso ((F.reduceHom le H).app s) :=
  H.isIso_liftMap_app _ _ ((F.toFaceCone.represents_reduce_iff hp hq le hx s
    (fun _ => hs)).mpr (F.complete.here s))

end

open SharedCat

variable [LinearOrder ι] [Preadditive C] [HasFiniteBiproducts C] (d : ℤ)

@[reassoc]
lemma reduceHom_eval (A : Sample p) :
    (faceCochain d A.block).map (F.reduceHom le H) ≫ H.eval d A =
      F.eval d (A.relax le) := by
  let T := ((simplex A.block).offset d).cochainFunctor (C:=C)
  have e : Functor.whiskerLeft (faceIncl A.block) (F.reduceHom le H) ≫ H.atSample A =
      F.atSample (A.relax le) := by
    ext s; exact F.reduceHom_proj ..
  exact (T.map_comp ..).symm.trans (congrArg T.map e)

@[reassoc]
lemma reduceHom_evalFrom (A : Sample p) {J} (h : A.block ⊆ J) :
    (faceCochain d J).map (F.reduceHom le H) ≫ H.evalFrom d A h =
      F.evalFrom d (A.relax le) h := by
  unfold evalFrom
  rw [NatTrans.naturality_assoc, reduceHom_eval]

lemma isIso_cochain_reduceHom (hp : Domain b p) (hq : Domain b' q)
    (hx : Subdivision X) (J : Finset ι) (hj : (↑J : Set ι) ⊆ b.axes) :
    IsIso ((faceCochain d J).map (F.reduceHom le H)) := by
  let g := Functor.whiskerLeft (faceIncl J) (F.reduceHom le H)
  have : ∀ s, IsIso (g.app s) := fun s =>
    F.isIso_reduceHom_app le H hp hq hx s.val (fun _ h => hj (s.property.1 h))
  have := NatIso.isIso_of_isIso_app g
  change IsIso (((simplex J).offset d).cochainFunctor.map g)
  infer_instance

end FaceLimit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
