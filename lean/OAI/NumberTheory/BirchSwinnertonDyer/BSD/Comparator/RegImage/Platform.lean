module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.SpaceCast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP

/-!
# The reader site is exactly QP
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
open BSD.Common CategoryTheory BSD.Plate BSDSpec.RegImage



open AlgebraicGeometry

variable {R : Type} [CommRing R]

abbrev spaceQP (X : QP R) := space X.space

@[instance_reducible]
def unspaceQPHom {X Y : QP R} (f : (spaceQP X).Hom (spaceQP Y)) : X ⟶ Y :=
  ⟨unspaceHom f⟩

lemma onSite (X : QP R) : (spaceQP X).OnSite := by
  obtain ⟨ι,_,i,h⟩ := X.qp
  exact ⟨spaceModel X.space.model,X.smooth,X.qc,ι,inferInstance,
    space (PS R ι),ps R ι,spaceModel (PS R ι).model,i.scheme,h⟩

lemma space_nice (X : QP ℚ) : (spaceQP X).Nice :=
  ⟨onSite X,onSite (X.bc _)⟩

variable {ι : Type}

def psIso {P : Sch R} (u : (space P).PS ι) : P ≅ PS R ι :=
  Sch.isoOfBijective
    { app := fun f => (u.equiv f).trans ((ps R ι).equiv f).symm
      naturality := fun i h x => by
        symm
        apply PS.Point.map_eq_iff.mpr
        exact u.nat i h x }
    (fun f => ((u.equiv f).trans ((ps R ι).equiv f).symm).bijective)

lemma qpPS {X P : Sch R} (m : X.Model) (p : P.Model)
    [Finite ι] (u : (space P).PS ι) (i : m.obj ⟶ p.obj) (hi : IsImmersion i.left) :
    QProj X := by
  let e := Sch.compareModel X.model m
  let g := Sch.modelMapIso p (PS R ι).model (psIso u)
  obtain ⟨f,hf⟩ := (Sch.toOver R).map_surjective (X := X) (Y := PS R ι) (e.hom ≫ i ≫ g.hom)
  refine ⟨ι,inferInstance,f,?_⟩
  change IsImmersion ((Sch.toOver R).map f).left
  rw [hf, Over.comp_left, Over.comp_left]
  infer_instance

@[instance_reducible]
def wrap {S : Space R} (h : S.OnSite) : QP R where
  space := unspace h.choose
  smooth := (Sch.prop_model_iff (@Smooth) (unspaceModel h.choose) _).mp h.choose_spec.1
  qc := (Sch.prop_model_iff (@QuasiCompact) (unspaceModel h.choose) _).mp h.choose_spec.2.1
  qp := by
    obtain ⟨ι,_,P,u,p,i,hi⟩ := h.choose_spec.2.2
    exact qpPS (P := unspace p) (unspaceModel h.choose) (unspaceModel p) u i hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
