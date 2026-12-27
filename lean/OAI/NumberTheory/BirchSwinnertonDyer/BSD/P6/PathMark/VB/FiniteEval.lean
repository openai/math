module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Packaging
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.FinitePush

/-!
# Finite flat bundle push and evaluation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark

namespace VB

universe u v
variable {X Y : QP ℚ} {F G H : Fabric X} {E : VB X}
variable {C : Type u} [Category.{v} C] {D A : C ⥤ Fabric X} {V : C ⥤ VB X}

open AlgebraicGeometry

variable {W : QP ℚ} (p : X ⟶ Y) [IsFinite p.hom.scheme.left] [Flat p.hom.scheme.left]

@[instance_reducible]
def finitePush : VB X ⥤ VB Y :=
  packaging (toFabric X ⋙ Fabric.pushing p) (fun E ↦ E.ribbon.pack.push_finite p)

theorem finite_short {J K : VB X} {f : E ⟶ J} {g : J ⟶ K} (h : Short f g) :
    Short ((finitePush p).map f) ((finitePush p).map g) :=
  (short_mapPack (E.ribbon.pack.push_finite p) (J.ribbon.pack.push_finite p)
    (K.ribbon.pack.push_finite p) (f.fabric.push p) (g.fabric.push p)).mpr
    ((short_fabric.mpr h).push_finite p J.ribbon.pack.co)

def finiteUnwrap (E : VB X) :
    ((finitePush p).obj E).fabric ⟶ E.fabric.push p :=
  unwrap (E.ribbon.pack.push_finite p)

def finiteArrow (E : VB X) : ((finitePush p).obj E).pull p ⟶ E :=
  Hom.ofFabric ((((finitePush p).obj E).fabricPull p).hom ≫
    (finiteUnwrap p E).pull p ≫ E.fabric.eval p)

def finiteUnit : finitePush p ⋙ pulling p ⟶ 𝟭 (VB X) where
  app E := finiteArrow p E
  naturality E J f := by
    have h : ((finitePush p).map f).fabric ≫ finiteUnwrap p J =
        finiteUnwrap p E ≫ f.fabric.push p :=
      unwrap_natural _ _ _
    exact hom_ext fun x v => congrArg (fun t : _ ⟶ J.fabric.push p => Fabric.Hom.atPt t (p.hom.allApp x) v ⟨x,rfl⟩) h

def finiteEval {o : W ⟶ Y} {e : W ⟶ X} (h : e ≫ p = o) :
    finitePush p ⋙ pulling o ⟶ pulling e := by
  subst o
  exact Functor.whiskerRight (finiteUnit p) (pulling e)

theorem finite_eval {o : W ⟶ Y} {e : W ⟶ X} (h : e ≫ p = o) (E : VB X)
    (w : W.space.All) (v : ((finitePush p).obj E).fiber (o.hom.allApp w)) :
    ((finiteEval p h).app E).atPt w v =
      (finiteUnwrap p E).atPt _ v ⟨e.hom.allApp w,
        congrArg (fun f : W ⟶ Y => f.hom.allApp w) h⟩ := by
  subst o; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB
