module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGp
public import OAI.NumberTheory.Transcendence.Deep.Integral.GroupsSh
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Standard

/-!
# Ga and Gm on the étale site
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.AGp
open _root_.AlgebraicGeometry CategoryTheory

variable {R : Type} [CommRing R] [IsLocallyNoetherian (Sp R)] {X : Scheme.{0}} (s : X ⟶ Sp R)

def gaEt : ((GaGroup R).et s).Hom (EtO X).toAbSh where
  app x := (gaPt (s.pt x.locPoint)).toAddMonoidHom
  map := by
    rintro U r ⟨a,h⟩
    refine ⟨a.hom.appTop (A1.coord R),fun x t => ?_⟩
    exact congrArg (gaPt _) (h x t)

lemma gaEt_app (x : X.GeomPt) :
    (gaEt s).app x = (gaPt (s.pt x.locPoint)).toAddMonoidHom := rfl

lemma gaEt_bijective (x : X.GeomPt) :
    Function.Bijective ((gaEt s).app x) :=
  (gaPt (s.pt x.locPoint)).bijective

def gmEt : ((GmGroup R).et s).Hom (EtO X).unitsAb where
  app x := (gmPt (s.pt x.locPoint)).toAddMonoidHom
  map := by
    rintro U r ⟨a,h⟩
    refine ⟨a.hom.appTop (Gm.coord R).val,fun x t => ?_⟩
    exact congrArg (fun v => (gmPt _ v).toMul.val) (h x t)

lemma gmEt_app (x : X.GeomPt) :
    (gmEt s).app x = (gmPt (s.pt x.locPoint)).toAddMonoidHom := rfl

lemma gmEt_bijective (x : X.GeomPt) :
    Function.Bijective ((gmEt s).app x) :=
  (gmPt (s.pt x.locPoint)).bijective

end OAI.NumberTheory.Transcendence.AGp
