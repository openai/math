module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Venue

/-! # Internal residue evaluator and transport -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4.Rec.Venue

open Rect Shore SharedCat
variable {C : Type*} [Category.{1} C] [Abelian C] (E : Venue C)

section
variable {R : P2.Realization} (J : Air R ⥤ C)

opaque visorAux : {F // F = glaze (Air.lee J)} := ⟨_,rfl⟩

/-- Opaque internal viewer. Avoids defeq through three Ind layers. -/
def visorOf := (visorAux J).1

omit [Abelian C] in
lemma visorOf_eq : visorOf J = glaze (Air.lee J) := (visorAux J).2

instance [J.Additive] : (visorOf J).Additive := by rw [visorOf_eq]; infer_instance

end

abbrev visor := visorOf E.J

lemma visor_eq : E.visor = E.ice := visorOf_eq _

abbrev vqa := cabinAQ E.B.R ⋙ E.visor

abbrev rawCell (A) := PIP.const.obj ((E.B.ashRaw E.J E.y).sight.cell A)
abbrev look (A) := E.vqa.obj (E.B.canopy.cell E.Y A)


-- QA comparison
abbrev right := E.B.ash E.J ⋙ PIP.const
def rotate : E.ice ≅ E.visor := eqToIso E.visor_eq.symm

def angle : E.right ≅ E.vqa :=
  Functor.isoWhiskerLeft (cabinAQ E.B.R) E.rotate

attribute [local instance_reducible] IP.const PIP.const Pro.const Lens.nominal P2.Box.base

def align (A) : E.rawCell A ≅ E.look A :=
  E.angle.app (E.B.canopy.cell E.Y A)

abbrev rawAct {A B} (l : A ≤ B) : E.rawCell A ⟶ E.rawCell B :=
  PIP.const.map ((E.B.ashRaw E.J E.y).sight.act l)

@[reassoc] lemma align_act {A B} (l : A ≤ B) :
    (E.align A).hom ≫ E.vqa.map (E.B.canopy.act E.Y l) =
      E.rawAct l ≫ (E.align B).hom :=
  (E.angle.hom.naturality (E.B.canopy.act E.Y l)).symm

abbrev rawStep (s : E.B.Rim) (I) := PIP.const.obj ((E.horn s).panel.K I)

def dial (s : E.B.Rim) (I) :
    E.rawStep s I ≅ E.vqa.obj (E.B.canopy.step E.Y s.val I) :=
  E.angle.app _

abbrev rawSkim (s : E.B.Rim) {A} (g : Gen s.val A) :
    E.rawCell A ⟶ E.rawStep s (A.slab s.val.root) :=
  PIP.const.map ((E.B.ashRaw E.J E.y).sight.skim (s:=E.peak s) g)

abbrev rawShow (s : E.B.Rim) {A} (g : Thick E.p.cfg.height s.val A) :
    E.rawStep s (A.slab s.val.root) ⟶ E.rawCell A :=
  PIP.const.map ((E.B.ashRaw E.J E.y).sight.showCell (s:=E.peak s) g)

@[reassoc] lemma align_skim (s : E.B.Rim) {A} (g : Gen s.val A) :
    (E.align A).hom ≫ E.vqa.map (E.B.canopy.skim E.Y g) =
      E.rawSkim s g ≫ (E.dial s _).hom :=
  (E.angle.hom.naturality (E.B.canopy.skim E.Y g)).symm

@[reassoc] lemma align_show (s : E.B.Rim) {A} (g : Thick E.p.cfg.height s.val A) :
    (E.dial s _).hom ≫ E.vqa.map (E.B.canopy.showCell E.Y (g.weaken E.y.height_le)) =
      E.rawShow s g ≫ (E.align A).hom :=
  (E.angle.hom.naturality (E.B.canopy.showCell E.Y (g.weaken E.y.height_le))).symm

lemma dial_hom (s : E.B.Rim) (I) :
    (E.dial s I).hom =
    E.rotate.hom.app ((cabinAQ _).obj (E.B.canopy.step E.Y s.val I)) :=
  rfl

end BSD.P4.Rec.Venue

end OAI.NumberTheory.BirchSwinnertonDyer
