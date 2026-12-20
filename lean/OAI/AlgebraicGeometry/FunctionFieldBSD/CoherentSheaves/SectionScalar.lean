module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.NumberTheory.Transcendence.Geo.QC.Scalar

/-! # Linear maps on sections over base scalars -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.ModSh

variable {k : Type} [CommRing k] {X : Scheme.{0}} {M N : X.Mod}

/-- Module on sections using base scalars; invoke with `letI`. -/
abbrev sectionScalar (M : X.Mod) (π : X ⟶ Sp k) : Module k M.Sections :=
  Module.compHom M.Sections π.spSections

/-- Stalk of a section, with base scalars. -/
def evalScalar (M : X.Mod) (π : X ⟶ Sp k) (x : X) :
    letI := M.sectionScalar π
    M.Sections →ₛₗ[π.spStalk x] M x :=
  letI := M.sectionScalar π
  { toFun := fun s => s x ()
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

lemma evalScalar_apply (π : X ⟶ Sp k) (x : X) (s : M.Sections) :
    letI := M.sectionScalar π
    M.evalScalar π x s = s x () := rfl

def Hom.sectionsScalar (f : M.Hom N) (π : X ⟶ Sp k) :
    letI := M.sectionScalar π
    letI := N.sectionScalar π
    M.Sections →ₗ[k] N.Sections :=
  letI := M.sectionScalar π
  letI := N.sectionScalar π
  { toFun := f.sections
    map_add' := map_add _
    map_smul' := fun a x => map_smul _ (π.spSections a) x }

lemma Hom.sectionsScalar_apply (f : M.Hom N) (π : X ⟶ Sp k) (s : M.Sections) :
    letI := M.sectionScalar π
    letI := N.sectionScalar π
    f.sectionsScalar π s = f.sections s := rfl

def Hom.sectionsScalarAddHom (M N : X.Mod) (π : X ⟶ Sp k) :
    letI := M.sectionScalar π
    letI := N.sectionScalar π
    M.Hom N →+ (M.Sections →ₗ[k] N.Sections) :=
  letI := M.sectionScalar π
  letI := N.sectionScalar π
  { toFun := fun f => f.sectionsScalar π
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

end OAI.NumberTheory.Transcendence.ModSh
