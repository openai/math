module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.NumberTheory.Transcendence.Geo.QC.Scalar

/-!
# Scalar actions, helpers for the geometric-code API

We add shorter notation `M.globModule π` and `M.stalkModule π x` for instances
`Module.compHom` on `M.Sections` and on `M x`, respectively.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence


namespace OAI.NumberTheory.Transcendence.ModSh

variable {A B : Type} [CommRing A] [CommRing B]
  {X Y : Scheme.{0}}

abbrev globModule (M : X.Mod) (π : X ⟶ Sp A) : Module A M.Sections :=
  Module.compHom _ π.spSections

abbrev stalkModule (M : X.Mod) (π : X ⟶ Sp A) (x : X) : Module A (M x) :=
  Module.compHom _ (π.spStalk x)

variable {π : X ⟶ Sp A} {ρ : Y ⟶ Sp B} {σ : A →+* B}
  {f : Y ⟶ X} {M M' : X.Mod} {N : Y.Mod}

def Map.sectionsOverSpec (u : Map f.map𝒪 M N) (e : f ≫ π = ρ ≫ Sp.map σ) :
    letI := M.globModule π
    letI := N.globModule ρ
    M.Sections →ₛₗ[σ] N.Sections :=
  letI := M.globModule π
  letI := N.globModule ρ
  { u.sections.toAddMonoidHom with
    map_smul' := fun a v => by
      change u.sections (π.spSections a • v) = ρ.spSections (σ a) • u.sections v
      rw [u.sections.map_smulₛₗ, (Scheme.Hom.liesOver_spSections e).sections] }


abbrev Map.sectionsOver {g : Y ⟶ Sp A} (u : Map f.map𝒪 M N) (e : f ≫ π = g) :
    letI := M.globModule π
    letI := N.globModule g
    M.Sections →ₗ[A] N.Sections :=
  u.sectionsOverSpec (by simpa)

def Hom.sectionsOver (u : M.Hom M') (π : X ⟶ Sp A) :
    letI := M.globModule π
    letI := M'.globModule π
    M.Sections →ₗ[A] M'.Sections :=
  letI := M.globModule π
  letI := M'.globModule π
  { u.sections.toAddMonoidHom with
    map_smul' := fun a => u.sections.map_smul (π.spSections a) }

end OAI.NumberTheory.Transcendence.ModSh
