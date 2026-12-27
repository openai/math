module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.StarBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Thick



@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits SharedCat P3.Stars

universe v


variable {p : Cfg} {C : Type*} [Category.{v} C]

namespace Cfg

variable (p)

/-- Short actual trims of a star. -/
@[instance_reducible]
def crew (s : Scene) : Spot p where
  locus t := p.Ok t ∧ Trim s t
  ok _ h := h.1
  fix h k := h.2.root.symm.trans k.2.root

abbrev Crew (s) := (p.crew s).Stars
abbrev hand {s} (i : p.Crew s) := (p.crew s).play i

end Cfg

namespace Truss

variable {s t : Scene}

/-- Restriction along actual trims. -/
@[instance_reducible]
def trim (k : Trim s t) : p.Crew t ⥤ p.Crew s where
  obj := widen fun _ h => ⟨h.1,k.trans h.2⟩
  map f := homOfLE f.le

/-- Test system on a truss. -/
abbrev test (X : p.Plays ⥤ C) (s) : p.Crew s ⥤ C :=
  (restrict (p.crew s).ok).obj X

variable [HasLimitsOfSize.{0,0} C]

/-- The wide value of an all-root system. -/
abbrev wide (X : p.Plays ⥤ C) (s) := limit (test X s)

variable {X : p.Plays ⥤ C} (F : FaceLimit X) {i : Finset ℝ}

/-- Formal sections onto the wide value. -/
def project (s : Scene) (h : i ⊆ s.face) : F.diagram.obj i ⟶ wide X s :=
  limit.lift (test X s)
    { pt := F.diagram.obj i
      π :=
        { app := fun j => F.proj (p.hand j) (h.trans j.property.2.face.le)
          naturality := fun j k f =>
            (Category.id_comp _).trans
              (F.proj_map (A := p.hand j) (B := p.hand k) (homOfLE f.le)
                (h.trans j.property.2.face.le)).symm } }

@[reassoc]
lemma project_π (s) (h : i ⊆ s.face) (j) :
    project F s h ≫ limit.π (test X s) j =
      F.proj (p.hand j) (h.trans j.property.2.face.le) :=
  by unfold project; rw [limit.lift_π]

end Truss


variable [Abelian C] {s : Scene}

namespace Truss

/-- The two stars tests without insertion, on a habitat of short trims. -/
structure Rich (F : p.Crew s ⥤ C) : Prop extends Subdivision F where
  shrink : AcyclicShrink F

variable {F G : p.Crew s ⥤ C}

lemma Rich.iso (h : Rich F) (e : F ≅ G) : Rich G :=
  ⟨h.toSubdivision.transport e, h.shrink.transport e⟩

lemma Rich.post (h : Rich F) {D : Type*} [Category* D] [Abelian D]
    (φ : C ⥤ D) [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ] :
    Rich (F ⋙ φ) :=
  ⟨h.toSubdivision.post φ, h.shrink.post φ⟩

end Truss

open Truss

namespace StarTests

variable {D : Type*} [Category* D] [Abelian D] {X : Raw p D}

lemma rich {F : p.Crew s ⥤ C} (h : StarTests X F) : Rich F :=
  ⟨h.toSubdivision, h.shrink⟩

lemma rich_test {F : p.Plays ⥤ C} (h : StarTests X F) (s) : Rich (test F s) :=
  (h.localize (p.crew s).ok).rich

end StarTests
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
