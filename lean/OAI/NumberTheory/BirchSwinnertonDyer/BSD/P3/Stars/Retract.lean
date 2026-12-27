module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Cubes
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Retract.RetractMore

/-!
# Retractions compatible with fixed-root shrinking

Used for inheriting subdivision and shrink-cube exactness in sectors of
labels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat

universe v u
variable {ι G : Type} [Group G]
  {p : Aster ι G → Prop}
  {C : Type u} [Category.{v} C] [Abelian C]

/-- On shrinking arrows with one root, a natural retraction. -/
structure ShrinkRetract (X Y : Subtype p ⥤ C) where
  retract (A) : Retract (X.obj A) (Y.obj A)
  comm {A B : Subtype p} (f : A ⟶ B)
    (hf : A.val.face = B.val.face) (hr : A.val.root = B.val.root) :
    (retract A).Comm (retract B) (X.map f) (Y.map f)

namespace ShrinkRetract

variable {X Y : Subtype p ⥤ C} (r : ShrinkRetract X Y)
include r

theorem subdivision (h : Subdivision Y) : Subdivision X where
  empty A hA := IsZero.of_mono (r.retract A).i (h.empty A hA)
  pullback c hc := by
    unfold arrow
    refine Retract.Comm.isPullback ?_ ?_ ?_ ?_
      (p:=r.retract _) (q:=r.retract _) (r:=r.retract _) (s:=r.retract _)
      (h.pullback c hc)
    all_goals exact r.comm _ rfl rfl

omit [Abelian C] in
theorem epicShrink (h : EpicShrink Y) : EpicShrink X :=
  fun _ _ f hf hr => (r.comm f hf hr).epi (h f hf hr)

variable [LinearOrder ι]

omit [Abelian C] [LinearOrder ι] in
def shrinkDiagram {J : Finset ι} (e : Shrinking p J) :
    Retract (e.diagram X) (e.diagram Y) where
  i := { app := fun _ => (r.retract _).i
         naturality := fun _ _ f => (r.comm (e.stars.map f) rfl rfl).i.symm }
  r := { app := fun _ => (r.retract _).r
         naturality := fun _ _ f => (r.comm (e.stars.map f) rfl rfl).r }
  retract := by ext; exact (r.retract _).retract

theorem acyclicShrink (h : AcyclicShrink Y) : AcyclicShrink X := by
  intro J e n hn
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact IsZero.of_mono ((r.shrinkDiagram e).map
    ((cubeFr J).cochainFunctor ⋙ HomologicalComplex.homologyFunctor _ _ n)).i
    (h e n hn).isZero_homology

end ShrinkRetract
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
