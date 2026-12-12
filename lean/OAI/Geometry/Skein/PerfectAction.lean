import OAI.Geometry.Skein.SewingOperations
import OAI.Geometry.Skein.TangleOperad

/-!
Assignments on tangle sites induce an action on their perfect hulls.
-/

namespace OAI.Geometry.Skein.TangleOperad

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open EnhancedSewing PhasedTangle

section

structure TangleAssignment {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2}
    (s : Background h M) where
  category : CategoryTheory.BigradedDG.Morita.BundledCategory
  closedUnderConesAndRetracts : category.IsComplete
  objectOfTangle : DecoratedTangle s → category

abbrev Assignments :=
  ∀ {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (s : Background h M), TangleAssignment s

variable (H : CategoryTheory.BigradedDG.Morita.PerfectHulls) (R : PhasedCategories)

def assignmentOfSite {h : PhaseMode} (s : PhasedSite h) : TangleAssignment (site s) where
  category := (H.hull (R.C s)).category
  closedUnderConesAndRetracts := (H.hull (R.C s)).perfect
  objectOfTangle a := (H.hull (R.C s)).includeObj (basedTangle s a)

def assignment (L : Assignments) {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2}
    (i : Color h M) :
    TangleAssignment i.background :=
  Color.cases (P := fun j => TangleAssignment j.background) L (fun b => assignmentOfSite H R ⟨M, b⟩)
    i

end

open TangleOperad

structure PerfectAction (H : CategoryTheory.BigradedDG.Morita.PerfectHulls)
    (R : PhasedCategories) where
  assignments : Assignments
  operation {h : PhaseMode} {J : Type} [Finite J] {M : J → Manifold.Collars.CollaredPiece 2} {N : Manifold.Collars.CollaredPiece 2}
    (i : ∀ j, Color h (M j)) (k : Color h N) :
    Insertion (fun j => (i j).background) k.background → (∀ j, (assignment H R assignments (i j)).category) → (assignment H R assignments k).category
  forgetPhase {M : Manifold.Collars.CollaredPiece 2} (i : Color .lifted M) :
    (assignment H R assignments i).category ⥤ₕ (assignment H R assignments i.forgetPhase).category

namespace PerfectAction

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}

def action (F : PerfectAction H R) : TangleOperad where
  category i := (assignment H R F.assignments i).category
  closedUnderConesAndRetracts i := (assignment H R F.assignments i).closedUnderConesAndRetracts
  objectOfTangle i := (assignment H R F.assignments i).objectOfTangle
  insertion := F.operation
  forgetPhase := F.forgetPhase

end PerfectAction

end

end OAI.Geometry.Skein.TangleOperad
