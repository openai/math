import OAI.Geometry.Skein.SignedDisk.MovieEvaluation
import OAI.Geometry.Skein.TangleMovie.ClosedWord

/-!
The reduced space of states of a closed word is compared with its graded link homology.
-/

namespace OAI.Geometry.Skein.SignedDisk

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Lee.Khovanov.ClosedTangles (ClosedWord emptyBoundary emptyWord)
open TangleMovie TangleMovie.Equivariant TangleMovie.ClosedWord

variable {F : Sectors} {D : WordModel F} {M : MovieEvaluation D}

abbrev Sectors.simple (F : Sectors) := F.zero.port emptyBoundary emptyBoundary

abbrev WordModel.State (D : WordModel F) (x : Lee.Khovanov.ClosedTangles.ClosedWord) :=
  F.simple.cohomology (D.reduced emptyWord) (D.reduced x)

def movieMap (M : MovieEvaluation D) {s : Box} {x y : Lee.Khovanov.ClosedTangles.ClosedWord}
    (f : Film s x y) :
    ClosedMap :=
  let z := (M.graded f).representative
  ⟨x, y, f.q, D.read.matrix x y z.val, D.read.cycle z.degree z.closed⟩

abbrev MovieEvaluation.reduced (M : MovieEvaluation D) {s : Box}
    {x y : Lee.Khovanov.ClosedTangles.ClosedWord} (f : Film s x y) :
    F.simple.cohomology (D.reduced x) (D.reduced y) :=
  Morita.BundledCategory.StrictFunctor.mapCohomology (F.reduce ..) (M.eval f)

abbrev Sectors.simpleStack (F : Sectors) :
    F.simple.tensorProduct F.simple ⥤₀ F.simple := F.zero.stack (boundaryList emptyBoundary)
      (boundaryList emptyBoundary) (boundaryList emptyBoundary)

abbrev TensorIdentification (D : WordModel F) : Type :=
  (x y : Lee.Khovanov.ClosedTangles.ClosedWord) →
    F.simple.Iso (F.simpleStack.obj (D.reduced x, D.reduced y)) (D.reduced (x.cat y))

def tensorState (l : TensorIdentification D) {x y : Lee.Khovanov.ClosedTangles.ClosedWord}
    (u : D.State x) (v : D.State y) :
    D.State (x.cat y) :=
  (l x y).val ⋄ (Morita.BundledCategory.StrictFunctor.mapCohomology₂ F.simpleStack u v) ⋄
    (l emptyWord emptyWord).inv

structure HomologyComparison (M : MovieEvaluation D) where
  equiv (x : Lee.Khovanov.ClosedTangles.ClosedWord) : D.State x ≃ₗ[ℂ] Kh x
  gr (x : Lee.Khovanov.ClosedTangles.ClosedWord) (g : Degree) (u : D.State x) :
    Morita.Homogeneous g u ↔ ClosedWord.HasFramedDegree x 0 g (equiv x u)
  film {s : Box} {x y : Lee.Khovanov.ClosedTangles.ClosedWord} (f : Film s x y) (u : D.State x) :
    equiv y (M.reduced f ⋄ u) = ClosedWord.inducedMap (movieMap M f).isCycle (equiv x u)
  link : TensorIdentification D
  pair {x y : Lee.Khovanov.ClosedTangles.ClosedWord} (u : D.State x) (v : D.State y) :
    equiv _ (tensorState link u v) = ClosedWord.pair x y (equiv x u) (equiv y v)
  unit : equiv emptyWord (F.simple.one _) = ClosedWord.unit

end

end OAI.Geometry.Skein.SignedDisk
