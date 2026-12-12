import OAI.Geometry.Skein.SewingOperations

/-!
Degree-zero movies at the slots and seams give the trace classes acting on the paired modules.
-/

namespace OAI

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.Incidence

variable {K : Geometry.Skein.BallOperations} {R : PhasedCategories} {h : PhaseMode}
variable {s : PhasedSite h} {i : PhasedTangle s}

structure Geometry.ExoticSphere.Detection.TraceMovie (K : Geometry.Skein.BallOperations)
    {s : PhasedSite h} (i : PhasedTangle s) where
  movie : PhasedFilm K i i
  degree_zero : movie.eval = 0

structure Geometry.ExoticSphere.Detection.TraceMovies (K : Geometry.Skein.BallOperations)
    {s : PhasedSite h} (i : PhasedTangle s) where
  slot : Slot → Geometry.ExoticSphere.Detection.TraceMovie K i
  seam : Seam → Geometry.ExoticSphere.Detection.TraceMovie K i

def Geometry.ExoticSphere.Detection.TraceMovie.evaluate
    (L : Geometry.ExoticSphere.Detection.TraceMovie K i) (Q : FilmEvaluation K R) :
    Morita.DegreeZeroClass (R.C s) i :=
  ⟨Q.eval L.movie, L.degree_zero ▸ Q.degree L.movie⟩

def Geometry.ExoticSphere.Detection.TraceMovies.traces
    (L : Geometry.ExoticSphere.Detection.TraceMovies K i) (Q : FilmEvaluation K R) :
    Geometry.ExoticSphere.Detection.Traces (R.C s) i where
  slot j := (L.slot j).evaluate Q
  seam j := (L.seam j).evaluate Q

@[ext] theorem CategoryTheory.BigradedDG.Morita.DegreeZeroClass.ext {I : Type}
    {A : Morita.IndexedCategory I} {a : I} {p q : Morita.DegreeZeroClass A a}
    (h : p.val = q.val) : p = q := by cases p; cases q; cases h; rfl

end

end OAI
