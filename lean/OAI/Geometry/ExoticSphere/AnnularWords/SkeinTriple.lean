import OAI.CategoryTheory.BigradedDG.Morita.Representability
import OAI.Geometry.Skein.SewingOperations

/-!
The three local pictures at a crossing determine the skein relation and its writhe correction.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace AnnularWords
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.TangleCategory Skein.EnhancedSewing Skein
open scoped _root_.Manifold

abbrev Picture (M : Manifold.Collars.CollaredPiece 2) := Tangle M (FramedPoints.empty _)

variable {M : Manifold.Collars.CollaredPiece 2}

def mark (a : Picture M) (p : M.inside.X) (v : M.inside.atlas.E) : ℝ :=
  a.w p v 0

/-- In oriented crossing chart, x-axis over y-axis. -/
def localCrossing (ρ : ℝ → ℝ) (i : Fin 3) (p : Skein.Euclidean 3) : Prop :=
  let x := p 0; let y := p 1; let z := p 2
  let t := ρ (x^2 + y^2)
  if i = 0 then x*y = -t ∧ z = 0
  else if i = 1 then (x = 0 ∧ z = 0) ∨ (y = 0 ∧ z = t)
  else x*y = t ∧ z = 0

structure SkeinTriple (a : Fin 3 → Picture M) where
  chart : Manifold.Collars.OrientedEmbedding (Manifold.Collars.euclidean 3) M.inside
  bump : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) bump
  antitone : Antitone bump
  bump_pos : 0 < bump 0
  bump_lt_one : bump 0 < 1
  compact (x) : 1 ≤ x → bump x = 0

  support_in_chart (i) (p : Skein.Euclidean 3) : ‖p‖ < 5 →
    (chart.f p ∈ support (a i).w ↔ localCrossing bump i p)
  normal (i) (p : Skein.Euclidean 3) : ‖p‖ < 5 → localCrossing bump i p →
    0 < pullFrame (TangleCategory.Euclidean 3) chart.f (a i).w p
      (EuclideanSpace.single 2 (1 : ℝ)) 0
  agree_outside (i p) : p ∉ chart.f '' {x : Skein.Euclidean 3 | ‖x‖ < 3} →
    mark (a i) p = mark (a 0) p

structure WrithedObject (s : Morita.BundledCategory) where
  obj : s
  writhe : ℤ

def writheShift (n : ℤ) : Degree := (n, -n)

def crossingSign (i : Fin 3) : ℤ := 1 - i.val

def WritheEquivalent {s : Morita.BundledCategory} (a b : WrithedObject s) : Prop :=
  ∃ n : ℤ, a.writhe = b.writhe + 2*n ∧ Nonempty (s.ShiftedIso a.obj b.obj (writheShift n))

namespace WritheCorrection

variable (H : Morita.PerfectHulls) (R : PhasedCategories)

abbrev perfectHull (M : Manifold.Collars.CollaredPiece 2) :=
  H.hull (R.emptyBoundaryCategory .lifted M)

abbrev category (M) := (perfectHull H R M).category

open Set

/-- Excludes twice-torsion, expressed by squared phase line. -/
def HasPhaseLift (N : Manifold.Collars.CollaredPiece 2) : Prop :=
  ∀ (a : Picture N) (u : N.inside.X → Circle),
  IsCompact (closure (Function.mulSupport u)) →
  (∀ x ∉ support a.w, ContinuousAt u x) →
  (∀ x ∈ support a.w, ∀ f, NormalEquation a.w x f →
    ContinuousAt (u / ((SeparatingCut.Phases.unitDirection ∘ f)^2)) x) →
  ∃ c : PhasedTangle (nil .lifted N), c.tangle = a

def Resolves (b : Fin 3 → WrithedObject (category H R M)) : Prop :=
  ∃ n : Fin 3 → ℤ,
    (∀ i, (b i).writhe + crossingSign i = (b 1).writhe + 2*(n i)) ∧
    let y := fun i => (perfectHull H R M).shift (writheShift (n i)) (b i).obj
    (category H R M).FormsTriangle (y 0) (y 1) (y 2)

def quoted {N : Manifold.Collars.CollaredPiece 2} (w : Picture N → ℤ)
    (c : PhasedTangle (nil .lifted N)) : WrithedObject (category H R N) :=
  ⟨(perfectHull H R N).includeObj c, w c.tangle⟩

structure WritheResolution (N : Manifold.Collars.CollaredPiece 2) where
  realizations : Picture N → Set (WrithedObject (category H R N))
  writhe : Picture N → ℤ
  writhe_vacuum : writhe (Tangle.empty _) = 0
  depends_on_mark (a b) : mark a = mark b → realizations a = realizations b
  resolves_triple (a) : SkeinTriple (M := N) a → ∀ i y, y ∈ realizations (a i) →
    ∃ b, (∀ j, b j ∈ realizations (a j)) ∧ b i = y ∧ Resolves H R b

  quoted_mem (c) : quoted H R writhe c ∈ realizations c.tangle
  unique_up_to_writhe : HasPhaseLift N → ∀ c : PhasedTangle (nil .lifted N), ∀ y ∈ realizations c.tangle,
    ∃ d : PhasedTangle (nil .lifted N), d.tangle = c.tangle ∧ WritheEquivalent y (quoted H R writhe d)

end WritheCorrection

abbrev WritheResolutions (H : Morita.PerfectHulls) (R : PhasedCategories) :=
  ∀ M, WritheCorrection.WritheResolution H R M

end AnnularWords

end

end OAI.Geometry.ExoticSphere
