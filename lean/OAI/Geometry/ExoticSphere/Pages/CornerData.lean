import OAI.Geometry.ExoticSphere.AnnularWords.TensorWords

/-!
Page generators and stacking determine categories of label pairs. Restricting the diagonal to these
pairs gives the page corner data.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Pages
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open AnnularWords Skein.EnhancedSewing Skein.TangleCategory Skein Manifold.Gluing

inductive BoundaryCount
  | three | four

variable (h : Morita.PerfectHulls) (R : PhasedCategories)

structure Page where
  surface : Manifold.Collars.OrientedManifold 2
  Label : Type
  tangle : Label → SurfaceCategory R .lifted surface
  at_zero (i) (p : surface.cylinder.inside.X) : p ∈ support (tangle i).tangle.w → p.2 = 0
  empty : Label
  empty_eq_vacuum : tangle empty = EnhancedSewing.emptyTangle
  crossings : Label → Label → ℕ
  simple : Label → (h.hull (R.emptyBoundaryCategory .lifted surface.cylinder)).category

namespace Page
variable {h R} (a : Page h R)

abbrev hull := h.hull (R.emptyBoundaryCategory .lifted a.surface.cylinder)

abbrev category := a.hull.category

abbrev generator (i : a.Label) : a.category := a.hull.includeObj (a.tangle i)

structure GeneratorLaws : Prop where
  generates : a.category.Generates a.simple
  simple_retract (i) : Nonempty (a.category.Retract (a.simple i) (a.generator i))
  decompose (i) : ∃ (n : ℕ) (j : Fin n → a.Label), Nonempty (a.category.Biproduct (a.simple ∘ j) (a.generator i))
  vacuum : a.category.Isomorphic (a.simple a.empty) (a.generator a.empty)
  diagonalZero_generator (i) : a.category.GeneratedOnDiagonal a.simple (a.generator i)

end Page

abbrev PageFamily := ∀ _ : BoundaryCount, { a : Page h R // a.GeneratorLaws }

abbrev HasPositiveSimples {h R} (b : PageFamily h R) :=
  ∀ n, (b n).val.category.PositiveGenerators (b n).val.simple

namespace Page
variable {h R} (a : Page h R) (b : CylinderOps)

abbrev stack (i j : a.Label) : a.category :=
  a.hull.includeObj ((stackingOperation b a.surface .lifted).obj (a.tangle i) (a.tangle j))

structure StackLaws : Prop where
  builds (i j) : a.category.GeneratedInDegrees a.simple
    (fun k d => totalDegree d = 0 ∨ a.crossings i k < a.crossings i j) (a.stack b i j)
  adjoint (i j k) : a.category.NonnegativeHoms (a.stack b i k) (a.generator j) →
    a.category.NonnegativeHoms (a.generator k) (a.stack b i j)

theorem diagonalZero_stack (ridge : Morita.BundledCategory.HasShiftSupport) (s : a.GeneratorLaws)
    (l : a.category.PositiveGenerators a.simple) (t : a.StackLaws b) (i j) :
    a.category.GeneratedOnDiagonal a.simple (a.stack b i j) := by
  let p := ridge.shiftSupport a.simple l
  refine (p.builds _ _).mpr ?_
  change Morita.BundledCategory.diagonalZero _
  induction n : a.crossings i j using Nat.strong_induction_on generalizing j with
  | h n' ih =>
    refine p.edge ?_
    intro k d peak
    rcases (p.builds _ _).mp (t.builds i j) _ _ peak with z|smaller
    · exact .inl z
    right
    obtain ⟨r⟩ := s.simple_retract k
    rw [n] at smaller
    exact (t.adjoint i j k (p.nonnegativeHoms _ _ (ih _ smaller k rfl)
      ((p.builds _ _).mp (s.diagonalZero_generator j)))).ret r

end Page

end Pages

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Pages.Page
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open AnnularWords Skein.EnhancedSewing

variable {h : Morita.PerfectHulls} {R : PhasedCategories} (a : Page h R)

abbrev generatorCategory := a.category.underlying.restrict a.generator

abbrev LabelPair := a.Label × a.Label

abbrev vacuumPair : a.LabelPair := (a.empty, a.empty)

abbrev envelopingCategory := a.generatorCategory.op ⊠ a.generatorCategory

section
variable (B : Morita.IndexedCategory a.LabelPair)
  (pair : Morita.QuasiFunctor a.envelopingCategory B id)
  (diag : Morita.PointedLeftModule B a.vacuumPair)

def restrictDiagonal :
    Morita.PointedBimodule a.generatorCategory.op a.generatorCategory.op a.empty a.empty :=
  let x := (pair.pointedAt a.vacuumPair).comp diag
  ⟨x.bimodule.split (), x.point, x.point_degree⟩

end

attribute [local irreducible] restrictDiagonal
set_option genInjectivity false

structure CornerData where
  source : Morita.BundledCategory
  unit : source
  Label : Type
  simple : Label → source
  positiveSimples : source.PositiveGenerators simple
  diagonalZero_unit : source.GeneratedOnDiagonal simple unit
  functor : source ⥤ₕ a.category
  homGap (i j) : Morita.ConeBound 1 (functor.mapCohomology (x := simple i) (y := simple j))
  maps_simples (i) : ∃ j, a.category.Isomorphic (functor.obj (simple i)) (a.simple j)
  maps_unit : a.category.Isomorphic (functor.obj unit) (a.generator a.empty)

  corner : Morita.IndexedCategory a.LabelPair
  pair : Morita.QuasiFunctor a.envelopingCategory corner id
  diagonal : Morita.PointedLeftModule corner a.vacuumPair
  restrictDiagonal_equiv : Nonempty (Morita.PointedEquivalence (a.restrictDiagonal corner pair diagonal) (a.generatorCategory.op.identity.pointedAt a.empty))

end Pages.Page

end

end OAI.Geometry.ExoticSphere
