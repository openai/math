import OAI.Geometry.ExoticSphere.BigradedTrace.LayerChart
import OAI.Geometry.ExoticSphere.Charge.DiagonalModule
import OAI.Geometry.ExoticSphere.JetBounds.Handle
import OAI.Geometry.ExoticSphere.JetCharts.LocalizedBounds

/-!
Ordered handle legs specify the joint algebra and its coordinate comparison under bimodule
localization.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
open scoped OAI.CategoryTheory.BigradedDG.Morita

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG.DerivedBimodule

/-- Comparison through localization, variables acting on the left. -/
def LocalizesBimodule {A B : Morita.DGAlgebra} (S : Set (Morita.AlgebraCohomology A))
    (x y : MarkedClass A B) :
    Prop :=
  ∃ (X Y : Morita.PointedBimodule A B () ()) (_ : X.toPointedAlgebraHom = x)
    (_ : Y.toPointedAlgebraHom = y) (f : Morita.PointedMap X Y),
    Morita.FractionCriterion S
      (fun s z => s.val ▷ z)
      (fun s z => s.val ▷ z)
      (fun z : X.bimodule.cohomology () () => f.map.cohomMap z)

end BigradedTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.FilteredDG JetCharts Charge.Collar JetBounds
  OAI.CategoryTheory.DG.DerivedBimodule
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.includeLeft Morita.includeRight
  Morita.tensorFamily Morita.includeFactor

variable {c : SurfaceAlgebras} {E A : Morita.DGAlgebra} {t : Morita.AlgebraCohomology E}

def side (i : Fin 9) (x : Morita.AlgebraCohomology A) :
    Morita.AlgebraCohomology (Morita.envelopingAlgebra A) :=
  if i.val % 3 = 1 then (Morita.includeRight A A.op).ring (Morita.toEnd x.val)
  else (Morita.includeLeft A A.op).ring x

structure CoordinateChange (t : Morita.AlgebraCohomology E) where
  f : Morita.AlgebraCohomology E → Morita.AlgebraCohomology E
  same : f t = t
  repr :
    (∃ r : Morita.AlgebraMorphism E E, r.FullyFaithful ∧ ∀ x, r.ring x = f x) ∨
    (∃ r : Morita.AlgebraMorphism E.op E, r.FullyFaithful ∧ ∀ x, r.ring (Morita.toEnd x.val) = f x)

structure JointLocalization (p : HandleCoefficient t A) where
  parameterMap : Morita.PolynomialRing (Fin 9) →ₐ[ℂ] Morita.AlgebraCohomology (Morita.envelopingAlgebra A)
  parameterMap_X (i) : parameterMap (MvPolynomial.X i) =
    side i (p.joint.endEval () (MvPolynomial.X i))
  envelopingMap : Morita.AlgebraMorphism (Morita.envelopingAlgebra A) (Morita.envelopingAlgebra (p.joint.endAlgebra ()))
  parameterMap_apply (i x) :
    envelopingMap.ring (side i x) = side i ((p.joint.endMap ()).ring x)
  fractions : LocalizesBimodule (parameterMap '' handleIndices) (Charge.Diagonal.diagonalClass A)
    (DerivedBimodule.MarkedClass.compose envelopingMap.pointedBimodule.toPointedAlgebraHom
      p.reg.module.toPointedAlgebraHom)

structure HandleCharts (a : c.Layers) (A : Morita.DGAlgebra) where
  surface : Fin 3 → ComparisonData Unit
  layerChart (k) : LayerChart a .handle (surface k).secondGraded
  admitsCommutativeModel (k) : AdmitsCommutativeModel (surface k).secondGraded
  page : Ho.of (Morita.tensorFamily (fun k => (surface k).totalAlgebra)) ≅ Ho.of A

variable {a : c.Layers}

def HandleCharts.jetCoeff (s : HandleCharts a A) (k : Fin 3) (l : Legs .handle) (n : ℕ) :
    Morita.AlgebraCohomology A :=
  (quasiFunctorClass s.page.hom).algebraMap
    ((Morita.includeFactor (fun k => (s.surface k).totalAlgebra) k).ring
      ((quasiFunctorClass (s.surface k).algebraComparison).algebraMap ((s.layerChart k).jetCoeff l n)))

structure OrderedHandleLegs (p : HandleCoefficient t A) (jets : ℕ → Morita.AlgebraCohomology E)
    (a : c.Layers) where
  handleCharts : HandleCharts a A
  order : (Σ _ : Fin 3, Legs .handle) ≃ Fin 9
  twist : Fin 9 → CoordinateChange t
  base (k l) : handleCharts.jetCoeff k l 0 = p.joint.endEval () (MvPolynomial.X (order ⟨k, l⟩))
  leg (k l n) :
    let i := order ⟨k, l⟩
    (p.leg i).ring ((twist i).f (jets n)) =
      side i ((p.joint.endMap ()).ring (handleCharts.jetCoeff k l n))

open Skein.EnhancedSewing

variable {H : Morita.PerfectHulls} {b : CylinderOps} {R : PhasedCategories}
  {D : AnnularWords.AnnularModel R b} {L : CurrentCharacterization}
variable {pin : Morita.DegreeZeroClass (AnnularWords.vacuumEnd D.models R) ()}
  {w : AnnularAction H b pin}
variable {T : JetRealization L D} {Z : AnnularWords.AnnulusInTorus D.models}
  {j : IntegrationFiltration T Z}

def post (w : AnnularAction H b pin) (m : AnnularComparison a j pin) (n : ℕ) :
    Morita.AlgebraCohomology w.algebra :=
  (w.slot.endMap emptyTangle).ring
    (j.compareVacuum.ring ((quasiFunctorClass m.comparison).algebraMap
          ((c.legSeries .annulus 0).coefficient n)))

structure HandleComparison (p : HandleCoefficient w.parameter A)
    (m : AnnularComparison a j pin) where
  jointLocalization : JointLocalization p
  orderedHandleLegs : OrderedHandleLegs p (post w m) a

end BigradedTrace

end

end OAI.Geometry.ExoticSphere
