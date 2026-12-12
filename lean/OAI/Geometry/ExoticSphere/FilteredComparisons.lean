import OAI.Geometry.ExoticSphere.JetBounds.Handle

/-!
A two-stage filtration of the cofiber reduces strictness of the axis comparisons to a bound on one
exceptional layer.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace AxisComparison
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open JetBounds

variable {E V : Morita.DGAlgebra} {I : Type} [Fintype I]
variable {r : SlotEstimate E} {D : Set (Morita.PolynomialRing I)}
  {u : Morita.JetLocalization r.generators D}
variable {legs : I → Morita.AlgebraMorphism E V}

set_option genInjectivity false
attribute [local irreducible] Morita.tensorFamily Morita.QuasiFunctor.compose Morita.Bimodule.comp
  Morita.SequentialFiltration.layer

/-- Same-axis, three-leg induction. -/
structure EnhancedComparison (t : PantsChart r u legs) where
  enhancedAlgebra : Morita.DGAlgebra
  enhance : Morita.AlgebraMorphism t.coefficientRing enhancedAlgebra
  slot : Morita.AlgebraMorphism (Morita.tensorPower E I) enhancedAlgebra
  baseChange : Morita.BaseChangeSquare (Morita.tensorPowerMap I r.comparison) t.collars slot enhance
  comparison : Morita.AlgebraMorphism enhancedAlgebra V
  via : Nonempty ((enhance.compose comparison).MarkedIso t.comparison)
  acts : Nonempty ((slot.compose comparison).MarkedIso t.actual)

variable {t : PantsChart r u legs}

structure FilteredComparison (a : EnhancedComparison t) where
  cofiberModel : Morita.CofiberModel a.comparison.pointedBimodule
  outer : Morita.SequentialFiltration (a.enhance.bimodule ⊚ cofiberModel.cofiber)
  inner (p : ℕ) : Morita.SequentialFiltration (outer.layer p)
  bound_of_ne_exceptional (p n) : (p, n) ≠ (1, 2) → ((inner p).layer n).ShiftsBound 1

def ExceptionalLayerBound {a : EnhancedComparison t} (f : FilteredComparison a) : Prop :=
  ((f.inner 1).layer 2).ShiftsBound 1

lemma EnhancedComparison.enhance_strict (p : Morita.TensorCofiberBound) (a : EnhancedComparison t) :
    Morita.LeftStrict a.enhance :=
  a.baseChange.horizontal.strict (r.strict.tensorPower p)

lemma FilteredComparison.strict (b : Morita.HasModuleCounits) (p : Morita.TensorCofiberBound)
    {a : EnhancedComparison t} (f : FilteredComparison a) (h : ExceptionalLayerBound f) :
    Morita.LeftStrict a.comparison := by
  apply f.cofiberModel.bound_of_relative b (a.enhance_strict p)
  refine f.outer.rel fun i => (f.inner i).rel fun n => ?_
  by_cases e : (i, n) = (1, 2)
  · cases e; exact h
  exact f.bound_of_ne_exceptional i n e

open Decomposition Skein.EnhancedSewing AnnularWords Charge.Collar Incidence

variable {x : HeightSplitting} {P : SeamDecomposition x}
variable {H : Morita.PerfectHulls} {b : CylinderOps} {R : PhasedCategories} {m : Models}
  {p : Morita.DegreeZeroClass (vacuumEnd m R) ()}

variable {F : CollarData H b p P} {r : SlotEstimate F.annular.algebra} {l : Morita.JetLocalizations}
variable {g : VertexCharts F r l} {d : InvertFirstJet r}

abbrev AxisComparisons (s : PantsLocalizations g d) :=
  ∀ i h, EnhancedComparison (s.chart i h)

def StrictComparisons {s : PantsLocalizations g d} (w : AxisComparisons s) : Prop :=
  ∀ i h, Morita.LeftStrict (w i h).comparison

lemma strictComparisons_of_exceptionalBound {s : PantsLocalizations g d}
    (q : Morita.HasModuleCounits) (z : Morita.TensorCofiberBound) (w : AxisComparisons s)
    (f : ∀ i h, FilteredComparison (w i h)) (e : ∀ i h, ExceptionalLayerBound (f i h)) :
      StrictComparisons w :=
  fun i h => (f i h).strict q z (e i h)

end AxisComparison

end

end OAI.Geometry.ExoticSphere
