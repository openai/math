module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.PolarShifts
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.AnalyticCoordinates
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Calculus on slices

 Plot translation also as in PolarizedFamily.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open KaehlerDifferential
open scoped _root_.Topology

def xy (P : Plain E ι) (y : P.H.Mark) := P.coord (P.H.loc y)

structure Slice (P : Plain E ι) (f : ℂ → P.H.Mark) (z : ℂ) : Prop where
  cont : ContinuousAt f z
  xy (i) : AnalyticAt ℂ (fun w => HodgeMetric.xy P (f w) i) z

namespace Slice

variable {P : Plain E ι} {f : ℂ → P.H.Mark} {z : ℂ}
    (h : Slice P f z)

include h

lemma hol (a) : AnalyticAt ℂ (fun w => P.H.loc (f w) a) z :=
  P.analyticAt h.xy a

def plot : Plot P.H where
  pt := f ∘ (· + z)
  cont := ContinuousAt.comp (by simpa using h.cont) (continuousAt_id.add continuousAt_const)
  hol a := (show AnalyticAt ℂ (fun w => P.H.loc (f w) a) (0 + z) from by
    simpa using h.hol a).comp (f := (· + z)) (analyticAt_id.add analyticAt_const)

lemma plot_zero : h.plot.pt 0 = f z := by simp [plot]

lemma unshift {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u : P.H.Mark → X) (v : X)
    (d : HasDerivAt (u ∘ h.plot.pt) v 0) :
    HasDerivAt (u ∘ f) v z := by
  rw [← sub_self z] at d
  simpa [Function.comp_def,plot] using HasDerivAt.comp_sub_const z z d

lemma hit (i : ι) (a : ℂ)
    (d : HasDerivAt (fun w => HodgeMetric.xy P (f w) i) a z) :
    h.plot.hit (D ℚ P.H.A (P.X i)) = a :=
  (h.unshift (fun x => HodgeMetric.xy P x i) _ (h.plot.der (P.X i))).unique d

end Slice

namespace PeriodVariation.Good

variable {V : PeriodVariation B n} (hv : V.Good) {f : ℂ → B.U.Mark} {z : ℂ}

include hv

lemma horizontal_slice (h : Slice B.open f z) :
    OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal (V.F ∘ f) z :=
  hv.horizontal _ _ h.cont h.hol

lemma deriv_slice (h : Slice B.open f z) (a : Option ι → ℂ)
    (d : ∀ i, HasDerivAt (fun w => xy B.open (f w) i) (a i) z) :
    HasDerivAt (fun w => (V.P (f w)).val)
      ((V.P (f z)).val *
        ((a none / xy B.open (f z) none) • (V.ω none).map (B.loc.pt (B.U.loc (f z))) +
         ∑ i, a (some i) • (V.ω (some i)).map (B.loc.pt (B.U.loc (f z))))) z := by
  have g := hv.fits h.plot
  unfold smoothEval at g
  simp_rw [fun i => h.hit i _ (d i), h.plot_zero, Fintype.sum_option, Option.elim_none,
    Option.elim_some, div_one] at g
  exact h.unshift (fun x => (V.P x).val) _ g

lemma differentiable_slice (h : Slice B.open f z) :
    DifferentiableAt ℂ (fun w => (V.P (f w)).val) z :=
  (hv.deriv_slice h _ (fun i => (h.xy i).differentiableAt.hasDerivAt)).differentiableAt

end PeriodVariation.Good

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
