module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Segment
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Slice

/-!
# Leg derivative
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open scoped _root_.Topology

lemma slice_leg (y : B.D.Mark) (a : ι → ℂ) (s : ℂ)
    (h : ContinuousAt (leg B y a) s)
    (hy : ∀ᶠ t in 𝓝 s, center B (leg B y a t) = center B y + t • a) :
    Slice B.face (leg B y a) s where
  cont := h
  xy i := by
    have an : AnalyticAt ℂ (fun t => center B y i + t * a i) s :=
      analyticAt_const.add (analyticAt_id.mul analyticAt_const)
    exact an.congr (hy.mono fun _ eq => congrFun eq.symm i)

namespace BoundaryVariation

variable [Tangent.Current] {V : PeriodVariation B n} {b : NearbyMark B}
    {f : ℂ → B.D.Mark} {z : ℂ} (c : BoundaryVariation b V)

lemma deriv_slice (h : Slice B.face f z) (a : ι → ℂ)
    (d : ∀ i, HasDerivAt (fun w => center B (f w) i) (a i) z) :
    HasDerivAt (fun w => (c.P (f w)).val)
      ((c.P (f z)).val *
        ∑ i, a i • (V.ω (some i)).map (faceVal B (f z))) z := by
  have g := c.fits h.plot
  unfold PeriodVariation.boundaryEval at g
  simp_rw [fun i => h.hit i _ (d i), h.plot_zero] at g
  exact h.unshift (fun x => (c.P x).val) _ g

lemma leg_derivative (y : B.D.Mark) (a : ι → ℂ) (s : ℂ)
    (h : ContinuousAt (leg B y a) s)
    (hy : ∀ᶠ t in 𝓝 s, center B (leg B y a t) = center B y + t • a) :
    HasDerivAt (fun t => (c.P (leg B y a t)).val)
      ((c.P (leg B y a s)).val *
        ∑ i, a i • (V.ω (some i)).map (faceVal B (leg B y a s))) s := by
  apply c.deriv_slice (slice_leg y a s h hy)
  intro i
  have d : HasDerivAt (fun t => center B y i + t * a i) (a i) s := by
    simpa using ((hasDerivAt_id' s).mul_const (a i)).const_add (center B y i)
  exact d.congr_of_eventuallyEq (hy.mono fun _ eq => congrFun eq i)

end BoundaryVariation

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
