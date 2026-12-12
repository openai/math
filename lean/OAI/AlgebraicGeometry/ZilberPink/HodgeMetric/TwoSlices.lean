module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Slice
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.EvaluationChart

/-!
# Two slices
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

open Filter _root_.Topology
open scoped Real

local notation "θ" => (2 * π * Complex.I : ℂ)

lemma analytic_q (z) : AnalyticAt ℂ Puiseux.q z := Puiseux.differentiable_q.analyticAt _

lemma deriv_q (z) : HasDerivAt Puiseux.q (θ * Puiseux.q z) z := by
  unfold Puiseux.q
  simpa [mul_comm] using ((hasDerivAt_id' z).const_mul θ).cexp

namespace NearbyMark

variable (b : NearbyMark B)

lemma room_ev {X : Type*} [TopologicalSpace X] {x : X}
    {y : X → B.D.Mark} {τ : X → ℂ}
    (hy : ContinuousAt y x) (ht : ContinuousAt τ x)
    (h : ‖Puiseux.q (τ x)‖ < 2 * b.rad (y x)) :
    ∀ᶠ u in 𝓝 x, ‖Puiseux.q (τ u)‖ < 2 * b.rad (y u) :=
  (Puiseux.continuous_q.continuousAt.comp ht).norm.eventually_lt
    (continuousAt_const.mul (b.continuous_rad.continuousAt.comp hy)) h

lemma contAt {X : Type*} [TopologicalSpace X] {x : X}
    {y : X → B.D.Mark} {τ : X → ℂ}
    (hy : ContinuousAt y x) (ht : ContinuousAt τ x)
    (h : ‖Puiseux.q (τ x)‖ < 2 * b.rad (y x)) :
    ContinuousAt (fun u => b.seat (y u) (τ u)) x :=
  (b.cont _ h.le).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hy.prodMk_nhds ht,(b.room_ev hy ht h).mono fun _ h => h.le⟩)

lemma slice {f : ℂ → B.D.Mark} {τ : ℂ → ℂ} {z}
    (hf : Slice B.face f z) (ht : AnalyticAt ℂ τ z)
    (h : ‖Puiseux.q (τ z)‖ < 2 * b.rad (f z)) :
    Slice B.open (fun u => b.seat (f u) (τ u)) z :=
  ⟨b.contAt hf.cont ht.continuousAt h,analyticAt_pi_iff.mp
    ((analytic_splice (analyticAt_pi_iff.mpr hf.xy) ((analytic_q _).comp ht)).congr
      ((b.room_ev hf.cont ht.continuousAt h).mono fun _ h => (b.coord _ _ h.le).symm))⟩

lemma slice_q {y : B.D.Mark} {z} (h : ‖Puiseux.q z‖ < 2*b.rad y) :
    Slice B.open (b.seat y) z :=
  b.slice (f := fun _ => y) ⟨continuousAt_const,fun _ => analyticAt_const⟩ analyticAt_id h

end NearbyMark

variable {V : PeriodVariation B n} (hv : V.Good) (b : NearbyMark B)

include hv

lemma PeriodVariation.Good.deriv_q {y : B.D.Mark} {τ}
    (h : ‖Puiseux.q τ‖ < 2*b.rad y) :
    HasDerivAt (fun z => (V.P (b.seat y z)).val)
      ((V.P (b.seat y τ)).val * (θ • view B (V.ω none) y (Puiseux.q τ))) τ := by
  have d := hv.deriv_slice (b.slice_q h) (splice 0 (θ * Puiseux.q τ)) (fun i =>
    HasDerivAt.congr_of_eventuallyEq (f := fun z => splice (center B y) (Puiseux.q z) i)
      (by cases i; exact HodgeMetric.deriv_q τ; exact hasDerivAt_const _ _)
      ((b.room_ev continuousAt_const continuousAt_id h).mono fun _ h =>
        congrFun (b.coord _ _ h.le) i))
  rw [b.view_q _ _ _ h.le]
  simpa [xy,b.coord _ _ h.le, splice,Puiseux.q_ne] using d

lemma PeriodVariation.Good.deriv_side {f : ℂ → B.D.Mark} {z} (hf : Slice B.face f z)
    (a : ι → ℂ) (da : ∀ i, HasDerivAt (fun z => center B (f z) i) (a i) z)
    {τ} (h : ‖Puiseux.q τ‖ < 2*b.rad (f z)) :
    HasDerivAt (fun u => (V.P (b.seat (f u) τ)).val)
      ((V.P (b.seat (f z) τ)).val * ∑ i, a i • view B (V.ω (some i)) (f z) (Puiseux.q τ)) z := by
  have d := hv.deriv_slice (b.slice hf analyticAt_const h) (splice a 0) (fun i =>
    HasDerivAt.congr_of_eventuallyEq (f := fun z => splice (center B (f z)) (Puiseux.q τ) i)
      (by cases i; exact hasDerivAt_const _ _; exact da _)
      ((b.room_ev hf.cont continuousAt_const h).mono fun _ h =>
        congrFun (b.coord _ _ h.le) i))
  simpa [b.view_q _ _ _ h.le, splice] using d

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
