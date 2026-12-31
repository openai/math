module

public import OAI.Analysis.AsymptoticField.AnalyticBall.Constructions
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation

/-!
# Sheet purse

The `LineExtensionBound` balls make a good `AnalyticGauge`. Among other things this lets
us take the quadratic Taylor remainder along a plot with sharp budget,
using just pointwise analyticity (`Sheet.deriv_lineExtensionBound`).
-/

open OAI.Analysis.AsymptoticField AnalyticBall
open AnalyticDisc
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.MovingDomain

open Analysis.AsymptoticField

variable [Scale]
  {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  (S : MovingDomain.Sheet X)
  (E : Type) {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Loan with pointwise plot testing. -/
def Sheet.purse : AnalyticGauge (X → E) :=
    AnalyticGauge.table S.dom (MovingDomain.LineExtensionBound S)

variable [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]

theorem Sheet.laws : AnalyticGauge.Laws (X := X → E) (MovingDomain.LineExtensionBound S) where
  zero := MovingDomain.LineExtensionBound.zero _
  mono h := h.mono
  add h h' := h.add_same h'
  smul h a := (MovingDomain.LineExtensionBound.const S a).smul h
  radial _ h := MovingDomain.LineExtensionBound.of_gt h

theorem Sheet.sealed : (AnalyticGauge.fields S.dom E).Sealed (MovingDomain.LineExtensionBound S) where
  toLaws := Sheet.laws S E
  lim _ hl h := MovingDomain.LineExtensionBound.uniform_seq h
    (AnalyticGauge.uniform_of_lim hl) tendsto_const_nhds

/-- The purse is good (in particular Cauchy estimates hold). -/
theorem Sheet.good : (Sheet.purse S E).Good := by
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  have : CompleteSpace E := ModelVectorSpace.complete
  exact (Sheet.sealed S E).good (AnalyticGauge.good_fields E _) fun _ _ h _ hx => h.bound hx

variable {S E}

/-- The sharp degree-one estimate (coefficient and remainder). -/
def Sheet.LinearEstimate (S : MovingDomain.Sheet X) (f : 𝓡 → X → E) (r : ℝ) : Prop :=
  MovingDomain.LineExtensionBound S (fun x => deriv (fun z => f z x) 0) r ∧
    ∀ z, ‖z‖ < 1 → MovingDomain.LineExtensionBound S
      (fun x => f z x - f 0 x - z • deriv (fun u => f u x) 0) (‖z‖ ^ 2 * r)

variable {f : 𝓡 → X → E} {r : ℝ}

/-- A Loan bound on a pointwise-analytic plot controls its derivative. -/
theorem Sheet.deriv_lineExtensionBound (h : ∀ x ∈ S.dom, Disc (fun z => f z x))
    (hb : ∀ z, ‖z‖ < 1 → MovingDomain.LineExtensionBound S (f z - f 0) r) :
      (Sheet.LinearEstimate S) f r := by
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  have : CompleteSpace E := ModelVectorSpace.complete
  obtain ⟨v, hv, rem⟩ := (Sheet.good S E).linear_approx (hb 0 (by simp)).nonneg h hb
  change MovingDomain.LineExtensionBound S _ _ at hv
  change ∀ _, _ → MovingDomain.LineExtensionBound S _ _ at rem
  have id x (hx : x ∈ S.dom) : deriv (fun z => f z x) 0 = v x :=
    (hasSlope_hasDerivAt.mp ((AnalyticGauge.firm_std E).slope fun z hz => (rem z hz).bound hx)).deriv
  exact ⟨hv.congr id, fun z hz => (rem z hz).congr fun x hx => by rw [id x hx]; rfl⟩

theorem Sheet.deriv_loan' (h : ∀ x ∈ S.dom, Disc (fun z => f z x))
    (hb : ∀ z, ‖z‖ < 1 → MovingDomain.LineExtensionBound S (f z) r) : (Sheet.LinearEstimate S) f r :=
  Sheet.deriv_lineExtensionBound h fun z hz => (Sheet.laws S E).sub (hb z hz) (hb 0 (by simp))

end PressureFeedback.MovingDomain

end

end OAI.MathematicalPhysics.NavierStokes
