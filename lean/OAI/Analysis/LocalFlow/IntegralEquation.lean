module

public import OAI.Analysis.LocalFlow.ImplicitFunction

/-! The rescaled integral equation has a smooth family of solutions near zero elapsed time. -/

@[expose] public section

open Filter Set Function
open scoped ContDiff Topology

noncomputable section

namespace OAI.Analysis.LocalFlow

universe u

variable {E K : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]

/-- An external parameter, a starting time and an initial value. -/
abbrev InitialData (E K : Type u) := K × ℝ × E

/-- Initial data paired with the elapsed time. -/
abbrev TimedData (E K : Type u) := InitialData E K × ℝ

def timeCurve : Curve ℝ := ⟨fun t => (t : ℝ), continuous_subtype_val⟩

namespace IntegralEquation

variable (W : InitialData E K → E)

/-- Pair each curve value with the external parameter and rescaled time. -/
def rescaledGraph (p : TimedData E K) (Q : Curve E) : Curve (InitialData E K) :=
  pairCurves (constCurve p.1.1, pairCurves (constCurve p.1.2.1 + p.2 • timeCurve, Q))

/-- A zero of the residual solves the integral equation in rescaled time. -/
def residual (H : ContDiff ℝ ∞ W) (v : TimedData E K × Curve E) :=
  let p := v.1
  v.2 - constCurve p.1.2.2 - p.2 • integration (postcompose H.continuous (rescaledGraph p v.2))

omit [CompleteSpace K] in
lemma contDiff_residual (H : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (residual W H) := by
  have c : ContDiff ℝ ∞ (uncurry (rescaledGraph (E := E) (K := K))) := by
    unfold rescaledGraph uncurry
    fun_prop
  unfold residual
  have Z := contDiff_postcompose (X := timeInterval) H
  fun_prop

/-- At zero elapsed time the derivative of the residual in the curve variable is the identity.
The implicit function theorem therefore produces a smooth family of solutions. -/
lemma exists_smooth_family (H : ContDiff ℝ ∞ W) (z : InitialData E K) :
    ∃ Q : TimedData E K → Curve E, Q (z, 0) = constCurve z.2.2 ∧
      (∀ᶠ p in 𝓝 (z, 0), ContDiffAt ℝ ∞ Q p ∧ residual W H (p, Q p) = 0) := by
  let p := constCurve z.2.2
  have j : residual W H ∘ (fun l => ((z, (0 : ℝ)), l)) = fun l => l - p := by
    ext l
    simp [residual, p]
  have a : HasFDerivAt (fun l => ((z, (0 : ℝ)), l))
      (ContinuousLinearMap.inr ℝ (TimedData E K) (Curve E)) p :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have s :=
    (((contDiff_residual W H).differentiable (by simp) ((z, 0), p)).hasFDerivAt.comp p a).fderiv
  rw [j] at s
  have S := s.symm.trans (((hasFDerivAt_id p).sub_const p).fderiv)
  obtain ⟨Q, hQ, hsmooth, hzero, _⟩ := exists_smooth_implicit_function (residual W H) (z, 0) p
    (contDiff_residual W H) (by simp [residual, p]) S
  exact ⟨Q, hQ, hsmooth.and hzero⟩

end IntegralEquation

end OAI.Analysis.LocalFlow
