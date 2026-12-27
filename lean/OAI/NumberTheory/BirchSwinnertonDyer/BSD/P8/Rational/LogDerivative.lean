module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Transfer
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Meromorphic.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.RelativeBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational

open BSD.Common _root_.Representation Representation
open scoped RepNotation

variable {K F : Type} [Field K] [NumberField K] [Places K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (A : AV K) (i : F →ₐ[K] AlgebraicClosure K)

open IntermediateField Filter Topology

/-- Meromorphic continuation to the plane, of the logarithmic derivative
on the initial half-plane (as usual using the shifted variable). -/
def ContinuesLogDerivative (f Q : ℂ → ℂ) : Prop :=
  Meromorphic Q ∧ Set.EqOn Q (logDeriv f) {z | 1/2 < z.re}

theorem continues_untwisted : ∃ Q, ContinuesLogDerivative A.euler.L Q := by
  obtain ⟨_, h⟩ := P5.exists_global_relative P4.Basin.chosen A
  exact ⟨_, h.meromorphic, h.eq_logDeriv⟩

variable [Fintype (Subgroup Gal(F/K))] [∀ H : Subgroup Gal(F/K), Places (fixedField H)]
    {U V : FiniteRep ℂ Gal(F/K)} {b : Subgroup Gal(F/K) → ℚ}
    (h : Expansion (U.character - V.character) b)

include h

/-- Any choice of continuations for the logarithmic derivatives over the
fixed fields gives one for the virtual twist by taking the same combination. -/
theorem logDerivative_sum (Q : Subgroup Gal(F/K) → ℂ → ℂ)
    (hQ : ∀ H, ContinuesLogDerivative (over A H).euler.L (Q H)) :
    ContinuesLogDerivative ((T A i U).L / (T A i V).L) (fun z => ∑ H, (b H : ℂ) * Q H z) := by
  refine ⟨Meromorphic.fun_sum (fun H _ => (Meromorphic.const _).fun_mul (hQ H).1), fun z hz => ?_⟩
  change 1/2 < z.re at hz
  let g := fun w => ∑ H, (b H : ℂ) * (over A H).euler.logL w
  have e : (T A i U).L / (T A i V).L =ᶠ[𝓝 z] fun w => Complex.exp (g w) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    rw [Pi.div_apply, show g w = _ from (log_relation A i h hw).symm,
      Complex.exp_sub, exp_logL _ _ _ hw, exp_logL _ _ _ hw]
  have d : HasDerivAt g (∑ H, (b H : ℂ) * Q H z) z := by
    refine HasDerivAt.fun_sum (fun H _ => HasDerivAt.const_mul _ ?_)
    have m := (over A H).eulerCompatible.good
    have r : -1/2 + 1 < z.re := by linarith
    rw [(hQ H).2 hz, m.logDeriv_L r]
    exact (m.analyticAt_logL r).differentiableAt.hasDerivAt
  rw [logDeriv_apply, (d.cexp.congr_of_eventuallyEq e).deriv, e.eq_of_nhds,
    mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- In particular these continuations exist. -/
theorem logDerivative_exists :
    ∃ Q : Subgroup Gal(F/K) → ℂ → ℂ,
      (∀ H, ContinuesLogDerivative (over A H).euler.L (Q H)) ∧
      ContinuesLogDerivative ((T A i U).L / (T A i V).L) (fun z => ∑ H, (b H : ℂ) * Q H z) := by
  choose Q hQ using fun H : Subgroup Gal(F/K) => continues_untwisted (over A H)
  exact ⟨Q, hQ, logDerivative_sum A i h Q hQ⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational
