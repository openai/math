module

public import OAI.NumberTheory.BSD.RADCOM.EC.Defs
public import OAI.NumberTheory.RankCircuits.XL.Modularity
import OAI.NumberTheory.RankCircuits.Analytic.HW.Model

/-!
# Matching traces between short model and modular atlas

Only cofinite matching is needed. We therefore need no results on
independence of choices at bad primes under variable change.
-/

public section

open Filter
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.Classic

namespace OAI.NumberTheory.BSD.RADCOM.C09

open Polynomial in
theorem eventually_trace {E : WeierstrassCurve ℚ} {W : Curve}
    (u : WeierstrassCurve.VariableChange ℚ) (heq : u • E = W.weier ℚ)
    {A : Atlas} (hA : ∀ p : Nat.Primes,
      (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val) = A.poly p) :
    ∀ᶠ p in cofinite, W.tr p = A.trace p := by
  have h : W.integral.Δ ≠ 0 := by
    rw [Curve.integral_delta]
    exact mul_ne_zero (by norm_num) W.disc
  filter_upwards [OAI.NumberTheory.RankCircuits.HW.eventually_lp h u heq] with p hp
  have hp' : A.poly p =
      1 - C (W.tr p) * X + C (p.val : ℤ) * X^2 :=
    (hA p).symm.trans hp
  have := congrArg (fun r => r.coeff 1) hp'.symm
  simpa [Atlas.poly, coeff_X_pow] using this

theorem exists_atlas (modularity : XL.Modularity) (E : Curve) :
    ∃ A : Atlas, A.Strong ∧ ∀ᶠ p in cofinite, E.tr p = A.trace p := by
  obtain ⟨A,hA,hpoly⟩ := modularity (E.weier ℚ) inferInstance
  exact ⟨A,hA,eventually_trace 1 (one_smul ..) hpoly⟩

end OAI.NumberTheory.BSD.RADCOM.C09
