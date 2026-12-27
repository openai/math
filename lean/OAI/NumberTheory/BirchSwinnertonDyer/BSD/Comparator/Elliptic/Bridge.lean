module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.Elliptic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Mount

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
open BSD.Common

/-- Transfer intrinsic leading coefficient formula to Weierstrass comparator. -/
theorem strong (h : ∀ E : EC ℚ, Finite E.Sha ∧
    ∃ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f {s | 3/2 < s.re ∨ (s.im = 0 ∧ 1 ≤ s.re)} ∧
      (∀ s : ℂ, 3/2 < s.re → f s = E.L s) ∧
      analyticOrderAt f 1 = E.rank ∧
      iteratedDeriv E.rank f 1 / E.rank.factorial = E.B) :
    BSDSpec.Elliptic.Strong := by
  exact ascent h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
