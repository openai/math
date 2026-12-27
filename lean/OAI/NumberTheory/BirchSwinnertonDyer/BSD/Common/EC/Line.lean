module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Hypothesis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Product
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Series

/-!
# Elliptic Taylor series and logarithmic derivative via the half-plane hypothesis

For the relationship of `page` with more usual data, see `Base`, in
particular `page_xi`, `page_L`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
open BSDSpec.Taylor

variable (E : EC ℚ) [HalfPlane]

theorem page_taylor₁ : E.page.Series := by
  let _ := (inferInstance : HalfPlane)
  exact E.page_series

/-- Logarithmic derivative in the completion normalization used for G. -/
theorem page_logDeriv_G₁ {z : ℂ} (hz : z ≠ 0) (hne : E.page.G z ≠ 0) :
    HasSum (fun t : Page.Half =>
      E.page.m t * (2*z) / (((t : ℝ) : ℂ)^2 + z^2))
      (logDeriv E.page.G z - (E.page.r : ℂ)/z) :=
  E.page_logDeriv_finish hz hne

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
