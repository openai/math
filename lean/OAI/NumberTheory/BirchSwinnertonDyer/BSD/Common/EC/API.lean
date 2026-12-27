module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Line
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pos

/-!
# Elliptic Taylor series and logarithmic derivative

For the relationship of `page` with more usual data, see `Base`, in
particular `page_xi`, `page_L`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
open BSDSpec.Taylor

theorem halfPlane : HalfPlane := ⟨fun E _ => E.entireL_ne_zero⟩

variable (E : EC ℚ)

theorem page_taylor : E.page.Series := by
  have := halfPlane; exact E.page_taylor₁

/-- Logarithmic derivative in the completion normalization used for G. -/
theorem page_logDeriv_G {z : ℂ} (hz : z ≠ 0) (hne : E.page.G z ≠ 0) :
    HasSum (fun t : Page.Half =>
      E.page.m t * (2*z) / (((t : ℝ) : ℂ)^2 + z^2))
      (logDeriv E.page.G z - (E.page.r : ℂ)/z) := by
  have := halfPlane; exact E.page_logDeriv_G₁ hz hne

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
