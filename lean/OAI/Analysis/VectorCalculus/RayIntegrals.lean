module

public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Derivative of a line -/

namespace OAI.Analysis

public section

namespace VectorCalculus

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem hasDerivAt_smul (t : 𝕜) (v : E) :
    HasDerivAt (fun s : 𝕜 => s • v) v t := by
  simpa only [one_smul] using (hasDerivAt_id' t).smul_const v

/-- For differentiating a composition at zero see also
`HasFDerivAt.hasLineDerivAt`. -/
theorem hasDerivAt_add_smul (t : 𝕜) (x v : E) :
    HasDerivAt (fun s : 𝕜 => x + s • v) v t :=
  (hasDerivAt_smul t v).const_add x

end VectorCalculus

end

end OAI.Analysis
