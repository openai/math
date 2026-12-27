module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.ZeroFree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Projected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.EulerAV

/-!
# Zero-free branch

Common to the relative and direct endings. The Frobenius estimate
supplies the zero-free continuation for the sign argument.
-/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open Common

/-- Zero-free continuation to the right of center. Apply the log
existence over ℚ to the Weil restriction and use equality of the
L-functions in the initial half-plane. -/
theorem av_zeroFree {K : Type} [Field K] [NumberField K] [Places K]
    (A : AV K) : P5.ZeroFree A.euler.L := by
  obtain ⟨_,hf⟩ := av_log (A.res ℚ)
  obtain ⟨F,h,hn,he⟩ := hf.exists_extension
  refine ⟨F,h,hn,fun z hz => (he z hz).trans ?_⟩
  change 1/2 < z.re at hz
  have hs : 3/2 < (z+1).re := by simp; linarith
  simpa only [AV.L, add_sub_cancel_right] using A.res_L ℚ hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
