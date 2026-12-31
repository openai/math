module

public import OAI.NumberTheory.Langlands.AEB.Dictionary
import OAI.NumberTheory.Langlands.AEB.Complete
import OAI.NumberTheory.Langlands.AEB.HilbClosure
import OAI.NumberTheory.Langlands.AEB.RapidClosure

namespace OAI.NumberTheory.Langlands.AEB

set_option autoImplicit false

/-- HC crosswalk for cuspidal representations. -/
public theorem dictionary (n : ℕ) (F : Type) [Field F] [NumberField F] [NeZero n] :
    Dictionary n F := by
  have h := haveHC n F
  have := haveBridge n F
  exact ofAPI n F

end OAI.NumberTheory.Langlands.AEB
