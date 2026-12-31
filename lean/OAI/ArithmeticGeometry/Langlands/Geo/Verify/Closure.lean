module

public import OAI.ArithmeticGeometry.Langlands.Geo.Verify.Dictionary
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.HTFrameAPI
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure

public section

set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Geo.Verify

open NumberTheory.Langlands

open scoped Period.Canonical Geo.Canonical

theorem dictionary (p : ℕ) [Fact p.Prime] : Dictionary p := proof

theorem frames : GeoFrameAPI := inferInstance

theorem preservation (p : ℕ) [Fact p.Prime] : Preservation p := preservation_proof p

end OAI.ArithmeticGeometry.Langlands.Geo.Verify
