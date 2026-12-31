module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSections
public import OAI.NumberTheory.Langlands.ArithGeneric

/-!
# Bundle prerequisites for using arithmetic systems

Only theorem dependencies (needed to refer to `v.system`,
`v.sections` etc in statements). Not properties of an arithmetic.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

class HaveSys : Prop extends
    LMS.CompletionTheory.{0}, LMS.RevalueAPI.{0}, LMS.HaveSections.{0,0}

/-- Packaging the inputs. -/
theorem HaveSys.make [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}]
    [LMS.HaveSections.{0,0}] : HaveSys := {}

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
