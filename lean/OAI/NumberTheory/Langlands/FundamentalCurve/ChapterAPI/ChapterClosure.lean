module

public import OAI.NumberTheory.Langlands.Chapter
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveFormCompletion.ExistenceClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RegularResolutionAPI.RegularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure

/-! Closure: ChapterAPI -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections.Arith

public theorem ChapterAPI.proved : ChapterAPI := by
  exact @chapterAPI_of_apis Resolutions.proved RegularResolutionAPI.proved ReflectionAPI.proved
    BasedLifts.proved BasedTestAPI.proved BasedUniqueAPI.proved HaveFormCompletion.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
