module

public import OAI.NumberTheory.Langlands.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RealizationWithPrescribedData
import OAI.NumberTheory.Langlands.Choices
import OAI.NumberTheory.Langlands.Base.Good

/-!
# Existence of an arithmetic base

Closure import only.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

/-- Some valid arithmetic exists. -/
public instance haveBase : HaveBase := by
  obtain ⟨s⟩ := OC.Scale.exists_scale
  obtain ⟨D, h⟩ := exists_prescribed
  obtain ⟨κ, k⟩ := h s
  obtain ⟨Λ, le, large⟩ := Arith.exists_largeCard_ge κ
  obtain ⟨B, _, ec, sep, reg, r⟩ := k Λ le large
  have ord : B.Ordinary := ⟨s, r⟩
  have good : B.Good D := Base.good reg ec sep ord
  exact ⟨B, good.valid⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections
