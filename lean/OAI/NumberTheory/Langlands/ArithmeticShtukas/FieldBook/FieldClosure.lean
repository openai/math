module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FieldBook
import OAI.NumberTheory.Langlands.ArithmeticShtukas.PlaceProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HushProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Charity
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabCompat.StabCompat
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePrimeDistribution.Prime

/-! Closure for FieldBook. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open FundamentalCurve

attribute [local instance]
  HaveContact.proved
  HaveStabCompat.proved
  HavePrimeDistribution.proved
  Tower.absorption

public theorem FieldBook.proved : FieldBook := by
  exact {
    absorption T := Tower.absorption T
    donor T := Tower.donorLaws T
    scope T := scopeAPI T
    placement T := placementAPI T
    hushing T := _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.hushing T
  }

end OAI.NumberTheory.Langlands.ArithmeticShtukas
