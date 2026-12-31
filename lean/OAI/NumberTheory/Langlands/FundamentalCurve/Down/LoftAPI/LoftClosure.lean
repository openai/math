module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.LoftAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.TestShell
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loft.Duet
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loft.Pay
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyTheory.EnergyClosure

/-! Studio builds lofts. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

theorem LoftAPI.proved [ShellAPI.{0}] : LoftAPI := by
  have : Entangle.EnergyTheory.{0} := Entangle.EnergyTheory.proved
  constructor
  intro C _ _ _ _ M X s hs w D _ _ a Y j ha clear
  obtain ⟨G,_,_,g,Z,i,hg,h⟩ := Loft.shell hs j ha clear
  obtain ⟨S,x,hi⟩ := Loft.illustration hs h
  exact ⟨G,inferInstance,inferInstance,S,Z,x,g,i,hg,
    ⟨hi.toStock, Loft.tame hi, Loft.spans hs hi, Loft.duet hs hi,
      fun p qs rich c => Loft.pay hs hi p c qs rich,
      fun p qs rich c => Loft.rebate hs hi p c qs rich⟩, hi⟩

