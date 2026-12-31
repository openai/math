module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.DeckAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.SupplyEstimate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Tame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.StartSignal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Solo
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Shear
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Center
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Cut

/-!
Closures for the gate estimates.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open OC Oscillator Literal Filter
open Glass

theorem deckAPI [Process] [Helpers] : DeckAPI := by
  constructor
  intro p hp N L V hN hL hV c K h z w live hs g hg T ht
  let G := deckGate g z
  let Q : Script G V := fun _ ↦ g.val
  have fed : Fed K G z Q := by
    refine ⟨hg.time,hg.time,rfl,live,hg.tame.subset ?_,fun _ _ _ ↦ rfl,
      fun _ _ _ _ _ ↦ rfl⟩
    rintro _ _ ⟨_,t,y,x,rfl⟩
    exact ⟨t,y,x,rfl⟩
  have paid : PaidScript c.frame G Q w := by
    intro ε he
    filter_upwards [hg.cost ε he] with i hi l t y x
    simp only [Q,G,deckGate,Gate.total,Bundle.score_ofSlots,zero_add]
    exact hi t y x
  exact ⟨fed.legal, by simpa only [total,one_mul] using supply_estimate h ht fed paid hs⟩

theorem gateStart [Process] [Helpers] : GateStartAPI := by
  constructor
  intro p hp N L hN hL c P K
  exact {
    available_poly := by
      intro h _ _ _ _ _ live supply _ _ control tame gauss
      exact poly h live supply control tame gauss
    supply_default := fun h ↦ supply_base h
    supply_row := fun h ↦ supply_row h
    supply_power := fun h ↦ supply_power h
    solo := fun o ↦ solo c o
  }

theorem gateAPI [Process] [Helpers] : GateAPI := by
  let := gateStart
  constructor
  intro p hp N L hN hL c P K
  exact {
    toGateStartLaws := GateStartAPI.law _ _ _
    cut := fun h _ ho _ hlt ↦ cut h ho hlt
    center := fun h ↦ center h
    shear := fun h _ ho _ _ g row power sr sp ↦ shear h ho g row power sr sp
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
