module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Dial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.OnePinLaw.OnePin
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Law
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.Flight.SkyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.OracleLaw.CloseOracle

/-! Packing closure. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications

theorem haveOnePinLaw : OnePinLaw := by
  have := haveCanvasLaw
  exact @onePinLaw _

theorem havePodLaw : PodLaw := by
  have := haveCanvasLaw
  have := Flight.SkyAPI.proved
  have := Cache.OracleLaw.proved
  exact @podLaw _ _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
