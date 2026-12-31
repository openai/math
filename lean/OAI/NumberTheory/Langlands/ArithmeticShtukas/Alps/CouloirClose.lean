module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Cairn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gunnel
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.DrydockClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.HaulClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.FlorinClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.RecoreClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.SailLaw.SailActivation

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications

attribute [local instance]
  Cart.SailLaw.proved sealLaw haveCastLaw haveCanvasLaw
  PIT.Forge.DialLaw.proved Dust.chartKit
  florinLaw drydockKit florinPorchLaw haulKit

public theorem corniceKit : CorniceKit := by
  exact ⟨fun σ sep => cornice (FlorinLaw.bank sep σ) (DrydockKit.dock σ)⟩

public theorem cairnKit : CairnKit := by
  exact ⟨fun σ sep => cairn (FlorinPorchLaw.recore sep σ) (HaulKit.haul σ)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
