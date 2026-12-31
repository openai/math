module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Vault
public import OAI.NumberTheory.Langlands.DensityExtension
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine.Prize

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
open LatticeModifications

public theorem vaultKit [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}]
    [Brew] [Blend] [GenericKit.{0}] [HasDenseExtensions.{0}]
    [Horizon] [HemKit] : VaultKit := by
  exact ⟨fun z _ => Iodine.vault z⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
