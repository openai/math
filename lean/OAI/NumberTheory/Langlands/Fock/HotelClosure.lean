module

public import OAI.NumberTheory.Langlands.Fock.Prism
public import OAI.NumberTheory.Langlands.DG.Hull
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
public import OAI.NumberTheory.Langlands.Probe.SubLine.Patch
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
public import OAI.NumberTheory.Langlands.BankAPI

import OAI.NumberTheory.Langlands.Fock.PrismProof
import OAI.NumberTheory.Langlands.Fock.BoundaryAssembly

/-! Fock closure, relative to foundations APIs. -/

public section
namespace OAI.NumberTheory.Langlands.Fock

open DG Probe

theorem hotel_assembly [MoritaLaw] [BUP.Law] [ComparisonAPI] [SubLine.PatchAPI.{0}]
    [PricingAPI] [FrontAPI] [BankAPI] : HotelLaw := by
  let := boundary_assembly
  exact hotelLaw

theorem prism_assembly [MoritaLaw] [ComparisonAPI] [SubLine.PatchAPI.{0}]
    [PricingAPI] [FrontAPI] : PrismLaw := by
  exact prismLaw

end OAI.NumberTheory.Langlands.Fock
