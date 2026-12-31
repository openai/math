module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CarriageAPI.RenewalCarriageAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Inn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.KitProof
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Usher

/-! # Renewal with carriage -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Voucher

variable [DeviationAPI]
variable [EvalMPAPI]
variable [SetupPricesAPI] [RatesAPI]
variable [RelAPI]
variable [ProvisionAPI] [KernelAPI] [Jet.SpecializationAPI] [Jet.ExtendedDegreeAPI]
variable [BookingAPI]

theorem CarriageAPI.complete : CarriageAPI where
  renew h _ _ v c X r hp := by
    let := h.left.ambient
    let := h.right.arith
    obtain ⟨n,hn⟩ := BookingAPI.book (kit h.left.fair) h.ballot v c X
    have peaks j := n.adjust (hp j)
    choose x shift using fun j => (hn j).issue (Passage.bridge _ (peaks j).ui)
      ((peaks j).firm (Passage.bridge _ (peaks j).ui))
    exact ⟨n.pad,_,fun j => (x j).seat,n.valid,fun j => (x j).valid,shift,
      fun i j => (x i).carries (x j)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
