module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilGroup.Hat

/-! Minimal interface so construction and application of edge ring decouple. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile

open Common.Hodge

/-- The data of the rings and basic maps. -/
structure RingData (p : Nat.Primes) where
  R : EdgeProfile p → Type
  [commRing : ∀ h, CommRing (R h)]
  [algebra : ∀ h, Algebra ℤ_[p] (R h)]
  x (h) : AInf p →ₐ[ℤ_[p]] R h
  y (h) : AInf p →ₐ[ℤ_[p]] R h
  res (h k) (_ : k ≤ h) : R h →ₐ[ℤ_[p]] R k
  res_x (h k le a) : res h k le (x h a) = x k a
  res_y (h k le a) : res h k le (y h a) = y k a
  res_self (h a) : res h h le_rfl a = a
  res_res (h k l hk kl a) : res k l kl (res h k hk a) = res h l (kl.trans hk) a
  alignEquiv (h) (g : WeilGroup p) : R h ≃ₐ[ℤ_[p]] R (h.align g)
  alignEquiv_x (h g a) : alignEquiv h g (x h a) = x _ a
  alignEquiv_y (h g a) : alignEquiv h g (y h a) = y _ (g.hat.symm a)
  res_alignEquiv (h k le g a) :
    res _ _ (align_mono le g) (alignEquiv h g a) = alignEquiv k g (res h k le a)

attribute [instance] RingData.commRing RingData.algebra

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile
