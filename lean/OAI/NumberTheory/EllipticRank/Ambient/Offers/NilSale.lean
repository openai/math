module

public import OAI.NumberTheory.EllipticRank.Ambient.Supply.Supply
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.OffBook
public import OAI.NumberTheory.RankCircuits.Rectangle.MaskPage

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096

namespace Playhouse
variable (z : Playhouse)

@[internal] def coupon (s : Slot) (p : HPrime) (r : ℝˢ) : Prop :=
  ∃ m : ℕˢ, ℙᵖ(P.sale s p m r) ∧
    m ≤ z.high.booking ∧
    m * p.log ≤ z.n * z.high.floorWide

/-- Nil-column rebates, before the rectangular sale wrappers.
Per slot, one internal table of savings; summed accuracy through Ceiling.
Proved in Payback. -/
def NilSale :=
  ∀ s, z.high.Live s → z.high.Dyad s →
    ∃ save : hPrimes ⟶ᵢ ★(ℝ),
      (∀ p, z.high.Has p → z.coupon s p (save p)) ∧
        s.t*s.nu*(z.k.rd/2) ≤ₐ[Ceiling.v] hsumOn z.primes (fun p => save p)

end Playhouse

end OAI.NumberTheory.EllipticRank.Casting
