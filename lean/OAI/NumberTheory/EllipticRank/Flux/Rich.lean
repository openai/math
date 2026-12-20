module

public import OAI.NumberTheory.EllipticRank.Inv.Contract

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems

variable {P : Palette}

/-- Richness per demand: accepted coupon value and a primitive key achieving at least
that value (paying primitive cost, unboosted) up to small error. -/
def RichAt (E : P.Extra) (d : Coupon P.C P.roll) : Prop :=
  ∃ S : ℝ, ∃ k : P.C.Key, ∃ i : (P.C.shape k).Iso d.src,
    P.accept {d with S} ∧
    ∀ m : P.Menu, ∀ p ∈ E m,
      S ≤ P.s.L * p.rkey (.seed k) - 2 * P.s.L *
        d.ask P.C.offer p ((Bundle.single P.C.tokens (.seed k)).turn i)
        - P.cost (.key k) + P.s.dust

/-- Cash richness on all small normalized demands with eligible noise. -/
def Rich (E : P.Extra) (eligible : P.C.Key → Prop) : Prop :=
  ∀ (src : Shape.Code P.g) (dst : P.roll.Ω → Shape.Code P.g) (n : ℕ) (ks : Fin n → P.C.Key),
    let l := SlotList.ofFamily ks
    let fog := l.bundle P.C
    src.shape.vol ≤ P.s.G → fog.vol ≤ P.s.G → (∀ t, (dst t).shape.vol ≤ P.s.G) →
    n ≤ P.s.G → (∀ i, eligible (ks i)) →
    ∀ test, RichAt E ⟨src.shape, fog, l.wrap P.C, fun t => (dst t).shape, test, 0⟩

end OAI.NumberTheory.EllipticRank.Inv.Palette
