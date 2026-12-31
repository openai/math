module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Foil

/-!
# Amplification removal for isomorphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped Pointwise

/-- Amplification removal interface. -/
class Amplification [Zoom] : Prop where
  replay_iso {S : Space} (hs : Sat S) {k r s B C}
    (hb : Foil k r B) (hc : Foil k s C)
    {I J : Ivl S} (hi : I.Bare) (hj : J.Bare) (hbi : Apart r I) (hcj : Apart s J)
    {a : Cut (zoom S k)}
    (ha : a.Iso (I.amp (zIvl k B)) (J.amp (zIvl k C)))
    {t : Set Wire} (ht : Local t) (hrt : r ⊆ t) (hst : s ⊆ t)
    (hti : Supports t I) (htj : Supports t J) (hta : Supports t a)
    {T : Set (Cut S × Cut S)} (hT : T.Countable) :
    ∃ b : Cut S, b.Iso I J ∧ Supports t b ∧
      ∀ x y, (x,y) ∈ T → I.Has x → J.Has y → Apart r x → Apart s y →
        (b.image x = y ↔ a.image (I.ampSub (zIvl k B) x) = J.ampSub (zIvl k C) y)

namespace Sat
export Amplification (replay_iso)
end Sat

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
