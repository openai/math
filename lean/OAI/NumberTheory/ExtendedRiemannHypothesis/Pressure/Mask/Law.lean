module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Law

/-!
# Statement interface: mask theorem

This file records the mask theorem (`r:masks`). The bundled laws cover
both genuinely masked reads and singleton affine tap additions. The
lower bound does *not* require the hypothesis on an existing read.

As in the paper the bounds also hold in the presence of a background
weight. Signals themselves are always marker-independent here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- The mask theorem interface, bundling also its imports from Bose theory. -/
class Mask.Law : Prop extends toBoseLaw : Bose.Law where
  /-- Lower cost of a mask: at least its dummy pressure. -/
  lower {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
    (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (w : BoseWeight K L X) (M : Mask) (z : Signal R L X) :
    T.press P t w + (M.dummy t : EReal) ≤
      (T.mask M z).press P t (BoseWeight.rename Sum.inl w)
  /-- Upper cost of a mask: pay its dummy plus its excess over a read. -/
  upper {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
    (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (w : BoseWeight K L X) (M : Mask) {z : Signal R L X} {g : PL}
    (hr : T.Read z g) (hg : M.profile 0 < g 0) :
    (T.mask M z).press P t (BoseWeight.rename Sum.inl w) ≤
      T.press P t w + (M.dummy t : EReal) +
        (↑(∫ x, (M.profile x - g x)⁺ ∂bose t) : EReal)
  /-- Upper cost of a single tap: pay its excess over a read. -/
  tap {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
    (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (w : BoseWeight K L X) (a : Pair) {z : Signal R L X} {g : PL}
    (hr : T.Read z g) (ha : a.b < g 0) :
    (T.addTap a z).press P t w ≤
      T.press P t w + (↑(∫ x, (a x - g x)⁺ ∂bose t) : EReal)

end OAI.NumberTheory.ExtendedRiemannHypothesis
