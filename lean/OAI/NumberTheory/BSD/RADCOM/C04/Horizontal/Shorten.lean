module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Jet
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Grid
public import OAI.NumberTheory.BSD.RADCOM.RatReal

/-!
# Unary shortening and signed translations

Small API needed for diagonal pair geometry. Follows from horizontal
wall systems.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

/-- Packet shortening: embed smaller system into larger system as
one packet, with packet preimages given by the depth shift. -/
structure Sheet.Shortens {C : Sheet} {Λ : Type*} (X Y : C.Ob)
    (P Q : Λ → ℝ → C.Cut) (g : Λ) (r : ℝ) (f : C.Arr) : Prop where
  on : f :ₒ X ⟶ Y
  mono : f.Mono
  im : f.im = Q g r
  same (b) : f.comap (Q g b) = P g (b-r)
  other {g'} : g' ≠ g → ∀ b, f.comap (Q g' b) = P g' b

namespace Coh

class JetShortenAPI : Prop where
  jet_shorten (W : Coh) [W.Coords] (E : Curve) (t : ℝ) {w r : ℝ} (g : E.dyadic) :
    RatReal w → RatReal r → 0 ≤ r → r < w →
    ∃ f, Shortens (W.η.ob (W.unary t (w-r))) (W.η.ob (W.unary t w))
      (fun j : E.dyadic => W.jet E t (w-r) j) (fun j : E.dyadic => W.jet E t w j) g r f
  spec_jet_shorten (W : Coh) [W.Coords] (E : Curve) (t : ℝ) {w r : ℝ} (g : E.dyadic) {p h} :
    RatReal w → RatReal r → 0 ≤ r → r < w → E.Good p → 0 ≤ h →
    ∃ f, Shortens ((W.place p).red h (W.unary t (w-r))) ((W.place p).red h (W.unary t w))
      (fun (j : E.dyadic) b => (W.place p).spec h (W.unary t (w-r)) (W.jet E t (w-r) j b))
      (fun (j : E.dyadic) b => (W.place p).spec h (W.unary t w) (W.jet E t w j b)) g r f
  jet_signed (W : Coh) [W.Coords] (E : Curve) (t t' : ℝ) {w : ℝ} (g : E.dyadic) {z : ℤ} :
    RatReal w → 0 < w → (z = 1 ∨ z = -1) →
    ∃ f : W.C.Arr, (f :ₒ W.unary t w ⟶ W.unary t' w) ∧ f.Iso ∧
      ∀ (j : E.dyadic) b, (W.η.arr f).map (W.jet E t w j b) =
        W.jet E t' w (g + z • j : E.dyadic) b

export JetShortenAPI (jet_shorten spec_jet_shorten jet_signed)
end Coh
end OAI.NumberTheory.BSD.RADCOM
