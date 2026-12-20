module

public import OAI.NumberTheory.BSD.C07.Pair.One.Rich
public import OAI.NumberTheory.BSD.C04.Packet.Sys
public import OAI.NumberTheory.BSD.C14.Box.PointDefs
public import OAI.NumberTheory.BSD.Central.Point.Good

/-!
# Entry to single-pair geometry

At any good point of an arithmetic system carrying packets, pair a
vertical column of a slot with a width-positive ordinary unary horizontal
axis packet, translated; with arbitrary spectator bundle.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C07

open RankCircuits.EC ShaFiniteness Stage Obj
open scoped HeckeWeil.AR.DualLen

class PairEntry [RFClosed] : Prop where
  rich {S : ArithSys} {E : Geo} {κ : Type} [Finite κ]
    {X : PacketSys S E κ} {m : PktMode} {r K : ℝ}
    {a : Herm κ ℚ} {u : Col κ} {C : ℚ}
    (hx : X.Valid m r K) (ha : m.PD a) (hu : m.Column u)
    {P : S.A.Point} (hP : P.Good (S.goodEnv E).place)
    (hC : 0 < C) (τ : Dyad)
    {Z D : S.A.Bundle} (e : Z ≅ᵦ Horiz.Z S.coord C ⊗ᵦ D)
    {B : Box} {w : ℝ}
    (p : Coupling (P.obj (X.slot a B w ⊗ᵦ Z)).DCut Dyad)
    (vp : ∀ g d, p.v.pkt g d = P.dspec (X.slot a B w ⊗ᵦ Z)
      (X.Y a B w u g d ⊗ᵈ (⊤ : Z.DCut)))
    (vw : p.v.width = (a.span (u.vec ℚ) : ℝ))
    (hp : ∀ g d, p.h.pkt g d = P.dspec (X.slot a B w ⊗ᵦ Z)
      ((⊤ : (X.slot a B w).DCut) ⊗ᵈ e.fiber.hom.dmap
        (Horiz.pkt S.coord E C (↑(g + τ)) d ⊗ᵈ (⊤ : D.DCut))))
    (hw : p.h.width = C) :
    PairRich B (fun b => P.dspec (X.slot a B w ⊗ᵦ Z)
      ((X.R a).slotCut B w b ⊗ᵈ (⊤ : Z.DCut))) p

end OAI.NumberTheory.BSD.C07
