module

public import OAI.NumberTheory.BSD.C13.Joint.Defs
public import OAI.NumberTheory.BSD.C13.Milestone
public import OAI.NumberTheory.BSD.Cat.Form.PoleDefs

@[expose] public section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual

namespace OAI.NumberTheory.BSD.C13
open C07

variable [RFClosed]

/-- Placed packets return from joint evaluations, at specified cost.
The isomorphism points from the slot to the centered fiber, so dmap
transports packets back. -/
def Coupon {X : Case} {d : ℕ} {S : ArithSys} {G : PhaseGroup}
    {D : Kit S X.E G (Fin d)}
    (J : Joint X D) (P : Placement S.A (goodPrimes X.E) d)
    (t : Fin d → ℚ) (a : ℚ) (ε : ℝ) : Prop :=
  ∀ (B : Box) (w : ℝ),
    let W := vWidth X (fun _ => a) t
    ∃ e : (P.R.slot B w).fiber ≅ₒ ((J.V B w).eval W).fiber,
      (P.R.slot B w).Paid ((J.V B w).eval W) e.hom
        ((P.R.slot B w).rank * (ε * B.band.upper)) ∧
      (∀ C, e.hom.dmap (toDual ((J.sub B w C).eval W)) = P.R.slotCut B w C) ∧
      (∀ i g r, e.hom.dmap (toDual ((J.packet B w i g r).eval W)) = P.pkt B w i g r)

class MoveAPI : Prop where
  place {X : Case} {d : ℕ} {S : ArithSys} {G : PhaseGroup}
    {D : Kit S X.E G (Fin d)}
    (J : Joint X D) (F : BSD.Mixed.Bank X S) (dir : Fin X.a)
    (t : Fin d → ℚ) {a : ℚ} {ε K : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hε : 0 < ε) (h : D.pkt.Valid .axial 1 K) :
    ∃ P : Placement S.A (goodPrimes X.E) d, P.Sound F dir t a K ∧ Coupon J P t a ε

end OAI.NumberTheory.BSD.C13
