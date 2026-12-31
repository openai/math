module

public import OAI.NumberTheory.Langlands.PacketSat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSumAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomRep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cylinder

/-!
# Passive amplifiers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter

def FramedI {S : PP Mat} (B : ZIdx → Ivl S) : Prop :=
  Framed (fun i => (B i).hi)

variable {S : Space}

/-- Passive factor data on supports `r` for magnification scale `k`. -/
structure Foil (k : ℕ) (r : Set Wire) (B : ZIdx → Ivl S) : Prop where
  loc : Local r
  framed : FramedI B
  supports (i : ZIdx) : Supports r (B i)
  ev_frame : ∀ᶠ i in thinU.f, (B i).Bare ∧
    ∃ F : FrameSum S (Fin (zCount i ^ k)),
      F.Good Cut.unit.ivl (fun _ => B i) ∧ Supports r F

variable [Zoom] {k : ℕ}

namespace Ivl

/-- Amplified interval. -/
abbrev amp (I : Ivl S) (b : Ivl (zoom S k)) : Ivl (zoom S k) :=
  I.map (zStd k) ⊗ᵥ b

/-- Amplified subobject. -/
abbrev ampSub (I : Ivl S) (b : Ivl (zoom S k)) (x : Cut S) : Cut (zoom S k) :=
  (I.map (zStd k)).cyl b (x.map (zStd k))

/-- Amplified arrow. -/
abbrev ampRel (I J : Ivl S) (b : Ivl (zoom S k)) (a : Cut S) : Cut (zoom S k) :=
  (I.map (zStd k)).wk (J.map (zStd k)) (a.map (zStd k)) b

end Ivl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
