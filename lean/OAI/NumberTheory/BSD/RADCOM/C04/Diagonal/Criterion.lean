module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Series
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Full

/-!
# Diagonal criterion

We package vertical hypotheses at a single real width. The packet
cuts must be given at all point labels; the conclusion uses dyadic
labels.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal

open Sheet

variable {W : Coh} [W.Coords] {E : Curve}

/-- Packet data on boxes and slots. -/
abbrev ExtendedPacket (W : Coh) (E : Curve) :=
  Box → ℝ → E.Point KB → ℝ → W.G.Cut

/-- Kite data at a box. -/
def kites (F : W.C.RF) (σ : ExtendedPacket W E) (w : ℝ) (B : Box) :
    Kite W E where
  amb := F.S B w
  age h := (W.η.arr (F.res B (B.band.box h) w)).ker
  pkt := σ B w

class Criterion : Prop where
  diagonal {W : Coh} [W.Coords] {E : Curve} {F : W.C.RF} {σ : ExtendedPacket W E}
      {w a Ps} :
    Series (kites F σ w) Ps a → ∀ {B}, (kites F σ w B).Uniform B →
    ∀ {c}, 0 < c → F.PacketDB a (fun T u g => σ T u g.val) B w c

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
