module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Valid

/-!
# Producing vertical markers by pencil completion
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.PacketRF

class VMarkSeed : Prop where
  strong {T : Tower} [T.Laws] {h : Color} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
    {q : PacketRF W P (h.curve T.E)} {s : Finset ℕ} {m : MarkMap T (W.R P)} {c K : ℝ} :
    q.Full s c K → q.Marked s m → (q.vmark s m).Strong s c K

alias Full.vmark_strong := VMarkSeed.strong

end OAI.NumberTheory.BSD.RADCOM.PacketRF
