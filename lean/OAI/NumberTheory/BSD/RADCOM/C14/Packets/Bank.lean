module
public import OAI.NumberTheory.BSD.RADCOM.C13.Translation
public import OAI.NumberTheory.BSD.RADCOM.C14.Packets.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Duo.Link

/-!
# Vertical packets from translation

Bank packets, viewed on the back of the sheet as `C14.Packets`. The
laws here need only the vertical part of the translation output.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

namespace Translation.Bank
open C14

variable {W : Coh} {E : Curve}

def packets (b : Bank W E) (Ps : GoodSet) (p q : Nat.Primes) (d : ℕ) :
    Packets W d E where
  D := ⟨b.R, Ps, p, q⟩
  pkt B w i g x := (W.η.ob (b.R.S B w)).perp (b.σ (y i) B w g x)

theorem Vertical.represents [W.Zonal] {b : Bank W E} {Ps : GoodSet} {d : ℕ} {a : ℚ}
    (hb : b.Vertical Ps d a) (p q : Nat.Primes) (B w) :
    Duo.Represents W (b.R.S B w) (fun g x => (b.packets Ps p q d).rect g x B w)
      (fun i => b.σ (y i) B w) :=
  ⟨fun i g x => (((hb.packets.packet (y_mem i)).fan B w).mem g x).2, fun _ _ => rfl⟩

end Translation.Bank

namespace C14
open Translation

class PacketAPI : Prop where
  good {W : Coh} [W.Zonal] {E : Curve} {b : Bank W E}
    {Ps : GoodSet} {d : ℕ} {a : ℚ} {p q : Nat.Primes} :
    b.Vertical Ps d a → 0 < a → p ∈ Ps → q ∈ Ps → p ≠ q →
    (b.packets Ps p q d).Good a

end C14
end OAI.NumberTheory.BSD.RADCOM
