module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Loop.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.RF

/-!
# Bridge service

Naturality and packet compatibility of the two-crossing bridge.
The packet condition is that masks respect packet kernels.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet

class BridgeTheory : Prop where
  natural {W : Coh} [W.Here] {P : GoodSet} {G : QGroup} {F H : PhaseRF W P G}
      {f} (hf : F.Valid) (hh : H.Valid) (h : F.IsHom H f)
      {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d) (B w)
      {n} (hn : MeasurableSet n) :
    H.bridge p d B w n ⊚ (W.place p).redArr d (f (.slot (B.early p d) w)) =
      (W.place p).redArr d (f (.slot B w)) ⊚ F.bridge p d B w n
  res {W : Coh} [W.Here] {P : GoodSet} {G : QGroup} {F : PhaseRF W P G}
      (hf : F.Valid) {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d)
      {A B : Box} (h : A ≤ B) (w) {n} (hn : MeasurableSet n) :
    F.bridge p d A w n ⊚
      (W.place p).redArr d (F.fam.res (B.early p d) (A.early p d) w) =
      (W.place p).redArr d (F.fam.res B A w) ⊚ F.bridge p d B w n
  packet {W : Coh} [W.Zonal] {P : GoodSet} {G : QGroup} {F : PhaseRF W P G}
      (hf : F.Valid) {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d)
      {E : Curve} (he : E.Good p)
      {a} {σ : W.RFPacket E} (hs : F.fam.IsRFPacket P a σ)
      (B w) {n} (hn : MeasurableSet n)
      (g b)
      (hm : ∀ B g, (F.proj B w n).map (σ B w g b) ≤ σ B w g b) :
    (F.bridge p d B w n).map (F.fam.specPacket p d σ (B.early p d) w g b) ≤
      F.fam.specPacket p d σ B w g b

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
