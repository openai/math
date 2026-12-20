module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Fee
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Full
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PacketRF
open Sheet

variable {W : Coh} [W.Coords] {Ps : GoodSet} [W.RRegular Ps]
  {E : Curve} (q : PacketRF W Ps E)

/-- Use the vertical grid with spans given by diagonal entries. -/
abbrev dyad (A : HMat ℕ) (B : Box) (w : ℝ) (I : Finset ℕ) (n : ℕ) :=
  PacketGrid.ker ⊥ (q.gS A B w).full A.diagonal (fun i => q.axes A i B w) I n

structure Retrofit (y : Finset ℕ) (K : ℝ) (F : HMat ℕ → W.C.RF) : Prop where
  rf {A : HMat ℕ} : A.DP y → (F A).IsRF Ps
  eta {A : HMat ℕ} : A.DP y → ∀ B w, W.η.ob ((F A).S B w) = q.gS A B w
  res {A : HMat ℕ} : A.DP y → ∀ B B' w,
    W.η.arr ((F A).res B B' w) = W.η.arr ((q.rf A).res B B' w)
  dyad {A : HMat ℕ} {I n} : A.DP y → I ⊆ y → 0 < n →
    ∀ (B : Box) S,
      W.Fee ((F A).S B B.mass) (q.dyad A B B.mass I n S)
        (W.r ((F A).S B B.mass) * PacketGrid.bound B K A.diagonal I n)
  shorten {A : HMat ℕ} {i} {r : ℝ} : A.DP y → i ∈ y → RatReal r → 0 ≤ r →
    let p : Wall ℤ := ⟨QMat.unitRow i, 0, r⟩
    ∀ B w, W.Integral ((F A).S B w) ((F (A+p.wt)).S B w)
      ((W.gv Ps (.slot B w)).arr (q.d p A))

end OAI.NumberTheory.BSD.RADCOM.PacketRF
