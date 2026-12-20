module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Peel
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Geo
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Exit
public import OAI.NumberTheory.BSD.RADCOM.C10.Sweep.Defs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10.Kit
open C09 Sheet OAI.NumberTheory.HeckeWeil.AR

/-- Centered volume on individuals only. -/
def indVol (s : Kit) {K : Type} [Fintype K] (bg : Edges K Packet) (D : HMat K) : ℝ :=
  s.vol (J := Empty) bg (HMat.block 1 0 D)

/-- Unspread centered volume with no background. -/
def bareVol (s : Kit) : Sweep.Vol :=
  fun D => s.indVol 0 D

/-- Calibration on raw matrices, i.e., before elimination of anchors or pins. -/
class Calib (s : Kit) : Prop where
  /-- Volume computes rank. -/
  len_atom {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) :
    len (s.atom t A) = s.vol A.bg (A.raw s.a)
  /-- Kernel on single individual by shortening. -/
  len_ker_exitInd {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)
      (k : A.K) {l r : ℝ}
      (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ (A.ind k).h) :
    len (s.atom t A ⊓ (s.exitInd t A k l r).ker) =
      s.vol A.bg (A.raw s.a - ((r - l) / s.a) • HMat.diagId {Sum.inr k})
  len_ker_exitSpr_le {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)
      (q : A.spr.J) {r m c : ℝ} {b : QCol A.K} {C : HMat A.K}
      (hr : r ∈ Set.Ioc (0 : ℝ) 1)
      (hbg : A.bg = 0)
      (peel : Sweep.Peel (A.raw s.a) (Sum.inr q) m c b C) :
    len (s.atom t A ⊓ (s.exitSpr t A q r).ker) ≤
      m ^ s.a * Sweep.bill s.bareVol s.a r c b C

export Calib (len_atom len_ker_exitInd len_ker_exitSpr_le)

end OAI.NumberTheory.BSD.RADCOM.C10.Kit
