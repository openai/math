module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Phase
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Cuts
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core

/-!
# Masks as marker endomorphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseV

open Sheet

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
  {Ps : GoodSet} [W.RRegular Ps] {G : QGroup}
  (v : PhaseV T W Ps G) (z : Finset ℕ) (B : Box) (w : ℝ)

/-- Generic mask projector with horizontal markers (extended to joint widths). -/
def mask (m : Set (Z G)) : HMat ℕ → W.G.Arr :=
  let F := (v.slot z B w).gen
  let a := splitDP v.y z fun A C =>
    v.proj A B w m * (W.η.ob (W.horiz T.E C)).id
  F.extend F a (Pen.dpDom (v.y ∪ z))

def maskKer (m : Set (Z G)) (D : HMat ℕ) : W.G.Cut :=
  (v.mask z B w m D).ker

end OAI.NumberTheory.BSD.RADCOM.PhaseV
