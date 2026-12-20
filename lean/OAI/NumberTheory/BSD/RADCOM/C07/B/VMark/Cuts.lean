module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Joint
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Legal
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Packet
public import OAI.NumberTheory.BSD.RADCOM.HMat.Diag

/-!
# Packet event kernels in a marker pencil

Our cuts are width-indexed kernel cuts on `v.slot` (generic).
They are defined by closure, i.e. testing section images at
positive diagonal widths. The pencil theory of cuts lets us extend
flatness to widths dominating a legal diagonal width.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

/-- Assemble data defined on pairs of positive diagonal widths.
To be used on positive diagonal widths; see `VMark.ker`. -/
def splitDP {α : Sort*} (y z : Finset ℕ)
    (x : HMat ℕ → HMat ℕ → α) (D : HMat ℕ) : α :=
  x (.diagOn y D.diagonal) (.diagOn z D.diagonal)

namespace VMark

open Cones

variable {T : Tower} [T.CoreBridge] {h : Color} {W : Coh} [W.Coords]
  {Ps : GoodSet} [W.RRegular Ps]
  (v : VMark T h W Ps) (z : Finset ℕ) (B : Box) (w : ℝ)

abbrev loom (A C : HMat ℕ) :=
  v.q.loom T.E h A C


/-- Close a cut on the generic slot from positive diagonal widths,
given as pairs of widths (vertical axes and horizontal axes). -/
def ker (x : HMat ℕ → HMat ℕ → W.G.Cut) : HMat ℕ → W.G.Cut :=
  (v.slot z B w).gen.closeCut (Pen.dpDom (v.y ∪ z)) (splitDP v.y z x)

def rectKer (r : Rect (h.curve T.E).dyadic) : HMat ℕ → W.G.Cut :=
  v.ker z B w fun A C => ((v.loom A C).net B w).anyRect r

variable (m : Pairing (h.curve T.E).dyadic) (e : Event)

def eventKer : HMat ℕ → W.G.Cut :=
  v.ker z B w fun A C => ((v.loom A C).net B w).event B m e

/-- Slot pencil on the event tail. -/
abbrev eventSlot : Pen T W.C :=
  (v.slot z B w).over (e.tail (v.y ∪ z) B m)

/-- Event quotient, on the event tail. -/
abbrev eventQ : Pen T W.G :=
  (v.eventSlot z B w m e).gen.quot (v.eventKer z B w m e)

/-- Event intersected with a further piece (e.g. mask, profile),
i.e. quotient by the sum of the kernels. -/
abbrev eventQOn (x : HMat ℕ → W.G.Cut) : Pen T W.G :=
  (v.eventSlot z B w m e).gen.quot (v.eventKer z B w m e ⊔ x)

end VMark

end OAI.NumberTheory.BSD.RADCOM
