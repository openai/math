module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Atom
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Ten
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10
open C09 Sheet
open scoped Quaternion

/-- Width-cost functions incident to each anchor.

`sprFee` is per leaf of the spread query vertex, accumulated over
all leaves of a given anchor. `indFee` takes the varying signal as-is. -/
structure Fees where
  sprFee : ℍ → NW → ℝ
  indFee : Signal → NW → ℝ
  sprFee_zero : sprFee 0 = 0
  indFee_zero : indFee 0 = 0
  sprFee_nonneg (q) : 0 ≤ sprFee q
  indFee_nonneg (q) : 0 ≤ indFee q

namespace Fees

variable (s : Fees) {I : Type} [Fintype I]

def sprWidth (P : Pins I) (j : P.J) : NW → ℝ :=
  1 + ∑ i, s.sprFee (P.mat i j)

def indWidth (v : Ind I) : NW → ℝ :=
  (fun _ => v.b) + ∑ i, s.indFee (v.ask i)

/-- Spread plug at parameter `r` (`0 < r ≤ 1`). Full exit at 1. -/
def sprPlug (P : Pins I) (j : P.J) (r : ℝ) : Plug :=
  .spr (s.sprWidth P j) r

/-- Individual plug at portion `[l, r)`. Full exit at `[0, v.h)`. -/
def indPlug (v : Ind I) (l r : ℝ) : Plug :=
  .ind (s.indWidth v) l r

end Fees

/-- Core data shared by finite and limiting kits. -/
structure Kit extends Fees where
  a : ℕ
  pos : 0 < a
  N : Sheet
  [ab : N.Ab]
  [tensor : N.Tensor]
  [rectangle : N.Rectangle]
  [biexact : N.Biexact]
  [length : N.Length]
  [ranked : N.Ranked]
  [tag : N.Tag]
  rk_mul (X Y : N.Ob) : (X * Y).rk = X.rk * Y.rk
  rk_one : (1 : N.Ob).rk = 1
  /-- Color for tagging extra external factors. -/
  extra : ℕ ↪ ℝ
  plug : Hue → Plug → N.Ob
  /-- Color-change iso `plug c p ⟶ plug d p`. -/
  retag (c d : Hue) (p : Plug) : N.Arr
  /-- Further exit `plug c p ⟶ plug c p'` when applicable. -/
  exit (c : Hue) (p p' : Plug) : N.Arr
  /-- The atom cut, on `board t A`. -/
  atom {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) : N.Cut
  /-- Edge cut on two passive individual vertex slots, with widths given,
  full exit lengths equal to those widths. -/
  passive (tag tag' : ℕ) (b b' : ℝ) (p : Packet) : N.Cut
  /-- Spread-volume (used in limiting kit). -/
  vol {J K : Type} [Fintype J] [Fintype K] (bg : Edges K Packet) (D : HMat (J ⊕ K)) : ℝ

namespace Kit

attribute [instance] ab tensor rectangle length tag
attribute [instance] biexact ranked

variable (s : Kit) {I : Type} [Fintype I]

/-- Object for the individual vertex exit with a given portion. -/
def window (v : Ind I) (k : ℕ) (l r : ℝ) : s.N.Ob :=
  s.plug (.ind k) (s.indPlug v l r)

/-- Individual vertex full exit object. -/
def full (v : Ind I) (k : ℕ) : s.N.Ob :=
  s.window v k 0 v.h

/-- Further exit of an individual vertex (from full exit to portion). -/
def project (v : Ind I) (k : ℕ) (l r : ℝ) : s.N.Arr :=
  s.exit (.ind k) (s.indPlug v 0 v.h) (s.indPlug v l r)

/-- Exit object of a pin list with parameters. -/
def pinWindows (P : Pins I) (t : P.J ↪ Shade) (r : P.J → ℝ) : s.N.Ob :=
  Finset.univ.ten fun j => s.plug (.spr (t j)) (s.sprPlug P j (r j))

/-- Pin plate, i.e. full exit object of a pin list. -/
def plate (P : Pins I) (t : P.J ↪ Shade) : s.N.Ob :=
  s.pinWindows P t (fun _ => 1)

/-- Exit on a plate. -/
def pinProject (P : Pins I) (t : P.J ↪ Shade) (r : P.J → ℝ) : s.N.Arr :=
  Finset.univ.ten fun j =>
    s.exit (.spr (t j)) (s.sprPlug P j 1) (s.sprPlug P j (r j))

/-- Product of individual vertex full exit objects. -/
def tray (A : Atom I) : s.N.Ob :=
  Finset.univ.ten fun k => s.full (A.ind k) (A.ink k)

/-- Exit object of an atom (full exits). -/
def panel (A : Atom I) : s.N.Ob :=
  s.plate A.spr A.tint * s.tray A

/-- Anchor tensor product. -/
def anc (t : I ↪ ℕ) : s.N.Ob :=
  Finset.univ.ten fun i => s.plug (.anc (t i)) .anc

/-- Board, or ambient for atom semantics. -/
def board (t : I ↪ ℕ) (A : Atom I) : s.N.Ob :=
  s.anc t * s.panel A

end Kit

end OAI.NumberTheory.BSD.RADCOM.C10
