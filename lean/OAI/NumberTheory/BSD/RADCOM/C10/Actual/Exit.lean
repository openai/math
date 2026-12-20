module

public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.AtomLaw

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10.Kit
open Sheet
open scoped Classical

variable (s : Kit) {I : Type} [Fintype I]

def plateErase (P : Pins I) (c : P.J ↪ Shade) (j : P.J) : s.N.Ob :=
  s.plateOn P c (Finset.univ.filter (· ≠ j))

def trayErase (A : Atom I) (k : A.K) : s.N.Ob :=
  s.trayOn A (Finset.univ.filter (· ≠ k))

def restInd (t : I ↪ ℕ) (A : Atom I) (k : A.K) : s.N.Ob :=
  s.anc t * (s.plate A.spr A.tint * s.trayErase A k)

def restSpr (t : I ↪ ℕ) (A : Atom I) (j : A.spr.J) : s.N.Ob :=
  s.anc t * (s.plateErase A.spr A.tint j * s.tray A)

def exitInd (t : I ↪ ℕ) (A : Atom I) (k : A.K) (l r : ℝ) : s.N.Arr :=
  s.project (A.ind k) (A.ink k) l r * (s.restInd t A k).id

def exitSpr (t : I ↪ ℕ) (A : Atom I) (j : A.spr.J) (r : ℝ) : s.N.Arr :=
  s.exit (.spr (A.tint j)) (s.sprPlug A.spr j 1) (s.sprPlug A.spr j r) * (s.restSpr t A j).id

def between (v : Ind I) (k : ℕ) (l r l' r' : ℝ) : s.N.Arr :=
  s.exit (.ind k) (s.indPlug v l r) (s.indPlug v l' r')

def trayBetween (A : Atom I) (l r l' r' : A.K → ℝ) : s.N.Arr :=
  Finset.univ.ten fun k => s.between (A.ind k) (A.ink k) (l k) (r k) (l' k) (r' k)

def pinBetween (P : Pins I) (c : P.J ↪ Shade) (r r' : P.J → ℝ) : s.N.Arr :=
  Finset.univ.ten fun j =>
    s.exit (.spr (c j)) (s.sprPlug P j (r j)) (s.sprPlug P j (r' j))

def trayWindowsRetag (A : Atom I) (d' : A.K ↪ ℕ) (l r : A.K → ℝ) : s.N.Arr :=
  Finset.univ.ten fun k =>
    s.retag (.ind (A.ink k)) (.ind (d' k)) (s.indPlug (A.ind k) (l k) (r k))

def pinWindowsRetag (P : Pins I) (c c' : P.J ↪ Shade) (r : P.J → ℝ) : s.N.Arr :=
  Finset.univ.ten fun j => s.retag (.spr (c j)) (.spr (c' j)) (s.sprPlug P j (r j))

end OAI.NumberTheory.BSD.RADCOM.C10.Kit
