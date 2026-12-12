module

public import OAI.AlgebraicGeometry.ZilberPink.Period.System

/-!
# Adding a Tate coordinate

Using the Tate panels of *Arithmetic estimates* (`PanelOps`).
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period.AffineSystem

open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems Matrix

variable {i : FI} (A : AffineSystem i)

def plusTate : AffineSystem i where
  H := A.H
  coord := A.coord
  n := .of (A.n ⊕ Unit)
  V := A.V.sum (.tate _ _ 1)
  weight := Sum.elim A.weight (fun _ => -2)
  grade := Sum.elim A.grade (fun _ => -1)
  ω j := fromBlocks (A.ω j) 0 0 0
  patch := A.patch
  U := A.U
  lift := A.lift
  bud := max A.bud 3

end OAI.AlgebraicGeometry.ZilberPink.Period.AffineSystem
