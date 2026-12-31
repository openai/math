module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Winch

/-! Winch dispatch from full dial. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications.Sweep _root_.CategoryTheory

structure Dispatch (X Y : Davit) (t : ℚ) where
  readX : X.Reading
  readY : Y.Reading
  S : X.dial.C.Obj ⥤ Y.dial.C.Obj
  L : X.Coef ⥤ Y.Act
  β : ((readX t ⋙ L) ⋙ Y.enter) ⟶ (X.enter ⋙ S)

namespace Dispatch

variable {X Y : Davit} {t : ℚ}

structure Ride (p : Dispatch X Y t) where
  S : X.Act ⥤ Y.Act
  β : (p.readX t ⋙ p.L) ⟶ S
  exact : TriCat.Exact S
  passes : X.loom.Passes Y.loom S
  iso : S ⋙ Y.enter ≅ X.enter ⋙ p.S
  travels (v) : Y.enter.map (β.app v) ≫ iso.hom.app v = p.β.app v

variable {p : Dispatch X Y t}

abbrev Ride.winch (r : p.Ride) : Winch X Y t :=
  ⟨p.readX, p.readY, r.S, p.L, r.β⟩
