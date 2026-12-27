module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllTw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Calc.ModImpl

/-!
# Conductors and coefficient twists
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

open Common

open Nat (Primes)

theorem conductorE : E.conductor = 389 := by
  exact Calc.conductorE

theorem conductorF0 : F0.conductor = 389 * 8^2 := by
  exact Calc.result₀.2.2

theorem conductorF1 : F1.conductor = 389 * 4^2 := by
  exact Calc.result₁.2.2

theorem geom0 : E.GeomIsogenous F0.toGS := by
  exact Calc.result₀.1.1

theorem geom1 : E.GeomIsogenous F1.toGS := by
  exact Calc.result₁.1.1

local notation "ι" => algebraMap ℚ (AlgebraicClosure ℚ)

open scoped CategoryTheory in
theorem iso0 : Nonempty ((E.bc ι).toGS ≅ (F0.bc ι).toGS) := by
  exact Calc.result₀.1.2

open scoped CategoryTheory in
theorem iso1 : Nonempty ((E.bc ι).toGS ≅ (F1.bc ι).toGS) := by
  exact Calc.result₁.1.2

theorem twist0 : E.Twist F0 ZMod.χ₈' := by
  exact Calc.result₀.2.1

theorem twist1 : E.Twist F1 ZMod.χ₄ := by
  exact Calc.result₁.2.1

theorem ap (q : Primes) (hq : q.val ≠ 389) :
    E.ap q = q.val + 1 - (Nat.card (model 1 (ZMod q.val)).toAffine.Point : ℤ) := by
  exact Calc.ap q hq

abbrev fiberF1 (p : Primes) := Nat.card ((F1.locAV (ratPlace p)).special.pts (LocalRes ℚ_[p]))

theorem counts :
    fiberF1 ⟨11,by decide⟩ = 8 ∧ fiberF1 ⟨23,by decide⟩ = 20 ∧ fiberF1 ⟨67,by decide⟩ = 63 := by
  exact Calc.counts

theorem size23 : Nat.card (model (-4) (ZMod (⟨23,by decide⟩ : Primes).val)).toAffine.Point = 20 := by
  exact Calc.size23

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
