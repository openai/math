module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Outside
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Arith

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Special.Canopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Light

/-!
## Sound places, residual interpolation
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
open Filter
variable {P : Pencil} {v : AbsPlace}

theorem IsFull.sound [P.IsArith] (h : P.IsFull) :
    ∀ᶠ v in outside, P.Sound v := by
  filter_upwards [outside.nonarch, Special.Boot.power h, lit h] with v na prod disks
  exact ⟨h,h.metricLaws na,prod,disks⟩

noncomputable def interpCost (P : Pencil) : ℕ :=
  2 * Grid.seedGenus P

theorem Sound.interp (h : P.Sound v) : P.Interpolates v P.interpCost := by
  obtain ⟨R⟩ := Special.Canopy.exists_of h
  exact R.interp

theorem Sound.bezout (h : P.Sound v) : P.Bezout v := by
  obtain ⟨R⟩ := Special.Canopy.exists_of h
  exact R.bezout

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
