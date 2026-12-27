module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.CM
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Acquire.Acquire

/-!
# Palettes exist in the CM case
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

theorem cm_palette (E : EC ℚ) (h : CM E) :
    ∃ c : Palette, E.Isogenous (@refE c).toGS := by
  exact Acquire.fromCM E h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
