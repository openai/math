module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.SimpleFunc

/-!
# Phase coefficient period
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open _root_.MeasureTheory MeasureTheory Common.Hodge

/-- The period used at a sensor: simple phase functions with integral respectively
localized coefficients, modulo p^n. -/
abbrev phasePeriod (p : Nat.Primes) (n : ℕ) : Patch.Period where
  A := SimpleFunc (Phase p) (WInt p n)
  L := SimpleFunc (Phase p) (WLoc p n)
  z := SimpleFunc.const _ (WInt.z p n)

variable {p : Nat.Primes} {n : ℕ}

theorem phasePeriod_injective :
    Function.Injective (phasePeriod p n).incl := WLoc.simple_algebraMap_injective

theorem phasePeriod_integral (f : SimpleFunc (Phase p) (WLoc p n)) :
    f ∈ (phasePeriod p n).incl.range ↔ ∀ x, f x ∈ WLoc.ι.range :=
  SimpleFunc.mem_range_map _ f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
