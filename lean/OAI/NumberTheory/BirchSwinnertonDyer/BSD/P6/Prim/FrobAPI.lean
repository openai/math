module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Recover.Recover

/-!
# Arithmetic recovery (API)
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Palette] {q : Primes}

/-- The two coefficients are recovered using the trace and mixed trace
of the special-fiber Frobenius. -/
theorem split_pi (hq : Sound q) (hg : (ratPlace q).arithFrob ∈ gSub) :
    ∃ π, SplitFrob q π := by
  exact Recover.split_pi hq hg

/-- Étaleness (at good primes) of the quadratic order. -/
theorem delta_unit (hq : Sound q) : IsUnit (gDelta : Gd q) := by
  exact Recover.delta_unit hq

/-- Inert residue field calculation. -/
theorem pow_inert (h : IsInert q) (x : Gd q) : x ^ q.val = star x := by
  exact Recover.pow_inert h x

open Classical in
theorem split_or_inert (hq : Sound q) : (∃ π, SplitFrob q π) ∨ IsInert q :=
  if h : (ratPlace q).arithFrob ∈ gSub then .inl (split_pi hq h) else .inr ⟨hq,h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
