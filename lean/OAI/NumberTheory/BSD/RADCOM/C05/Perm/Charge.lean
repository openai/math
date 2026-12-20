module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic

/-!
# Permutation sign charges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PermCharge

/-- ±1 according to bit. -/
def signVal (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

/-- Independent left and right bits. -/
abbrev Signs (I : Type*) := (I → ZMod 2) × (I → ZMod 2)

variable {I : Type*} [Fintype I] (π : Equiv.Perm I)

/-- Bit tested in the displacement estimate. -/
def parity (z : Signs I) : ZMod 2 :=
  ∑ i, z.1 i * z.2 (π i)

/-- Slope of the permutation summand. -/
def slope (x y : I → ℝ) : ℝ :=
  (∑ i, x i * y (π i)) / Real.sqrt (Fintype.card I)

/-- Test at one sign pair. -/
def single (z : Signs I) : ℝ :=
  slope π (fun i => signVal (z.1 i)) (fun i => signVal (z.2 i))

/-- Pooled test at n sign pairs. -/
def pooled {n : ℕ} (z : Fin n → Signs I) : ℝ :=
  ∑ t, single π (z t)

end OAI.NumberTheory.BSD.RADCOM.PermCharge
