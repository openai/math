module

public import Mathlib.Data.Finset.Insert

/-!
# Cellular controller type

Nearest-neighbor update on a finite alphabet (represented by naturals).
0 is the quiescent symbol. A subset of the alphabet `boots`, excluding 0,
gives the allowed non-quiescent symbols at the first tick.
At handover transmit one such symbol or 0, via observation `tx`.
Other observations (`print`, `guard`) emit dither bits. See Vb, Vj–Vk.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code

set_option autoImplicit false
@[expose] public section
noncomputable section

/-- Signed neighbor offset: left, center, right. -/
def nbr (a : Fin 3) : ℤ := a.val - (1 : ℤ)

structure Aut where
  syms : Finset ℕ
  boots : Finset ℕ
  step : (Fin 3 → ℕ) → ℕ
  print : ℕ → Bool
  guard : ℕ → Bool
  tx : ℕ → ℕ
  zero_mem : 0 ∈ syms
  boots_sub : boots ⊆ syms
  boot_ne {s} : s ∈ boots → s ≠ 0
  step_zero : step (fun _ => 0) = 0
  step_mem {v} : (∀ a, v a ∈ syms) → step v ∈ syms
  tx_mem {s} : s ∈ syms → tx s = 0 ∨ tx s ∈ boots
  obs_zero {s} : s = 0 ∨ s ∈ boots → print s = false ∧ guard s = false ∧ tx s = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code
