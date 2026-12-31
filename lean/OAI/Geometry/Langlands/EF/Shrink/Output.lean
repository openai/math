module

public import OAI.Geometry.Langlands.EF.Page
public import Mathlib.Algebra.Field.Rat

/-!
# EF Shrink: output data

Interface of the page planner.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

open Page

/-- Literal planner output: dictionary plus coefficient tensor. -/
structure Output (s : Scale) where
  dict : Dict s
  coeff : s.Cost × s.Cost × Desc s → ℤ

namespace Output

variable {s : Scale}

structure Good (o : Output s) (p budget k : ℕ) : Prop where
  tv : TV (s.tiny 12) o.coeff
  support (j₀ j : s.Cost) (g : Desc s) :
    o.coeff (j₀, j, g) ≠ 0 → Desc.Valid g p budget ∧ (s.exp j).natAbs ≤ k

def eval (o : Output s) {p : ℕ} (j₀ : s.Cost) (z : Fin p → Packet s) : ℚ :=
  ∑ᶠ j : s.Cost, ∑ᶠ g : Desc s,
    (2 : ℚ) ^ s.exp j * (o.coeff (j₀, j, g) : ℚ) * (Page.Desc.contract g o.dict z : ℚ)

end Output

end OAI.Geometry.Langlands.EF.Shrink
