module
public import OAI.NumberTheory.BSD.C05.Energy.Paint

/-! # Two-block paint for bordered systems -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints.Paint

/-- Two blocks with both parameters 1. -/
abbrev pair (κ : Bool → Type) [∀ b, Fintype (κ b)] : Paint where
  I := Bool
  axis := κ
  k := fun _ => 1
  k_pos _ := zero_lt_one
  k_le _ := le_rfl

end OAI.NumberTheory.BSD.Paints.Paint
