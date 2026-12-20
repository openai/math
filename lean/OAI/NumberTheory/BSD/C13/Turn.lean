module

public import OAI.NumberTheory.BSD.C13.Page
public import OAI.NumberTheory.BSD.C15.Mixed.Packet

/-!
# Turn

The centered horizontal bundle at uniform width.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Mixed.Bank
open C13

variable {X : Case} {S : ArithSys} (F : Bank X S) (dir : Fin X.a)
  {d : ℕ} (z : Fin d ↪ ℕ) (t : Fin d → ℚ) (c : ℚ)

/-- Bundle with horizontal centers `t`, width `c`, in direction `dir` and slots `z`. -/
abbrev turn : S.A.Bundle := F.obj (page X dir z t c)

/-- Horizontal packets on a turn. -/
abbrev tab (i : Fin d) (g : Dyad) (r : ℝ) : (F.turn dir z t c).DCut :=
  F.J (page X dir z t c) (slot X dir (z i)).z.row g r

end OAI.NumberTheory.BSD.Mixed.Bank
