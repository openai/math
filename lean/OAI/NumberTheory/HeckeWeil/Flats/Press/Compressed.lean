module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Start
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Run

/-! Interfacing iteration and terminal pass. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

variable (c : Scale)

/-- Final potential (hence width) bound needed. -/
@[oom_hint] def target := c.E / c.r ^ ⌜4000⌝

/-- Can expand any prepared network to a stage with target potential and leave room for two
final slots. -/
def Compressed : Prop :=
  ∀ g : c.Prepared, ∃ (f : Format c) (s : Stock f) (w : Weight) (n : ℕ),
    n + 2 ≤ c.p ∧ Run (Seed.origin g) (s.stage w (target c)) n

end OAI.NumberTheory.HeckeWeil.Flats.Press
