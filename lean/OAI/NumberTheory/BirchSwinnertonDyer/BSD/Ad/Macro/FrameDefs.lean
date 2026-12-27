module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.GridDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.State

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.Filter Filter

namespace Macro

variable {I : Type}

/-!
# Path endpoints

`Primer` describes the activation diamond before propagation. `Frame` describes
the resulting grid and quantifies amplification at its central square.
-/

/-- Input to path propagation: activation seed. -/
structure Primer (e : Macro I) (P : ℝ) (M A J : e.Roll .unit (Fin 2)) : Prop where
  diamond : e.GermDiamond M A A.bar J
  marker : M.Node
  activation : A.Node
  fixed : M.bar = M
  cool : J.Cool (fun i => -P * (e.s i).k)
  seed : ∃ C > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in e.filter, (A.p i).StrongSeed ε C

/-- Output of path propagation: a grid with a quantitative central square. -/
structure Frame (e : Macro I) (N : ℤ) (C : ℝ)
    (W : ℤ → ℤ → e.Roll .core (Fin 2)) : Prop where
  grid : Grid N C W
  marker : ∃ m : e.Roll .core (Fin 2), m.Step ∧ m.full = (W 0 0).full
  amp : Roll.Amplify 1 (W 1 1) (W 0 0)

end Macro
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
