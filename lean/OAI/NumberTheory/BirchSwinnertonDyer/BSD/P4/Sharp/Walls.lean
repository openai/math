module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Posts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.PortExposure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Steady

/-!
# Sharp behavior of raw frames

Predicates entering omission and sharpness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Sharp
open SharedCat

open Rect
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]

/-- k-fold direct sum. -/
abbrev copies (L : C) (k : ℕ) := ⨁ fun _ : Fin k => L

variable {p : Cfg} [fl : Flooring p] {X : Raw p C}

/-- Coface concentration for both port and port-mod-compact. -/
structure Sentinels (x : Valid X) (A : Set ℝ) : Prop where
  ratio_mono : Mono x.RV
  ratio : Cofaces (cokernel x.RV) A
  v : Cofaces x.V A

end BSD.P4.Sharp

end OAI.NumberTheory.BirchSwinnertonDyer
