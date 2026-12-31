module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.RealizationCore
public import OAI.NumberTheory.Langlands.Route

/-!
# Handoff from the first band to further axes

For purely scalar bands this route has no more axes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench

open Search Pave

variable {g n : ℕ} {L : Type} [CompleteLattice L]

def tray (f : Labels g n → Search.Win g n → Score L) : Tray g n L := ⟨f, f⟩

/-- Arbitrary passage through the remaining axes, given a test
in the identity color at the location `X`. -/
def Extra {S D : Type} [CompleteLattice D] [Ranked L] [Ranked D]
    (b : Bench g n S L) (H : Score L → Score D) (h : D → EReal)
    (p : Cfg g n) (w r : ℝ) (V : Ax g → ℝ) : Prop :=
  ∀ X s, Route H h p r V 1 (tray (b.moved p w X)) (b.onward p V X s)
