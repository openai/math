module

public import OAI.NumberTheory.BSD.C13.Casting.Base
public import OAI.NumberTheory.BSD.C06.LexCut.Width

/-!
# Patterns on Lex cuts

Use a pattern to lift cones from the dual packets to the vanishing
cuts. Note not to expect preservation of corners or cones without
further hypotheses.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C13.Casting.Pattern

open ShaFiniteness ShaFiniteness.Stage OrderDual
open RankCircuits.EC (Geo)

variable {E : Geo} {C : Stage} {J : Scope} {d : ℕ} {F : LexMod (widthChart E J) C}
    {B : Box} {l e : ℝ} (p : Pattern d F.Cutᵒᵈ)

/-- Pointwise ingredients. -/
def eval (W : Width) : Pattern d (F.eval W).DCut :=
  p.map fun U => toDual ((ofDual U).eval W)

variable (σ : Label d) (j : Corner d B l e) (W : Width)

theorem ingredient_eval (k : Kind d) :
    (ofDual (p.ingredient σ j k)).eval W =
      ofDual ((p.eval W).ingredient σ j k) := by
  rw [eval, map_ingredient]
  rfl

variable [C.Full]

/-- Proposed compatible vanishing cut. -/
def vanish (B : Box) (l e : ℝ) (σ : Label d) : F.Cut :=
  ofDual (p.cone B l e σ)

theorem corner_eval
    (h : (⨆ k, ofDual (p.ingredient σ j k)).eval W =
      ⨆ k, (ofDual (p.ingredient σ j k)).eval W) :
    (ofDual (p.corner σ j)).eval W = ofDual ((p.eval W).corner σ j) := by
  rw [corner_eq, corner_eq, ofDual_iInf, ofDual_iInf, h]
  simp only [ingredient_eval]

theorem vanish_eval
    (h : ∀ j : Corner d B l e,
      (ofDual (p.corner σ j)).eval W = ofDual ((p.eval W).corner σ j)) :
    (p.vanish B l e σ).eval W = ofDual ((p.eval W).cone B l e σ) := by
  rw [vanish, cone_eq, cone_eq, ofDual_iSup, ofDual_iSup, LexMod.Cut.iInf_eval]
  simp only [h]

end OAI.NumberTheory.BSD.C13.Casting.Pattern
