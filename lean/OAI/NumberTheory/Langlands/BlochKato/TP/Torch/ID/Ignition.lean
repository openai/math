module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Dial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
public import OAI.NumberTheory.Langlands.RealizationPalette
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Flame addenda

Clear seeds and ignition at finite places. Used on top of Cartridge rules.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections

variable {μ L : Type}

/-- Clear seeds. -/
structure Pristine [CompleteLattice L] (c : Cartridge μ L) (clear : L → Prop) : Prop where
  site (i : μ) (x : Option (AlgClosure ℚ)) (t : ℝ) : clear ((c.site i x).ge t)
  pin (p : Pin) (t : ℝ) : clear ((c.pin p).ge t)

variable {E : Base} [LengthComplete E.R.G]

/-- Finite-place law. -/
def Ignition (s : Mixed.Spindle E.R) (w : ℝ) (c : Cartridge μ (s.X w).Cutᵒᵈ) : Prop :=
  ∀ (F : GField) (v : FinPlace F) (d D : ℝ), 0 < D → D < d → v.toPlace.weight*d < w →
    ∃ (f : Profile F.G) (a : ℝ), 0 < a ∧ (∀ x : ℝ, 0 < x → x < a →
      a ≤ f (Multiplicative.ofAdd x, 1)) ∧
    (E.pal F).sp v 0 D _ (s.slot w F f) ≤
      (E.pal F).sp v 0 D _ ((c.pin (d • Pin.stud F v.toPlace)).ge 1).ofDual

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
