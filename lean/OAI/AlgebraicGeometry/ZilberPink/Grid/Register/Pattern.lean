module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Relabel
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.Pattern

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Wire Wire.Register

@[implicit_reducible] def Pattern [M : World] (A B : Wire) := ★ (DigitWindows.Pattern A.X B.X)

@[implicit_reducible] def Pattern.eval [M : World] {a : ★ Arena} {A B : Wire}
    (v : Pattern A B) (x : A.Register a) : B.Register a := ☆(v.eval x)

class PatternKit (M : World) : Prop extends RelabelKit M where
  pattern_pair {L A C B R : Wire} {e : Chart L A C} {f : Chart B C R}
    {i : Hom L A} {p : Hom A C} {j : Hom B C} {q : Hom C R} :
    e.Honest i p → f.Honest j q → ∃ v : Pattern A B,
      ∀ {a : ★ Arena} (x : A.Register a), v.eval x = f.left (e.right x)

open Arena DigitWindows.PairedData in
theorem PatternKit.event : ∀ᵂ M, PatternKit M := by
  eventually M =>
  refine' { toRelabelKit := ‡RelabelKit.event, .. }
  all_goals transfer
  intro L A C B R e f i p j q h k
  exact ⟨{ L := L.X, B := C.X, R := R.X,
           left := e, right := f,
           good_left := h.choose, good_right := k.choose }, fun x => rfl⟩

variable [M : World] [Arith M] [PatternKit M] {A B : Wire}

lemma DropSpec.pattern (p : DropSpec A B) :
    ∃ v : Pattern A B, ∀ {ρ : ★ ℝ} {a : ★ Arena} {t : Temp} {b : RegisterModel ρ a t}
      {x : A.Register a} {X : b.Obj A}, b.Rep x X → b.Rep (v.eval x) (ValuedLattice.residue p X) := by
  obtain ⟨e,h⟩ := ChartKit.honest p.surj.ses
  obtain ⟨f,k⟩ := ChartKit.honest p.inj.ses
  obtain ⟨v,hv⟩ := PatternKit.pattern_pair h k
  refine ⟨v,fun l => ?_⟩
  rw [hv]
  exact (l.right h).left k

end OAI.AlgebraicGeometry.ZilberPink.Grid
