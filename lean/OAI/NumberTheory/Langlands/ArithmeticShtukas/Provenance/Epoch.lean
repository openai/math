module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Reel
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
Calendar stamp: split the year just before the first microscopic regime.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open LatticeModifications Supply

variable {I : Type} {U : UFrame I}

lemma first_epoch {d : Deck U} (v : d.Valid) {a} (h : a ∈ d) (e : ∀ b ∈ d, a.tempo ≤ b.tempo) :
    d.epoch = a.tempo.regime.lo := by
  have m := v.first_mem ⟨_, h⟩
  unfold Deck.epoch
  rw [(v.tempo _ m).antisymm (v.tempo _ h) (v.first_le h).1 (e _ m)]

open scoped Classical

lemma singleton_epoch {a : Card U} (v : ({a} : Deck U).Valid) :
    ({a} : Deck U).epoch = a.tempo.regime.lo := by
  apply first_epoch v
  · simp
  · simp

lemma pair_epoch {a b : Card U} (v : ({a, b} : Deck U).Valid) (e : a.tempo ≤ b.tempo) :
    ({a, b} : Deck U).epoch = a.tempo.regime.lo := by
  apply first_epoch v
  · simp
  · simpa using e

open Filter

local notation "ω" => UFrame.omega.f

/-- Rank at fixed design. -/
lemma epoch_rank (i : MainIdx) (P : MainIdx → Prop) :
    (∀ᶠ j in (mainTempo.regime.lo.inn i).f, P j) ↔
      ∀ᶠ m in ω, P (i.1,m) := Iff.rfl

/-- Still at fixed design. -/
lemma epoch_still (i : Rush.Index) (P : Rush.Index → Prop) :
    (∀ᶠ j in (Rush.tempo.regime.lo.inn i).f, P j) ↔
      ∀ᶠ m in ω, P ⟨i.1,i.2.1,m⟩ := Iff.rfl

/-- Shoot, stamp at second design. -/
lemma epoch_late (i : Run) (P : Run → Prop) :
    (∀ᶠ j in ((Rush.finalTempo takes).regime.lo.inn i).f, P j) ↔
      ∀ᶠ m in ω, P ⟨i.1,i.2.1,i.2.2.1,m⟩ := Iff.rfl

/-- Shoot, stamp at first design. -/
lemma epoch_early (i : Run) (P : Run → Prop) :
    (∀ᶠ j in ((mainTempo.roll schedule).regime.lo.inn i).f, P j) ↔
      ∀ᶠ m in ω, ∀ᶠ n in ω, ∀ᶠ w in ω, ∀ᶠ r in Rush.frame.f,
        P ⟨⟨⟨(i.1.1.1.1,m),n⟩,w⟩,r⟩ := Iff.rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
