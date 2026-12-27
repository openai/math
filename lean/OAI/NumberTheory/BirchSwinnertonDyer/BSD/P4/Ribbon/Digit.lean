module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shrink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Ticks
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Digit sectors

Sector tests for a binary bit. We use an echelon filtered by the
negative log of the mesh; this controls the estimates.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
open Time

/-- Predicate on time sets with negative-log mesh bound m.
Normally used in addition to `IsSector`. -/
def Digit (x : Ribbon) (m : ℝ) (s : Set (ℝ → ℝ)) : Prop :=
  ∃ i ∈ x.leaves, ∃ g : Ticks, -Real.log g.h ≤ m ∧
    ∀ t ∈ x.times, (t ∈ s ↔ t i - t x.star.root ∈ g.stripe)

variable {x y : Ribbon} {s : Set (ℝ → ℝ)} {m n : ℝ}

lemma Digit.mono (d : x.Digit m s) (h : m ≤ n) : x.Digit n s :=
  let ⟨_,e,_,k,s⟩ := d; ⟨_,e,_,k.trans h,s⟩

lemma Digit.shrink (d : x.Digit m s) (h : x.Shrink y) : y.Digit m s := by
  obtain ⟨i,e,_,k,s⟩ := d
  refine ⟨i,h.leaves ▸ e,_,k,fun t ht => (s t (h.times ht)).trans ?_⟩
  rw [h.root]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
