module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Shine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Nibs

/-!
# Moving away from a pinned place
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Light
open scoped NNReal

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable [MeasurableSpace K] [BorelSpace K]
variable (x y : ℕ)
variable (v : Place ℚ)

abbrev flee (d : Cost (Pole K)) : Set (Cost (Pole K)) :=
  {e | Passage x y (nib K v) (nib K v) d e}

lemma flee_self (d : Cost (Pole K)) : d ∈ flee x y v d :=
  Passage.refl (nib_nonneg ..) (nib_nonneg ..)

variable {x y v}

lemma flee_trans {d e f : Cost (Pole K)} (he : e ∈ flee x y v d) (hf : f ∈ flee x y v e) :
    f ∈ flee x y v d := Passage.trans he hf

lemma flee_square {d e f : Cost (Pole K)} (he : e ∈ flee x y v d) (hf : f ∈ flee x y v d) :
    ∃ g ∈ flee x y v e, g ∈ flee x y v f := by
  refine ⟨f + (e - d), ?_, ?_⟩
  · simpa using Passage.shift (t := e - d) hf
  · rw [← add_sub_assoc, add_comm, add_sub_assoc]
    simpa using Passage.shift (t := f - d) he

variable (x y v) in
lemma flee_dir (d : Cost (Pole K)) : DirectedOn (· ≤ ·) (flee x y v d) := by
  intro e he f hf
  obtain ⟨g, hg, hg'⟩ := flee_square he hf
  exact ⟨g, flee_trans he hg, Passage.le hg, Passage.le hg'⟩

end

namespace Reflector

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable [MeasurableSpace K] [BorelSpace K]
variable {x y : ℕ}
variable {v : Place ℚ}
variable {E : Point} {G : Type} [AddCommGroup G] [Module E.R G]
variable {p : Film K E G (Cost (Pole K))}
variable (h : Reflector x y p)

include h

lemma flees {d e : Cost (Pole K)} :
    e ∈ flee x y v d ↔ ∃ c, Away v c ∧ e = d + p.cut c := by
  simp only [Film.cut, h.x_eq, h.y_eq, ← add_assoc]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨fun i => if i then b else a, fun | false => ha | true => hb, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨_, _, hc false, hc true, rfl⟩

lemma widen_away (d : Cost (Pole K)) {N : Type} [CompleteLattice N] (W : Cost (Pole K) → N) :
    widen (flee x y v d) W = ⨆ c, ⨆ (_ : Away v c), W (d + p.cut c) := by
  apply le_antisymm
  · apply widen.le
    intro e he
    obtain ⟨c, hc, rfl⟩ := h.flees.mp he
    exact le_iSup₂_of_le c hc le_rfl
  · exact iSup₂_le fun c hc => widen.reach W (h.flees.mpr ⟨_, hc, rfl⟩)

end Reflector

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
