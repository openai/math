module

public import OAI.AlgebraicGeometry.ZilberPink.Period.System
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-!
# Points and lifts
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

namespace AffineSystem

variable {i : FI} (X : AffineSystem i)

lemma place_mem_base (s) : X.place s ∈ X.base := ⟨_, rfl⟩

lemma mem_base_iff {x} : x ∈ X.base ↔ ∃ s, X.place s = x := by
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨s,rfl⟩ := X.H.surjective p
    exact ⟨s,rfl⟩
  · rintro ⟨s,rfl⟩
    exact place_mem_base ..

lemma base_nonempty : X.base.Nonempty := ⟨_, X.place_mem_base X.H.zero⟩

namespace Good
variable {X}

lemma subset_base (h : X.Good) (j) : X.U j ⊆ X.base :=
  fun x hx => X.mem_base_iff.mpr ⟨_, h.section_lift j x hx⟩

lemma here_lift (h : X.Good) {j x} (hx : x ∈ X.U j) : X.Here (X.lift j x) :=
  ⟨j, by rw [h.section_lift j x hx]; exact ⟨hx,rfl⟩⟩

lemma exists_here (h : X.Good) {x} (hx : x ∈ X.base) :
    ∃ s, X.Here s ∧ X.place s = x :=
  let ⟨j,hj⟩ := h.cover x hx
  ⟨_, h.here_lift hj, h.section_lift j x hj⟩

end Good
end AffineSystem
end OAI.AlgebraicGeometry.ZilberPink.Period
