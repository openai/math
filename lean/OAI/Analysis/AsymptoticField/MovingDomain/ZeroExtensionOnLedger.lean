module

public import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
public import OAI.Analysis.AsymptoticField.ChangeOfChart

/-!
# Zero extension on a ledger

For compact fields, blank the ledger outside its original domain,
preserving estimates on the ledger granted `Inlage` geometry.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField.MovingDomain

open AsymptoticField Set
open scoped FastCol

variable [Scale] {X : Type}

namespace Ledger

/-- Full space on the clock. -/
abbrev blank (L : Ledger X) := L.restrict (L.clock.dom ×ˢ univ)

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] {L : Ledger X}

theorem OK.blank (h : L.OK) : L.blank.OK :=
  { h with
    time := fun hp => hp.1
    mem := fun hp hs => ⟨h.clock.mem hp.1 hs.1, mem_univ _⟩ }

theorem OK.blank_sub (h : L.OK) : L.sheet.Sub L.blank :=
  ⟨fun _ hp => ⟨h.time hp, mem_univ _⟩, fun _ => subset_rfl⟩

end Ledger

variable {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {L : Ledger X} {f : 𝓡 × X → E} {A : ℝ} {K : Set (𝓡 × X)}

theorem LineExtensionBound.fill_of_ni (hf : LineExtensionBound L f A) (h : L.OK) {S : Set (𝓡 × X)}
    (hs : (L.restrict S).OK) (hi : Inside S L.dom f) (hn : NearlyInternalOn f S) :
    LineExtensionBound (L.restrict S) f A :=
  hf.refill h.sheet hs.sheet (fun _ _ _ => subset_rfl) hn (fun _ => hi.eq_zero)

variable [ModelVectorSpace X X₀] [ModelVectorSpace E E₀] [ColFD X] [ColFD E]

theorem LineExtensionBound.blank (hf : LineExtensionBound L f A) (h : L.OK)
    (hk : Inlage L.clock.dom L.dom K) (hi : Inside L.blank.dom K f) :
    LineExtensionBound L.blank f A :=
  hf.fill_of_ni h h.blank (hi.weaken hk.sub)
    (hk.reg (hf.reg h.sheet) hi).ni

theorem LineExtensionBound.blank_indicator (hf : LineExtensionBound L f A) (h : L.OK)
    (hk : Inlage L.clock.dom L.dom K) (hi : Inside L.dom K f) :
    LineExtensionBound L.blank (L.dom.indicator f) A :=
  (hf.congr fun _ h => indicator_of_mem h _).blank h hk (hi.indicator.mono (subset_univ _))

theorem HasLineExtensionBound.blank (hf : HasLineExtensionBound L f) (h : L.OK)
    (hk : Inlage L.clock.dom L.dom K) (hi : Inside L.blank.dom K f) :
    HasLineExtensionBound L.blank f :=
  ⟨_, hf.loan.blank h hk hi⟩

theorem HasLineExtensionBound.blank_indicator (hf : HasLineExtensionBound L f) (h : L.OK)
    (hk : Inlage L.clock.dom L.dom K) (hi : Inside L.dom K f) :
    HasLineExtensionBound L.blank (L.dom.indicator f) :=
  ⟨_, hf.loan.blank_indicator h hk hi⟩

end AsymptoticField.MovingDomain

end

end OAI.Analysis
