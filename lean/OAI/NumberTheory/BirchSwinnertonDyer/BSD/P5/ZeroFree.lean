module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HasLead


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open Set Common

/-- Hypothesis about a function initially defined on Re z > 1/2:
there is a zero-free continuation to Re z > 0. -/
def ZeroFree (L : ℂ → ℂ) : Prop :=
  ∃ F, AnalyticOnNhd ℂ F {z | 0 < z.re} ∧ (∀ z, 0 < z.re → F z ≠ 0) ∧
    EqOn F L {z | 1/2 < z.re}

lemma ZeroFree.congr {L L' : ℂ → ℂ} (h : ZeroFree L)
    (he : EqOn L L' {z | 1/2 < z.re}) : ZeroFree L' := by
  obtain ⟨F, hF, hne, heq⟩ := h
  exact ⟨F, hF, hne, heq.trans he⟩

lemma ZeroFree.of_hasLead {L : ℂ → ℂ} {r : ℕ} {c : ℂ} (h : HasLead L r c) :
    ZeroFree L := by
  obtain ⟨F, hF, he, hne, _⟩ := HasLead.nat_iff.mp h
  exact ⟨F, (fun z hz => hF z (.inl hz)), hne, fun _ hz => he _ hz⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
