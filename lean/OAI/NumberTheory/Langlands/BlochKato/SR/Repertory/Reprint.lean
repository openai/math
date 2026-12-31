module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Repertory
public import OAI.NumberTheory.Langlands.BlochKato.SR.Optimize

/-! # Publishing with extra game provenance -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}
variable {A : Device R → Prop} {ρ : ℝ} {On : Game ι → Prop}

theorem Repertory.published (h : Repertory A ρ On) (cl : CompleteLayers A) :
    ∃ K, 0 < K ∧ Published ρ (fun a : CampaignKit A K ↦ On a.g) := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K, hK, h.mono ?_⟩
  intro k hk ε he
  obtain ⟨δ,g,hd,hs,c,good⟩ := hk ε he
  obtain ⟨P⟩ := c.challenge.pressure
  obtain ⟨l⟩ := c.left.reply cl
  obtain ⟨r⟩ := c.right.reply cl
  exact ⟨⟨_,_,_,_,c,P,l,r⟩, good, rfl, hd, hs, rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.SR
