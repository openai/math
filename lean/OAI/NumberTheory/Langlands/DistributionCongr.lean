module

public import OAI.NumberTheory.Langlands.DistributionDefs
import OAI.NumberTheory.Langlands.Distribution

/-! Transport distribution properties along equality on tests. -/

public section

namespace OAI.NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
    {L L' : (G → ℂ) → ℂ}

omit [IsMatrixLie G] in
lemma IsGroupDistribution.congr (h : IsGroupDistribution L) (e : EqOnTest L L') :
    IsGroupDistribution L' where
  add hf hg := by rw [← e (hf.add hg), ← e hf, ← e hg, h.add hf hg]
  smul c _ hf := by rw [← e (hf.const_smul c), ← e hf, h.smul c hf]
  bounded hc := by
    obtain ⟨n, C, hb⟩ := h.bounded hc
    exact ⟨n, C, fun f hf => by rw [← e hf]; exact hb hf⟩

lemma IsCentralDistribution.congr (h : IsCentralDistribution L) (e : EqOnTest L L') :
    IsCentralDistribution L' where
  toIsGroupDistribution := h.toIsGroupDistribution.congr e
  central k _ hf := by rw [← e (hf.comp_conj k), ← e hf, h.central k hf]

end OAI.NumberTheory.Langlands
