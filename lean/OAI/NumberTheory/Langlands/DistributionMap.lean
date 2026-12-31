module

public import OAI.NumberTheory.Langlands.DistributionDefs
import OAI.NumberTheory.Langlands.Distribution
import OAI.LieTheory.Langlands.JetBounds

/-!
# Distribution pushforward
-/

public section

namespace OAI.NumberTheory.Langlands

open LieTheory.Langlands

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  [Group H] [TopologicalSpace H] [IsMatrixLie H]
  {L : (G → ℂ) → ℂ}

lemma IsGroupDistribution.map (h : IsGroupDistribution L) (φ : G →ₜ* H)
    (hφ : IsProperMap φ) :
    IsGroupDistribution (fun f => L (fun x => f (φ x))) where
  add hf hg := h.add (hf.comp_hom φ hφ) (hg.comp_hom φ hφ)
  smul c _ hf := h.smul c (hf.comp_hom φ hφ)
  bounded := by
    intro K hK
    obtain ⟨n, C, hb⟩ := h.bounded (hφ.isCompact_preimage hK)
    refine ⟨n, |C| * max 1 ‖LieAlg.mapL φ‖ ^ n, fun f hf hs => ?_⟩
    rw [mul_assoc]
    exact (hb (hf.comp_hom φ hφ) (fun x hx => hs hx)).trans
      (mul_le_mul (le_abs_self C) (smoothNorm_comp_hom_le (hf.smooth.isC n) hf.hasCompactSupport φ)
        (smoothNorm_nonneg ..) (abs_nonneg C))

lemma IsCentralDistribution.map (h : IsCentralDistribution L) (φ : G →ₜ* H)
    (hφ : IsProperMap φ) (hs : Function.Surjective φ) :
    IsCentralDistribution (fun f => L (fun x => f (φ x))) where
  toIsGroupDistribution := h.toIsGroupDistribution.map φ hφ
  central k f hf := by
    obtain ⟨y, rfl⟩ := hs k
    simpa only [map_mul, map_inv] using h.central y (hf.comp_hom φ hφ)

end OAI.NumberTheory.Langlands
