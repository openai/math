module

public import OAI.Analysis.AsymptoticField.MVT
public import OAI.Analysis.AsymptoticField.KSet
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Uniform first-order approximation on compacta -/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public section
namespace AsymptoticField

open Set

variable [Scale] {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
  {S K : Set X} {f : X → Y}

/-- Uniform first-order approximation on all short segments from a KSet. -/
theorem RegularOn.klinear (hf : RegularOn f S) (hu : UniqueDiffOn 𝓡 S)
    (hK : KSet K) (hs : K ⊆ S) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, dist y x < δ →
      (∀ t ∈ Icc (0:𝓡) 1, x + t • (y-x) ∈ S) →
      ‖f y - f x - fderivWithin 𝓡 f S x (y - x)‖ ≤ ε * ‖y - x‖ := by
  let D := fderivWithin 𝓡 f S
  have hn := (hf.tangent hu).ni
  obtain ⟨δ,hδ,g⟩ := hn.op_kuniform hK hs he
  refine ⟨δ,hδ,fun x hx y d s => ?_⟩
  let F z := f z - D x z
  have n : NearlyInternalOn F S :=
    hf.ni.sub (hn.comp ((NearlyInternalOn.const x).prod NearlyInternalOn.id)
      (fun _ _ => ⟨hs hx,trivial⟩))
  have hd z (hz : z ∈ S) : HasFDerivWithinAt F (D z - D x) S z :=
    (hf.diff z hz).hasFDerivWithinAt.sub (D x).hasFDerivAt.hasFDerivWithinAt
  rw [map_sub, sub_sub_sub_comm]
  change ‖F y - F x‖ ≤ _
  conv_lhs => rw [← add_sub_cancel x y]
  apply n.segment_le (fun z hz => (hd z hz).differentiableWithinAt) s
  intro t ht
  have tn : ‖t‖ ≤ 1 := (norm_mono ht.1 ht.2).trans_eq (norm_one)
  have q := g x hx _ (s t ht) (by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg tn).trans_lt d)
  rw [AsymptoticField.dirDerivWithin, (hd _ (s t ht)).fderivWithin (hu _ (s t ht))]
  exact (D _ - D x).le_of_opNorm_le q.le _

end AsymptoticField

end

end OAI.Analysis
