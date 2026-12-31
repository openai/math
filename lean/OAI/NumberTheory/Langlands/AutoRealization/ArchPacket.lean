module

public import OAI.NumberTheory.Langlands.RealizationBasic
public import OAI.NumberTheory.Langlands.MGL.ArchAPI

/-!
# Applying the mirabolic archimedean estimates to realizations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AutoRealization

open _root_.MeasureTheory Filter Topology
open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

variable [NeZero n] {π : HilbRep (MGL n (Adele F))} (r : AutoRealization π)
variable [HaveAutoGrowth]

lemma archPacket (hu : π.Unitary) {m : ℕ} (hm : 0 < m) :
    ArchPacket π m (ContinuousMonoidHom.id _) (fun _ : Unit => r.form) where
  add _ := map_add r.form
  smul _ := map_smul r.form
  equiv _ v g h := r.form_mul v g (ofArch h)
  rational _ := r.rational
  continuous _ := r.continuous_level hm
  level := ⟨m, hm, fun _ _ hv => r.level hv⟩
  growth := by
    obtain ⟨d, D, C, hC, h⟩ := r.growth hu
    refine ⟨D, fun S hS => ?_⟩
    obtain ⟨B, hB⟩ := (hS.image
      ((π.continuous_aSemi d).comp continuous_subtype_val)).bddAbove
    refine ⟨C * m ^ d * max B 1, by positivity, fun _ v hv g => ?_⟩
    calc
      _ ≤ _ := h m hm v v.property g
      _ ≤ C * height g ^ D * m ^ d * max B 1 := by
        have := height_pos g
        exact mul_le_mul_of_nonneg_left ((hB ⟨v, hv, rfl⟩).trans (le_max_left ..))
          (by positivity)
      _ = _ := by ring

lemma good_whittaker [HaveArchDecay F]
    (hu : π.Unitary) {ψ : AddCharacter (Adele F)} (hψ : ψ.IsGlobal) (v : π.ASmooth) :
    IsGoodWhittaker ψ (whittakerCoeff ψ (r.form v)) := by
  obtain ⟨m, hm, hv⟩ := π.exists_level v
  exact HaveArchDecay.good (NeZero.pos n) (r.archPacket hu hm) hψ () hv

end OAI.NumberTheory.Langlands.AutoRealization
