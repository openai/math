module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Fan
public import OAI.NumberTheory.Langlands.Profile.Basic

/-!
# Artin profile for seam pairs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {F : Fabric R (Paint K)} {x y : ℕ} {e : Seam K}

open _root_.MeasureTheory
open scoped NNReal

variable [SecondCountableTopology K] [Stabilizers K] [HasContact K] [ArtinContact K]
variable {L : GField} {U : Set (TimeGroup L.G)} {f : Seam K}

set_option backward.isDefEq.respectTransparency.types false in
lemma breeze (he : Neat e) (hf : Neat f) (hU : IsCompact U) (hne : 1 ∉ U)
    (inc : ∀ z w : TimeGroup K, e z ≠ 0 → f w ≠ 0 →
      TimeGroup.map (GalCompact.artin K L) (z*w⁻¹) ∈ U) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ P : Profile K,
      (∀ (x : PlacePt K) (p : PinPoint), p.place L.toLField = x.place L.base →
        ∫⁻ z, ENNReal.ofReal (P z) ∂x.contact ≤ ENNReal.ofReal ((c • pulse hU) p)) ∧
      ∀ y z, e.flip y ≠ 0 → f.flip (y*z) ≠ 0 →
        Real.exp y.1.toAdd * max (2 * e.flip y) (2 * f.flip (y*z)) ≤ P z := by
  obtain ⟨_,t,a,he⟩ := he.flip.sash
  obtain ⟨_,_,b,hf⟩ := hf.flip.sash
  let c := Real.exp t * (2 * max a b)
  have hc : 0 ≤ c := mul_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num)
    (he.thick.trans (le_max_left ..)))
  have proper : IsProperMap (TimeGroup.map (GalCompact.artin K L)) :=
    isProperMap_id.prodMap (GalCompact.artin K L).continuous.isProperMap
  have hcpt : IsCompact (TimeGroup.map (GalCompact.artin K L) ⁻¹' U) :=
    proper.isCompact_preimage hU
  refine ⟨c,hc, Profile.strip hcpt.measurableSet hcpt.closure ⟨c,hc⟩, ?_, ?_⟩
  · intro x p hp
    have ind (s : Set (TimeGroup K)) (g : TimeGroup K → ℝ) (z) :
        ENNReal.ofReal (s.indicator g z) = s.indicator (fun w => ENNReal.ofReal (g w)) z := by
      by_cases hz : z ∈ s <;> simp [hz]
    simp only [Profile.coe_strip, ind]
    rw [lintegral_indicator hcpt.measurableSet, setLIntegral_const]
    change _ ≤ ENNReal.ofReal (c * pulse hU p)
    rw [ENNReal.ofReal_mul hc]
    exact mul_le_mul_right (pulse_pays hU hne x p hp) _
  · intro y z hy hz
    have hmem := inc y⁻¹ ((y*z)⁻¹)
      (by rw [Seam.flip_apply] at hy; exact right_ne_zero_of_mul hy)
      (by rw [Seam.flip_apply] at hz; exact right_ne_zero_of_mul hz)
    rw [inv_inv,inv_mul_cancel_left] at hmem
    rw [Profile.coe_strip, Set.indicator_of_mem (Set.mem_preimage.mpr hmem)]
    apply mul_le_mul (Real.exp_le_exp.mpr (he.span _ hy).2) _ _ (Real.exp_pos _).le
    · exact max_le (by gcongr; exact (he.le _).trans (le_max_left ..))
        (by gcongr; exact (hf.le _).trans (le_max_right ..))
    · exact le_sup_of_le_left (mul_nonneg (by norm_num) (he.nonneg y))
