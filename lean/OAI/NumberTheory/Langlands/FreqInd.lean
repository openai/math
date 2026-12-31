module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Add
public import OAI.NumberTheory.Langlands.TimeGroup.Incl
public import OAI.NumberTheory.Langlands.UOpsInd
import OAI.NumberTheory.Langlands.TimeGroupIndex
import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.UOpsInduction
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.UOpsCharacter

/-!
# Induction and restriction of modes and spectral terms

`FundamentalCurve.Wave.freqTime_ind` relates spectral frequencies for an open subgroup
to those of the induced time-group coefficient.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

variable {K : Type*} [Group K] [TopologicalSpace K]

namespace URep.Class

open Analysis.Langlands

set_option backward.isDefEq.respectTransparency.types false in
public lemma mult_of_char_mode (X : Class K) (Y : Class (TimeGroup K)) (t : ℝ)
    (h : ∀ z, Y.char z = timeChar (-t) z.1 * X.char z.2)
    (m : TimeMode K) :
    Y.mult m.irred = if t = m.2 then X.mult m.1 else 0 := by
  classical
  let L := (TimeMode.irred ((1, t) : TimeMode K)).val
  have hL (z : TimeGroup K) : L.char z = timeChar (-t) z.1 := by
    change (TimeMode.irred (1, t)).char z = _
    simp [TimeMode.irred_char, TimeMode.char_apply]
  have hY : Y = L * X.comp (.snd _ _) := by
    apply char_injective
    funext z
    rw [h, char_mul, Pi.mul_apply, hL, char_comp]
    rfl
  rw [hY]
  clear h hY
  induction X using induction with
  | zero => simp
  | step ρ X ih =>
    have : L * ρ.val.comp (.snd _ _) = (TimeMode.irred (ρ, t)).val := by
      apply char_injective
      funext z
      rw [char_mul, Pi.mul_apply, hL, char_comp]
      change _ = (TimeMode.irred (ρ, t)).char z
      rw [TimeMode.irred_char, TimeMode.char_apply]
      rfl
    rw [comp_add, mul_add, this, mult_add, ih, mult_add, mult_val, mult_val]
    have e : TimeMode.irred (ρ, t) = m.irred ↔ ρ = m.1 ∧ t = m.2 :=
      TimeMode.irred_injective.eq_iff.trans Prod.ext_iff
    simp only [e]
    by_cases ht : t = m.2 <;> simp [ht]

end URep.Class

namespace TimeMode

public lemma mult_comp {H : Type*} [Group H] [TopologicalSpace H]
    (f : H →ₜ* K) (m : TimeMode K) (n : TimeMode H) :
    (m.irred.val.comp (TimeGroup.map f)).mult n.irred =
      if m.2 = n.2 then (m.1.val.comp f).mult n.1 else 0 := by
  apply URep.Class.mult_of_char_mode
  intro z
  rw [URep.Class.char_comp, URep.Class.char_comp]
  change m.irred.char _ = _
  rw [irred_char, char_apply]
  rfl

end TimeMode
end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open Langlands

open _root_.MeasureTheory Langlands.TimeGroup
variable {K : Type*} [Group K] [TopologicalSpace K] (H : OpenSubgroup K)

public lemma index_range_incl :
    (incl H).toMonoidHom.range.index = H.toSubgroup.index := by
  rw [incl, index_range_map]
  change H.toSubgroup.subtype.range.index = _
  rw [Subgroup.range_subtype]

section

variable [IsTopologicalGroup K] [CompactSpace K]

public lemma goodInd_incl : Param.GoodInd (incl H) where
  isOpenEmbedding := isOpenEmbedding_incl H
  finiteIndex := by
    rw [Subgroup.finiteIndex_iff, index_range_incl]
    exact Subgroup.FiniteIndex.index_ne_zero

set_option backward.isDefEq.respectTransparency.types false in
public lemma timeMult_ind (X : URep.Class (TimeGroup H)) (t : ℝ) :
    (X.ind (incl H)).timeMult t = X.timeMult t := by
  rw [URep.Class.timeMult_eq, URep.Class.timeMult_eq, URep.Class.mult, URep.Class.mult,
    X.homDim_ind _ (goodInd_incl H)]
  congr 1
  apply URep.Class.char_injective
  funext z
  rw [URep.Class.char_comp]
  change (TimeMode.irred (1, -t)).char _ = (TimeMode.irred (1, -t)).char _
  simp [TimeMode.irred_char, TimeMode.char_apply]

public lemma poleTerm_ind (X : URep.Class (TimeGroup H)) (h : ℝ → ℂ) :
    poleTerm (X.ind (incl H)) h = poleTerm X h := by
  simp only [poleTerm, timeMult_ind]

end

variable [MeasurableSpace K] [Wave K]

public lemma freqRestricted_mult (σ : UDual H) :
    freqRestricted H σ =
      Measure.sum (fun ρ : UDual K ↦ (ρ.val.comp H.subtypeₜ).mult σ • freq ρ) := by
  apply congrArg Measure.sum
  funext ρ
  congr 1
  exact σ.val.rep_iso.homDim ((ρ.val.rep_comp H.subtypeₜ).symm.trans
    (ρ.val.comp H.subtypeₜ).rep_iso)

private lemma freqTime_mode_ind (m : TimeMode H) (Y : URep.Class (TimeGroup K))
    (h : ∀ ρ : UDual (TimeGroup K),
      Y.mult ρ = (ρ.val.comp (incl H)).mult m.irred) :
    freqTime Y = freqSub H m.irred.val := by
  ext s hs
  have hm (t : ℝ) : Measurable (· - t) := measurable_id.sub_const _
  rw [freqTime, combine, Measure.sum_apply _ hs,
    freqSub_irred, Measure.map_apply (hm _) hs, freqRestricted_mult,
    Measure.sum_apply _ (hs.preimage (hm _))]
  simp only [TimeMode.irred_homDim, h, incl, TimeMode.mult_comp]
  unfold TimeMode
  rw [ENNReal.tsum_prod' (α := UDual K) (β := ℝ)]
  refine tsum_congr fun ρ ↦ ?_
  dsimp only
  rw [tsum_eq_single m.2]
  · rw [ite_eq_left rfl, Measure.smul_apply, Measure.smul_apply, Measure.map_apply (hm _) hs]
  · intro t ht; simp [ht]

public theorem freqTime_ind [IsTopologicalGroup K] [CompactSpace K]
    (X : URep.Class (TimeGroup H)) :
    freqTime (X.ind (incl H)) = freqSub H X := by
  induction X using URep.Class.mode_induction with
  | zero => rw [URep.Class.ind_zero, freqTime_zero, freqSub_zero]
  | add X Y hx hy =>
    rw [URep.Class.ind_add, freqTime_add, freqSub_add, hx, hy]
  | mode m =>
    apply freqTime_mode_ind
    intro ρ
    rw [URep.Class.mult, URep.Class.mult, URep.Class.homDim_ind _ _ (goodInd_incl H),
      URep.Class.homDim_comm]

public theorem freqRestricted_eq_aggregate [IsTopologicalGroup K] [CompactSpace K]
    (σ : UDual H) :
    freqRestricted H σ = aggregate freq (σ.val.ind H.subtypeₜ) := by
  have hg : Param.GoodInd H.subtypeₜ := {
    isOpenEmbedding := H.isOpen.isOpenEmbedding_subtypeVal
    finiteIndex := by
      change H.toSubgroup.subtype.range.FiniteIndex
      rw [Subgroup.range_subtype]
      infer_instance
  }
  rw [freqRestricted_mult, aggregate]
  apply congrArg Measure.sum
  funext ρ
  rw [URep.Class.mult, URep.Class.mult, σ.val.homDim_ind ρ.val hg,
    URep.Class.homDim_comm]

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
