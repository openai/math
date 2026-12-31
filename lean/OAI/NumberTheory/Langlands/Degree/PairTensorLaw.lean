module

public import OAI.NumberTheory.Langlands.Degree.CapacityTensor
public import OAI.NumberTheory.Langlands.IndepPair
public import OAI.NumberTheory.Langlands.RankHomScore
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Degree.OptCharges
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.Degree.CapacityRecovery
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Paired tensor law

Package the tilt convolution property restricted to separate-cut tilts
on both axes. Give consequences for capacities of rectangles.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Degree
open Filter MeasureTheory
open scoped _root_.Topology NNReal

variable {L M N : Type*} [CompleteLattice L] [Ranked L]
  [CompleteLattice M] [Ranked M] [CompleteLattice N] [Ranked N]
  [CutOK L] [CutOK M] [CutOK N]

structure PairTensorLaw (D : Degree L) (E : Degree M) (H : Degree N) (P : IndepPair L M N) :
    Prop where
  convCharge (J : CutTilt L) (K : CutTilt M) :
    (H + (J.refMap P.left).charges + (K.refMap P.right).charges).hn.law =
      (D + J.charges).hn.law ∗ (E + K.charges).hn.law

namespace PairTensorLaw

open Probability.Langlands

variable {D : Degree L} {E : Degree M} {H : Degree N} {P : IndepPair L M N}
    (h : PairTensorLaw D E H P)
include h

lemma left : TensorLaw D E H P.left := ⟨fun J => by
  simpa only [CutTilt.refMap_nil, CutTilt.charges_nil, add_zero] using h.convCharge J []⟩

lemma conv : H.hn.law = D.hn.law ∗ E.hn.law := by
  simpa only [CutTilt.refMap_nil, CutTilt.charges_nil, add_zero] using h.left.convolution []

lemma swap : PairTensorLaw E D H P.swap := ⟨fun J K => by
  rw [add_right_comm, Measure.conv_comm]
  exact h.convCharge K J⟩

lemma right : TensorLaw E D H P.right := h.swap.left

lemma charges_left (J : CutTilt L) :
    PairTensorLaw (D + J.charges) E (H + (J.refMap P.left).charges) P := ⟨fun K T => by
  simpa only [CutTilt.refMap_append, CutTilt.charges_append, ← add_assoc] using
    h.convCharge (J ++ K) T⟩

lemma charges_right (K : CutTilt M) :
    PairTensorLaw D (E + K.charges) (H + (K.refMap P.right).charges) P :=
  (h.swap.charges_left K).swap

lemma penalty_left (X : L) (s : ℝ≥0) :
    PairTensorLaw (D.penalize X s) E (H.penalize (P.left X) s) P := by
  simpa only [penalize, CutTilt.refMap_cons, CutTilt.refMap_nil, CutTilt.charges_cons,
    CutTilt.charges_nil, add_zero] using h.charges_left [(s, X)]

lemma capacity_right_le (Y : M) (v w : ℝ) :
    H.capacity (P.right Y) (v+w) ≤ D.capacity ⊤ v * rk Y + rk (⊤ : L) * E.capacity Y w := by
  rw [h.right.capacity, D.capacity_top, D.profit_eq_callPayoff, callPayoff]
  have hi := D.hn_l1
  change Integrable (fun t => t) _ at hi
  have hb : Integrable (fun t => max (t - -v) 0 * rk Y) D.hn.law :=
    ((hi.sub (integrable_const _)).sup (integrable_const _)).mul_const _
  rw [← integral_mul_const, ← D.hn.law_real_univ, ← smul_eq_mul, ← integral_const,
      ← integral_add hb (integrable_const _)]
  apply integral_mono (E.integrable_capacity Y _ hi) (hb.add (integrable_const _))
  intro t
  rw [Pi.add_apply, ← sub_le_iff_le_add]
  rcases le_total (v+w+t) w with hw | hw
  · exact (sub_nonpos.mpr (E.capacity_monotone Y hw)).trans
      (mul_nonneg (le_max_right ..) (rk_nonneg _))
  · apply (E.capacity_sub_le Y hw).trans
    rw [show v+w+t-w = t - -v by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (rk_nonneg _)

/-- In particular when capacity on the right side vanishes, we obtain
the bound by left capacity at shifted width, times the rank on the right. -/
lemma capacity_rect_le (X : L) (Y : M) (v w : ℝ) :
    H.capacity (P.rect X Y) (v+w) ≤ D.capacity X v * rk Y + rk (⊤ : L) * E.capacity Y w := by
  apply ge_of_tendsto ((D.tendsto_capacity_penalize_top X v).mul_const _ |>.add_const _)
  refine .of_forall fun s => le_trans (H.capacity_le fun Z hZ => ?_)
    ((h.penalty_left X s).capacity_right_le Y v w)
  have hr := (H.penalize (P.left X) s).reward_le_capacity (v+w) (le_inf_iff.mp hZ).2
  rwa [reward, penalize_apply, gap_eq_zero.mpr (le_inf_iff.mp hZ).1,
    mul_zero, neg_zero, EReal.coe_zero, add_zero] at hr

lemma ne_bot_left {X : L} {Y : M} (hr : 0 < rk Y) (hv : H (P.rect X Y) ≠ ⊥) :
    D X ≠ ⊥ := by
  let d := (H (P.rect X Y)).toReal
  have hd : H (P.rect X Y) = ↑d := (EReal.coe_toReal (H.ne_top _) hv).symm
  have bound : (((d - rk (⊤ : L) * E.capacity Y 0) / rk Y : ℝ) : EReal) ≤ D X := by
    apply ge_of_tendsto (D.tendsto_capacity_sub X)
    refine .of_forall fun v => EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hr).mpr ?_)
    have k := (H.le_capacity _ le_rfl hd.ge).trans (h.capacity_rect_le X Y v 0)
    rw [P.rk_rect, add_zero] at k
    rw [sub_mul, mul_assoc, le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add]
    exact k
  exact ((EReal.bot_lt_coe _).trans_le bound).ne'

end PairTensorLaw

lemma hn_law_add_flat (D : Degree L) (v : ℝ) :
    (D + flat v).hn.law = D.hn.law ∗ Measure.dirac v := by
  rw [Measure.conv_dirac, hn_add_flat]
  apply Score.law_unique
  refine ⟨inferInstance, fun t => ?_⟩
  have e : (· + v) ⁻¹' Set.Ici t = Set.Ici (t - v) :=
    Set.ext fun x => (sub_le_iff_le_add : t - v ≤ x ↔ _).symm
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, e, Score.law_real_Ici, Score.ge_addConst]

lemma bonus_charges_add_flat (J : CutTilt L) :
    J.charges + flat J.weightSum = J.degree := by
  ext x
  rw [add_apply, J.charges_apply, J.charge_eq, flat_apply, J.degree_apply, ← EReal.coe_add]
  congr 1
  ring

namespace PairTensorLaw

variable {D : Degree L} {E : Degree M} {H : Degree N} {P : IndepPair L M N}
    (h : PairTensorLaw D E H P)
include h

lemma flat_left (v : ℝ) : PairTensorLaw (D + flat v) E (H + flat v) P := ⟨fun J K => by
  rw [add_right_comm H, add_right_comm (H + _), add_right_comm D,
    hn_law_add_flat, hn_law_add_flat, h.convCharge, Measure.conv_assoc,
    Measure.conv_comm _ (Measure.dirac v), ← Measure.conv_assoc]⟩

lemma bonus_left (J : CutTilt L) :
    PairTensorLaw (D + J.degree) E (H + (J.refMap P.left).degree) P := by
  rw [← bonus_charges_add_flat, ← bonus_charges_add_flat, CutTilt.weightSum_refMap,
    ← add_assoc, ← add_assoc]
  exact (h.charges_left J).flat_left _

lemma bonus_right (K : CutTilt M) :
    PairTensorLaw D (E + K.degree) (H + (K.refMap P.right).degree) P :=
  (h.swap.bonus_left K).swap

end PairTensorLaw

/-- Transfer of optimization along a rank hom preserving capacities
up to scaling. Applies e.g. to tensoring with a neutral factor. -/
structure CapacityMap (D : Degree L) (E : Degree M) (f : RankHom L M) : Prop where
  capacity (X : L) (v : ℝ) : E.capacity (f X) v = f.scale * D.capacity X v

namespace CapacityMap

variable {D : Degree L} {E : Degree M} {f : RankHom L M} (h : CapacityMap D E f)
include h

omit [CutOK L] [CutOK M] in
lemma profit (t : ℝ) : E.profit t = f.scale * D.profit t := by
  have ht : f ⊤ = ⊤ := f.map_top'
  simpa only [ht, capacity_top, neg_neg] using h.capacity ⊤ (-t)

lemma apply (X : L) : E (f X) = ↑f.scale * D X := by
  have he := E.tendsto_capacity_sub (f X)
  simp_rw [h.capacity, f.rk_apply, mul_left_comm _ f.scale, ← mul_sub, EReal.coe_mul] at he
  refine tendsto_nhds_unique he ?_
  by_cases hz : ↑f.scale = (0 : EReal)
  · simp_rw [hz, zero_mul]
    exact tendsto_const_nhds
  · exact EReal.Tendsto.mul tendsto_const_nhds (D.tendsto_capacity_sub X)
      (.inl hz) (.inl hz) (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))

lemma hn : E.hn = f.mapScore D.hn := by
  refine Eq.symm (IsHN.eq fun t => ?_)
  rw [RankHom.ge_mapScore, h.profit, EReal.coe_mul, net, h.apply, f.rk_apply, mul_left_comm t f.scale,
    EReal.coe_mul, ← EReal.mul_sub_of_nonneg_of_ne_top
      (EReal.coe_nonneg.mpr f.scale_nonneg) (EReal.coe_ne_top _),
    ← net, D.net_hn_ge]

lemma ge (t : ℝ) : E.hn.ge t = f (D.hn.ge t) := by rw [h.hn, RankHom.ge_mapScore]

lemma gt (t : ℝ) : E.hn.gt t = f (D.hn.gt t) := by rw [h.hn, RankHom.gt_mapScore]

end CapacityMap

lemma PairTensorLaw.capacityMap_left {D : Degree L} {E : Degree M} {H : Degree N}
    {P : IndepPair L M N} (h : PairTensorLaw D E H P)
    (ht : E.total = 0) (hp : E.profit 0 = 0) : CapacityMap D H P.leftHom :=
  ⟨h.left.capacity_neutral ht hp⟩

lemma PairTensorLaw.capacityMap_right {D : Degree L} {E : Degree M} {H : Degree N}
    {P : IndepPair L M N} (h : PairTensorLaw D E H P)
    (ht : D.total = 0) (hp : D.profit 0 = 0) : CapacityMap E H P.rightHom :=
  ⟨h.right.capacity_neutral ht hp⟩

end OAI.NumberTheory.Langlands.Degree
