module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan.Valid.Staging
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan.StageForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Bands
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Mask normalization on the leaking side
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan.Valid

open _root_.MeasureTheory Mask Wide

variable {I J W L : Type} {K : GField}
variable [Fintype I] [Fintype J]
variable {p : Plan I J W L K} (hp : p.Valid)
include hp

/-- On projected contact, any minimizing strip can pass on its tariff. -/
private lemma wet_min (i : I) (s : Bool) (q : Plane) (hs : Model.sign q = s)
    (j : J)
    (h : p.t * p.clipped i s j q - p.ρ * p.T i s j ≤ p.t * p.m.head i q)
    (hk : ∀ k, p.t * p.clipped i s j q - p.ρ * p.T i s j ≤
      p.t * p.clipped i s k q - p.ρ * p.T i s k) :
    q ∈ p.m.wet i (p.T i) (p.η i) j := by
  rw [Model.mem_wet]
  have tc : p.t * p.m.clause i j q ≤ p.t * p.clipped i s j q :=
    mul_le_mul_of_nonneg_left (le_max_left ..) hp.t_pos.le
  have tg : p.t * (p.m.g q + p.pad i s j) ≤ p.t * p.clipped i s j q :=
    mul_le_mul_of_nonneg_left (le_max_right ..) hp.t_pos.le
  have sl := hp.collar i
  have bp := hp.b_pos i
  have le := hp.leak_lt i s j
  refine ⟨?_, ?_, ?_⟩
  · change p.m.g q ≤ p.m.head i q + p.η i
    apply le_of_mul_le_mul_left _ hp.t_pos
    linarith [hp.pad_bound i s j]
  · apply le_of_mul_le_mul_left _ hp.t_pos
    linarith
  · intro k ck
    change p.T i (Model.sign q) j ≤ p.T i (Model.sign q) k
    rw [hs]
    by_contra! hlt
    have e : p.clipped i s k q = p.m.g q + p.pad i s k := by
      refine max_eq_right ?_
      apply le_of_mul_le_mul_left _ hp.t_pos
      linarith [hp.pad_bound i s k, mul_lt_mul_of_pos_left ck hp.t_pos]
    specialize hk k
    rw [e] at hk
    linarith [hp.priority i s k j hlt]

variable [Nonempty J] [Finite W] [Nonempty W]
variable (B : Band)

/-- The pointwise loss of the tax lifted to the plane. -/
private lemma tax (i : I) (s : Bool) (q : Plane) (hs : Model.sign q = s) :
    (p.left B).tax i s q ≤ (p.base B p.t).tax i s q +
      p.ρ * p.m.wash i (p.T i) (p.η i) q := by
  have hl (j) : (p.left B).F i s j q = p.t * p.clipped i s j q - p.ρ * p.T i s j := by
    rw [left,p.F_stage B hp.t_pos.le,Pi.zero_apply]
    ring
  have hr (j) : (p.base B p.t).F i s j q = p.t * p.clipped i s j q := by
    rw [base,p.F_stage B hp.t_pos.le]; simp
  have he (d) : (p.stage B p.t 0 d).head i q = p.t * p.m.head i q := by
    rw [p.head_stage, Pi.zero_apply,add_zero]
  rw [Config.tax,Config.tax,add_assoc]
  apply add_le_add
  · simp only [left, base,p.F_sub B hp.t_pos.le,le_refl]
  rw [show (p.left B).head i q = _ from he p.ρ,
      show (p.base B p.t).head i q = _ from he 0]
  obtain ⟨j,hj⟩ := exists_eq_ciInf_of_finite (f := fun j => (p.left B).F i s j q)
  rw [← hj, hl]
  have hn := mul_nonneg hp.ρ_pos.le
    (p.m.wash_nonneg i (p.T i) (fun _ _ => (hp.T_pos ..).le) (p.η i) q)
  refine max_le ?_ (add_nonneg (posPart_nonneg _) hn)
  by_cases h : p.t * p.clipped i s j q - p.ρ * p.T i s j ≤ p.t * p.m.head i q
  · have hw : Model.rates (p.T i) j q ≤ p.m.wash i (p.T i) (p.η i) q := by
      apply p.m.le_wash
      refine hp.wet_min i s q hs j h fun k => ?_
      rw [← hl, hj, ← hl]
      exact ciInf_le (Finite.bddBelow_range _) _
    change p.T i (Model.sign q) j ≤ _ at hw
    rw [hs] at hw
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left hw hp.ρ_pos.le)
    rw [← hr]
    refine le_trans ?_ (le_max_left ..)
    exact sub_le_sub le_rfl (ciInf_le (Finite.bddBelow_range _) j)
  · exact (sub_nonpos.mpr (le_of_not_ge h)).trans (add_nonneg (posPart_nonneg _) hn)

private lemma mask :
    (p.left B).maskFee ≤ (p.base B p.t).maskFee +
      ∑ i, p.ρ * (p.o.G i + 2 * p.e) := by
  unfold Config.maskFee
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let l := p.left B
  let r := p.base B p.t
  let μ := Λ Plane
  let w (q) := p.ρ * p.m.wash i (p.T i) (p.η i) q
  have wi : Integrable w μ :=
    (p.m.integrable_wash i (p.T i) (fun _ _ => (hp.T_pos ..).le)
      (hp.gap i)).const_mul p.ρ
  have wn (q) : 0 ≤ w q :=
    mul_nonneg hp.ρ_pos.le (p.m.wash_nonneg i _ (fun _ _ => (hp.T_pos ..).le) _ _)
  have add (s) :
      (∫ q in l.band s, l.tax i s q ∂μ) ≤
        (∫ q in l.band s, r.tax i s q ∂μ) + ∫ q in l.band s, w q ∂μ := by
    have li := (hp.left_valid B).int_tax i s
    have ri : IntegrableOn (r.tax i s) (l.band s) μ :=
      (hp.base_valid B hp.t_pos).int_tax i s
    rw [← integral_add ri wi.integrableOn]
    refine setIntegral_mono_on li (ri.add wi.integrableOn) (l.measurableSet_band s)
      (fun q hq => hp.tax B i s q ?_)
    unfold Model.sign
    cases s
    · exact ite_eq_left (hq.2.trans (neg_neg_of_pos B.pos))
    · exact ite_eq_right (B.pos.trans hq.1).asymm
  refine (Finset.sum_le_sum fun s _ => add s).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  calc
    _ = ∫ q in l.band true ∪ l.band false, w q ∂μ := by
      have dis : Disjoint (l.band true) (l.band false) :=
        Set.disjoint_left.mpr fun _ h₁ h₂ => Bool.false_ne_true.symm
          ((hp.left_valid B).sign_unique h₁ h₂)
      rw [Fintype.sum_bool,
          setIntegral_union dis (l.measurableSet_band _) wi.integrableOn wi.integrableOn]
    _ ≤ ∫ q, w q ∂μ := setIntegral_le_integral wi (.of_forall wn)
    _ ≤ _ := by
      unfold w; rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hp.wash i) hp.ρ_pos.le

lemma fee_left (hb : 4 * p.C / B.far ≤ p.e) (m n) :
    (p.left B).fee m n ≤ p.t * p.unitFee B m n + ∑ i, p.leak i := by
  rw [← p.fee_base B hp.t_pos.le, Config.fee, Config.fee]
  have hy : (p.base B p.t).bonusFee = 0 := by simp [Config.bonusFee,base,stage]
  have hx : (p.left B).bonusFee ≤ ∑ _ : I, p.ρ * p.e := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Fintype.sum_bool]
    change 2 * (p.ρ * p.C) / B.far + (2 * (p.ρ * p.C) / B.far) ≤ _
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb hp.ρ_pos.le)
    ring
  have he : (∑ i, p.leak i) =
      (∑ i, p.ρ * (p.o.G i + 2 * p.e)) + (∑ _ : I, p.ρ * p.e) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold leak; ring
  rw [hy,add_zero,add_assoc,add_assoc,he]
  refine add_le_add le_rfl ?_
  linarith [hp.mask B]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan.Valid
