module

public import OAI.NumberTheory.BSD.C11.D.Random.Spec
public import OAI.NumberTheory.BSD.C11.D.Surface.Core
public import OAI.NumberTheory.BSD.C11.D.Surface.Variation
import OAI.NumberTheory.BSD.C11.D.Surface.Horizontal
import OAI.NumberTheory.BSD.Prob.Energy.Closed
import OAI.NumberTheory.BSD.Prob.Degree.Deriv
import OAI.NumberTheory.BSD.Prob.Degree.Law

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C11.D.Surface

open ShaFiniteness HeckeWeil.AR MeasureTheory Filter
open scoped Topology

/-! ## The probe has bounded range -/

variable {L : Type*} [RankLat L]

private theorem probe_bounds (D : Degree L) (lo hi : ℝ)
    (hl : ∀ t ≤ lo, D.Opt t ⊤) (hh : ∀ t ≥ hi, D.Opt t ⊥) :
    D.Finite ∧ ∀ᶠ B in atTop, Taper D.probe B := by
  have hf : D.Finite := by
    rw [Degree.finite_iff_area]
    let b := max 0 (max hi (-lo))
    let f t := D.call t + D.put (-t)
    have fc : Continuous f := D.continuous_call.add (D.continuous_put.comp continuous_neg)
    rw [← Set.Ioc_union_Ioi_eq_Ioi (show 0 ≤ b from le_max_left ..)]
    refine IntegrableOn.union (fc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      ((integrableOn_zero ..).congr_fun ?_ measurableSet_Ioi)
    intro t ht
    obtain ⟨_, hh', hl'⟩ := (show 0 ≤ t ∧ hi ≤ t ∧ -lo ≤ t by
      simpa [b] using (show b < t from ht).le)
    dsimp only
    rw [D.opt_bot_iff.mp (hh t hh'), D.opt_top_iff.mp (hl _ (neg_le.mp hl')), add_zero]
  refine ⟨hf, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (max 0 (max hi (-lo))))] with B hB
  simp only [max_lt_iff] at hB
  refine Eventually.of_forall fun t ht => ?_
  split
  next ht' =>
    refine top_unique (hf.le_cut_of_opt (hl t ?_))
    by_contra! h
    exact ht ⟨(neg_lt.mp hB.2.2).le.trans h.le, ht'.trans_lt hB.1⟩
  next ht' =>
    refine bot_unique (hf.cut_le_of_opt (hh hi le_rfl) ?_)
    by_contra! h
    exact ht ⟨(neg_nonpos.mpr hB.1.le).trans (not_le.mp ht').le, h.trans_lt hB.2.1⟩

variable {ι T X : Type} [Fintype ι] [AddCommGroup T] [Sites T] [AddCommGroup X]
variable {C : Stage} [C.Full] {V : C.Obj}

variable (A : Atlas T X V) (x : X) (p : Pack ι V.Cut) (D : Degree V.Cut)
  (hr : D.reg = (A.degree x).reg)
  (hd : ∀ Y, (A.degree x).reg Y →
    D.d Y = (A.degree x).d Y + ∑ i, p.w i * len (Y ⊓ p.U i))

include hr hd

private theorem bounds : D.Finite ∧ ∀ᶠ B in atTop, Taper D.probe B := by
  obtain ⟨lo,hi,d,h⟩ := A.total x
  apply probe_bounds D lo (hi + p.mass)
  · intro t ht
    refine .of_ge D.reg_top (D.call_le fun Y hY => ?_)
    rw [hr] at hY
    rw [hd Y hY, hd ⊤ (A.degree x).reg_top, A.d_band h, add_sub_right_comm,
      add_sub_right_comm d]
    refine add_le_add ?_ (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (len_mono (inf_le_inf_right _ le_top)) (p.nonneg _))
    linarith only [A.d_le_lo h hY le_top, mul_le_mul_of_nonneg_right ht
      (sub_nonneg.mpr (len_mono (show Y ≤ ⊤ from le_top)))]
  · intro t ht
    refine .of_ge D.reg_bot (D.call_le fun Y hY => ?_)
    rw [hr] at hY
    rw [hd Y hY, D.d_bot, len_bot, mul_zero, sub_self, sub_nonpos]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (len_nonneg _))
    rw [add_mul, Pack.mass, Finset.sum_mul]
    exact add_le_add (A.d_le_hi h hY le_top) (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (len_mono inf_le_left) (p.nonneg _))

variable [RandomEvalGap]

private theorem sampling [DecidableEq ι] (hf : D.Finite) :
    Sampling A x p D.probe := by
  let E := (A.degree x).penalize (.ofFamily p.w p.U)
  have hc : E.Closed := (A.degree_closed x).penalize _
  have hE : ∀ᵐ t : ℝ, DifferentiableAt ℝ E.call (t - p.mass) :=
    ae_iff.mpr ((E.countable_not_differentiableAt_call.preimage
      (show Function.Injective (· - p.mass) from fun _ _ h => sub_left_inj.mp h)).measure_zero _)
  have hD : ∀ᵐ t : ℝ, DifferentiableAt ℝ D.call t :=
    ae_iff.mpr (D.countable_not_differentiableAt_call.measure_zero _)
  filter_upwards [hE, hD] with t ht ht' d hlim ε hε
  have e (Y) (hY : (A.degree x).reg Y) :
      D.d Y - t * len Y = E.d Y - (t - p.mass) * len Y := by
    unfold E
    rw [hd Y hY, Degree.d_penalize _ hY, Penalty.ofFamily_cost, sub_mul, Pack.mass,
      Finset.sum_mul]
    simp_rw [fun i => max_eq_left (p.nonneg i), gap_eq, mul_sub, Finset.sum_sub_distrib]
    ring
  have ho := hc.opt_strict (t - p.mass)
  have ho' : D.Opt t (E.strict (t - p.mass)) := by
    refine .of_ge (by rw [hr]; exact ho.reg) (D.call_le fun Y hY => ?_)
    rw [hr] at hY
    rw [e Y hY, e _ ho.reg, ho.eq]
    exact E.le_call hY _
  rw [← hf.eq_cut_of_opt ho' ht']
  filter_upwards [A.eval_random x p.w p.U (t - p.mass) ht d
    (by simpa [N] using hlim) ε hε] with m hm H hH b
  exact hm (fun _ => H) (fun _ => hH) b

omit hr hd

public theorem variation (e : X → X → ℝ) (hrr : RR A A.degree e) :
    HasVariation A.degree e := by
  classical
  intro x y ι _ r w hw U hU D hr hd
  let p : Pack ι V.Cut := ⟨w,hw,r,U⟩
  obtain ⟨hf,ht⟩ := bounds A x p D hr hd
  obtain ⟨hreg,h⟩ := estimate A e hrr x y p hU D.probe (sampling A x p D hr hd hf)
    (by rw [hf.len_probe, hd ⊤ (A.degree x).reg_top]; simp only [top_inf_eq]; rfl)
    ht
  exact ⟨hreg, sub_le_iff_le_add.mp h⟩

end OAI.NumberTheory.BSD.C11.D.Surface
