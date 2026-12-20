module
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.StarTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.RectTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.AlgebraTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Task
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Comparison
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Net
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Exhaust
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.Pressure.CapMap
import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorRect
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Optimal
import OAI.NumberTheory.BSD.RADCOM.C08.Section.FocusTr

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Filter Profile Topology Sheet C08 OAI.NumberTheory.HeckeWeil.AR
universe u


section
set_option linter.unusedSectionVars false

variable [TensorPressureTheory] {W : Coh} [W.Core]

local instance : W.StarEst where
  left x y := x.cap_mul_le_left y
  right x y := y.cap_mul_le_right x
  loss f l h :=
    f.cap_loss ((Arr.map_le_iff_le_comap (h.trans (Arr.comap_le_full ..))).mpr h) l

variable [AlgebraTheory] [CoreTheory] [SectionTheory] [RectangleTheory] [W.Scaled]
variable {G : QGroup} {R : Rotor W G} [R.Law] [R.HasTapes] {T : Kernel W G}
variable (ht : T.Normal R)

/-! ## Restoring profiles -/

namespace KNet
variable {ι : Type u} [Fintype ι] {P Q : ι → Profile G} {N : KNet W G ι}

private def energy (N : KNet W G ι) (P : ι → Profile G) (t : ℝ) :=
  ∑ i, W.r (N.side i) * W.cap (N.tape i).obj ((N.tape i).ker (P i)) t

namespace Input
variable (h : N.Input R)
include h

private lemma loss (hpq : ∀ i, Q i ≤ P i) (z : Z G) (t : ℝ) :
    W.capAt z.R N.obj (N.kernel Q z) t - W.capAt z.R N.obj (N.kernel P z) t ≤
      N.energy Q t - N.energy P t + N.kFee / z.R := by
  apply le_of_mul_le_mul_left _ z.R_pos
  rw [mul_sub, W.mul_capAt z.R_pos.ne', W.mul_capAt z.R_pos.ne',
      mul_add, mul_div_cancel₀ _ z.R_pos.ne']
  let U i := (N.tape i).ker ((P i).rt z) * (W.η.ob (N.side i)).full
  have l i := (h.tape i).ker_anti (rt_mono (hpq i) z)
  have ub := Coh.cap_meets_loss (U := U) h.arrow
    (fun i => mul_le_mul_left (l i) _) (N.le_kernel_iff.mp le_rfl).2 (z.R * t)
  have le : meets (N.kernel Q z) (fun i => (N.arrow i).comap (U i)) ≤ N.kernel P z :=
    meets_mono (N.kernel_le ..) fun _ => le_rfl
  refine (sub_le_sub_left (h.mask.bundle.cap_mono le _) _).trans (ub.trans ?_)
  refine le_trans ?_ (add_le_add le_rfl h.sideFee_le)
  unfold energy sideFee
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  refine ((h.input i).core _).visible.toHost.cap_mul_loss
    (l i) (h.side i).reg_full (z.R*t) |>.trans ?_
  rw [← (h.input i).tr_ker, ← (h.input i).tr_ker,
      ((h.input i).core _).cap_tr, ((h.input i).core _).cap_tr,
      ← mul_sub, ← mul_sub, mul_left_comm]
  exact le_rfl

include ht

private lemma approx (hp : ∀ i, (P i).Lsc) (L : W.G.Cut) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : ι → Profile G, (∀ i, (Q i).Lsc) ∧ (∀ i, Q i ≪ₚ P i) ∧
      len (N.diag T L Q) < len (N.diag T L P) + ε ∧
      N.energy Q (len L) < N.energy P (len L) + ε := by
  choose q hq using fun i => (hp i).exhaust
  let Q n i := q i n
  have a := N.tendsto_diag (p := Q) T L P fun i =>
    (ht.diag (h.tape i)).tendsto (hq i).lsc (hq i).mono (hq i).pointwise
  have b : Tendsto (fun n => N.energy (Q n) (len L)) atTop (𝓝 (N.energy P (len L))) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ?_
    exact (h.tape i).neutral.bundle.tendsto_cap
      (((h.tape i).continuous_ker.tendsto _).comp (hq i).tendsto)
      (Eventually.of_forall fun n => (h.tape i).ker_anti ((hq i).below n).le)
      tendsto_const_nhds
  obtain ⟨n, ha, hb⟩ :=
    ((a.len.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))).and
      (b.eventually (gt_mem_nhds (lt_add_of_pos_right _ he)))).exists
  exact ⟨Q n, fun i => (hq i).lsc n, fun i => (hq i).below n, ha, hb⟩

private lemma restore {l : Filter (Z G)} {L : W.G.Cut}
    (hf : T.Focuses L l) (hp : ∀ i, (P i).Lsc)
    (htend : Tendsto (fun z => N.kFee / z.R) l (𝓝 0)) :
    Tendsto (fun z => W.capAt z.R N.obj (N.kernel P z) (len L)) l
      (𝓝 (len (N.diag T L P))) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have he' : 0 < ε/4 := by positivity
  obtain ⟨Q, hq, hpq, hr, hc⟩ := h.approx ht hp L he'
  have nn := N.mask.len_nonneg
  obtain ⟨δ, hd, b⟩ : ∃ δ, 0 < δ ∧ δ * len N.mask ≤ ε/4 :=
    ⟨_, div_pos he' (show 0 < len N.mask + 1 by positivity),
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (by positivity)).trans (div_mul_cancel₀ _ (by positivity)).le⟩
  obtain ⟨A, -, ha⟩ := ht.compare hf hp hq hpq hd
  have k := htend.const_mul A
  rw [mul_zero] at k
  filter_upwards [ha, k.eventually (gt_mem_nhds he'), htend.eventually (gt_mem_nhds he')]
    with z hz hu hv
  obtain ⟨h1, h2⟩ := hz h
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor
  · linarith only [h1, hr, b, hu, he]
  · linarith only [h.loss (fun i => (hpq i).le) z (len L), h2, hc, b, hu, hv]

end Input
end KNet

namespace Kernel.Normal
include ht

variable [OptimizerTheory]

private lemma unmasked (l : Filter (Z G)) : T.Focuses (W.η.ob T.obj).full l := by
  intro hp ε he
  obtain ⟨F, hF⟩ := ht.exists_focus (hp.trans_eq ht.rank_eq) 1 ε he
  refine ⟨F.mass, hF.mass_pos, Eventually.of_forall fun z => ⟨F.rt z, hF.tr_one ht.toInput z, mass_rt ..⟩⟩

private lemma masked {P : Profile G} (hp : P.Lsc) (hr : W.Reg T.obj (T.ker P)) :
    T.Focuses (T.ker P) (Filter.map Z.tau atTop) := by
  intro h ε he
  rw [ht.len_eq, lt_max_iff, or_iff_left (lt_irrefl _), sub_pos] at h
  obtain ⟨F, hF, late⟩ := ht.exists_focus_mask h hp hr 1 ε he
  refine ⟨F.mass, hF.mass_pos, eventually_map.mpr ?_⟩
  filter_upwards [late] with n hn
  refine ⟨F.rt (Z.tau n), ?_, mass_rt ..⟩
  simpa [ht.tr_ker, Z.tau_neg, rt_rt] using hn.tr ht.toInput (ht.core _) (Z.tau n)

private lemma spec : StarSpec.{u} T R where
  late {L} hl hr ι _ N hN P hP := by
    let := Fintype.ofFinite ι
    have t := hN.restore ht (ht.masked hl hr) hP
    rw [tendsto_map'_iff, tendsto_map'_iff] at t
    exact t (tendsto_const_nhds.div_atTop Real.tendsto_exp_atTop)
  clear {ι} _ N hN hc P hp z := by
    let := Fintype.ofFinite ι
    have c : N.kFee = 0 := by
      rw [KNet.kFee_of_neutral hc.mask.neutral hc.side, hc.mask.eq, neg_zero]
    have t := hN.restore ht (ht.unmasked (pure z)) hp (by simp only [c, zero_div]; exact tendsto_const_nhds)
    rw [show len (W.η.ob T.obj).full = T.width from ht.rank_eq] at t
    exact tendsto_nhds_unique (tendsto_pure_nhds ..) t
  uniform {ι} _ P Q hp hq hpq ε he := by
    let := Fintype.ofFinite ι
    obtain ⟨A, ha, h⟩ := ht.compare (ht.unmasked ⊤) hp hq hpq he
    rw [show len (W.η.ob T.obj).full = T.width from ht.rank_eq, eventually_top] at h
    refine ⟨A, ha, fun {N} hn hne hs z => ?_⟩
    simpa only [KNet.kFee_of_neutral hne hs, neg_div, mul_neg, sub_eq_add_neg] using h z hn

end Kernel.Normal
end

public theorem C08.starTheory [TensorPressureTheory]
    [AlgebraTheory] [CoreTheory] [SectionTheory] [RectangleTheory]
    [OptimizerTheory] :
    StarTheory.{u} where
  spec h := h.spec

end OAI.NumberTheory.BSD.RADCOM
