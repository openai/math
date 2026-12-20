module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.CalLaw
import OAI.NumberTheory.BSD.RADCOM.C07.A.FracCone
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cap
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Rank
import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Width
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
import OAI.NumberTheory.BSD.RADCOM.C07.E.Rectangle

/-!
# Calibration entries

For an admissible pair:

* affine rank via masked cut formula → two pure entries;
* extend the mixed entry from legal trials via Gram endpoint independence;
* calibrated quadratic charge via integration of squared distance.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseV

open Cones Sheet MeasureTheory Eul
open HMat (diagId)

namespace CalPair
variable {y : Finset ℕ} {B : Box} {i j k : ℕ} {e l : ℝ} {A : HMat ℕ}
  {G : QGroup} {U : Set (Z G)} (h : CalPair y B i j e l A)
include h

lemma i_mem : i ∈ y ∪ ({j} : Finset ℕ) := Finset.mem_union_left _ h.mem
omit h in lemma j_mem (_ : CalPair y B i j e l A) : j ∈ y ∪ ({j} : Finset ℕ) := by simp

lemma pos_i : 0 < A.diagonal i := h.dp.pos h.i_mem
lemma pos_j : 0 < A.diagonal j := h.dp.pos h.j_mem

lemma step {r : ℚ} (hk : k ∈ y ∪ ({j} : Finset ℕ)) (hr : 0 ≤ r) :
    CalPair y B i j e l (A + r • diagId {k}) := by
  have d k' : A.diagonal k' ≤ (A + r • diagId {k}).diagonal k' := by
    rw [HMat.diagonal_add]
    exact le_add_of_nonneg_right (HMat.diagonal_nonneg
      (smul_nonneg hr (HMat.diagId_nonneg _)) _)
  exact { h with
    dp := h.dp.step hk hr
    small := fun t ht => (h.small t ht).trans_le
      (cap_mono h.pos_i h.pos_j (d i) (d j) le_rfl) }

omit h in
lemma diag_step (r : ℚ) :
    (A + r • diagId {k}).diagonal i =
      A.diagonal i + if i = k then (r : ℝ) else 0 := by
  rw [← Rat.cast_smul_eq_qsmul ℝ, HMat.diagonal_add, HMat.diagonal_smul,
    HMat.diagonal_diagId]
  by_cases hi : i = k <;> simp [hi]

lemma step_prod {r : ℚ} (hk : k = i ∨ k = j) :
    ∏ m ∈ y.erase i, (A + r • diagId {k}).diagonal m =
      ∏ m ∈ y.erase i, A.diagonal m := by
  refine Finset.prod_congr rfl fun m hm => ?_
  have : m ≠ k := by
    obtain ⟨hmi,hmy⟩ := Finset.mem_erase.mp hm
    rcases hk with rfl | rfl
    · exact hmi
    · exact fun eq => h.fresh (eq ▸ hmy)
  rw [diag_step, ite_eq_right this, add_zero]

open Trials.Width Filter in
lemma exists_trial : ∃ (a b : ℚ) (q : Trials.Width), 0 ≤ a ∧ 0 ≤ b ∧ q.Legal B e l ∧
    A.diagonal i + a = q.a ∧ A.diagonal j + b = q.c := by
  obtain ⟨n, hn, hi, hj⟩ := ((eventually_diag_legal h.nonneg h.slope).and
    ((tendsto_diag.eventually (eventually_ge_atTop (A.diagonal i))).and
     (tendsto_diag.eventually (eventually_ge_atTop (A.diagonal j))))).exists
  rw [← diag_a] at hi
  rw [← diag_c] at hj
  obtain ⟨ri, hi'⟩ := h.dp.rat i
  obtain ⟨rj, hj'⟩ := h.dp.rat j
  refine ⟨(diag n).a - ri, (diag n).c - rj, _, sub_nonneg.mpr ?_, sub_nonneg.mpr ?_, hn, ?_, ?_⟩
  · exact_mod_cast hi'.le.trans hi
  · exact_mod_cast hj'.le.trans hj
  · simp [hi']
  · simp [hj']

lemma surplus_le {u : ℝ} (hu : 0 ≤ u) : max (e - l * u) 0 ≤ e :=
  max_le (sub_le_self _ (mul_nonneg (B.nuHi_pos.le.trans h.slope) hu)) h.nonneg

private lemma frac {t u : ℝ} (ht : t ∈ B.cc) (hu : 0 ≤ u) :
    A.diagonal i * A.diagonal j *
      (Event.coneConst {i} e l).frac (fun k => cap (A.diagonal k) (A.diagonal j)) (t,u) =
      A.diagonal i * (Real.exp t * Trials.D e l (t,u)) +
        A.diagonal j * Trials.D e l (t,u) := by
  have hp := cap_pos h.pos_i h.pos_j t
  unfold Event.coneConst
  rw [Event.frac_singleton (i := i) rfl hp]
  simp only [Trials.D, Cones.Test.price_const, Price.q, Price.surplus_const]
  rw [min_eq_right ((div_le_one hp).mpr ((h.surplus_le hu).trans (h.small t ht).le))]
  rw [div_eq_mul_inv _ (cap ..), cap_inv h.pos_i h.pos_j]
  field_simp [h.pos_i.ne', h.pos_j.ne']
  ring

private lemma integral_frac (I : Intensity G) (hu : MeasurableSet U) :
    A.diagonal i * A.diagonal j * (∫ x in (B.profile.piece U).hypo,
      (Event.coneConst {i} e l).frac (fun k => cap (A.diagonal k) (A.diagonal j))
        (x.1.t,x.2) ∂I.μ) =
      A.diagonal i * (∫ x in (B.profile.piece U).hypo, x.1.R * Trials.D e l (x.1.t,x.2) ∂I.μ)
      + A.diagonal j * ∫ x in (B.profile.piece U).hypo, Trials.D e l (x.1.t,x.2) ∂I.μ := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add]
  · refine setIntegral_congr_fun (Profile.measurableSet_hypo _) fun x hx => ?_
    rw [Profile.hypo_piece _ hu, Box.hypo_profile] at hx
    exact h.frac (Set.Ioo_subset_Icc_self hx.1.1) hx.1.2.1
  all_goals exact I.integrableOn_hypo _ (by fun_prop)

end CalPair

end OAI.NumberTheory.BSD.RADCOM.PhaseV

namespace OAI.NumberTheory.BSD.RADCOM.Tests.Good
open Sheet Eul

variable {T : Tower} [T.Laws] [Pen.Laws] [GramTheory]
  {C : Sheet} [C.Tensor] [C.Length] [C.Biexact] [C.Rectangle] [C.ProductLength]
    [C.Reg] [C.Linear KB] [C.Compatible KB]
  {F : Pen T C} {A : HMat ℕ} {Y : Tests T C}
  (hy : Y.Good) (hf : F.Fine)
include hy hf

lemma diagonal_forward {k} (hk : k ∈ F.supp) (ha : A ∈ F.dom)
    (hb : A + (1 : ℚ) • HMat.diagId {k} ∈ F.dom) :
    (F.gram Y Ob.rk A).diagonal k =
      (F.obj (A + (1 : ℚ) • HMat.diagId {k})).rk - (F.obj A).rk := by
  rw [eq_sub_iff_add_eq, add_comm, ← hf.ex.ep_rank ha, ← hf.ex.ep_rank hb,
    Pen.gram, ← (hy.rank_tensorial hf).gram_diag hy.test (hf.width ha).on hk, hy.ext_empty hf]
  simpa [QMat.sq_unitRow] using (hf.ex.shell_rank.eval_add_smul_sq (.unitRow k) A 1).symm

lemma move_first {i j} (hi : i ∈ F.supp) (hj : j ∈ F.supp) (ha : A ∈ F.dom) (r : ℚ) :
    F.gram Y Ob.rk (A + r • HMat.diagId {i}) i j = F.gram Y Ob.rk A i j := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact (hy.rank_tensorial hf).gram_endpoint_entry hy.test (hf.width ha).on hi hj _

lemma move_second {i j} (hi : i ∈ F.supp) (hj : j ∈ F.supp) (ha : A ∈ F.dom) (r : ℚ) :
    F.gram Y Ob.rk (A + r • HMat.diagId {j}) i j = F.gram Y Ob.rk A i j := by
  simpa only [HMat.star_apply] using congrArg star (hy.move_first hf hj hi ha r)

end OAI.NumberTheory.BSD.RADCOM.Tests.Good

namespace OAI.NumberTheory.BSD.RADCOM.PhaseV
open Sheet MeasureTheory Eul

variable [MaskTheory] {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.TorComplete] {P : GoodSet} [W.RRegular P]
  {G} {v : PhaseV T W P G} {y c K} {Y : Tests T W.N}
  {B i j e l A U}
  (pair : CalPair y B i j e l A)
  (hv : v.Valid y c K) (hm : v.Masks y) (good : ∀ p ∈ P, T.E.Good p)
  (hy : Y.Good) (hU : MeasurableSet (U : Set (Z G))) (w : ℝ)

include hv

omit [T.Laws] [T.Levels] [MaskTheory] [W.TorComplete] in
lemma calQ_supp : (v.calQ B w i j e l U).supp = y ∪ {j} := by
  rw [← hv.y_eq]
  rfl

include hm good

section
include pair hU

lemma CalPair.rank_affine :
    ((v.calQ B w i j e l U).obj A).rk =
      (c * ∏ k ∈ y.erase i, A.diagonal k) *
      (A.diagonal i * (∫ x in (B.profile.piece U).hypo, x.1.R * Trials.D e l (x.1.t,x.2)
        ∂v.intensity.μ) +
       A.diagonal j * ∫ x in (B.profile.piece U).hypo, Trials.D e l (x.1.t,x.2) ∂v.intensity.μ) := by
  refine ((pair.masked hv hm good hU).rank pair.dp w).trans ?_
  rw [← pair.integral_frac v.intensity hU, ← mul_assoc, ← mul_assoc,
    mul_assoc c _ (A.diagonal i), Finset.prod_erase_mul _ _ pair.mem,
    Finset.prod_union pair.room.disjoint, Finset.prod_singleton]
  rw [← mul_assoc c]
  rfl

end

variable [Pen.Laws] [GramTheory]
include hy

include pair hU in
theorem CalPair.entries : v.PureEntries Y y c B w i j e l U A := by
  have hy' := hy.good_g
  have hf := pair.fine hv hm good hU w
  have ha := pair.mem_q hv w U
  refine ⟨hy'.gram_nonneg hf ha, ?_, ?_⟩
  · have step := pair.step pair.i_mem (r := 1) zero_le_one
    have hi : i ∈ (v.calQ B w i j e l U).supp := by rw [calQ_supp hv]; exact pair.i_mem
    rw [calGram, hy'.diagonal_forward hf hi ha (step.mem_q hv w U), step.rank_affine hv hm good hU,
      pair.rank_affine hv hm good hU, pair.step_prod (.inl rfl), diag_step, diag_step]
    rw [ite_eq_left rfl, ite_eq_right pair.ne.symm, Rat.cast_one]
    ring
  · have step := pair.step pair.j_mem (r := 1) zero_le_one
    have hj : j ∈ (v.calQ B w i j e l U).supp := by rw [calQ_supp hv]; exact pair.j_mem
    rw [calGram, hy'.diagonal_forward hf hj ha (step.mem_q hv w U), step.rank_affine hv hm good hU,
      pair.rank_affine hv hm good hU, pair.step_prod (.inr rfl), diag_step, diag_step]
    rw [ite_eq_right pair.ne, ite_eq_left rfl, Rat.cast_one]
    ring

open CalPair in
theorem TrialCalibration.extend (cal : v.TrialCalibration Y y c) :
    v.Calibration Y y c := by
  constructor
  intro B i j e l A U pair hU w
  obtain ⟨a,b,q,ha,hb,hq,hi,hj⟩ := pair.exists_trial
  have first := pair.step pair.i_mem ha
  have both := first.step first.j_mem hb
  have big := cal.cross both q hq
    (by rw [diag_step,diag_step,ite_eq_right pair.ne,ite_eq_left rfl,add_zero,hi])
    (by rw [diag_step,diag_step,ite_eq_right pair.ne.symm,ite_eq_left rfl,add_zero,hj]) hU w
  rw [first.step_prod (.inr rfl), pair.step_prod (.inl rfl)] at big
  have hy' := hy.good_g
  have hf := pair.fine hv hm good hU w
  have hi' : i ∈ (v.calQ B w i j e l U).supp := by rw [calQ_supp hv]; exact pair.i_mem
  have hj' : j ∈ (v.calQ B w i j e l U).supp := by rw [calQ_supp hv]; exact pair.j_mem
  rw [calGram, ← hy'.move_first hf hi' hj' (pair.mem_q hv w U) a,
    ← hy'.move_second hf hi' hj' (first.mem_q hv w U) b]
  exact big

end OAI.NumberTheory.BSD.RADCOM.PhaseV

namespace OAI.NumberTheory.BSD.RADCOM.PhaseV
open scoped Quaternion RealInnerProductSpace
open MeasureTheory
open QMat (unitRow scalar)

private lemma pair_form (A : HMat ℕ) (s : ℍ) (i j : ℕ) :
    A.quad (unitRow i - scalar s * unitRow j).adj =
      A.diagonal i - 2 * ⟪s, A i j⟫ + ‖s‖ ^ 2 * A.diagonal j := by
  rw [← A.rowPair_self_re]
  simp only [HMat.rowPair_sub_left, HMat.rowPair_sub_right, HMat.rowPair_scalar_mul_left,
    HMat.rowPair_scalar_mul_right, HMat.rowPair_unitRow]

  have he : s * A j j = A.diagonal j • s := by
    rw [Algebra.smul_def, Algebra.commutes, ← A.coe_diagonal]
    rfl
  rw [sub_mul, he, ← A.star_apply i j, Quaternion.re_sub, Quaternion.re_sub, Quaternion.re_sub,
    ← Quaternion.inner_def, ← Quaternion.inner_def, real_inner_comm (A i j),
    ← Quaternion.inner_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
  change A.diagonal i - _ - _ = _
  ring

variable {G : QGroup}

private lemma mean_sq (I : Intensity G) (P : Profile G) (e l : ℝ) (s : ℍ) :
    (∫ x in P.hypo, Trials.D e l (x.1.t,x.2) * dist x.1.s s ^ 2 ∂I.μ) =
      (∫ x in P.hypo, x.1.R * Trials.D e l (x.1.t,x.2) ∂I.μ)
        - 2 * ⟪s, ∫ x in P.hypo, Trials.D e l (x.1.t,x.2) • x.1.s ∂I.μ⟫
        + ‖s‖ ^ 2 * ∫ x in P.hypo, Trials.D e l (x.1.t,x.2) ∂I.μ := by
  have hi : IntegrableOn (fun x => Trials.D e l (x.1.t,x.2) • x.1.s) P.hypo I.μ :=
    (ContinuousOn.integrableOn_compact P.isCompact_closure_hypo (by fun_prop)).mono_set subset_closure
  rw [← integral_inner hi, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub, ← integral_add]
  · refine setIntegral_congr_fun P.measurableSet_hypo fun x hx => ?_
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right, Z.norm_s_sq, real_inner_comm s]
    ring
  all_goals exact I.integrableOn_hypo _ (by fun_prop)

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
  {v : PhaseV T W P G} {y c} {Y : Tests T W.N}
  {B i j e l A U} (pair : CalPair y B i j e l A) {w : ℝ}
  (cal : v.Calibration Y y c) (entries : v.PureEntries Y y c B w i j e l U A)
  (hU : MeasurableSet U)
include pair cal entries hU

theorem CalPair.charge (s : ℍ) :
    (v.calGram Y B w i j e l U A).quad (unitRow i - scalar s * unitRow j).adj =
      (c * ∏ k ∈ y.erase i, A.diagonal k) * ∫ x in (B.profile.piece U).hypo,
        Trials.D e l (x.1.t,x.2) * dist x.1.s s ^ 2 ∂v.intensity.μ := by
  rw [pair_form, entries.left, entries.right, cal.cross pair hU, real_inner_smul_right, mean_sq]
  ring

theorem CalPair.charge_le (hc : 0 ≤ c) {d : ℝ} (hd : 0 ≤ d) (s : ℍ) (ε : ℝ)
    (h : ∀ z ∈ B.strip, z ∈ U → dist z.s s ≤ ε) :
    (d • v.calGram Y B w i j e l U A).quad (unitRow i - scalar s * unitRow j).adj ≤
      (d * (c * ∏ k ∈ y.erase i, A.diagonal k) * (e / B.nuLo)) *
        ε ^ 2 * v.intensity.m (B.profile.piece U) := by
  have hprod := Finset.prod_nonneg (s := y.erase i)
    fun k hk => (pair.dp.pos (Finset.mem_union_left _ (Finset.mem_of_mem_erase hk))).le
  rw [HMat.smul_quad, pair.charge cal entries hU, ← mul_assoc]
  calc
    _ ≤ (d * (c * ∏ k ∈ y.erase i, A.diagonal k)) *
        ∫ _x in (B.profile.piece U).hypo, e / B.nuLo * ε ^ 2 ∂v.intensity.μ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hd (mul_nonneg hc hprod))
      refine setIntegral_mono_on (v.intensity.integrableOn_hypo _ (by fun_prop))
        (v.intensity.integrableOn_hypo _ continuous_const) (Profile.measurableSet_hypo _) ?_
      intro x hx
      rw [Profile.hypo_piece _ hU, Box.hypo_profile] at hx
      refine mul_le_mul ?_ (pow_le_pow_left₀ dist_nonneg (h _ hx.1.1 hx.2) _) (sq_nonneg _)
        (div_nonneg pair.nonneg B.nuLo_pos.le)
      exact div_le_div₀ pair.nonneg (pair.surplus_le hx.1.2.1) B.nuLo_pos
        (Band.nuLo_lt_R _ hx.1.1).le
    _ = _ := by rw [setIntegral_const, smul_eq_mul, Intensity.m]; ring

end OAI.NumberTheory.BSD.RADCOM.PhaseV
