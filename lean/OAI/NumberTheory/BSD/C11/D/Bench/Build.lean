module

public import OAI.NumberTheory.BSD.C11.D.Bench.Spec
public import OAI.NumberTheory.BSD.C05.Energy.Grad.API
import OAI.NumberTheory.BSD.C11.D.Bench.Valid
import OAI.NumberTheory.BSD.C05.Initial.Install
import OAI.NumberTheory.BSD.C05.Initial.Pooled
import OAI.NumberTheory.BSD.C05.Flags.SectorTransfer
import OAI.NumberTheory.BSD.C05.Sep.Query
import OAI.NumberTheory.BSD.C05.Frame.Basic
import OAI.NumberTheory.BSD.C11.B.Moment

/-!
# Checking the frame hypotheses

Two covariance bounds apply to the trace test:
* small one-sided slope on the entire joint flag space (test on simple flags),
* lower bound on a good initial flag, about which we arrange the opening.

Frame approximation uses exactly the centered moment calculations
of sector (B).
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness

private lemma Simple.spread_sum {L : Type*} [RankLat L] {ι : Type*} {x : F L}
    (hx : Simple x) (s : Finset ι) (f : ι → L → ℝ) (hf : ∀ i, f i ⊥ = 0) :
    spread (fun u => ∑ i ∈ s, f i u) x = ∑ i ∈ s, spread (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spread, layer]
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    rw [hx.spread_add (hf i) (by simp [hf]), ih]

end OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD
open Paints QHerm GFrame ShaFiniteness

namespace C11.Initial
open D

variable {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol]
  {k : Initial C} {β : Set.Ioc (0:ℝ) 1}
  {σ : C.KLin Kalg} {a K ε : ℝ}

namespace Good
variable (h : k.Good σ a β K ε)
include h

private lemma simple : (k.joint β).Simple k.F :=
  ⟨h.seed.simple, fun t => (k.reg_joint β _).mpr ⟨h.seed.reg t, fun x => h.dreg x t⟩⟩

private lemma ample (ha : 1 ≤ a) : 1 / 40 ≤ Table.amplitude k.q :=
  (div_le_div_of_nonneg_right ha (by norm_num : (0:ℝ) ≤ 40)).trans h.amp

/-! ## Covariance -/

variable [AtlasGap] [MatrixGap] [JoinGap] [GradeTheory]

private lemma htrace (ha : 1 ≤ a) {F} (hf : (k.joint β).Simple F) :
    h.validBench.bench.trace false ⬝ₘ (k.joint β).spread F = k.tab.htrace k.q k.h F := by
  rw [Bench.trace_eq_sum, Paint.dot_sum_left]
  have e (z) : h.validBench.bench.test false z ⬝ₘ (k.joint β).spread F =
      spread (k.h.probe (k.probeH z)).d F := by
    rw [ValidBench.test_eq, test_false, ← MatrixDegree.spread_view _
      hf.regular.int (k.htest_nonneg _ _)]
    exact (h.h_part _).toPart.spread (hf.regular.view (k.htest_nonneg _ _))
  simp_rw [e]
  rw [Table.htrace, ← hf.simple.spread_sum _ _ (fun _ => Degree.d_bot _),
    ← hf.simple.spread_sum _ _ (fun _ => Degree.d_bot _), ← spread_mul]
  congr 1
  funext A
  simp only [QDegree.d_probe]
  exact k.tab.sum_eval_hprobe_stdPair k.q
    ((by norm_num : (0:ℝ) < 1 / 40).trans_le (h.ample ha)) _

private lemma dtrace {F} (hf : (k.joint β).Regular F) :
    h.validBench.bench.trace true ⬝ₘ (k.joint β).spread F = k.dtrace F := by
  rw [Bench.trace_eq_sum, Paint.dot_sum_left, Initial.dtrace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun (i : k.tab.Both) _ => ?_
  rw [ValidBench.test_eq]
  change (k.palette β).probe true (k.probeD (stdPair i)) ⬝ₘ _ = _
  rw [probeD, k.tab.dprobe_stdPair, Paint.probe_smul, Paint.dot_smul_left, mul_pow,
    Table.orient_sq, mul_one,
    ← show rvec (Pi.single i 1) = Pi.single i 1 by rw [rvec_single, Int.cast_one]]
  have hp := (k.palette β).probe_nonneg true (rvec (Pi.single i 1))
  rw [← MatrixDegree.spread_view _ hf.int hp]
  exact congrArg (_ * ·) ((h.d_general (fun _ => Pencil.lines_q_single ..)).toPart.spread
    (hf.view hp))

omit [MatrixGap] [JoinGap] [GradeTheory] in
private lemma dtrace_nonpos {F} (hf : (k.joint β).Simple F) : k.dtrace F ≤ 0 := by
  refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (Finset.sum_nonpos fun i _ => ?_)
  have he : ∀ s, k.lines.q s (Pi.single i 1) = 0 :=
    fun s => Pencil.lines_q_single ..
  rw [spread_eq_integral (h.d_top he)]
  refine MeasureTheory.integral_nonpos fun t => ?_
  simpa using k.g.degree_d_le h.lines (x := Pi.single i 1) (hi := 0)
    (by simp [he]) (((k.reg_joint β _).mp (hf.reg t)).2 _)

private lemma trace (ha : 1 ≤ a) {F} (hf : (k.joint β).Simple F) :
    h.validBench.bench.K ⬝ₘ (k.joint β).spread F =
      k.tab.htrace k.q k.h F + k.dtrace F := by
  rw [Bench.K, Paint.dot_add_left, h.htrace ha hf, h.dtrace hf.regular]

private lemma slope (ha : 1 ≤ a) :
    size (h.validBench.bench.toStudio.G h.validBench.bench.K) ≤ ε := by
  refine ((MatrixDegree.ok_size_le_iff _
    (bare_nonneg h.validBench.bench.K_nonneg) h.eps).mpr ?_).2
  intro F hf
  rw [MatrixDegree.eval_bare, h.trace ha hf]
  exact (add_le_of_nonpos_right (h.dtrace_nonpos hf)).trans
    (h.htrace_upper hf.simple (fun t => ((k.reg_joint β _).mp (hf.reg t)).1))

private lemma lower (ha : 1 ≤ a) :
    -(ε + ε) * √k.n ≤ h.validBench.bench.toStudio.D k.F h.validBench.bench.K := by
  rw [Studio.D_eq, h.trace ha h.simple, neg_mul, add_mul, neg_add]
  exact add_le_add h.seed.lower h.dtrace_lower

/-! ## Opening -/

section
omit [AtlasGap] [MatrixGap] [JoinGap] [GradeTheory]
open Stage.Obj

private lemma transfer :
    k.g.blocks.Transfers k.split.hom.map (sectors k.lanes) := by
  intro i
  rw [k.g.blocks_block]
  exact (h.split_sector {i}).trans ((sectors _).mask_singleton i)

private lemma pooled :
    (k.n : ℝ) / K ≤ k.g.blocks.pooled k.n k.tab.π k.F := by
  have e := h.transfer.pooled k.split.embed k.F k.n k.tab.π
  rw [one_mul] at e
  exact h.seed.pooled.trans_eq e

private lemma distance {κ : Type} [Fintype κ] [LinearOrder κ]
    (y : Bits k.tab.P) (r : Bits k.tab.P → κ) :
    dist k.F ((k.g.blocks.coarsen fun s => r (y ∘ k.tab.π s)).grF k.F)
    ≤ 8 * √K := by
  have := σ.toScalars.rational_of_charZero
  let p s := r (y ∘ k.tab.π s)
  have e : k.split.mapF ((k.g.blocks.coarsen p).grF k.F) =
      ((sectors k.lanes).coarsen p).grF (k.split.mapF k.F) :=
    (h.transfer.coarsen k.split.embed p).grF k.split.embed _
  rw [← k.split.dist_mapF, e]
  exact (dist_query_le k.tab.π y r _).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h.seed.cost) (by norm_num))

end

private lemma opening (ha : 1 ≤ a) (hK : 1 ≤ K) {δ} (hd : ε + ε ≤ δ) :
    h.validBench.bench.HasOpening (1 / (3 * K)) (max K (8 * √K)) δ := by
  have hK' : 0 ≤ K := le_trans zero_le_one hK
  have hn : 0 < √(k.n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h.n_pos)
  refine ⟨_, hn, k.F, h.simple.regular, ?_, ?_, ?_⟩
  · have hc := h.seed.cap.size_le_sqrt_total_mul (mul_nonneg hK' hn.le)
    rw [h.total_eq, Real.sqrt_one, one_mul] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hn.le)
  · exact (mul_le_mul_of_nonneg_right (neg_le_neg hd) hn.le).trans (h.lower ha)
  · refine Opening.of_pooled (b := k.g.blocks) (π := k.tab.π)
      h.total_eq h.n_pos ?_ ?_ ?_
    · exact fun z => ⟨_, fun i => (Table.c_apply k.tab z.1 z.2 i).trans (sub_eq_add_neg ..)⟩
    · exact le_trans (le_of_eq (by ring)) h.pooled
    · intro κ fin lin y r
      constructor
      · exact (h.simple.grF _ (MatrixDegree.reg_coarsen _ _ _ h.validBench.block.reg)).regular
      · exact (h.distance y r).trans (le_max_right ..)

/-! ## Errors read on the initial table -/

local notation "B" => h.validBench.bench

private lemma errR_false (z) :
    wnorm (B).w ((B).errR false z) ^ 2 = k.tab.errRh k.q z := rfl

private lemma errR_true (z) : wnorm (B).w ((B).errR true z) ^ 2 = 0 := by
  rw [Bench.errR, ValidBench.r_true, sub_self, wnorm_zero]; norm_num

private lemma errFF (hb : β.val = a⁻¹) (z u) :
    |(B).errE false false z u| = k.tab.errEuler k.q z u a k.debit := by
  rw [Bench.errE, ValidBench.h_e, eH, h.euler_eq, Bench.k, ite_eq_left rfl,
    ValidBench.kappa_false, hb]
  rfl

private lemma errFT (z u) :
    |(B).errE false true z u| = k.tab.errMixed k.q z u := by
  rw [Bench.errE, Bench.k, ite_eq_right (by decide), zero_mul, sub_zero]
  exact congrArg (fun e => |e - wdot (B).w ((B).c z) ((B).c u)|) (h.euler_cross z u)

private lemma errTF (z u) :
    |(B).errE true false z u| = k.tab.errMixed k.q u z := by
  rw [Bench.errE, Bench.k, ite_eq_right (by decide), zero_mul, sub_zero, Studio.e_symm,
    wdot_comm]
  exact congrArg (fun e => |e - wdot (B).w ((B).c u) ((B).c z)|) (h.euler_cross u z)

private lemma errTT (z u) : |(B).errE true true z u| = 0 := by
  rw [Bench.errE, Bench.k, ite_eq_left rfl, Bench.κ_true, one_mul,
    abs_eq_zero, sub_eq_zero]
  exact h.euler_true _ _

end Good
end C11.Initial

namespace GFrame.Bench

private lemma errR_nonneg (B : Bench) (b) (m : ℕ) (s : Pair (Fin m)) :
    0 ≤ av (cols B.ι m) (fun F => wnorm B.w (B.errR b (run F s)) ^ 2) :=
  av_nonneg (fun _ => sq_nonneg _)

private lemma errE_nonneg (B : Bench) (b b') (m : ℕ) (s t : Pair (Fin m)) :
    0 ≤ av (cols B.ι m) (fun F => |B.errE b b' (run F s) (run F t)|) :=
  av_nonneg (fun _ => abs_nonneg _)

end GFrame.Bench

namespace C11
open D Filter Topology

/-! ## Along a series -/

namespace InitialSeries.Good

variable {M : ℕ → Stage} [∀ i, (M i).Full] [∀ i, (M i).Tensor]
  [∀ i, (M i).TensorFlat] [∀ i, (M i).TensorVol]
  {S : InitialSeries M} {σ a β} (h : S.Good σ a β)
include h

private lemma estimate {m} (s t : Pair (Fin m)) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      let k := S.stage n
      av (cols k.tab.P m) (fun F => k.tab.errRh k.q (run F s)) ≤ f n ∧
      av (cols k.tab.P m) (fun F => k.tab.errMixed k.q (run F s) (run F t)) ≤ f n ∧
      av (cols k.tab.P m) (fun F => k.tab.errEuler k.q (run F s) (run F t) a k.debit) ≤ f n := by
  obtain ⟨C,-,hC⟩ := Table.frame_error s t
  refine ⟨fun n => C * √(S.err n), by simpa using h.tendsto_err.sqrt.const_mul C, ?_⟩
  filter_upwards [h.tendsto_err.eventually_le_const zero_lt_one] with n hn
  exact hC _ _ ((h.stage n).ample h.a) _ _ _
    h.a (h.stage n).debit.1 (h.stage n).debit.2 (h.stage n).loss hn

variable [AtlasGap] [MatrixGap] [JoinGap] [GradeTheory]

private lemma approx : Approx (fun n => (h.stage n).validBench.bench) where
  errR b m s := by
    cases b
    · obtain ⟨f,hf,he⟩ := h.estimate s s
      refine squeeze_zero' (.of_forall fun n => Bench.errR_nonneg ..) (he.mono fun n hn => ?_) hf
      simp only [(h.stage n).errR_false]
      exact hn.1
    · simp only [fun n => (h.stage n).errR_true, av_zero]
      exact tendsto_const_nhds
  errE b b' m s t := by
    cases b <;> cases b'
    · obtain ⟨f,hf,he⟩ := h.estimate s t
      refine squeeze_zero' (.of_forall fun n => Bench.errE_nonneg ..) (he.mono fun n hn => ?_) hf
      simp only [(h.stage n).errFF h.beta]
      exact hn.2.2
    · obtain ⟨f,hf,he⟩ := h.estimate s t
      refine squeeze_zero' (.of_forall fun n => Bench.errE_nonneg ..) (he.mono fun n hn => ?_) hf
      simp only [(h.stage n).errFT]
      exact hn.2.1
    · obtain ⟨f,hf,he⟩ := h.estimate t s
      refine squeeze_zero' (.of_forall fun n => Bench.errE_nonneg ..) (he.mono fun n hn => ?_) hf
      simp only [(h.stage n).errTF]
      exact hn.2.1
    · simp only [fun n => (h.stage n).errTT, av_zero]
      exact tendsto_const_nhds

private lemma inputs : Inputs (fun n => (h.stage n).validBench.bench) where
  params := ⟨β, fun _ => Initial.ValidBench.kappa_false _⟩
  approx := h.approx
  second := .of_forall fun n => (S.stage n).tab.av_cpair_sq_le
  slope := squeeze_zero (fun _ => size_nonneg _) (fun n => (h.stage n).slope h.a) h.tendsto_err
  gap := by
    have hK : 0 < S.K := zero_lt_one.trans_le h.bound
    refine ⟨1 / (3 * S.K), by positivity,
      max S.K (8 * √S.K), hK.trans_le (le_max_left ..), fun δ hd => ?_⟩
    have he := h.tendsto_err.add h.tendsto_err
    rw [add_zero] at he
    filter_upwards [he.eventually_le_const hd] with n hn
    exact (h.stage n).opening h.a h.bound hn

end InitialSeries.Good

public theorem buildBench [AtlasGap] [MatrixGap] [JoinGap] [GradeTheory] :
    BuildBench where
  valid h := ⟨fun n => (h.stage n).validBench, h.inputs⟩

end C11
end OAI.NumberTheory.BSD
