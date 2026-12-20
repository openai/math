module

public import OAI.NumberTheory.BSD.C11.D.Bench.Spec
public import OAI.NumberTheory.BSD.C05.Energy.Grad.API
import OAI.NumberTheory.BSD.C11.B.DyeClosed

/-!
# Validity of the frame experiment

Apply Joint to the arithmetic (false) and section (true) degrees.
Center and read lane rates. The true lane rates on tests give the
centered permutation charges exactly.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open Paints QHerm GFrame ShaFiniteness HeckeWeil.AR

namespace Paints.MatrixDegree
variable {L : Type*} [RankLat L] {P : Paint} {D : MatrixDegree P L}

private lemma closedCenter (h : D.Closed) : D.center.Closed := by
  rw [closed_iff_view_pd] at *
  intro X hX
  rw [D.view_center hX.nonneg]
  exact (h X hX).center

private lemma callCenter {X} (hX : 0 ≤ X) {E : Degree L}
    (h : (D.view X).CallPart E) (he : E.d ⊤ = 0) :
    (D.center.view X).CallPart E := by
  rw [D.view_center hX, Degree.center, Degree.mean, h.d (D.view X).reg_top, he,
    zero_div, neg_zero, (show (D.view X).shift 0 = (D.view X) from
      Degree.ext _ _ (fun _ => Iff.rfl) (fun _ hx => by
        rw [Degree.d_shift (D.view X) hx, zero_mul, add_zero]))]
  exact h

variable {S : Type*} [Fintype S] {b : Blocks L S}

lemma BlockRates.center {r} (h : D.BlockRates b r) :
    D.center.BlockRates b (fun s => r s - D.mean) where
  reg := h.reg
  rate s := by rw [D.d_center (h.reg s), h.rate, smul_sub]
  top := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← h.top, ← Finset.sum_smul]
    rw [b.mass, D.total_smul_mean, sub_self, D.d_center_top]

lemma BlockRates.duo {ι κ : Type} [Fintype ι] [Fintype κ]
    {k m : Set.Ioc (0:ℝ) 1}
    {H : MatrixDegree (Paint.mono ι k) L} {D : MatrixDegree (Paint.mono κ m) L}
    {r l} (h : H.BlockRates b r) (g : D.BlockRates b l) :
    (H.duo D).BlockRates b (fun s => Paint.zip (r s) (l s)) where
  reg s := ⟨h.reg s, g.reg s⟩
  rate s := by rw [H.d_duo _ ⟨h.reg s,g.reg s⟩, h.rate, g.rate, Paint.zip_smul]
  top := by
    rw [H.d_duo _ (H.duo D).reg_top, h.top, g.top]
    apply Paint.eq_of_tap
    rintro (_ | _) <;>
      simp only [map_sum, map_smul, Paint.tap_zip_false, Paint.tap_zip_true]

end Paints.MatrixDegree

namespace C11.Initial
open D

variable {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol]
  {k : Initial C} {β : Set.Ioc (0:ℝ) 1}
  {σ : C.KLin Kalg} {a K ε : ℝ}

namespace Good
variable (h : k.Good σ a β K ε)
include h

lemma mass (s) : len (k.g.blocks.block s) = k.w s := by
  rw [Display.blocks_block, h.len_lane]

lemma total_eq : total k.X.Cut = 1 := h.vol_X

/-! ## Applying Joint -/

lemma host :
    k.g.Host (k.h.real β) (k.eH.asEuler β) (k.rateH β) where
  closed := (h.blue.closed (.one ..) (.one _)).real β
  ei := by
    have hh := h.blue.bonus (.one ..) (.one _)
    rw [Slate.euler_one] at hh
    exact hh.ei
  block := by
    have rate s :
        (k.h.real β).d (k.g.blocks.block s) =
        len (k.g.blocks.block s) • k.rateH β s := by
      rw [h.mass, k.h.d_real, k.g.blocks_block, h.lane_degree, map_smul]
      rfl
    refine ⟨fun s => by rw [k.g.blocks_block]; exact h.lane_reg s, rate, ?_⟩
    simp only [← rate]
    simp only [QDegree.d_real, h.lane_top, k.g.blocks_block, map_sum]
  acts X hX := by
    rw [k.h.view_real hX]
    refine ⟨k.slate.base.scalar _ (wash_nonneg hX), rfl, fun z => ?_, fun z => ?_⟩
    · exact (h.integral.one.rho z).scalar _ _
    · exact (h.integral.one.shift z).scalar _ _

lemma valid_section [MatrixGap] : k.g.ValidMatrix k.lines :=
  MatrixGap.valid _ h.lines

lemma joined [JoinGap] :
    k.g.Joined (k.h.real β) (k.eH.asEuler β) (k.rateH β) k.lines :=
  JoinGap.joined h.host h.lines

lemma closed [MatrixGap] : (k.joint β).Closed :=
  MatrixDegree.closedCenter (h.host.closed.duo h.valid_section.closed)

section Center
variable [MatrixGap]

private lemma block_raw :
    ((k.h.real β).duo k.sectM).BlockRates k.g.blocks
      (fun s => Paint.zip (k.rateH β s) (k.lines.rate s)) :=
  h.host.block.duo h.valid_section.block.toBlockRates

private lemma topD : k.sectM.d ⊤ = k.tab.sched.wt.avg k.lines.rate := by
  have ht : k.sectM.d ⊤ = _ := h.valid_section.block.top
  rw [ht, StrongArtin.Marked.Law.avg_univ]
  simp only [h.mass]

private lemma mean_raw :
    ((k.h.real β).duo k.sectM).mean =
      Paint.zip 0 (k.tab.sched.wt.avg k.lines.rate) := by
  rw [MatrixDegree.mean, h.total_eq, inv_one, one_smul,
    MatrixDegree.d_duo _ _ (MatrixDegree.reg_top _), QDegree.d_real, h.h_top, map_zero, h.topD]

lemma block : (k.joint β).BlockRates k.g.blocks (k.rates β) := by
  have hr : k.rates β = fun s =>
      Paint.zip (k.rateH β s) (k.lines.rate s) - ((k.h.real β).duo k.sectM).mean := by
    funext s
    rw [h.mean_raw, ← Paint.zip_sub, sub_zero]
    rfl
  rw [hr]; exact h.block_raw.center

lemma ei [JoinGap] [GradeTheory] : (k.joint β).EI (k.euler β) := by
  have he := h.joined.ei.center
  rw [show k.g.laneWeight = k.w from funext h.mass, h.total_eq] at he
  change (k.joint β).EI (Paint.jointEuler (k.eH.asEuler β) k.w (k.rateH β)
    (fun s => k.lines.rate s - k.tab.sched.wt.avg k.lines.rate))
  rw [Paint.jointEuler_center_right]
  · rw [← h.mean_raw, k.sum_w]; exact he
  · rw [k.sum_w.trans h.total_eq.symm, ← h.mean_raw, MatrixDegree.total_smul_mean, h.block_raw.top]
    simp only [h.mass]

end Center

/-! ## Both blocks see the same charge (up to the initial arithmetic error) -/

lemma probeD_rate (z s) :
    (inkD k.tab.Both).probe () (k.probeD z) ⬝ₘ k.lines.rate s =
      Sep.permBilin (k.tab.π s) z.1 z.2 := by
  rw [Paint.probe_dot]
  apply Table.quad_dprobe
  all_goals
    intro i j
    rw [h.lines.rate_apply, Initial.lines, Pencil.lines_slope]
  · rw [Pencil.ZMatrix_apply_LL, Int.cast_zero]
  · rw [Pencil.ZMatrix_apply_RR, Int.cast_zero]
  · rw [Pencil.ZMatrix_apply_LR, Table.orient_eq_sign]
    split <;> simp

lemma probeD_rateD (z s) :
    (inkD k.tab.Both).probe () (k.probeD z) ⬝ₘ k.rateD s =
      k.tab.cpair z s := by
  let P := inkD k.tab.Both
  let L := (P.dotL.right (P.probe () (k.probeD z))).toLinearMap
  change L (k.tab.sched.wt.demean k.lines.rate s) = _
  rw [← StrongArtin.Marked.Law.demean_map_linear, show (fun s => L (k.lines.rate s)) = _
    from funext (h.probeD_rate z)]
  rfl

lemma mixD_rateD (z u s) :
    (inkD k.tab.Both).mix () (k.probeD z) (k.probeD u) ⬝ₘ k.rateD s =
      k.tab.cpol z u s := by
  simp only [Paint.mix, ← map_add, Paint.dot_smul_left,
    Paint.dot_sub_left, h.probeD_rateD]
  simp only [Table.cpair, Prod.fst_add, Prod.snd_add,
    Table.cpol, map_add, LinearMap.add_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit h [C.TensorFlat] [C.TensorVol] in
lemma probeH_rateH (z s) :
    (qPaint k.tab.Ax β).probe () (QCol.realEquiv (k.probeH z)) ⬝ₘ k.rateH β s =
      k.tab.rh k.q z s :=
  QHerm.probe_dot_dye ..

lemma eval (b z s) :
    k.test β b z ⬝ₘ k.rates β s = k.scores b z s := by
  rw [test, ← Paint.pour_probe, Paint.pour_dot]
  cases b
  · exact probeH_rateH z s
  · exact h.probeD_rateD z s

lemma euler_cross (z u) :
    k.euler β (k.test β false z) (k.test β true u) =
      wdot k.w (k.tab.rh k.q z) (k.tab.cpair u) := by
  simp only [euler, test, ← (k.palette β).pour_probe, Paint.jointEuler_cross]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_assoc, ← probeH_rateH (β := β), ← h.probeD_rateD]
  rfl

lemma euler_true (z u) :
    k.euler β (k.test β true z) (k.test β true u) =
      wdot k.w (k.tab.cpair z) (k.tab.cpair u) -
      wnorm k.w (k.tab.cpol z u) ^ 2 := by
  rw [wnorm_sq k.tab.sched.wt.weight_nonneg]
  simp only [euler, test, ← (k.palette β).pour_probe, ← Paint.tapEuler_apply,
    Paint.jointEuler_right, Paint.bill_apply, wdot, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Paint.price_probe]
  dsimp only [Z]
  rw [h.mixD_rateD, h.probeD_rateD, h.probeD_rateD,
    show ((1 : Set.Ioc (0:ℝ) 1) : ℝ) = 1 from rfl]
  ring

lemma null {v x} (hx : k.probeD (v, 0) = rvec x) (s) :
    k.lines.q s x = 0 := by
  have hh := h.probeD_rate (v,0) s
  rw [hx, ← latticeProbe, h.lines.latticeProbe_dot_rate] at hh
  simpa using hh

/-! ## Preservation of interval calls -/

lemma h_part [JoinGap] (x) :
    ((k.joint β).view (k.htest β x)).CallPart (k.h.probe x) := by
  apply MatrixDegree.callCenter (k.htest_nonneg _ _)
  · have hh := h.joined.call_left _ ((qPaint k.tab.Ax β).probe_nonneg () (QCol.realEquiv x))
    rw [QDegree.view_real_probe, LinearEquiv.symm_apply_apply] at hh
    rw [htest, ← Paint.pour_probe]
    exact hh
  · rw [QDegree.d_probe, h.h_top]; simp

variable [AtlasGap]

lemma d_top {x} (hx : ∀ s, k.lines.q s x = 0) : (k.d x).d ⊤ = 0 := by
  rw [(k.g.degree_blockSemistable h.lines x).d_top]
  simp only [h.lines.latticeProbe_dot_rate, hx, Int.cast_zero, mul_zero, Finset.sum_const_zero]

variable [MatrixGap] [JoinGap]

lemma d_general {x} (hx : ∀ s, k.lines.q s x = 0) :
    ((k.joint β).view ((k.palette β).probe true (rvec x))).CallPart (k.d x) := by
  apply MatrixDegree.callCenter ((k.palette β).probe_nonneg _ _) _ (h.d_top hx)
  rw [← Paint.pour_probe]
  exact (h.joined.call_right _ (latticeProbe_nonneg x)).trans (h.valid_section.call x)

lemma validBench [GradeTheory] : k.ValidBench β where
  closed := h.closed
  ei := h.ei
  block := h.block
  eval := h.eval
  mass := h.mass
  h_part := h.h_part
  d_part {v x} hx := by
    change ((k.joint β).view ((k.palette β).probe true (k.probeD (v,0)))).CallPart (k.d x)
    rw [hx]; exact h.d_general (h.null hx)
  null := h.null

end Good
end C11.Initial
end OAI.NumberTheory.BSD
