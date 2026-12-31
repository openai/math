module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Full
import OAI.MathematicalPhysics.NewtonianGravity.Chart
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Patches
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Generate
import OAI.MathematicalPhysics.NewtonianGravity.Bound
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

/-!
# Finite description of the chart

The rational power shears generate all powers in the availability system
of `EquivApprox`, by smooth limits of single shears. Thus their compositions
suffice to approximate any canonical chart. Using the approximation theorem
on larger and larger balls gives a single sequence with smooth convergence
on compacta, simultaneously for chart and inverse. The positive factor in
the chart condition is accommodated by postcomposing with rational dilations.

This file proves `RationalApprox` for the last step of Lemma U.
-/

open Filter Metric Set
open scoped ContDiff Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U
open Symp

local notation "E" => PC 2
local notation "Ω" => std 2

namespace Rational

/-- Rational shears generate in the Hamiltonian approximation system. -/
lemma generates : Generates Ω {f | Word f} 1 := by
  refine generates_one_of_powShear (isSymp_std 2) fun v n t => ?_
  have hq : DenseRange (Pi.map fun _ : Fin 2 => (Rat.cast : ℚ → ℝ)) :=
    .piMap fun _ => Rat.denseRange_cast
  have hd : Dense vectors := hq.prodMap hq
  obtain ⟨V, hV, hV'⟩ := mem_closure_iff_seq_limit.mp (hd v)
  obtain ⟨T, hT, hT'⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast t)
  refine ⟨fun i => powShear Ω (V i) n (T i), fun i => ?_, fun _ _ => ?_⟩
  · obtain ⟨q, hq⟩ := hT i
    beta_reduce
    rw [← hq]
    exact Word.shear _ (hV i) q n
  · have hs : ContDiff ℝ ∞ (fun z : (E × ℝ) × E => powShear Ω z.1.1 n z.1.2 z.2) :=
      contDiff_snd.add ((contDiff_fst.snd.mul
        ((((Ω).contDiff.comp contDiff_fst.fst).clm_apply contDiff_snd).pow n)).smul contDiff_fst.fst)
    exact cConv_param (Eventually.of_forall fun _ => hs.contDiffAt) (hV'.prodMk_nhds hT')

lemma Word.chart {f : E → E} (hf : Word f) :
    ∃ e : E ≃ E, ⇑e = f ∧ IsChart Ω Ω e 1 := by
  induction hf with
  | nil => exact ⟨_, rfl, IsChart.refl Ω⟩
  | shear v _ q n =>
    let s := powShear Ω v n
    have hs := (isSymp_std 2).skew
    have h (r : ℝ) : Function.LeftInverse (s (-r)) (s r) :=
      congrFun (show s (-r) ∘ s r = id by
        rw [← hs.powShear_add, neg_add_cancel, powShear_zero_time])
    have ha := h (-q)
    rw [neg_neg] at ha
    refine ⟨⟨s q, s (-q), h q, ha⟩, rfl, one_ne_zero, ?_, fun x => ?_⟩
    · exact (contDiff_powShear Ω v n).comp (contDiff_const.prodMk contDiff_id)
    · rw [one_smul]
      exact hs.preserves_powShear v n q x
  | comp _ _ ih jh =>
    obtain ⟨e, rfl, he⟩ := ih
    obtain ⟨d, rfl, hd⟩ := jh
    exact ⟨_, rfl, hd.trans_one he⟩

lemma patches {C : E ≃ E} (hc : IsChart Ω Ω C 1) (n : ℕ) :
    Patches Ω (fun _ : Unit => closedBall 0 n) (fun _ => C) where
  patch _ := ⟨isCompact_closedBall .., convex_closedBall ..,
    .of_forall fun _ => hc.contDiff.contDiffAt, C.injective.injOn, .of_forall fun x =>
      by simpa only [one_smul] using hc.preserves x⟩
  disjoint _ _ h := (h (Subsingleton.elim ..)).elim

lemma approx (ha : EquivApprox) {C : E ≃ E} (hc : IsChart Ω Ω C 1) :
    ∃ e : ℕ → E ≃ E,
      (∀ n, Word (e n) ∧ IsChart Ω Ω (e n) 1) ∧
      CConvOn ∞ atTop univ (fun n => e n) C := by
  obtain ⟨δ, -, hpos, hδ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ball (n : ℕ) : ∃ e : E ≃ E, Word e ∧ IsChart Ω Ω e 1 ∧
      ∀ y ∈ closedBall 0 (n : ℝ), CBound n (⇑e - ⇑C) y (δ n) := by
    obtain ⟨W, hW, hw⟩ := ha.approx_one (isSymp_std 2) (fun _ _ => Word.comp)
      ⟨fun _ => id, fun _ => Word.nil, fun _ _ => cConv_id⟩
      generates (patches (IsChart.refl _) n) (patches hc n)
    obtain ⟨_, _, hu, _, _, h⟩ := (hw ()).uniform (isCompact_closedBall _ _)
    obtain ⟨i, hi⟩ := (h n (WithTop.coe_le_coe.mpr le_top) _ (hpos n)).exists
    obtain ⟨e, he, hc⟩ := Word.chart (hW i)
    exact ⟨e, he.symm ▸ hW i, hc, he.symm ▸ fun y hy => hi y (hu hy)⟩
  choose e he hc' hbound using ball
  refine ⟨e, fun n => ⟨he n, hc' n⟩, fun x _ => ?_⟩
  obtain ⟨r, hr⟩ := exists_gt (dist x 0)
  refine ⟨closedBall 0 r, closedBall_mem_nhds_of_mem hr, fun _ _ => hc.contDiff.contDiffAt,
    .of_forall fun n _ _ => (hc' n).contDiff.contDiffAt, fun j _ ε hε => ?_⟩
  have hr := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)
  exact ((hr.and (eventually_ge_atTop j)).and (hδ.eventually_lt_const hε)).mono
    fun n ⟨⟨hn, hj⟩, hd⟩ y hy =>
      ((hbound n y (closedBall_subset_closedBall hn hy)).of_le hj).mono hd.le

noncomputable def dil {r : ℝ} (hr : 0 < r) : E ≃L[ℝ] E :=
  Units.mk0 r hr.ne' • ContinuousLinearEquiv.refl ℝ E

lemma dil_chart {r : ℝ} (hr : 0 < r) :
    IsChart Ω Ω (dil hr).toEquiv (r ^ 2) := by
  refine IsChart.linear _ (pow_ne_zero _ hr.ne') (fun x y => ?_)
  change (Ω) (r • x) (r • y) = r ^ 2 • Ω x y
  rw [map_smul, map_smul, smul_apply, pow_two, mul_smul]

lemma rat_seq {r : ℝ} (hr : 0 < r) :
    ∃ q : ℕ → ℚ, (∀ n, 0 < (q n : ℝ)) ∧ Tendsto (fun n => (q n : ℝ)) atTop (𝓝 r) := by
  obtain ⟨s, -, h, hs⟩ := exists_seq_strictAnti_tendsto r
  choose q hq hq' using fun n => exists_rat_btwn (h n)
  exact ⟨q, fun n => hr.trans (hq n), tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hs (fun n => (hq n).le) fun n => (hq' n).le⟩

lemma inverse {e : ℕ → E ≃ E} {C : E ≃ E} (hc : ContDiff ℝ ∞ C.symm)
    (h : CConvOn ∞ atTop univ (fun n => e n) C) :
    CConvOn ∞ atTop univ (fun n => (e n).symm) C.symm := by
  intro x _
  have hi : CConv ∞ atTop x (fun _ : ℕ => C.symm) C.symm :=
    cConv_fixed (.of_forall fun _ => hc.contDiffAt)
  have hf : CConv ∞ atTop x (fun n => e n ∘ C.symm) id :=
    (hi.post (h _ trivial)).congr EventuallyEq.rfl
      (.of_forall fun _ => (C.right_inv _).symm)
  exact cConv_change (W := fun n => (e n).symm) hf cConv_id (by decide)
    (by rw [fderiv_id]; exact ⟨.refl ℝ E, rfl⟩)
    (hi.congr (.of_forall fun _ => (e _).left_inv _) EventuallyEq.rfl)

end Rational

open Rational

public theorem rationalApprox (ha : EquivApprox) : RationalApprox := by
  intro C a ha' hc
  have hr := Real.sqrt_pos_of_pos ha'
  have h₀ := inv_pos.mpr hr
  have hnorm := hc.trans (dil_chart h₀)
  rw [inv_pow, Real.sq_sqrt ha'.le, mul_inv_cancel₀ ha'.ne'] at hnorm
  obtain ⟨w, hw, h⟩ := approx ha hnorm
  obtain ⟨q, hq, hq'⟩ := rat_seq hr
  let e (n) := (w n).trans (dil (hq n)).toEquiv
  have hconv : CConvOn ∞ atTop univ (fun n => e n) C :=
    fun x hx => ((cConv_const hq').smul (h x hx)).congr EventuallyEq.rfl
      (.of_forall fun _ => (smul_inv_smul₀ hr.ne' _).symm)
  refine ⟨e, fun n => ?_, hconv, inverse (hc.symm (isSymp_std _)).contDiff hconv⟩
  exact ⟨⟨_, q n, (hw n).1, Rat.cast_pos.mp (hq n), fun _ => rfl⟩,
    _, pow_pos (hq n) 2, (hw n).2.one_trans (dil_chart _)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.U
