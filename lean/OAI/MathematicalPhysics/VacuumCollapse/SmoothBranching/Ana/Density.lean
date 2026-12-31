module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Ball
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Splice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.AdjScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevEmbedding
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Density with Gaussian weight

Applying torus density (Zd1.2) for the finite-obstruction step of Zd4.
We only need to approximate to order zero and can simply truncate,
scale into a unit chart with the witness, periodize, approximate there,
then undo the torus identification and scaling. No analytic extension
of these approximating variations is needed at this stage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open Constraint PDE _root_.Filter _root_.Set Metric
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology

sb_fix_matrix

local notation "X" => V 3

variable {d w : Pair} {x : X} {a : ℝ}

/-- Linearized constraint at the datum, acting on encoded variations. -/
private def lin (d w : Pair) : Source :=
  L w + DN 0 (encode d) w

private lemma jet {w' : Pair} (h : w =ᶠ[𝓝 x] w') :
    Change.jet w x = Change.jet w' x := by
  have he : fst w =ᶠ[𝓝 x] fst w' := h.fun_comp Prod.fst
  simp only [Change.jet, h.eq_of_nhds, he.pd_eq]

private lemma lin_eq {d' w' : Pair} (hd : d =ᶠ[𝓝 x] d') (hw : w =ᶠ[𝓝 x] w') :
    lin d w x = lin d' w' x := by
  have hf : fst w =ᶠ[𝓝 x] fst w' := hw.fun_comp Prod.fst
  have hs : snd w =ᶠ[𝓝 x] snd w' := hw.fun_comp Prod.snd
  have he : encode d =ᶠ[𝓝 x] encode d' := hd.fun_comp enc
  simp only [lin, Pi.add_apply, L, (hf.pd _).pd_eq, hs.pd_eq, DN, jet he, jet hw]

private lemma lin_zero : lin d 0 x = 0 := by
  have hf : fst 0 = 0 := rfl
  have hs : snd 0 = 0 := rfl
  have hp (i) : pd i (0 : X → Mat 3 3) = 0 := funext fun _ => pd_zero
  have hj : Change.jet 0 x = 0 := by
    simp only [Change.jet, hf, hp]
    rfl
  simp only [lin, Pi.add_apply, L, hf, hp, Pi.zero_apply, Matrix.zero_apply,
    Finset.sum_const_zero, hs, DN, hj, map_zero, add_zero]
  rfl

private lemma lin_dilate (ha : a ≠ 0) :
    lin (dilatePair a d) (dilatePair a w) x = a ^ 2 • lin d w (a • x) := by
  have h := DN_dilate 0 ha (encode d) w x
  rw [mul_zero] at h
  rw [lin, lin, Pi.add_apply, Pi.add_apply, encode_dilate, h, L_dilate, smul_add]

/-- A patch supporting no adjoint solutions. -/
private def Patch (d : Pair) (U : Set X) : Prop :=
  U.Nonempty ∧ IsOpen U ∧ ∀ y, AdjKernel 0 d y U → EqOn y 0 U

variable {U : Set X}

private lemma patch_dilate (ha : a ≠ 0) (h : Patch d U) :
    Patch (dilatePair a d) ((a • ·) ⁻¹' U) := by
  obtain ⟨x, hx⟩ := h.1
  refine ⟨⟨a⁻¹ • x, ?_⟩, h.2.1.preimage (continuous_id.const_smul a), ?_⟩
  · rwa [mem_preimage, smul_inv_smul₀ ha]
  intro y hy z hz
  have hk := hy.dilate (inv_ne_zero ha)
  rw [← dilate_mul, inv_mul_cancel₀ ha, dilate_one, mul_zero] at hk
  have he := h.2.2 _ (hk.mono (fun x hx => by
    rwa [mem_preimage, mem_preimage, smul_inv_smul₀ ha])) (show a • z ∈ U from hz)
  rwa [inv_smul_smul₀ ha] at he

/-! ## Unit-scale argument -/

private def region : Set X := {x | ‖reduce x‖ < 1 / 4}

private lemma interior_region : interior region = region :=
  (isOpen_lt continuous_norm_reduce continuous_const).interior_eq

private lemma adjWitness_of (h : Patch d U) (hu : U ⊆ ball 0 (1 / 4)) :
    AdjWitness 0 d region := by
  unfold AdjWitness
  rw [interior_region]
  intro x hx
  obtain ⟨n, hn⟩ := exists_reduce x
  have hx' : reduce x ∈ ball 0 (1 / 4) := mem_ball_zero_iff.mpr hx
  have sub : ball (0 : X) (1 / 4) ⊆ region := fun y hy =>
    (norm_reduce_le_norm y).trans_lt (mem_ball_zero_iff.mp hy)
  refine ⟨n, U, hu.trans sub, h.2.1, ?_, h.2.2⟩
  obtain ⟨y, hy⟩ := h.1
  change (U ∩ connectedComponentIn region (x + latt n)).Nonempty
  rw [← hn]
  exact ⟨y, hy, (convex_ball _ _).isPreconnected.subset_connectedComponentIn hx' sub (hu hy)⟩

/-- A compactly supported approximation to the source with prescribed pointwise error. -/
private def Approx (d : Pair) (b : Source) (e : X → ℝ) : Prop :=
  ∃ w : Pair, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ IsSymm w ∧
    ∀ x, ‖lin d w x - b x‖ ≤ e x

variable {b : Source} {e : X → ℝ}

private lemma h₁ : (1 / 8 : ℝ) < 1 / 4 := by norm_num
private lemma h₂ : (1 / 4 : ℝ) < 1 / 3 := by norm_num
private lemma h₃ : (1 / 3 : ℝ) < 1 / 2 := by norm_num

private lemma approx_unit [Adj.API]
    (hd : ContDiff ℝ ∞ d) (hv : Valid d) (hp : Patch d U) (hu : U ⊆ ball 0 (1 / 4))
    (hb : ContDiff ℝ ∞ b) (hz : ∀ x, 1 / 8 < ‖x‖ → b x = 0)
    (he : Continuous e) (he' : ∀ x, 0 < e x) :
    Approx d b e := by
  -- Extend the data to the torus and obtain the witness from our patch.
  obtain ⟨p, hp₀, hpc, -, hpe⟩ := exists_contDiff_periodic_local_id_ball 0 h₃
    (by norm_num : (0 : ℝ) < 1 / 2) h₃
  have heq : EqOn d (d ∘ p) (ball 0 (1 / 3)) :=
    fun _ hx => congrArg d (hpe (ball_subset_closedBall hx)).symm
  have hp' : Patch (d ∘ p) U :=
    ⟨hp.1, hp.2.1, fun y hy => hp.2.2 y (hy.congr hp.2.1
      (heq.symm.mono (hu.trans (ball_subset_ball h₂.le))))⟩
  have wit : Witness 0 region (d ∘ p) := Adj.API.witness (hp₀.comp d)
    ((hd.comp hpc).of_le (by decide)) ⟨fun _ => hv.1 _, fun _ => hv.2 _⟩
    (isPeriodic_reduce.comp (fun x => ‖x‖ < 1 / 4)) (adjWitness_of hp' hu)
  -- Approximate the periodized source.
  have hs : tsupport (periodize b) ⊆ interior region := by
    rw [interior_region]
    have hc : IsClosed {x | ‖reduce x‖ ≤ 1 / 8} :=
      isClosed_le continuous_norm_reduce continuous_const
    have h : Function.support (periodize b) ⊆ {x | ‖reduce x‖ ≤ 1 / 8} :=
      fun x hx => le_of_not_gt fun h => hx (hz (reduce x) h)
    exact (closure_minimal h hc).trans
      (fun _ h => lt_of_le_of_lt h h₁)
  have compact := isCompact_closedBall (0 : X) (1 / 3)
  obtain ⟨x₀, -, hmin⟩ := compact.exists_isMinOn
    ⟨0, mem_closedBall_self (by positivity)⟩ he.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_mul_lt (he' x₀) embConst
  obtain ⟨v, -, hc, hsy, hs, ha⟩ := wit (periodize b) (isPeriodic_periodize b)
    (contDiff_periodize hb (h₁.trans (h₂.trans h₃)) hz) hs δ hδ
  -- Isolate the component near zero.
  let S := ball (0 : X) (1 / 3)
  let w := S.indicator v
  have hw {x} (hx : x ∈ S) : w =ᶠ[𝓝 x] v :=
    (isOpen_ball.eventually_mem hx).mono fun _ h => indicator_of_mem h v
  have hw₀ {x} (hx : x ∉ S) : w =ᶠ[𝓝 x] 0 := by
    have hx' : 1 / 4 < ‖x‖ := h₂.trans_le
      (le_of_not_gt fun h => hx (mem_ball_zero_iff.mpr h))
    refine ((isOpen_lt continuous_const continuous_norm).eventually_mem hx').mono ?_
    intro y (hy : 1 / 4 < ‖y‖)
    by_cases hym : y ∈ S
    · refine ((hw hym).eq_of_nhds).trans (by_contra fun h => ?_)
      have h' : ‖reduce y‖ < 1 / 4 := hs h
      rw [reduce_eq ((mem_ball_zero_iff.mp hym).trans h₃)] at h'
      exact lt_asymm h' hy
    exact indicator_of_notMem hym v
  refine ⟨w, contDiff_iff_contDiffAt.mpr ?_, .of_support_subset_isCompact compact ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ S
    · exact hc.contDiffAt.congr_of_eventuallyEq (hw hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (hw₀ hx)
  · exact fun x h => ball_subset_closedBall (by_contra fun hx => h (hw₀ hx).eq_of_nhds)
  · intro x
    by_cases hx : x ∈ S
    · rw [(hw hx).eq_of_nhds]
      exact hsy x
    · rw [(hw₀ hx).eq_of_nhds]
      exact ⟨Matrix.isSymm_zero, Matrix.isSymm_zero⟩
  · intro x
    by_cases hx : x ∈ S
    · rw [lin_eq (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)) (hw hx),
        ← periodize_eq b ((mem_ball_zero_iff.mp hx).trans h₃), norm_sub_rev]
      exact (ha.norm_le (by decide) x).trans
        (hδ'.le.trans (hmin (ball_subset_closedBall hx)))
    · have hx' := mt mem_ball_zero_iff.mpr hx
      rw [lin_eq EventuallyEq.rfl (hw₀ hx), lin_zero,
        hz x ((h₁.trans h₂).trans_le (le_of_not_gt hx')), sub_zero, norm_zero]
      exact (he' x).le

/-! ## Scaling -/

private lemma cd_dilate (hd : ContDiff ℝ ∞ d) (a : ℝ) :
    ContDiff ℝ ∞ (dilatePair a d) :=
  (hd.fst.prodMk (hd.snd.const_smul a)).comp (contDiff_id.const_smul a)

private lemma compact_dilate (hd : HasCompactSupport d) (ha : a ≠ 0) :
    HasCompactSupport (dilatePair a d) := by
  let A : X ≃L[ℝ] X := .smulLeft (Units.mk0 a ha)
  exact without_expected_type (hd.comp_homeomorph A.toHomeomorph).comp_left
    (g := fun z : Mat 3 3 × _ => (z.1, a • z.2))
    (Prod.ext rfl (smul_zero a))

private lemma of_dilate (ha : 0 < a) (h : Approx (dilatePair a d)
    (fun x => a ^ 2 • b (a • x)) (fun x => a ^ 2 * e (a • x))) :
    Approx d b e := by
  obtain ⟨v, hc, hs, hy, he⟩ := h
  let w := dilatePair a⁻¹ v
  refine ⟨w, cd_dilate hc _, compact_dilate hs (inv_ne_zero ha.ne'), hy.dilate _, fun x => ?_⟩
  have heq : dilatePair a w = v := by
    rw [← dilate_mul, mul_inv_cancel₀ ha.ne', dilate_one]
  have h₂ := pow_pos ha 2
  specialize he (a⁻¹ • x)
  dsimp only at he
  rw [← heq, lin_dilate ha.ne', smul_inv_smul₀ ha.ne',
    ← smul_sub, norm_smul, Real.norm_of_nonneg h₂.le] at he
  exact le_of_mul_le_mul_left he h₂

private lemma approx [Adj.API]
    (hd : ContDiff ℝ ∞ d) (hv : Valid d) (hp : Patch d U) (hu : Bornology.IsBounded U)
    (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b)
    (he : Continuous e) (he' : ∀ x, 0 < e x) :
    Approx d b e := by
  obtain ⟨R, hR⟩ := (hu.union hs.isCompact.isBounded).subset_ball 0
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ, 0 < a ∧ R < a * (1 / 8) := by
    obtain ⟨a, h⟩ := exists_gt (max 0 (R / (1 / 8)))
    exact ⟨a, (le_max_left ..).trans_lt h,
      (div_lt_iff₀ (by positivity)).mp ((le_max_right ..).trans_lt h)⟩
  have small {x} (hx : a • x ∈ U ∪ tsupport b) : ‖x‖ < 1 / 8 := by
    have h := (mem_ball_zero_iff.mp (hR hx)).trans ha'
    rw [norm_smul, Real.norm_of_nonneg ha.le] at h
    exact (mul_lt_mul_iff_right₀ ha).mp h
  exact of_dilate ha <| approx_unit (cd_dilate hd _) (hv.dilate _) (patch_dilate ha.ne' hp)
    (fun _ h => mem_ball_zero_iff.mpr ((small (.inl h)).trans h₁))
    ((hb.comp (contDiff_id.const_smul _)).const_smul _)
    (fun x hx => smul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
      (fun h => lt_asymm hx (small (.inr h)))))
    ((he.comp (continuous_id.const_smul a)).const_mul _)
    (fun _ => mul_pos (pow_pos ha _) (he' _))

/-! ## Gaussian tails -/

private lemma truncate {δ : ℝ} (hb : CBall 3 0 b a) (hδ : 0 < δ) :
    ∃ f : Source, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ ∀ x, wt 2 x * ‖f x - b x‖ ≤ δ := by
  obtain ⟨R, hR₁, hR⟩ : ∃ R : ℝ, 1 < R ∧ a / δ < R := by
    obtain ⟨R, hR⟩ := exists_gt (max 1 (a / δ))
    exact ⟨R, max_lt_iff.mp hR⟩
  let χ : ContDiffBump (0 : X) := ⟨R, R + 1, zero_lt_one.trans hR₁, lt_add_one _⟩
  refine ⟨fun x => χ x • b x, χ.contDiff.smul hb.smooth, χ.hasCompactSupport.smul_right,
    fun x => ?_⟩
  dsimp only
  rcases le_total ‖x‖ R with hx | hx
  · rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx), one_smul, sub_self, norm_zero,
      mul_zero]
    exact hδ.le
  have htail : a / δ ≤ wt 1 x := by
    rw [wt, one_mul]
    exact ((hR.le.trans hx).trans (le_self_pow₀ (hR₁.le.trans hx) (by decide : 2 ≠ 0))).trans
      ((norm_sq_le_rSq x).trans ((le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp _)))
  have he : b x - χ x • b x = (1 - χ x) • b x := by rw [sub_smul, one_smul]
  rw [norm_sub_rev, he, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr χ.le_one)]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
    (sub_le_self _ χ.nonneg)) (wt_nonneg ..)).trans ?_
  apply le_of_mul_le_mul_left _ (wt_pos 1 x)
  rw [← mul_assoc, ← wt_add, show (1 : ℝ) + 2 = 3 by norm_num]
  exact (hb.value x).trans ((div_le_iff₀ hδ).mp htail)

private lemma dense_of_patch [Adj.API]
    (hd : ContDiff ℝ ∞ d) (hv : Valid d) (hp : Patch d U) (hu : Bornology.IsBounded U) :
    LinDense (encode d) := by
  intro b a hb ε hε
  obtain ⟨f, hf, hs, he⟩ := truncate hb (half_pos hε)
  obtain ⟨w, hw, hc, hy, h⟩ := approx hd hv hp hu hf hs (e := fun x => ε / 2 / wt 2 x)
    (continuous_const.div (continuous_wt _) (fun _ => (wt_pos ..).ne'))
    (fun x => div_pos (half_pos hε) (wt_pos ..))
  refine ⟨w, hw, hc, hy, fun x => ?_⟩
  change wt 2 x * ‖lin d w x - b x‖ ≤ ε
  have tri := norm_add_le (lin d w x - f x) (f x - b x)
  rw [sub_add_sub_cancel] at tri
  refine (mul_le_mul_of_nonneg_left tri (wt_nonneg ..)).trans ?_
  rw [mul_add]
  exact (add_le_add ((le_div_iff₀' (wt_pos ..)).mp (h x)) (he x)).trans_eq (add_halves ε)

/-- Gaussian-weight density for data with a splice witness, after any zoom. -/
public theorem dense_of [Adj.API] (d : Data) (hd : d.SmoothVac) (hw : Launch.SpliceWitness d)
    (a : ℝ) (ha : 0 < a) : LinDense (encode (dilatePair a d)) := by
  have hv : Valid d :=
    ⟨(fun x => ⟨(hd.vac x).pos.isHermitian, (hd.vac x).symm⟩), fun x => (hd.vac x).pos⟩
  obtain ⟨U, hne, ho, hb, hp⟩ := hw
  apply dense_of_patch (cd_dilate hd.cd a) (hv.dilate a)
    (patch_dilate ha.ne' (show Patch d U from ⟨hne, ho, hp⟩))
  refine (isBounded_ball (x := (0 : X)) (r := 0.132 / a)).subset (fun x hx => ?_)
  rw [mem_ball_zero_iff, lt_div_iff₀' ha,
    ← Real.norm_of_nonneg ha.le, ← norm_smul]
  exact (norm_le_rad _).trans_lt (hb _ hx).2

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana
