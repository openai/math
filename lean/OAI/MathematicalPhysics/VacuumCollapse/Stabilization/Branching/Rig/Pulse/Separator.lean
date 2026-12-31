module

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.PulseStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

/-!
# Quantitative smooth cutoff

Smooth separator at a specified length scale. In particular for tubes,
using their quantitative safety margin.
-/

set_option autoImplicit false

public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.RealArith SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra Matrix Filter Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Zoom Bench
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4

namespace Separator

open MeasureTheory Metric

variable {n : ℕ}

private def bump : ContDiffBump (0 : V n) :=
  ⟨1/16, 1/8, by rarith, by rarith⟩

private def kernel (x y : V n) : ℝ := bump.normed volume (y - x)

private lemma kernel_near {x y : V n} (h : kernel x y ≠ 0) : dist y x < 1/8 := by
  change y - x ∈ Function.support (bump.normed volume) at h
  rw [bump.support_normed_eq, mem_ball, dist_zero_right] at h
  rwa [dist_eq_norm]

private lemma kernel_integral (x : V n) : ∫ y, kernel x y = 1 := by
  unfold kernel
  rw [integral_sub_right_eq_self, bump.integral_normed]

private def average (s : Set (V n)) (x : V n) : ℝ :=
  ∫ y in cthickening (1/4) s, kernel x y

private lemma average_one {s : Set (V n)} {x : V n} (hx : x ∈ s) :
    average s =ᶠ[𝓝 x] 1 := by
  filter_upwards [ball_mem_nhds x (by rarith : (0:ℝ) < 1/8)] with z hz
  show average s z = 1
  unfold average
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, kernel_integral]
  intro y hy
  by_contra h
  apply hy
  exact mem_cthickening_of_dist_le _ _ _ _ hx (by
    rarith [dist_triangle y z x, kernel_near h, mem_ball.mp hz])

private lemma average_zero {s : Set (V n)} {x : V n} (hx : ∀ y ∈ s, 1 ≤ dist x y) :
    average s =ᶠ[𝓝 x] 0 := by
  filter_upwards [ball_mem_nhds x (by rarith : (0:ℝ) < 1/8)] with z hz
  show average s z = 0
  unfold average
  rw [setIntegral_congr_fun (g := fun _ => 0) isClosed_cthickening.measurableSet,
    integral_zero]
  intro y hy
  by_contra h
  have hv : y ∈ thickening (1/2) s := cthickening_subset_thickening'
    (by rarith) (by rarith) s hy
  obtain ⟨p,hp,hyp⟩ := mem_thickening_iff.mp hv
  rarith [hx p hp, dist_triangle4 x z y p, hyp, kernel_near h, dist_comm z y,
    mem_ball.mp hz, dist_comm x z]

private lemma average_local (s : Set (V n)) (x : V n) :
    average s =ᶠ[𝓝 x]
      fun z => ∫ y in closedBall x 1 ∩ cthickening (1/4) s, kernel z y := by
  filter_upwards [ball_mem_nhds x (by rarith : (0:ℝ) < 1/8)] with z hz
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    isClosed_cthickening.measurableSet inter_subset_right
  intro y hy
  by_contra h
  exact hy.2 ⟨mem_closedBall.mpr (by
    rarith [dist_triangle y z x, kernel_near h, mem_ball.mp hz]), hy.1⟩

variable {β : Budget}

private lemma average_jet (s : Hy (Set (V n))) (x : Hy (V n)) :
    AllJetAt β 1 (average s) x := by
  let K : Hy (Set (V n)) := closedBall x 1 ∩ cthickening (1/4) s
  have hK : Ev (IsCompact K) :=
    .of_forall (fun [_] => (isCompact_closedBall x _).inter_right isClosed_cthickening)
  have vol : 1 * volume.real K ≲[β] 1 := by
    simp only [one_mul]
    apply Budget.Bound.trans _ (.const (volume.real (ball (0 : V n) 1)))
    refine .of_le (.of_forall measureReal_nonneg) (.of_forall ?_)
    intro i
    refine (measureReal_mono inter_subset_left (isCompact_closedBall x _).measure_lt_top.ne).trans ?_
    rw [Measure.addHaar_real_closedBall _ _ zero_le_one, one_pow, one_mul]
  refine AllJetAt.congr (AllJetAt.mono (AllJetAt.setIntegral_compact
    (μ := volume) (f := kernel) hK ?_) vol) (.of_forall (average_local s x))
  intro y hy
  have hd : Ev (y - x ∈ closedBall (0 : V n) 1) := hy.mono fun h => by
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact h.1
  let L : V n × V n →L[ℝ] V n :=
    ContinuousLinearMap.snd ℝ _ _ - ContinuousLinearMap.fst ℝ _ _
  exact (AllJetAt.of_clm (L := L) (.const _)
    (.of_le (.of_forall (norm_nonneg _)) (hd.mono fun h => by
      rw [mem_closedBall, dist_zero_right] at h
      exact h))).comp_left (g := bump.normed volume) (.of_compact
        (isCompact_closedBall _ _) (fun _ _ => bump.contDiff_normed.contDiffAt) hd)

/-- A smooth cutoff adapted to a set at scale ℓ. -/
def gate (ℓ : ℝ) (s : Set (V n)) (x : V n) : ℝ :=
  average ((ℓ⁻¹ • ·) '' s) (ℓ⁻¹ • x)

lemma gate_bound (ℓ : ℝ) (s : Set (V n)) (x : V n) : gate ℓ s x ∈ Icc (0:ℝ) 1 := by
  unfold gate average
  have h (y : V n) : 0 ≤ kernel (ℓ⁻¹ • x) y := bump.nonneg_normed _
  refine ⟨integral_nonneg h, (setIntegral_le_integral ?_ (.of_forall h)).trans
    (kernel_integral _).le⟩
  by_contra e
  have := integral_undef e
  rw [kernel_integral] at this
  exact one_ne_zero this

lemma gate_one (ℓ : ℝ) {s : Set (V n)} {x : V n} (hx : x ∈ s) :
    gate ℓ s =ᶠ[𝓝 x] 1 :=
  (continuousAt_id.const_smul ℓ⁻¹).tendsto.eventually
    (average_one (mem_image_of_mem (ℓ⁻¹ • ·) hx))

lemma gate_zero {ℓ : ℝ} (hℓ : 0 < ℓ) {s : Set (V n)} {x : V n}
    (hx : ∀ y ∈ s, ℓ ≤ dist x y) : gate ℓ s =ᶠ[𝓝 x] 0 := by
  have h : ∀ y ∈ (ℓ⁻¹ • ·) '' s, 1 ≤ dist (ℓ⁻¹ • x) y := by
    rintro _ ⟨y, hy, rfl⟩
    rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr hℓ).le,
      le_inv_mul_iff₀ hℓ, mul_one]
    exact hx y hy
  exact (continuousAt_id.const_smul ℓ⁻¹).tendsto.eventually (average_zero h)

lemma near_of_support {ℓ : ℝ} (hℓ : 0 < ℓ) {s : Set (V n)} {x : V n}
    (hx : x ∈ tsupport (gate ℓ s)) : ∃ y ∈ s, dist x y < ℓ := by
  by_contra! h
  exact notMem_tsupport_iff_eventuallyEq.mpr (gate_zero hℓ h) hx

lemma gate_comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ℓ : Hy ℝ} (s : Hy (Set (V n))) {g : Hy (Y → V n)} {x : Hy Y}
    (hg : AllJetAt β ℓ (fun z => g z - g x) x) :
    AllJetAt β 1 (fun z => gate ℓ s (g z)) x := by
  unfold gate
  apply AllJetAt.comp_centered (f := fun z => ℓ⁻¹ • g z) (average_jet _ _)
  simp only [← smul_sub]
  exact (hg.const_smul .rfl).mono (by ugrow [])

lemma gate_jet {ℓ : Hy ℝ} (hℓ : 1 ≲[β] ℓ) (s : Hy (Set (V n))) (x : Hy (V n)) :
    AllJetAt β 1 (gate ℓ s) x := by
  apply gate_comp (g := id)
  show AllJetAt β ℓ (fun z => z - x) x
  simp only [sub_eq_neg_add]
  apply AllJetAt.comp_add_left (f := id)
  simp only [neg_add_cancel]
  exact (AllJetAt.id (.const _)).mono hℓ

lemma gate_smooth (ℓ : ℝ) (s : Set (V n)) : ContDiff ℝ ∞ (gate ℓ s) := by
  have h (S : Set (V n)) : ContDiff ℝ ∞ (average S) :=
    contDiff_iff_contDiffAt.mpr fun x => contDiffAt_infty.mpr fun k =>
      ev_const.mp (average_jet (β := .base) S x k).cd
  exact (h _).comp (contDiff_id.const_smul ℓ⁻¹)

end Separator

lemma gate_arrives {n : ℕ} {I : Type*} [TopologicalSpace I]
    (ℓ : Hy ℝ) {K : Hy (Set I)} {t : Hy I} (ht : Ev (t ∈ K))
    {s : Hy (I → Set (V n))} (hs : Ev (∀ᶠ u in 𝓝[K] t, s u = s t)) (x : Hy (V n)) :
    Arrives K (fun u => Separator.gate ℓ (s u)) t x :=
  (Arrives.fixed (v := Separator.gate ℓ (s t)) fun _ =>
    .of_forall (contDiffAt_infty.mp (Separator.gate_smooth ..).contDiffAt _)).congr ht
      (hs.mono fun h => (tendsto_fst.eventually h).mono fun z e => by rw [e])

/-! ### Cutting to tubes -/

variable [Zoom] [Depth] [Bench]

@[expose] def tubeSep : Hy (ℝ → ℝ → Kit → Lift → X → ℝ) :=
  fun t u k i => Separator.gate ((u-t)*δ^2/200) (tube k i t).region

lemma tubeSep_one : Ev (∀ t u k i x, x ∈ (tube k i t).region →
    tubeSep t u k i =ᶠ[𝓝 x] 1) :=
  .of_forall fun _ _ _ _ _ hx => Separator.gate_one _ hx

lemma tubeSep_travels {a : Hy Lot} (ha : Sweep a) (t u : Hy ℝ) :
    Streams (seats a) (fun j => tubeSep t u (useKit a j) (lift0 j)) := by
  intro j hj x _
  exact gate_arrives _ hj ((ha.seat_fixed hj).mono fun h => h.mono fun _ e => by rw [e.2.2.2]) x

variable [Early] [Slow] [Brief]

lemma tubeSep_support : Ev (∀ t u k i, t < u → 1 ≤ u →
    tsupport (tubeSep t u k i) ⊆ (tube k i u).region) := by
  filter_upwards [tube_margin, δ_tick.1] with i hm hd t u k j h hu x hx
  obtain ⟨y, hy, d⟩ := Separator.near_of_support
    (div_pos (mul_pos (sub_pos.mpr h) (pow_pos hd.1 _)) (by rarith)) hx
  apply hm k j t u h.le hu y hy x
  apply (rad_le _).trans
  rw [← dist_eq_norm, show (↑(4:ℕ):ℝ) = 2^2 by norm_num, Real.sqrt_sq (by rarith)]
  rarith [d]

omit [Slow] in
lemma tubeSep_jet {t u : ℝ} (h : t < u) (k : Hy Kit) (i : Hy Lift) (x : Hy X) :
    AllJetAt subp 1 (tubeSep t u k i) x := by
  apply Separator.gate_jet
  have c : 1 ≲[subp] u-t := by ugrow [sub_pos.mpr h]
  ugrow [c, δ_tick.2.2.mono mac_subp]

omit [Slow] in
lemma tubeSep_reg {t u : ℝ} (h : t < u) (k : Hy Kit) (i : Hy Lift) {x : Hy X}
    (hx : R r x ≲[subp] 1) :
    Pulse.Reg subp r 1 (tubeSep t u k i) x :=
  ((plot_disk r_pos subp x).mono hx).comp_left (tubeSep_jet h k i _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
