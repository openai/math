module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Param
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

/-!
# Locking path coordinates

For a block of outputs whose scaled differential approximates the inputs
in that same block, we can lock those outputs to zero. We retain the
original parameter space: the new path goes via a `Tilt`, preserving all
other blocks.

The proof uses a standard small-Lipschitz perturbation of the identity map.

See in particular Ho1,Ho4.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open SmoothBranching.Ultra Set Filter
open scoped NNReal

variable [Keys] {e : Cal.Env} {n : ℕ}

/-- A block of outputs, leading from the projection `pr`. -/
structure Siren (r : ℝ) (pr : Cue e → V n)
    (f : Hy (Cue e → V n)) (df : Hy (Cue e → Cue e → V n)) : Prop where
  jets : Ev (Jets .ofNorm (Metric.ball 0 r) f df)
  origin : Ev (f 0 = 0)
  slope (p v : Hy (Cue e)) : Ev (‖p‖ < r) → ‖v‖ ≲ 1 →
    ‖df p v - pulse.σ • pr v‖ ≺ pulse.σ

namespace Siren

section

omit [Keys]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {r s : ℝ} {c : ℝ≥0}

private theorem invertible (hc : (c : ℝ) ≤ 1 / 2) (a : E →L[ℝ] E)
    (ha : ‖a - .id ℝ E‖ ≤ (c : ℝ)) :
    (∀ v, ‖v‖ ≤ 2 * ‖a v‖) ∧ ∃ m : E ≃L[ℝ] E, m.toContinuousLinearMap = a := by
  have key v : ‖v‖ ≤ 2 * ‖a v‖ := by
    have h₁ : ‖a v - v‖ ≤ 1 / 2 * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm (a - ContinuousLinearMap.id ℝ E) v).trans
        (mul_le_mul_of_nonneg_right (ha.trans hc) (norm_nonneg _))
    linarith [norm_sub_norm_le v (a v), norm_sub_rev v (a v)]
  refine ⟨key, ?_⟩
  have i : Function.Injective a.toLinearMap := by
    intro x y (eq : a x = a y)
    simpa [map_sub, eq, sub_eq_zero] using key (x-y)
  exact ⟨(LinearEquiv.ofBijective a.toLinearMap
    ⟨i, LinearMap.surjective_of_injective i⟩).toContinuousLinearEquiv, rfl⟩

private theorem rightInv [Nontrivial E] {t : ℝ}
    (hc : (c : ℝ) ≤ 1 / 2) (ht : 0 < t) (htr : t < r)
    (hst : s ≤ (1 - c) * t)
    (g : E → E) (hg : g 0 = 0) (cd : ContDiffOn ℝ 1 g (Metric.ball 0 r))
    (dg : ∀ x ∈ Metric.ball 0 r, ‖fderiv ℝ g x - .id ℝ E‖ ≤ (c : ℝ)) :
    ∃ h : E → E, h 0 = 0 ∧ ∀ y ∈ Metric.ball 0 s,
      h y ∈ Metric.ball 0 r ∧ g (h y) = y ∧ ContDiffAt ℝ 1 h y := by
  have diff (x : E) (hx : x ∈ Metric.ball 0 r) : DifferentiableAt ℝ g x :=
    (cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero
  let I := ContinuousLinearEquiv.refl ℝ E
  have approx : ApproximatesLinearOn g I.toContinuousLinearMap (Metric.ball 0 r) c := by
    rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith]
    apply (convex_ball _ _).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · exact fun x hx => (diff x hx).sub differentiableAt_id
    · intro x hx
      rw [fderiv_sub (diff x hx) I.toContinuousLinearMap.differentiableAt,
        I.toContinuousLinearMap.fderiv]
      exact NNReal.coe_le_coe.mp (dg x hx)

  have ident : ‖I.symm.toContinuousLinearMap‖₊⁻¹ = 1 := by
    change ‖ContinuousLinearMap.id ℝ E‖₊⁻¹ = 1
    simp
  have ci : c < ‖I.symm.toContinuousLinearMap‖₊⁻¹ := by
    rw [ident]
    exact NNReal.coe_lt_coe.mp (hc.trans_lt (by norm_num))
  let J := approx.toOpenPartialHomeomorph _ _ (Or.inr ci) Metric.isOpen_ball
  refine ⟨J.symm, ?_, ?_⟩
  · exact (congrArg J.symm hg.symm).trans (J.left_inv (Metric.mem_ball_self (ht.trans htr)))
  intro y hy
  have my : y ∈ J.target := by
    apply approx.closedBall_subset_target (Or.inr ci) Metric.isOpen_ball ht.le
      (Metric.closedBall_subset_ball htr)
    rw [hg, ident, NNReal.coe_one]
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball hst hy)
  have mx : J.symm y ∈ Metric.ball 0 r := J.map_target my
  obtain ⟨L, hL⟩ := (invertible hc _ (dg _ mx)).2
  refine ⟨mx, J.right_inv my, J.contDiffAt_symm (f₀' := L) my ?_
    (cd.contDiffAt (Metric.isOpen_ball.mem_nhds mx))⟩
  rw [hL]
  exact (diff _ mx).hasFDerivAt

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem approx_trim [Nontrivial E]
    {t a : ℝ} (hc : (c : ℝ) ≤ 1 / 2) (ht : 0 < t) (htr : t < r) (hst : s ≤ (1 - c) * t)
    (pr : E →L[ℝ] F) (put : F →L[ℝ] E)
    (left : Function.LeftInverse pr put)
    (bdput : ∀ y, ‖put y‖ ≤ ‖y‖)
    (bd : ∀ x, ‖x - put (pr x)‖ ≤ ‖x‖)
    {f : E → F} {df : E → E → F}
    (hf : Jets .ofNorm (Metric.ball 0 r) f df)
    (h0 : f 0 = 0) (ha : 0 < a)
    (slope : ∀ x ∈ Metric.ball 0 r, ∀ v : E, ‖v‖ = 1 →
      ‖df x v - a • pr v‖ ≤ c * a) :
    (∀ x ∈ Metric.ball 0 r, Function.Surjective (df x)) ∧
    ∃ (u : E → E) (du : E → E → E),
      Jets .ofNorm (Metric.ball 0 s) u du ∧ u 0 = 0 ∧
      ∀ x ∈ Metric.ball 0 s, u x ∈ Metric.ball 0 r ∧ f (u x) = 0 ∧
        (∃ y, u x = x + put y) ∧ (∀ v, ‖du x v‖ ≤ 2 * ‖v‖) ∧
        ∀ v, ∃ y, du x v = v + put y := by
  let k := ContinuousLinearMap.id ℝ E - put.comp pr
  let g x := k x + put (a⁻¹ • f x)
  have kpr (x) : pr (k x) = 0 := by
    change pr (x - put (pr x)) = 0
    rw [map_sub, left, sub_self]
  have g0 : g 0 = 0 := by simp [g, h0]
  have cg : ContDiffOn ℝ 1 g (Metric.ball 0 r) :=
    k.contDiff.contDiffOn.add (put.contDiff.comp_contDiffOn
      (contDiffOn_const.smul (hf.contDiffOn Metric.isOpen_ball)))
  have dg (x) (hx : x ∈ Metric.ball 0 r) (v) :
      fderiv ℝ g x v = k v + put (a⁻¹ • df x v) := by
    rw [← hf.fderiv_eq x hx]
    exact DFunLike.congr_fun
      (k.hasFDerivAt.add (put.hasFDerivAt.comp x
        ((hf.differentiableAt x hx).hasFDerivAt.const_smul a⁻¹))).fderiv v
  have approx (x) (hx : x ∈ Metric.ball 0 r) :
      ‖fderiv ℝ g x - .id ℝ E‖ ≤ (c : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm c.coe_nonneg
    intro v hv
    change ‖fderiv ℝ g x v - v‖ ≤ (c : ℝ)
    rw [dg _ hx]
    have eq : k v + put (a⁻¹ • df x v) - v = put (a⁻¹ • (df x v - a • pr v)) := by
      rw [smul_sub, inv_smul_smul₀ ha.ne', map_sub]
      change v - put (pr v) + _ - v = _
      abel
    rw [eq]
    apply (bdput _).trans
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le]
    exact (inv_mul_le_iff₀' ha).mpr (slope x hx _ hv)
  constructor
  · intro x hx y
    obtain ⟨L, hL⟩ := (invertible hc _ (approx _ hx)).2
    obtain ⟨v, hv⟩ := L.surjective (put (a⁻¹ • y))
    change L.toContinuousLinearMap v = _ at hv
    rw [hL, dg _ hx] at hv
    have e := congrArg pr hv
    rw [map_add, kpr, left, left, zero_add] at e
    refine ⟨v, ?_⟩
    simpa only [smul_inv_smul₀ ha.ne'] using congrArg (a • ·) e
  obtain ⟨h, hz, hh⟩ := rightInv hc ht htr hst g g0 cg approx
  let u := h ∘ k
  have kb : MapsTo k (Metric.ball 0 s) (Metric.ball 0 s) :=
    fun x hx => mem_ball_zero_iff.mpr ((bd _).trans_lt (mem_ball_zero_iff.mp hx))
  have cu (x) (hx : x ∈ Metric.ball 0 s) : ContDiffAt ℝ 1 u x :=
    (hh _ (kb hx)).2.2.comp _ k.contDiff.contDiffAt
  refine ⟨u, fun x v => fderiv ℝ u x v, Jets.of_contDiffOn Metric.isOpen_ball
    (fun x hx => (cu x hx).contDiffWithinAt) (fun _ _ => rfl), by simp [u, hz], ?_⟩
  intro x hx
  obtain ⟨hm, hg, _⟩ := hh _ (kb hx)
  change g (u x) = _ at hg
  change u x ∈ _ at hm
  have dv (v) : fderiv ℝ g (u x) (fderiv ℝ u x v) = k v := by
    have eh : g ∘ u =ᶠ[nhds x] k :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx) fun _ hm => (hh _ (kb hm)).2.1
    have eq := eh.fderiv_eq (𝕜 := ℝ)
    rw [k.fderiv, fderiv_comp _
      ((cg.contDiffAt (Metric.isOpen_ball.mem_nhds hm)).differentiableAt one_ne_zero)
      ((cu x hx).differentiableAt one_ne_zero)] at eq
    exact DFunLike.congr_fun eq v
  have step {v w : E} {z : F} (e : k w + put z = k v) :
      ∃ y, w = v + put y := by
    refine ⟨pr w - pr v - z, ?_⟩
    rw [map_sub, map_sub]
    change w - put (pr w) + put z = v - put (pr v) at e
    rw [← add_sub_assoc, ← add_sub_assoc, add_comm v, add_sub_assoc, ← e]
    abel
  have ec : k (u x) + put (a⁻¹ • f (u x)) = k x := hg
  refine ⟨hm, ?_, step ec, ?_, fun v => step ((dg _ hm _).symm.trans (dv v))⟩
  · have e := congrArg pr ec
    rw [map_add, kpr, left, kpr, zero_add] at e
    exact (smul_eq_zero.mp e).resolve_left (inv_ne_zero ha.ne')
  · intro v
    apply ((invertible hc _ (approx _ hm)).1 _).trans
    rw [dv]
    exact mul_le_mul_of_nonneg_left (bd v) (by norm_num)

end

variable {r s : ℝ} {f : Hy (Cue e → V n)} {df : Hy (Cue e → Cue e → V n)}

/-- We have full rank at the large scale, and can retract the smaller
disk to the zero locus on that large disk, adjusting only the given block. -/
structure Trim (s r : ℝ) (put : V n → Cue e)
    (f : Hy (Cue e → V n)) (df : Hy (Cue e → Cue e → V n)) : Prop where
  surj : Ev (∀ x ∈ Metric.ball 0 r, Function.Surjective (df x))
  tilt : ∃ t : Tilt e, t.Good s r ∧
    Ev (∀ x ∈ Metric.ball 0 s, f (t.fn x) = 0 ∧
      (∃ y, t.fn x = x + put y) ∧ ∀ v, ∃ y, t.vel x v = v + put y)

private theorem trimming (pr : Cue e →L[ℝ] V n) (put : V n →L[ℝ] Cue e)
    (h : Siren r pr f df) (hs : 0 < s) (hsr : s < r)
    (left : Function.LeftInverse pr put)
    (bdput : ∀ y, ‖put y‖ ≤ ‖y‖)
    (bd : ∀ x, ‖x - put (pr x)‖ ≤ ‖x‖)
    (fst : ∀ y, (put y).1 = 0) :
    Trim s r put f df := by
  obtain ⟨t, hst, htr⟩ := exists_between hsr
  have ht := hs.trans hst
  obtain ⟨b, hb, hb'⟩ := exists_between
    (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (div_pos (sub_pos.mpr hst) ht))
  let c : ℝ≥0 := ⟨b, hb.le⟩
  have hc : (c : ℝ) ≤ 1 / 2 := (lt_min_iff.mp hb').1.le
  have st : s ≤ (1 - b) * t := by
    linarith [(lt_div_iff₀ ht).mp (lt_min_iff.mp hb').2]
  have slope : Ev (∀ x ∈ Metric.ball 0 r, ∀ v, ‖v‖ = 1 →
      ‖df x v - pulse.σ • pr v‖ ≤ c * pulse.σ) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
    have hh := h.slope x v (hx.mono fun hm => mem_ball_zero_iff.mp hm) (.of_ev_eq hv)
    filter_upwards [hh.lt_mul hb, pulse.σ_pos] with _ hlt hp
    rw [abs_of_pos hp, abs_of_nonneg (norm_nonneg _)] at hlt
    exact hlt.le
  have k := (((h.jets.and h.origin).and pulse.σ_pos).and slope).mono
    (fun hk => approx_trim hc ht htr st pr put left bdput bd
      hk.1.1.1 hk.1.1.2 hk.1.2 hk.2)
  obtain ⟨surj, sol⟩ := ev_and.mp k
  obtain ⟨u, hu⟩ := ev_exists.mp sol
  obtain ⟨du, hh⟩ := ev_exists.mp hu
  obtain ⟨hj, hc⟩ := ev_and.mp hh
  obtain ⟨hz, hr⟩ := ev_and.mp hc
  refine ⟨surj, ⟨u, du⟩, ⟨hj, ?_, hz, ?_, ?_⟩, ?_⟩
  · exact hr.mono fun hk _ hp => (hk _ hp).1
  · filter_upwards [hr] with _ hk p hp
    obtain ⟨y, hy⟩ := (hk p hp).2.2.1
    rw [hy, Prod.fst_add, fst, add_zero]
  · intro p v hp hv
    change ‖du p v‖ ≲ 1
    refine Bound.trans ?_ hv
    refine ⟨2, by norm_num, ?_⟩
    filter_upwards [hr, hp] with _ hk hp
    simpa only [abs_of_nonneg (norm_nonneg _)] using (hk p (mem_ball_zero_iff.mpr hp)).2.2.2.1 v
  · filter_upwards [hr] with _ hk p hp
    obtain ⟨_, hb, ha, _, hd⟩ := hk p hp
    exact ⟨hb, ha, hd⟩

end Siren
namespace Siren

variable {r s : ℝ}
open ContinuousLinearMap

theorem trim_d {f df}
    (h : Siren (e := e) r (fun p => p.2.1) f df) (hs : 0 < s) (hsr : s < r) :
    Trim s r (fun y => (0, y, 0, 0)) f df := by
  refine trimming ((fst ..).comp (snd ..)) (.prod 0 (.prod (.id ..) 0)) h hs hsr
    (fun _ => rfl) ?_ ?_ (fun _ => rfl)
  · intro y; change ‖((0, y, 0, 0) : Cue e)‖ ≤ _
    simp [Prod.norm_def]
  · rintro ⟨u, v, w, z⟩
    change ‖((u-0, v-v, w-0, z-0) : Cue e)‖ ≤ _
    simpa only [sub_zero, sub_self, Prod.norm_def, norm_zero] using
      max_le_max le_rfl (max_le_max (norm_nonneg v) le_rfl)

theorem trim_o {f df}
    (h : Siren (e := e) r (fun p => p.2.2.1) f df) (hs : 0 < s) (hsr : s < r) :
    Trim s r (fun y => (0, 0, y, 0)) f df := by
  refine trimming (((fst ..).comp (snd ..)).comp (snd ..))
    (.prod 0 (.prod 0 (.prod (.id ..) 0))) h hs hsr
    (fun _ => rfl) ?_ ?_ (fun _ => rfl)
  · intro y; change ‖((0, 0, y, 0) : Cue e)‖ ≤ _
    simp [Prod.norm_def]
  · rintro ⟨u, v, w, z⟩
    change ‖((u-0, v-0, w-w, z-0) : Cue e)‖ ≤ _
    simpa only [sub_zero, sub_self, Prod.norm_def, norm_zero] using
      max_le_max le_rfl (max_le_max le_rfl (max_le_max (norm_nonneg w) le_rfl))

theorem trim_b {f df}
    (h : Siren (e := e) r (fun p => p.2.2.2) f df) (hs : 0 < s) (hsr : s < r) :
    Trim s r (fun y => (0, 0, 0, y)) f df := by
  refine trimming (((snd ..).comp (snd ..)).comp (snd ..))
    (.prod 0 (.prod 0 (.prod 0 (.id ..)))) h hs hsr
    (fun _ => rfl) ?_ ?_ (fun _ => rfl)
  · intro y; change ‖((0, 0, 0, y) : Cue e)‖ ≤ _
    simp [Prod.norm_def]
  · rintro ⟨u, v, w, z⟩
    change ‖((u-0, v-0, w-0, z-z) : Cue e)‖ ≤ _
    simp only [sub_zero, sub_self, Prod.norm_def, norm_zero]
    gcongr
    exact norm_nonneg _

end Siren

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
