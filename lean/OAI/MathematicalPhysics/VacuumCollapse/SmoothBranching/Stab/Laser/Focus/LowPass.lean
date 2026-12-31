module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Solver

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral

/-!
# Causal smoothing in the yard

[V] L5.4. A spatial shell cutoff followed by an ordinary spacetime
mollification, in radar coordinates with a kernel that respects
clock direction. We will use this at two different scales.

* Analysis tools: the L² majorant calculus and Fubini; calculus of
  shifts with a compact auxiliary space (`Mask`); the special case
  of a smooth spacetime kernel; a high-pass as a divergence (denoted
  `flux`), also a multiplier on derivatives.
* `Mask.rings` propagates ring estimates and `Kernel.magnify` yields
  pointwise jet bounds.
* Main lemmas are under `Band`, for the operation `soften`. Support:
  `forward`, `away`. Sizes: `dn_bound`, `crude` (pointwise jets).
  `short`: approximation in a negative norm.
  `energy`, `difference`: also bounded for energy and gives
  approximation in X.
  `box`: bounded in a graph norm for the wave operator, allowing a
  change in principal coefficient from `a` to `m`. In the proof,
  use bounds for the divergence-form operator, and pay also the
  derivative of the averaging kernel times the momentum difference
  (computed with the second coefficient frozen: formula `border_box`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix FilterAll Ultra.Grow

open WJ Ultra
open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Gauge MeasureTheory

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

variable {μ : Hy (Measure α)} {ν : Hy (Measure β)}

lemma major_mp {p : Hy α → Hy ℝ → Prop} {f : Hy (β → α)}
    (h : Major μ p) (hf : Ev (MeasurePreserving f ν μ)) :
    Major ν fun y B => p (f y) B := by
  obtain ⟨s, w, k, b, t⟩ := h
  exact ⟨fun y => s (f y), fun y => w (f y),
    filter_all _ => (¡hf).quasiMeasurePreserving.ae ¡k,
    filter_all _ => (¡b).lmp ¡hf, fun y => t (f y)⟩

lemma major_slice {p : Hy (α × β) → Hy ℝ → Prop}
    (h : Major (μ.prod ν) p) (l : Ev (SFinite μ)) (n : Ev (SFinite ν)) :
    Major μ fun x A => Major ν fun y B => p (x, y) (A*B) := by
  obtain ⟨s, w, k, b, t⟩ := h
  have q : Ev (∀ᵐ x ∂μ, ∀ᵐ y ∂ν, s (x, y)) := by
    filter_upwards [n, k] with i z e; exact Measure.ae_ae_of_ae_prod e
  have g : w ≲g[L1 (μ.prod ν)] 1 := ⟨1, b, by ugrow []⟩
  obtain ⟨u, hu, e⟩ := g.lslice l n
  majorize [hu.major1, Major.nonneg, Major.ae q, Major.ae e] with x A a ap r z
  have m : (fun y => w (x, y)) ≲g[L1 ν] A^2 := ⟨_, z, by ugrow [a]⟩
  majorize [m.major1, Major.nonneg, Major.ae r] with y B c bp v
  exact t _ _ v (filter_all _ => mul_nonneg ¡ap ¡bp) (by ugrow [c])

variable {W : Scale} {p : Hy X → Hy ℝ → Prop}

lemma RingMajor.pull {f : Hy (X × β → X)}
    (h : RingMajor W p)
    (n : Ev (SFinite ν))
    (hf : Ev (MeasurePreserving f (volume.prod ν) volume)) :
    RingMajor W fun x M => Major ν fun y B =>
      ∃ m : Hy ℝ, (rr W.K (f (x, y)) ≲ rr W.K x → m ≲ M*B) ∧ p (f (x, y)) m := by
  have k := major_slice (major_mp h hf) (.of_forall inferInstance) n
  majorize [k] with x A w
  majorize [w] with y B e
  exact ⟨_, fun le => by ugrow [le, rr_size W x, rr_size W (f (x, y))], e⟩

lemma shift_mp (ν : Measure β) [IsProbabilityMeasure ν] {d : β → X}
    (hd : Measurable d) :
    MeasurePreserving (fun z => z.1 - d z.2) (volume.prod ν) volume :=
  measurePreserving_snd.comp (((MeasurePreserving.id ν).skew_product
    (g := fun y x => x - d y)
    (measurable_snd.sub (hd.comp measurable_fst))
    (.of_forall fun y => (measurePreserving_sub_right volume (d y)).map_eq)).comp
      Measure.measurePreserving_swap)

variable {b : Budget} {c A : Hy ℝ}

lemma average {f : Hy (β → E)} {ν : Measure β} [IsProbabilityMeasure ν]
    (h : Major ν fun y B => c * ‖f y‖ ≲[b] A*B) :
    c * ‖∫ y, f y ∂ν‖ ≲[b] A := by
  have g : (fun y => c • f y) ≲g[b, L2 ν] A := by
    apply gbound_major_two.mpr
    majorize [h] with y B p; vgrow [p]
  have k := (g.lto1 (.of_forall inferInstance)).lintegral
  simp only [integral_smul, norm_smul, probReal_univ, Real.sqrt_one, one_mul] at k
  ugrow [k]

namespace LowPass
open SmoothBranching.Extensions

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [MeasureSpace T]
  [OpensMeasurableSpace T] [IsFiniteMeasureOnCompacts (volume : Measure T)]

structure Mask (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] [MeasureSpace T] where
  s : Set T
  d : T → X
  w : T → ℝ
  cp : IsCompact s
  unit : volume s = 1
  ds : ContDiff ℝ ∞ d
  ws : ContDiff ℝ ∞ w
  bound : ∀ y ∈ s, ‖d y‖ ≤ 2 ∧ ‖d y‖ ≤ 2 * d y 0

namespace Mask
section
variable (m : Mask T) (e : ℝ) {f : X → E}

def av (e : ℝ) (f : X → E) (x : X) : E :=
  ∫ y in m.s, m.w y • f (x - e • m.d y)

omit [OpensMeasurableSpace T] [IsFiniteMeasureOnCompacts (volume : Measure T)] in
private lemma joint (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : X × T => m.w z.2 • f (z.1 - e • m.d z.2)) :=
  (m.ws.comp contDiff_snd).smul (hf.comp
    (contDiff_fst.sub ((m.ds.comp contDiff_snd).const_smul e)))

lemma smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (m.av e f) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_setIntegral_compact m.cp
    (fun _ _ => (m.joint e hf).contDiffAt) (by decide)

lemma av_pd (hf : ContDiff ℝ ∞ f) (i : Fin 4) (x : X) :
    pd i (m.av e f) x = m.av e (pd i f) x := by
  unfold av
  rw [pd_setIntegral_compact m.cp
    (fun _ _ => ((m.joint e hf).of_le (by decide)).contDiffAt)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  change pd i (m.w y • (f ∘ (fun z => id z - e • m.d y))) x = _
  rw [pd_const_smul, pd_comp (hf.differentiable (by decide) _)
    (differentiableAt_id.sub_const _), pd_sub_const, pd_id]
  rfl

lemma integrable (hf : Continuous f) (x : X) :
    IntegrableOn (fun y => m.w y • f (x - e • m.d y)) m.s :=
  (m.ws.continuous.smul (hf.comp
    ((continuous_const (y := x)).sub (m.ds.continuous.const_smul e)))).continuousOn.integrableOn_compact
      m.cp

lemma av_sub {g : X → E} (hf : Continuous f) (hg : Continuous g) (x : X) :
    m.av e (fun y => f y - g y) x = m.av e f x - m.av e g x := by
  simp only [av, smul_sub]
  exact integral_sub (m.integrable e hf x) (m.integrable e hg x)

lemma av_map [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F)
    (hf : Continuous f) (x : X) :
    m.av e (fun y => L (f y)) x = L (m.av e f x) := by
  simp only [av, ← map_smul]
  exact L.integral_comp_comm (m.integrable e hf x)

lemma smooth_grad (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (grad f) :=
  contDiff_pi.mpr fun i => hf.pd i (by decide)

variable [CompleteSpace E]

lemma av_grad (hf : ContDiff ℝ ∞ f) (x : X) :
    grad (m.av e f) x = m.av e (grad f) x := by
  funext i
  exact (m.av_pd e hf i x).trans
    (m.av_map e (ContinuousLinearMap.proj i) (smooth_grad hf).continuous x)

lemma av_flux {g : X → Current E} (hg : ContDiff ℝ ∞ g) (x : X) :
    flux (m.av e g) x = m.av e (flux g) x := by
  unfold flux
  rw [m.av_grad e hg, m.av_map _ _ (smooth_grad hg).continuous]

end
end Mask

/-! A particular kernel. -/

def cube : Set X := Set.univ.pi fun _ => Set.Icc 1 2

lemma cube_compact : IsCompact cube :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma cube_unit : volume cube = 1 := by
  rw [cube, volume_pi_pi]
  norm_num

lemma cube_bound (y : X) (hy : y ∈ cube) : ‖y‖ ≤ 2 ∧ ‖y‖ ≤ 2 * y 0 := by
  have a : ‖y‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr fun i => by
    obtain ⟨l, u⟩ := hy i (Set.mem_univ i)
    rw [Real.norm_eq_abs, abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans l)]
    exact u
  exact ⟨a, by linarith only [a, (hy 0 (Set.mem_univ _)).1]⟩

structure Kernel where
  w : X → ℝ
  sm : ContDiff ℝ ∞ w
  off : ∀ y ∉ cube, w y = 0

lemma exists_kernel : ∃ k : Kernel, (∫ y in cube, k.w y) = 1 := by
  let z : X := fun _ => 3/2
  let f (y : X) := disk (1/8) (y - z) ^ 2
  have sm : ContDiff ℝ ∞ f :=
    ((disk_cd _).comp (contDiff_id.sub contDiff_const)).pow 2
  have off (y) (h : y ∉ cube) : f y = 0 := by
    have a : 2 * (1/8) ≤ ‖y-z‖ := by
      by_contra! p
      apply h
      intro i _
      have q := (norm_le_pi_norm (y-z) i).trans_lt p
      rw [Pi.sub_apply, Real.norm_eq_abs] at q
      dsimp [z] at q
      exact ⟨by linarith only [(abs_lt.mp q).1], by linarith only [(abs_lt.mp q).2]⟩
    unfold f
    rw [disk_zero (by norm_num) a]
    norm_num
  have cp := HasCompactSupport.of_support_subset_isCompact cube_compact
    (Function.support_subset_iff'.mpr off)
  have p : f z ≠ 0 := by
    unfold f
    rw [sub_self, disk_one (by norm_num) (by norm_num)]
    norm_num
  have h : 0 < ∫ y in cube, f y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero off]
    exact integral_pos_of_integrable_nonneg_nonzero sm.continuous
      (sm.continuous.integrable_of_hasCompactSupport cp) (fun _ => sq_nonneg _) p
  let b := (∫ y in cube, f y)⁻¹
  exact ⟨⟨_, sm.const_smul b, fun y hy => by simp [off y hy]⟩,
    (integral_smul ..).trans (inv_mul_cancel₀ h.ne')⟩

def standard : Kernel := exists_kernel.choose

lemma standard_mass : (∫ y in cube, standard.w y) = 1 :=
  exists_kernel.choose_spec

namespace Kernel
variable (k : Kernel) {f : X → E}

def mask : Mask X :=
  ⟨cube, id, k.w, cube_compact, cube_unit, contDiff_id, k.sm, cube_bound⟩

def partialKernel (i : Fin 4) : Kernel where
  w := pd i k.w
  sm := k.sm.pd _ (by decide)
  off y hy := by
    have h : k.w =ᶠ[𝓝 y] 0 :=
      (cube_compact.isClosed.isOpen_compl.eventually_mem hy).mono fun z hz => k.off z hz
    rw [h.pd_eq, pd_zero]

private lemma integrable (hf : ContDiff ℝ ∞ f) :
    Integrable (fun y => k.w y • f y) :=
  (k.sm.continuous.smul hf.continuous).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact cube_compact (Function.support_subset_iff'.mpr
      fun y hy => by simp [k.off y hy]))

private lemma ibp (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ∫ y, k.w y • pd i f y = -∫ y, (k.partialKernel i).w y • f y :=
  integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    ((k.partialKernel i).integrable hf) (k.integrable (hf.pd _ (by decide)))
    (k.integrable hf) (fun _ _ => k.sm.differentiable (by decide) _)
    (fun _ _ => hf.differentiable (by decide) _)

lemma av_eq (e : ℝ) (x : X) :
    k.mask.av e f x = ∫ y, k.w y • f (x - e • y) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by simp [mask, k.off y hy]

lemma pd_av (hf : ContDiff ℝ ∞ f) (e : ℝ) (i : Fin 4) (x : X) :
    e • pd i (k.mask.av e f) x = (k.partialKernel i).mask.av e f x := by
  let d (y : X) := x - e • y
  have hd : ContDiff ℝ ∞ d := contDiff_const.sub (contDiff_id.const_smul e)
  have p (y) : pd i (f ∘ d) y = -(e • pd i f (d y)) := by
    have h : pd i d y = -(e • Pi.single i 1) := by
      change pd i (fun y => x + (-(e • id)) y) y = _
      rw [pd_const_add, pd_neg, pd_const_smul, pd_id]
    rw [pd_comp (hf.differentiable (by decide) _) (hd.differentiable (by decide) _),
      h, map_neg, map_smul]
    rfl
  rw [k.mask.av_pd e hf, av_eq, av_eq]
  apply neg_injective
  refine Eq.trans ?_ (k.ibp (hf.comp hd) i)
  rw [← integral_smul, ← integral_neg]
  exact integral_congr_ae (.of_forall fun y => by
    dsimp only; rw [p, smul_neg, smul_comm e])

end Kernel

def ray (i : Fin 4) : Mask (X × ℝ) where
  s := cube ×ˢ Set.Icc 0 1
  d z := z.2 • z.1
  w z := standard.w z.1 * z.1 i
  cp := cube_compact.prod isCompact_Icc
  unit := by
    change (volume.prod volume) _ = _
    rw [Measure.prod_prod, cube_unit]
    norm_num
  ds := contDiff_snd.smul contDiff_fst
  ws := (standard.sm.comp contDiff_fst).mul (contDiff_pi.mp contDiff_fst i)
  bound := by
    rintro ⟨y, t⟩ ⟨hy, a, b⟩
    dsimp only at *
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg a, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    obtain ⟨u, v⟩ := cube_bound y hy
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) b).trans u, mul_le_mul_of_nonneg_left v a⟩

section
variable [CompleteSpace E] {f : X → E}

private lemma along_ray (hf : ContDiff ℝ ∞ f) (e : ℝ) (x y : X) :
    ∫ t in Set.Icc (0:ℝ) 1, e • fderiv ℝ f (x - e • t • y) y =
      f x - f (x - e • y) := by
  let g (t : ℝ) := x - e • t • y
  have c : Continuous g := continuous_const.sub ((continuous_id.smul
    (continuous_const (y := y))).const_smul e)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -(f (g t))) (fun t _ => ?_) ?_).trans ?_
  · have d : HasDerivAt g (-(e • y)) t := by
      simpa only [one_smul] using!
        ((((hasDerivAt_id t).smul_const y).const_smul e).const_sub x)
    have p := ((hf.differentiable (by decide) (g t)).hasFDerivAt.comp_hasDerivAt t d).neg
    rw [map_neg, neg_neg, map_smul] at p
    exact p
  · exact ((((hf.continuous_fderiv (by decide)).comp c).clm_apply
      continuous_const).const_smul e).intervalIntegrable ..
  · simp [g]; abel

lemma remainder (hf : ContDiff ℝ ∞ f) (e : ℝ) (x : X) :
    f x - standard.mask.av e f x = e • ∑ i, (ray i).av e (pd i f) x := by
  let s := cube ×ˢ Set.Icc (0:ℝ) 1
  let F (i : Fin 4) (z : X × ℝ) :=
    (standard.w z.1 * z.1 i) • pd i f (x - e • z.2 • z.1)
  have a i : IntegrableOn (F i) s (volume.prod volume) :=
    (ray i).integrable e (hf.pd i (by decide : ∞ + 1 ≤ ∞)).continuous x
  symm
  change e • ∑ i, ∫ z in s, F i z ∂volume.prod volume = _
  rw [← integral_finsetSum _ (fun i _ => a i), ← integral_smul, setIntegral_prod]
  · have h (y) : (∫ t in Set.Icc (0:ℝ) 1, e • ∑ i, F i (y, t)) =
        standard.w y • f x - standard.w y • f (x - e • y) := by
      rw [← smul_sub, ← along_ray hf, ← integral_smul]
      exact integral_congr_ae (.of_forall fun t => by
        dsimp [F]; rw [smul_comm (standard.w y), fderiv_apply_eq_sum_pd, Finset.smul_sum
          (r := standard.w y)]; simp only [mul_smul])
    rw [integral_congr_ae (.of_forall h), integral_sub, integral_smul_const, standard_mass,
      one_smul]
    · rfl
    · exact standard.mask.integrable e (continuous_const (y := f x)) x
    · exact standard.mask.integrable e hf.continuous x
  · exact (integrable_finsetSum _ fun i _ => a i).smul _
end

variable {Y : Yard W} {x z : Hy X} {e : Hy ℝ} {f : Hy (X → E)}

def Band (Y : Yard W) (e : Hy ℝ) := Ev (0 < e) ∧ e ≲ Y.δ ∧ W.K⁻¹ ≲ e

abbrev Far (e : Hy ℝ) (x : Hy X) := Ev (20 * e ≤ radius x)

def Hop (e : Hy ℝ) (z x : Hy X) :=
  Ev (‖x-z‖ ≤ 2*e) ∧ Ev (‖x-z‖ ≤ 2*(x 0 - z 0))

lemma Band.size (he : Band Y e) : Ev (0 < e) ∧ W.K⁻¹ ≲ e ∧ e ≺ 1 :=
  ⟨he.1, he.2.2, by ugrow [he.2.1, Y.small]⟩

lemma Hop.here (hz : Hop e z x) (he : Band Y e) (hl : Y.Here z) : Y.Here x :=
  hl.visits (by ugrow [hz.1, he.2.1])

lemma Hop.future (hz : Hop e z x) (he : Band Y e) (hl : Y.Future z) : Y.Future x := by
  have a := hz.here he hl.1
  have k : Ev (z 0 ≤ x 0) :=
    hz.2.mono fun p => by linarith only [p, norm_nonneg (x-z)]
  have d := hl.1.advance a k (by ugrow [hz.2])
  exact ⟨a, filter_all _ => (¡hl.2).trans ¡d⟩

lemma radius_dist (x z : X) : radius x - radius z ≤ 2 * ‖x-z‖ :=
  (rad_sub_rad_le _ _).trans (by rw [← sp_sub]; exact radius_le_two _)

lemma far_radius (hd : Ev (‖x-z‖ ≤ 2*e)) (hf : Far e z) :
    Ev (e ≤ radius x) ∧ radius x ≐ radius z := by
  have h : Ev (e ≤ radius x ∧ 0 ≤ radius x ∧ 0 ≤ radius z ∧
      radius z ≤ 2 * radius x ∧ radius x ≤ 2 * radius z) := by
    filter_upwards [hd, hf] with _ d f
    have l := radius_dist z x
    rw [norm_sub_rev] at l
    refine ⟨?_, radius_nonneg _, radius_nonneg _, ?_, ?_⟩ <;>
      linarith only [f, d, l, radius_dist x z, radius_nonneg z]
  exact ⟨h.mono fun a => a.1, by ugrow [h]⟩

lemma far_compare (W : Scale) (hd : Ev (‖x-z‖ ≤ 2*e)) (hf : Far e z) :
    rr W.K x ≐ rr W.K z := by
  ugrow [far_radius hd hf, rr_size W x, rr_size W z, W.K_pos]

namespace Mask

variable (m : Mask T)

omit [OpensMeasurableSpace T] [IsFiniteMeasureOnCompacts (volume : Measure T)] in
lemma hop (he : Ev (0 < e)) (x : Hy X) {y : Hy T} (hy : Ev (y ∈ m.s)) :
    Hop e (x - e • m.d y) x := by
  rw [Hop, ← ev_and]
  filter_upwards [he, hy] with _ p q
  rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos p, Pi.sub_apply,
    sub_sub_cancel, Pi.smul_apply, smul_eq_mul, mul_comm 2 e, mul_left_comm 2 e]
  exact ⟨mul_le_mul_of_nonneg_left (m.bound _ q).1 p.le,
    mul_le_mul_of_nonneg_left (m.bound _ q).2 p.le⟩

omit [IsFiniteMeasureOnCompacts (volume : Measure T)] in
lemma samples (he : Ev (0 < e)) (ha : Ev (m.av e f x ≠ 0)) :
    ∃ z : Hy X, Hop e z x ∧ Active f z := by
  have s : Ev (∃ y ∈ m.s, f (x - e • m.d y) ≠ 0) := by
    filter_upwards [ha] with _ h
    by_contra! q
    apply h
    unfold av
    refine Eq.trans (integral_congr_ae ((ae_restrict_mem m.cp.measurableSet).mono fun y hy => by
      dsimp only; rw [q y hy, smul_zero])) (integral_zero ..)
  obtain ⟨y, k⟩ := ev_exists.mp s
  obtain ⟨a, b⟩ := ev_and.mp k
  exact ⟨_, m.hop he x a, active b⟩

lemma forward (he : Band Y e) (hf : Y.Forward f) : Y.Forward (m.av e f) := by
  apply Yard.future_make
  · exact fun x _ => filter_all _ => (m.smooth _ ¡hf.sm).contDiffAt
  · intro x hx
    obtain ⟨z, a, b⟩ := m.samples he.1 hx
    exact a.future he (hf.loc b)

end Mask

abbrev Sparse (e : Hy ℝ) (f : Hy (X → E)) := ∀ x : Hy X, Active f x → Far e x

omit [NormedSpace ℝ E] in
lemma active_away {r : Hy ℝ}
    (h : ∀ x : Hy X, Ev (f x ≠ 0) → Ev (r ≤ radius x))
    (ha : Active f x) : Ev (r ≤ radius x) :=
  filter_all _ => closure_minimal
    (show Function.support f ⊆ {x | r ≤ radius x} from fun y => (¡(ev_forall.mpr
      (fun z => ev_imp.mpr (h z)))) y)
    (isClosed_le continuous_const continuous_radius) ¡ha

omit [NormedSpace ℝ F] [NormedSpace ℝ E] in
lemma Sparse.over (s : Sparse e f) {g : Hy (X → F)}
    (h : ∀ x : Hy X, ¬Active f x → Ev (g x = 0)) : Sparse e g := by
  intro x hx
  refine active_away (fun y hy => s _ ?_) hx
  by_contra a
  obtain ⟨_, p, q⟩ := (hy.and (h y a)).exists
  exact p q

lemma Sparse.grad (s : Sparse e f) : Sparse e (grad f) :=
  s.over fun _ => quiet_grad

namespace Mask
variable (m : Mask T)
omit [IsFiniteMeasureOnCompacts (volume : Measure T)]

lemma away (he : Ev (0 < e)) (s : Sparse e f) (ha : Active (m.av e f) x) :
    Ev (e ≤ radius x) := by
  refine active_away (fun y hy => ?_) ha
  obtain ⟨z, a, b⟩ := m.samples he hy
  exact (far_radius a.1 (s z b)).1

omit [OpensMeasurableSpace T] in
lemma prob : IsProbabilityMeasure (volume.restrict m.s) :=
  ⟨(Measure.restrict_apply_univ _).trans m.unit⟩

lemma weight : Major (volume.restrict m.s)
    (fun y _ => Ev (y ∈ m.s) ∧ m.w y ≲ 1) := by
  obtain ⟨C, h⟩ := (m.cp.image m.ws.continuous.norm).bddAbove
  have k := ae_restrict_mem (μ := volume) m.cp.measurableSet
  majorize [Major.ae (Ev.of_forall k)] with y A a
  have p : Ev (‖m.w y‖ ≤ C) :=
    filter_all _ => h ⟨_, ¡a, rfl⟩
  exact ⟨a, by ugrow [p]⟩

lemma rings {g : Hy (X → X → E)} (he : Ev (0 < e)) (n : ℕ)
    (h : RingMajor W fun z M => ∀ x : Hy X, Hop e z x →
      (Ev (g x z ≠ 0) → Far e z) ∧ rr W.K z ^ n * ‖g x z‖ ≲[b] M * A) :
    RingMajor W fun x M => rr W.K x ^ n * ‖m.av e (g x) x‖ ≲[b] M * A := by
  let := m.prob
  have k := h.pull (.of_forall inferInstance)
    (.of_forall (shift_mp (volume.restrict m.s) (m.ds.continuous.const_smul e).measurable))
  ring_maj [k] with x M t
  apply average
  majorize [t, m.weight] with y B q w
  obtain ⟨L, u, v⟩ := q
  have d := m.hop he x w.1
  obtain ⟨hf, size⟩ := v x d
  dsimp only at hf size u
  by_cases z : Ev (g x (x - e • m.d y) = 0)
  · vgrow [z]
  have cmp := far_compare W d.1 (hf (ev_not.mpr z))
  vgrow [size, w.2, u cmp.2, cmp.1.pow n]

lemma push (he : Ev (0 < e)) (s : Sparse e f) (n : ℕ)
    (h : RingMajor W fun z M => rr W.K z ^ n * ‖f z‖ ≲[b] M * A) :
    RingMajor W fun x M => rr W.K x ^ n * ‖m.av e f x‖ ≲[b] M * A := by
  refine m.rings (g := fun _ => f) he n ?_
  ring_maj [h] with z M p
  exact fun _ _ => ⟨fun a => s _ (active a), p⟩

end Mask

-- As in Cross/Lens.

private lemma finite_list (k : ℕ) : {l : List (Fin 4) | l.length ≤ k}.Finite := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ((Set.finite_iUnion fun i => ih.image (List.cons i)).insert []).subset ?_
    rintro (_|⟨i, l⟩) h
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, l, Nat.le_of_succ_le_succ h, rfl⟩)

lemma sj_pds (sm : Ev (ContDiffAt ℝ ∞ f x))
    (h : ∀ l, ‖pds l f x‖ ≲[b] A) : SmoothJetAt b A f x := by
  refine ⟨fun k => JetAt.of_pds (sm.mono fun p => p.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun l hl => ?_) (.const k), fun _ => sm⟩
  obtain ⟨t, _, e⟩ := (Ultrafilter.eventually_exists_mem_iff
    (P := fun t i => @l i = t) (f := ultra) (finite_list k)).mp
      (hl.mono fun p => ⟨_, p, rfl⟩)
  exact Budget.Bound.trans (.of_ev_eq (filter_all _ =>
    congrArg (fun l => ‖pds l f x‖) ¡e)) (h t)

lemma sj_family {ι : Type*} (g : ι → Hy (X → E))
    (cp : ∀ i j, ∃ t, Ev (pd j (g i) = g t))
    (bound : ∀ i, ‖g i x‖ ≲[b] A)
    (i : ι) (sm : Ev (ContDiffAt ℝ ∞ (g i) x)) :
    SmoothJetAt b A (g i) x := by
  refine sj_pds sm (fun l => ?_)
  have a : ∃ t, Ev (pds l (g i) = g t) := by
    induction l with
    | nil => exact ⟨i, .of_forall rfl⟩
    | cons j l ih =>
      obtain ⟨u, e⟩ := ih
      obtain ⟨t, q⟩ := cp u j
      exact ⟨t, filter_all _ => (congrArg (pd j) ¡e).trans ¡q⟩
  obtain ⟨t, e⟩ := a
  exact Budget.Bound.trans (.of_ev_eq (filter_all _ =>
    congrArg (fun f => ‖f x‖) ¡e)) (bound t)

namespace Kernel

lemma value (k : Kernel) (he : Ev (0 < e)) (hf : f ≲g[b, L2 volume] A) (x : Hy X) :
    ‖k.mask.av e f x‖ ≲[b] A / e ^ 2 := by
  have map : Ev (Measure.map (fun y : X => -e • y) volume ≤
      ENNReal.ofReal |((-e)^4)⁻¹| • volume) := by
    have card : Module.finrank ℝ X = 4 := (Module.finrank_pi _).trans (Fintype.card_fin _)
    filter_upwards [he] with _ p
    rw [Measure.map_addHaar_smul _ (neg_ne_zero.mpr p.ne'), card]
  have h := (hf.lmp (.of_forall (measurePreserving_add_left volume x))).lmap_scale
    (.of_forall (abs_nonneg _)) (.of_forall (measurable_id.const_smul (-e)).aemeasurable) map
  let := k.mask.prob
  have q : 1 * ‖k.mask.av e f x‖ ≲[b] A / e ^ 2 := by
    apply average
    majorize [gbound_major_two.mp h.lrestrict, k.mask.weight] with y B u w
    change ‖f (x + -e • y)‖ ≲[b] Real.sqrt _ * A * B at u
    simp only [neg_smul, ← sub_eq_add_neg] at u
    change 1 * ‖k.mask.w y • f (x - e • y)‖ ≲[b] _
    vgrow [u, w.2, he]
  ugrow [q]

private lemma zoomed (k : Kernel) {f : X → E} (sm : ContDiff ℝ ∞ f)
    (e : ℝ) (x : X) (i : Fin 4) :
    pd i (k.mask.av e f ∘ zoom e e x) =
      (k.partialKernel i).mask.av e f ∘ zoom e e x := by
  have a : factor e e i = e := by
    cases i using Fin.cases <;> rfl
  funext y
  rw [pd_comp ((k.mask.smooth e sm).differentiable (by decide) _)
    ((cd_zoom (n := ∞) ..).differentiable (by decide) _), pd_zoom, a, map_smul]
  exact k.pd_av sm e i _

lemma magnify (k : Kernel) (he : Ev (0 < e)) (sm : Ev (ContDiff ℝ ∞ f))
    (hf : f ≲g[b, L2 volume] A) (x : Hy X) :
    Magnify b e e x (A / e ^ 2) (k.mask.av e f) := by
  refine sj_family (fun j : Kernel => j.mask.av e f ∘ zoom e e x) ?_ ?_ k ?_
  · exact fun j i => ⟨_, filter_all _ => j.zoomed ¡sm e x i⟩
  · exact fun j => j.value he hf _
  · exact filter_all _ => ((k.mask.smooth _ ¡sm).comp (cd_zoom ..)).contDiffAt

end Kernel

/-! Cut out the center and smooth. -/

def edge (e : ℝ) := shell (20*e)

def clip (e : ℝ) (f : X → E) (x : X) := edge e x • f x

def soften (e : ℝ) (f : X → E) := standard.mask.av e (clip e f)

lemma edge_sm (e : ℝ) : ContDiff ℝ ∞ (edge e) := (shell_info _).1

namespace Band

lemma edge_mag (he : Band Y e) (x : Hy X) :
    Magnify Budget.base (rr W.K x) (rr W.K x) x 1 (edge e) :=
  mag_shell _ (he.1.mono fun p => by positivity) (by ugrow [rr_size W x, he.size])

end Band

lemma clip_fw (hf : Y.Forward f) (e : Hy ℝ) :
    Y.Forward (clip e f) :=
  hf.smul fun _ _ => .of_forall (edge_sm _).contDiffAt

lemma clip_sparse (he : Ev (0 < e)) : Sparse e (clip e f) := by
  intro x hx
  refine active_away (fun y hy => ?_) hx
  filter_upwards [he, hy] with _ p a
  by_contra! q
  apply a
  rw [clip, edge, shell_zero (by positivity) q.le, zero_smul]

namespace Band
variable (he : Band Y e)
include he

lemma forward (hf : Y.Forward f) : Y.Forward (soften e f) :=
  standard.mask.forward he (clip_fw hf e)

lemma away (ha : Active (soften e f) x) : Ev (e ≤ radius x) :=
  standard.mask.away he.1 (clip_sparse he.1) ha

lemma clip_val (x : Hy X) (f : Hy (X → E)) :
    ‖clip e f x‖ ≲ ‖f x‖ := by
  unfold clip
  vgrow [(he.edge_mag x).value]

lemma clip_diff (x : Hy X) (f : Hy (X → E)) :
    rr W.K x * ‖f x - clip e f x‖ ≲ e * ‖f x‖ := by
  by_cases h : Ev (2 * (20*e) ≤ radius x)
  · have a : Ev (f x - clip e f x = 0) := by
      filter_upwards [he.1, h] with _ p q
      rw [clip, edge, shell_one (by positivity) q, one_smul, sub_self]
    vgrow [a]
  · vgrow [he.clip_val x f, rr_size W x, he.size,
      (ev_not.mpr h).mono (fun h => lt_of_not_ge h)]

lemma clip_d (hf : Y.Forward f) : RingMajor W fun x M =>
    rr W.K x ^ 2 * ‖clip e f x‖ ≲[W.sub] M * dn W f := by
  ring_maj [hf.d_major W] with x M h
  ugrow [h, he.clip_val x f]

lemma dn_bound (hf : Y.Forward f) : dn W (soften e f) ≲[W.sub] dn W f :=
  dn_of (standard.mask.push he.1 (clip_sparse he.1) 2 (he.clip_d hf))

lemma crude (hf : Y.Forward f) (lt : dn W f ≲[W.sub] 1) (x : Hy X) :
    Magnify W.sub e e x ((e ^ 3)⁻¹) (soften e f) := by
  have h : clip e f ≲g[W.sub, L2 volume] e⁻¹ := by
    apply gbound_major_two.mpr
    majorize [hf.d_major W] with y B p
    by_cases a : Active (clip e f) y
    · ugrow [p, lt, he.clip_val y f, he.size, W.K_pos, rr_size W y,
        show Ev (20*e ≤ radius y) from clip_sparse he.1 y a]
    · vgrow [hush a]
  exact (standard.magnify he.1 (clip_fw hf e).sm h x).mono (by ugrow [he.size])

end Band

omit [NormedSpace ℝ E] in
lemma peak {ι : Type*} [Fintype ι] [Nonempty ι] (f : Hy (ι → E)) :
    ∃ i, Ev (‖f‖ ≤ ‖f i‖) := by
  apply Ultrafilter.eventually_exists_iff.mp
  refine Eventually.of_forall fun idx => ?_
  obtain ⟨i, _, h⟩ := Finset.exists_max_image _ (fun i => ‖@f idx i‖) Finset.univ_nonempty
  exact ⟨i, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => h _ (Finset.mem_univ _)⟩

lemma forward_pi {ι : Type} [Fintype ι] [Nonempty ι] {g : Hy (X → ι → E)}
    (h : ∀ i, Y.Forward (fun x => g x i)) : Y.Forward g := by
  have k : Ev (∀ i, ContDiff ℝ ∞ (fun x => g x i)) := eventually_all.mpr fun i => (h i).sm
  refine Yard.future_make (fun _ _ => k.mono fun p => (contDiff_pi.mpr p).contDiffAt) ?_
  intro x hx
  obtain ⟨i, a⟩ := peak (g x)
  exact (h i).loc (active (filter_all _ =>
    norm_pos_iff.mp ((norm_pos_iff.mpr ¡hx).trans_le ¡a)))

/-- Pack the rays as a current. -/
def duct (e : ℝ) (f : X → E) (x : X) : Current E :=
  fun i => e • (ray i).av e f x

lemma duct_forward (he : Band Y e) (hf : Y.Forward f) :
    Y.Forward (duct e f) :=
  forward_pi fun i => ((ray i).forward he hf).smul_const e

lemma duct_push (he : Ev (0 < e)) (s : Sparse e f) (n : ℕ)
    (h : RingMajor W fun z M => rr W.K z ^ n * ‖f z‖ ≲[b] M * A) :
    RingMajor W fun x M => rr W.K x ^ n * ‖duct e f x‖ ≲[b] M * A * e := by
  ring_maj [RingMajor.forall_countable fun i => (ray i).push he s n h] with x M a
  obtain ⟨i, k⟩ := peak (duct e f x)
  change Ev (‖duct e f x‖ ≤ ‖e • (ray i).av e f x‖) at k
  vgrow [k, a i]

section
variable [CompleteSpace E] {f : X → E}

lemma duct_flux (hf : ContDiff ℝ ∞ f) (e : ℝ) (x : X) :
    f x - standard.mask.av e f x = flux (duct e f) x := by
  rw [remainder hf, flux_eq, Finset.smul_sum]
  have c : ContDiff ℝ ∞ (duct e f) :=
    contDiff_pi.mpr fun i => ((ray i).smooth e hf).const_smul e
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pd_apply (c.differentiable (by decide) _)]
  change _ = pd i (e • (ray i).av e f) x
  rw [pd_const_smul, (ray i).av_pd e hf]

lemma duct_grad (hf : ContDiff ℝ ∞ f) (e : ℝ) (x : X) :
    f x - standard.mask.av e f x = divFlux (duct e (grad f) x) := by
  rw [remainder hf, Finset.smul_sum, divFlux, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = e • (ray i).av e (grad f) x i
  rw [← (ray i).av_grad e hf, ← (ray i).av_pd e hf]
  rfl

end

lemma Band.short [CompleteSpace E] (he : Band Y e) (hf : Y.Forward f)
    (lt : dn W f ≲[W.sub] 1) (gap : e ≺[W.sub] A) :
    Short W (fun x => f x - soften e f x) A := by
  have g := clip_fw hf e
  refine ⟨_, (duct_forward he g).loose.one, ?_⟩
  ring_maj [duct_push he.1 (clip_sparse he.1) 2 (he.clip_d hf), hf.d_major W] with x M h k
  have q : Ev (f x - soften e f x - flux (duct e (clip e f)) x = f x - clip e f x) := by
    filter_upwards [g.sm] with _ s; rw [← duct_flux s, soften, sub_sub_sub_cancel_right]
  exact ⟨by ugrow [h, gap, lt], by vgrow [q, he.clip_diff x f, k, gap, lt]⟩

namespace Band
variable (he : Band Y e)
include he

lemma edge_bound (x : Hy X) :
    (edge e x ≲ 1) ∧
    (rr W.K x * ‖grad (edge e) x‖ ≲ 1) ∧
    rr W.K x ^ 2 * ‖hess (edge e) x‖ ≲ 1 := by
  have ne := rr_ne W x
  have h := he.edge_mag x
  refine ⟨by ugrow [h.value], ?_, ?_⟩
  · ugrow [(h.grad ne ne (by ugrow [])).value, ne]
  · ugrow [(h.hess ne ne (by ugrow [])).value, ne]

lemma clip_both (hf : Y.Forward f) (bnd : Yard.Both W x A f) :
    Yard.Both W x A (clip e f) := by
  refine ⟨by ugrow [bnd.1, he.clip_val x f], ?_⟩
  obtain ⟨i, a⟩ := peak (grad (clip e f) x)
  have q : Ev (grad (clip e f) x i =
      edge e x • grad f x i + grad (edge e) x i • f x) :=
    filter_all _ => congrFun (grad_smul ((edge_sm e).differentiable (by decide) x)
      ¡(hf.diff x)) i
  vgrow [a, q, he.edge_bound x, bnd.1, bnd.2]

lemma clip_energy (hf : Y.Forward f) (en : Energy W f A) :
    Energy W (clip e f) A := by
  ring_maj [en] with x M h
  exact he.clip_both hf h

lemma clip_hess (hf : Y.Forward f) (bnd : Yard.Both W x A f) :
    rr W.K x ^ 2 * ‖hess (clip e f) x - edge e x • hess f x‖ ≲[W.sub] A := by
  let d : Hy (Hess E) := hess (clip e f) x - edge e x • hess f x
  change rr W.K x ^ 2 * ‖d‖ ≲[W.sub] A
  obtain ⟨i, a⟩ := peak d
  obtain ⟨j, b⟩ := peak (d i)
  have q : Ev (d i j =
      hess (edge e) x i j • f x +
      grad (edge e) x j • grad f x i +
      grad (edge e) x i • grad f x j) := by
    filter_upwards [hf.cd2 x] with _ p
    change hess (edge e • f) x i j - edge e x • hess f x i j = _
    rw [hess_smul ((edge_sm _).of_le (by decide)).contDiffAt p, ← add_assoc,
      add_sub_cancel_right]
  vgrow [a, b, q, bnd.1, bnd.2, he.edge_bound x]

lemma clip_box [FiniteDimensional ℝ E] (hf : Y.Forward f) (bnd : Yard.Both W x A f)
    {a : Hy (Mat 4 4)} (ha : ‖a‖ ≲ 1)
    (h : rr W.K x ^ 2 * ‖boxJet a (hess f x)‖ ≲[W.sub] A) :
    rr W.K x ^ 2 * ‖boxJet a (hess (clip e f) x)‖ ≲[W.sub] A := by
  have q : Ev (boxJet a (hess (clip e f) x) =
      boxJetL E a (hess (clip e f) x - edge e x • hess f x) +
      edge e x • boxJet a (hess f x)) := by
    apply Ev.of_forall; intro; simp only [← boxJetL_apply, map_sub, map_smul, sub_add_cancel]
  vgrow [q, h, ha, he.edge_bound x, he.clip_hess hf bnd]

lemma clip_grad (hf : Y.Forward f) (en : Energy W f A) :
    RingMajor W fun x M =>
      rr W.K x ^ 1 * ‖grad (clip e f) x‖ ≲[W.sub] M * A := by
  ring_maj [he.clip_energy hf en] with x M h
  simpa only [pow_one] using h.2

variable [CompleteSpace E]

lemma energy (hf : Y.Forward f) (en : Energy W f A) : Energy W (soften e f) A := by
  have a : RingMajor W fun x M =>
      rr W.K x ^ 0 * ‖clip e f x‖ ≲[W.sub] M * A := by
    ring_maj [he.clip_energy hf en] with x M h
    simpa only [pow_zero, one_mul] using h.1
  have sp := clip_sparse (f := f) he.1
  ring_maj [standard.mask.push he.1 sp 0 a,
    standard.mask.push he.1 sp.grad 1 (he.clip_grad hf en)] with x M b c
  have q : Ev (grad (soften e f) x = standard.mask.av e (grad (clip e f)) x) :=
    filter_all _ => standard.mask.av_grad e ¡(clip_fw hf e).sm x
  exact ⟨by unfold soften; ugrow [b], by vgrow [c, q]⟩

lemma difference (hf : Y.Forward f) (en : Energy W f A) :
    RingMajor W fun x M =>
      rr W.K x * ‖f x - soften e f x‖ ≲[W.sub] M * A * e := by
  ring_maj [duct_push he.1 (clip_sparse he.1).grad 1 (he.clip_grad hf en),
    en] with x M a b
  have q : Ev (f x - soften e f x =
      f x - clip e f x + divFlux (duct e (grad (clip e f)) x)) := by
    filter_upwards [(clip_fw hf e).sm] with _ p
    rw [← duct_grad p, sub_add_sub_cancel, soften]
  vgrow [a, b.1, q, he.clip_diff x f]

end Band

/-! Commuting through a second order operator. -/

def border (e : ℝ) (g : X → E) (x : X) : Current E :=
  fun i => (standard.partialKernel i).mask.av e g x

lemma border_flux {g : X → Current E} (hg : ContDiff ℝ ∞ g)
    (e : ℝ) (x : X) :
    divFlux (border e g x) = e • flux (standard.mask.av e g) x := by
  rw [flux, ← map_smul]
  exact congrArg _ (funext fun i => (standard.pd_av hg e i x).symm)

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "U" => (I → ℝ)

section
variable {u : X → I → ℝ} {a : X → Mat 4 4}

lemma frozen (m : Mat 4 4) {x : X} (hu : ContDiffAt ℝ 2 u x) :
    flux (momentum (fun _ => m) u) x = boxJet m (hess u x) := by
  rw [flux_momentum (differentiableAt_const _) hu, grad_const, map_zero, map_zero,
    zero_apply, add_zero]

def jump (a : X → Mat 4 4) (u : X → U) (m : Mat 4 4) (z : X) :=
  momentum (fun _ => m) u z - momentum a u z

omit [DecidableEq I] in
lemma jump_eq (a : X → Mat 4 4) (u : X → U) (m : Mat 4 4) (z : X) :
    jump a u m z = raise (m - a z) (grad u z) := by
  rw [map_sub]
  rfl

lemma border_box (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ (momentum a u))
    (m : Mat 4 4) (e : ℝ) (x : X) :
    e • boxJet m (hess (standard.mask.av e u) x) =
      divFlux (border e (jump a u m) x) +
      e • standard.mask.av e (flux (momentum a u)) x := by
  let r := standard.mask
  have g := Mask.smooth_grad hu
  have c : ContDiff ℝ ∞ (momentum (fun _ => m) u) := (raise (I := I) m).contDiff.comp g
  have eq : r.av e (momentum (fun _ => m) u) =
      momentum (fun _ => m) (r.av e u) := by
    funext z; unfold momentum; rw [r.av_grad e hu, r.av_map e _ g.continuous]
  have d (f : X → Current U) (h : ContDiff ℝ ∞ f) :=
    (standard.mask.smooth e h).differentiable (by decide) x
  unfold jump
  rw [← frozen m (((r.smooth e hu).of_le (by decide)).contDiffAt),
    ← eq, border_flux (c.sub ha), ← standard.mask.av_flux e ha,
    funext (standard.mask.av_sub e c.continuous ha.continuous),
    flux_sub (d _ c) (d _ ha), smul_sub, sub_add_cancel]

end

lemma segment_jump {f : X → E} {z x : X}
    (h : ∀ y ∈ segment ℝ z x, ContDiffAt ℝ ∞ f y) :
    ∃ y ∈ segment ℝ z x, ‖f x - f z‖ ≤ 4 * ‖grad f y‖ * ‖x-z‖ := by
  have c : ContinuousOn (fderiv ℝ f) (segment ℝ z x) := fun y hy =>
    ((h y hy).continuousAt_fderiv (by decide)).continuousWithinAt
  have cp : IsCompact (segment ℝ z x) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨y, a, p⟩ := cp.exists_isMaxOn
    ⟨_, left_mem_segment ..⟩ c.norm
  have b : ‖fderiv ℝ f y‖ ≤ 4 * ‖grad f y‖ := by
    refine (norm_fderiv_le_sum_pd f y).trans ?_
    simpa using! Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      norm_le_pi_norm (grad f y) i
  exact ⟨y, a, (convex_segment z x).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (h y hy).differentiableAt (by decide))
    (fun _ hy => (p hy).trans b) (left_mem_segment ..) (right_mem_segment ..)⟩

variable {a m : Hy (X → Mat 4 4)} {d : Hy (X → Drift I)} {l : Hy (X → Square I)}
variable {u : Hy (X → I → ℝ)}

omit [DecidableEq I] in
lemma motor_bound (h : Y.Motor a d l) (hx : Y.Here x) :
    (‖a x‖ ≲ 1) ∧ rr W.K x * ‖grad a x‖ ≲ 1 :=
  ⟨(h x hx).a_size hx, by
    ugrow [(h x hx).a1, rr_ne W x, hx.rr_le, Y.small, W.a_sub]⟩

def Fits (Y : Yard W) (e : Hy ℝ) (a m : Hy (X → Mat 4 4)) :=
  ∀ x : Hy X, Y.Here x → rr W.K x * ‖m x - a x‖ ≲[W.sub] e

omit [DecidableEq I] in
lemma variation (he : Band Y e) (h : Y.Motor a d l) (gap : Fits Y e a m)
    (hz : Y.Here z) (far : Far e z) (step : Hop e z x) :
    rr W.K z * ‖m x - a z‖ ≲[W.sub] e := by
  have hx := step.here he hz
  have k : Ev (∀ y ∈ segment ℝ z x, ContDiffAt ℝ ∞ a y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun p => (h y (hz.between hx p)).a_sm
  obtain ⟨y, s⟩ := ev_exists.mp (k.mono fun p => segment_jump p)
  have hy : Ev (‖y-z‖ ≤ 2*e) := by
    filter_upwards [step.1, s.left] with _ u v
    have w := Metric.mem_closedBall.mp (segment_subset_closedBall_left _ _ v)
    rw [dist_comm z, dist_eq_norm, dist_eq_norm] at w
    exact w.trans u
  have t : Ev (m x - a z = (m x - a x) + (a x - a z)) :=
    .of_forall (sub_add_sub_cancel ..).symm
  vgrow [t, gap x hx, step.1, s.right,
    motor_bound h (hz.between hx s.left), far_compare W hy far, far_compare W step.1 far]

omit [DecidableEq I] in
lemma border_bound (he : Band Y e) (h : Y.Motor a d l) (gap : Fits Y e a m)
    (hu : Y.Forward u) (su : Sparse e u) (en : Energy W u A) :
    RingMajor W fun x M =>
      rr W.K x ^ 2 * ‖border e (jump a u (m x)) x‖ ≲[W.sub] M * (A * e) := by
  have r (i) : RingMajor W fun x M =>
      rr W.K x ^ 2 * ‖border e (jump a u (m x)) x i‖ ≲[W.sub] M * (A * e) := by
    refine (standard.partialKernel i).mask.rings
      (g := fun x => jump a u (m x)) he.1 2 ?_
    ring_maj [en] with z M p
    intro x step
    by_cases hz : Active u z
    · refine ⟨fun _ => su z hz, ?_⟩
      simp only [jump_eq]
      vgrow [p.2, variation he h gap (hu.loc hz).1 (su z hz) step]
    · have q : Ev (jump a u (m x) z = 0) := by
        filter_upwards [quiet_grad hz] with _ g; rw [jump_eq, g, map_zero]
      exact ⟨fun p => (ev_not.mp p q).elim, by vgrow [q]⟩
  ring_maj [RingMajor.forall_countable r] with x M p
  obtain ⟨i, k⟩ := peak (border e (jump a u (m x)) x)
  ugrow [k, p i]

abbrev BoxBound (W : Scale) (a : Hy (X → Mat 4 4)) (u : Hy (X → I → ℝ)) (A : Hy ℝ) :=
  RingMajor W fun x M =>
    rr W.K x ^ 2 * ‖boxJet (a x) (hess u x)‖ ≲[W.sub] M * A

omit [DecidableEq I] in
lemma flux_off (a : Hy (X → Mat 4 4)) (ha : ¬Active u x) :
    Ev (flux (momentum a u) x = 0) := by
  filter_upwards [quiet ha] with _ p
  refine (flux_congr ?_).trans flux_zero
  filter_upwards [p.eventually_nhds] with y q
  have s : grad u y = 0 := (grad_congr q).trans (grad_const ..)
  rw [momentum, s, map_zero]

lemma flux_bound (h : Y.Motor a d l) (hu : Y.Forward u)
    (en : Energy W u A) (box : BoxBound W a u A) :
    RingMajor W fun x M =>
      rr W.K x ^ 2 * ‖flux (momentum a u) x‖ ≲[W.sub] M * A := by
  ring_maj [en, box] with x M p k
  by_cases ha : Active u x
  · have hx := (hu.loc ha).1
    have q : Ev (flux (momentum a u) x =
        boxJet (a x) (hess u x) +
        advect (divPrincipal I (grad a x)) (grad u x)) :=
      filter_all _ => flux_momentum ((¡(h x hx).a_sm).differentiableAt (by decide)) ¡(hu.cd2 x)
    vgrow [q, k, p.2, motor_bound h hx]
  · vgrow [flux_off a ha]

lemma av_box (he : Band Y e) (h : Y.Motor a d l) (gap : Fits Y e a m)
    (hu : Y.Forward u) (su : Sparse e u) (en : Energy W u A)
    (box : BoxBound W a u A) :
    BoxBound W m (standard.mask.av e u) A := by
  have b := border_bound he h gap hu su en
  have c := standard.mask.push he.1 (su.over (fun _ => flux_off a)) 2
    (flux_bound h hu en box)
  ring_maj [b, c] with x M p k
  have sm := (h.momentum_loc hu.home).sm
  have q : Ev (e • boxJet (m x) (hess (standard.mask.av e u) x) =
      divFlux (border e (jump a u (m x)) x) +
      e • standard.mask.av e (flux (momentum a u)) x) :=
    filter_all _ => border_box ¡hu.sm ¡sm ..
  vgrow [q, p, k, he.1]

lemma Band.box (he : Band Y e) (h : Y.Motor a d l) (gap : Fits Y e a m)
    (hu : Y.Forward u) (en : Energy W u A) (box : BoxBound W a u A) :
    BoxBound W m (soften e u) A := by
  have g := clip_fw hu e
  refine av_box he h gap g (clip_sparse he.1) (he.clip_energy hu en) ?_
  ring_maj [en, box] with x M p k
  by_cases ha : Active (clip e u) x
  · exact he.clip_box hu p (motor_bound h (g.loc ha).1).1 k
  have q : Ev (boxJet (a x) (hess (clip e u) x) = 0) := by
    filter_upwards [Yard.quiet_hess ha] with _ t; rw [t, ← boxJetL_apply, map_zero]
  vgrow [q]

end LowPass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus
