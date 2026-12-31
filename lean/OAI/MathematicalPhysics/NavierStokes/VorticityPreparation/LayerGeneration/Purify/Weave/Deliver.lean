module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Weave.Playback
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.FrozenKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Delivering amplifier gear actions

* Second scrub turns shear into its phase average to high accuracy:
  drift in phase can be paid by small spatial price **along the control
  axis**, hence also cheap with fast longitudinal carrier present.
  Use periodicity + Gevrey regularity for tiny error.
* Compare actual gear output with the amplification update.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify.Weave

open Set Metric VortexLayer
open scoped FastNormed FastVector ContDiff ComplexConjugate

variable {p : TierBudgets}

section
/-!
## Phase averaging with the last scrub
-/

open _root_.MeasureTheory

/-! A periodic Gevrey function on a very large scale is
almost constant with super-small error. We iterate a first
variation, the real-variable substitute for integration by parts
in its Fourier coefficients. -/

def hushed (p : TierBudgets) : Scale p := ⟨p.κ ^ (0.5 : ℝ), by payfund []⟩

section

open intervalIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

lemma uniform_translate (hp : Function.Periodic f 1) (x) :
    uniform.mean (fun y => f (y + x)) = uniform.mean f := by
  rw [uniform_mean, uniform_mean, integral_comp_add_right, zero_add, add_comm 1,
    hp.intervalIntegral_add_eq _ 0, zero_add]

variable [CompleteSpace E]

lemma period_close (m : ℕ) {n A} (hn : 0 ≤ n) (hu : n + m ≤ limit p)
    (hf : Cloth ((hushed p).rad n) f A) (hp : Function.Periodic f 1) (x) :
    ‖uniform.mean f - f x‖ ≤ 2 * gainDebt p ^ m * A := by
  induction m generalizing n A f with
  | zero =>
      rw [pow_zero, mul_one, two_mul]
      exact (norm_sub_le ..).trans (add_le_add
        (uniform_good.norm (fun _ _ => hf.value _)) (hf.value x))
  | succ m ih =>
      rw [Nat.cast_succ] at hu
      have hnext : n + 1 ≤ limit p := by linarith only [hu, m.cast_nonneg (α := ℝ)]
      have hstep := hf.step hn (le_trans (by linarith only) hnext)
      rw [← uniform_translate hp x]
      conv => lhs; arg 1; rhs; rw [← uniform_good.const (f x)]
      rw [← uniform_good.sub (by have := hf.cont; fun_prop) continuous_const, uniform_mean]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := 2 * gainDebt p ^ (m + 1) * A) ?_).trans (by simp)
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have hv := hf.variation hstep ((hushed p).rad_pos hnext).le t
      have g := ih (add_nonneg hn zero_le_one) (by linarith only [hu]) hv
        (fun z => by rw [add_right_comm z, hp, hp])
      rw [uniform_good.sub (by have := hf.cont; fun_prop) hf.cont,
        uniform_translate hp, sub_self, zero_sub, norm_neg] at g
      rw [add_comm t x, pow_succ, ← mul_assoc, mul_assoc _ (gainDebt p)]
      refine g.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num)
        (pow_nonneg (by payfund []) _)))
      rw [Scale.price, hushed, Real.norm_of_nonneg ht.1.le]
      payfund [hf.nn, ht.1, ht.2]

lemma tiny_close (hf : Cloth (p.κ ^ (0.5 : ℝ)) f (p.tierBudget 200000))
    (hp : Function.Periodic f 1) (x) :
    ‖f x - uniform.mean f‖ ≤ p.V⁻¹ := by
  have h : 0 + (depth p : ℝ) ≤ limit p := by
    rw [depth, zero_add]
    exact (Nat.ceil_lt_add_one (by payfund [])).le.trans (by payfund [])
  rw [norm_sub_rev]
  refine (period_close _ (A := p.tierBudget 200000) le_rfl h
    (by rw [Scale.rad_zero]; exact hf) hp x).trans ?_
  payfund [depth_tiny p, pow_nonneg (by payfund [] : 0 ≤ gainDebt p) (depth p)]

end

/-! ## Locking the fast parameter by translation -/

abbrev ponder (p : TierBudgets) := p.κ ^ (0.5 : ℝ)

def glide (p : TierBudgets) (i : Fin 3) : ℝ →L[ℝ] R3 :=
  ContinuousLinearMap.toSpanSingleton ℝ (-p.ampFreq⁻¹ • unitVec i)

lemma glide_norm (p : TierBudgets) (i) : ‖glide p i‖ = p.ampFreq⁻¹ := by
  simp [glide, norm_smul, abs_of_pos (show 0 < p.ampFreq by payfund [])]

lemma glide_coord (p : TierBudgets) (i t) :
    glide p i t i = t * -p.ampFreq⁻¹ := by simp [glide]

lemma glide_cross (p : TierBudgets) {i j} (h : j ≠ i) (t) :
    glide p i t j = 0 := by simp [glide, h]

variable {i : Fin 3}

lemma wash_glide (hi : i ≠ 0) (v : R3) :
    Cloth (ponder p) (fun r => p.washK (v + glide p i r)) (p.tierBudget 196000) := by
  let L := p.scrubB • glide p i
  have hl : ‖L‖ * ponder p ≤ (p.tierBudget 158000)⁻¹ := by
    unfold L
    rw [norm_smul, glide_norm]; payfund []
  have he : p.scrubD (p.scrubB • unitVec i) = unitVec i := by
    rw [map_smul, TierBudgets.scrubD_axis, TierBudgets.scrubRate, ite_eq_right hi, smul_smul,
      mul_inv_cancel₀ (by payfund []), one_smul]
  have eq r : p.scrubD (L r) = glide p i r := by
    simp only [L, glide, smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    rw [smul_comm _ r, smul_comm p.scrubB, map_smul, map_smul, he]
  intro k x
  have h := p.scrub_fine.scaled k (v + glide p i x)
  rw [← neg_add_cancel (L x)] at h
  have g := h.pull L hl
  simp only [map_add, map_neg, eq] at g
  simp only [← add_assoc, add_neg_cancel_right] at g
  exact g

local notation "B" => closedBall (0 : R3) 1

lemma glide_loc {v : R3} {r : ℝ} (hr : ‖r‖ ≤ 1)
    (hv : p.washK (v + glide p i r) ≠ 0) : v ∈ B := by
  have h := p.scrub_wash.supp (subset_tsupport _ hv)
  rw [mem_ball, dist_zero_right] at h
  rw [mem_closedBall, dist_zero_right, ← add_sub_cancel_right v (glide p i r)]
  payfund [h, hr, glide_norm p i]

lemma scrub_clip (f : Field) (x) :
    p.scrub f x = ∫ v in B, p.washK v • f (x + v) := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro v hv
  have : p.washK v = 0 := by
    by_contra hn
    exact hv (glide_loc (i := 0) (r := 0) (p := p) (by simp) (by simpa using hn))
  rw [this, zero_smul]

/-- Slow along the fast coordinate once the fast phase is peeled off. -/
structure Drifts (p : TierBudgets) (i : Fin 3) (Z : ℝ → Field) : Prop where
  cont : Continuous (Function.uncurry Z)
  per x : Function.Periodic (fun t => Z t x) 1
  cloth t v : Cloth (ponder p) (fun r => Z t (v + glide p i r)) (p.tierBudget 180000)

namespace Drifts

def sample (p : TierBudgets) (i : Fin 3) (Z : ℝ → Field) (x : R3) (s : ℝ) :=
  p.scrub (fun y => Z (s + p.ampFreq * y i) y) x

def lock (p : TierBudgets) (i : Fin 3) (Z : ℝ → Field) (x : R3) (s : ℝ) (v : R3) (r : ℝ) :=
  p.washK (v + glide p i r) • Z (s + p.ampFreq * (x + v) i) (x + v + glide p i r)

variable {Z : ℝ → Field}

lemma sample_shift (x s) {r} (hr : ‖r‖ ≤ 1) :
    sample p i Z x (s + r) = ∫ v in B, lock p i Z x s v r := by
  unfold sample TierBudgets.scrub Brush.act
  rw [← integral_add_right_eq_self _ (glide p i r)]
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  · apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro v
    have eq : s + r + p.ampFreq * (x + v + glide p i r) i = s + p.ampFreq * (x + v) i := by
      change s + r + p.ampFreq * ((x + v) i + glide p i r i) = _
      rw [glide_coord]
      have hn : p.ampFreq ≠ 0 := by payfund []
      field_simp; ring
    dsimp only
    rw [← add_assoc x, eq]; rfl
  · intro v hv
    have hz : p.washK (v + glide p i r) = 0 :=
      by_contra fun h => hv (glide_loc hr h)
    rw [lock, hz, zero_smul]

variable (h : Drifts p i Z)
include h

lemma sample_per (x) : Function.Periodic (sample p i Z x) 1 := by
  intro s
  unfold sample
  congr 2
  funext y
  rw [add_right_comm]; exact h.per _ _

lemma lock_cont (x s r) : Continuous (fun v => lock p i Z x s v r) :=
  (p.scrub_wash.smooth.continuous.comp
    (continuous_id.add (continuous_const (y := glide p i r)))).smul
  (h.cont.comp (f := fun v => (s + p.ampFreq * (x + v) i, x + v + glide p i r)) (by fun_prop))

lemma sample_cloth (hi : i ≠ 0) (x) :
    Cloth (ponder p) (sample p i Z x) (p.tierBudget 200000) := by
  intro k s
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨(Measure.restrict_apply_univ _).trans_lt (isCompact_closedBall _ _).measure_lt_top⟩
  have bound v : JetBoundOn k 2 (ponder p) (lock p i Z x s v) univ
      (p.tierBudget 196000 * p.tierBudget 180000) :=
    fun r _ => (wash_glide hi v).smul (h.cloth _ _) k r
  have hjet := jetOn_integral (μ := volume.restrict B) isOpen_univ (by payfund [])
    (integrable_const _) (Filter.Eventually.of_forall bound)
    (fun r _ => (h.lock_cont x s r).aestronglyMeasurable) 0 trivial
  have hj := hjet.congr (g := fun r => sample p i Z x (s + r))
    (Filter.eventuallyEq_of_mem (closedBall_mem_nhds _ zero_lt_one) fun r hr =>
      sample_shift _ _ (by simpa using hr))
  rw [setIntegral_const, smul_eq_mul] at hj
  have g := JetBoundAt.shift (a := -s) (x := s) (f := fun r => sample p i Z x (s + r))
    (by rw [neg_add_cancel]; exact hj)
  simp only [← add_assoc, add_neg_cancel, zero_add] at g
  exact g.weaken (by payfund [measureReal_nonneg, volume_closedBall_le 0 (r := 1) zero_le_one])

lemma sample_mean (x) :
    uniform.mean (sample p i Z x) = p.scrub (fun y => uniform.mean (fun t => Z t y)) x := by
  let m (t : ℝ) (v : R3) := Z (t + p.ampFreq * (x + v) i) (x + v)
  have eq v : uniform.mean (fun t => Z t (x + v)) = ∫ t in Ioc 0 1, m t v := by
    rw [← uniform_translate (f := fun t => Z t (x + v)) (h.per _)
      (p.ampFreq * (x + v) i),
      uniform_mean, intervalIntegral.integral_of_le zero_le_one]
  rw [uniform_mean, intervalIntegral.integral_of_le zero_le_one, scrub_clip]
  simp_rw [sample, scrub_clip, eq, ← integral_smul]
  apply integral_integral_swap
  have hc : Continuous (Function.uncurry (fun t v => p.washK v • m t v)) :=
    (p.scrub_wash.smooth.continuous.comp continuous_snd).smul
    (h.cont.comp (f := fun z : ℝ × R3 =>
      (z.1 + p.ampFreq * (x + z.2) i, x + z.2)) (by fun_prop))
  rw [Measure.prod_restrict]
  exact (hc.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)

theorem averaging (hi : i ≠ 0) (x) :
    ‖p.scrub (fun y => Z (p.ampFreq * y i) y) x -
      p.scrub (fun y => uniform.mean (fun t => Z t y)) x‖ ≤ p.V⁻¹ := by
  rw [← h.sample_mean]
  simpa only [sample, zero_add] using tiny_close (h.sample_cloth hi x) (h.sample_per x) 0

end Drifts

end

/-!
## Playback through one amplification module
-/

open Beat

lemma mat_flash (a : Setting p) (o x) :
    ofRealMat ℂ ((Shear.amplify o).mat a false x) =
      plate a o (p.ampFreq * x (tx o)) := by
  rw [mat_impulse, Shear.slope, Shear.coord, map_add, map_real_smul, map_real_smul,
    ofRealVec_unitVec, ofRealVec_unitVec, Complex.ofReal_mul, plate, mild,
    sub_sub, ← mul_smul, mul_comm _ (a.A : ℂ)]
  apply ContinuousLinearMap.ext; intro v
  rw [sub_apply, sub_apply, add_apply, smul_apply, smul_apply,
    elementary_apply, elementary_apply, ← mul_smul, ← mul_smul, ← add_smul,
    outer_apply, dot_add_left, dot_smul_left, dot_smul_left,
    dot_unitVec_left, dot_unitVec_left]

def duoAmplify (a : Setting p) (j : ℕ) (l : ℝ) (o : Bool) (G : Duo) : Duo :=
  duoWash p j l (duoTool a j l o (duoWash p j l G))

namespace Job
variable (w : Job p)

/-- Modulated wave just before the second scrub. -/
def flashNote (j : ℕ) (l : ℝ) (z : ℂ) (o : Bool) (G : Duo) (t : ℝ) (x : R3) :=
  (z * wave l x) • flash w.a l o t (w.raw j G (x + -kickShift w.a o t))

lemma flashNote_sample (j l z o G x) :
    w.flashNote j l z o G (p.ampFreq * x (tx o)) x =
      boost w.a l • w.a.relabel (.amplify o) false (w.play j l z G) x := by
  have back : (Shear.amplify o).back w.a x =
      x + -kickShift w.a o (p.ampFreq * x (tx o)) :=
    sub_eq_add_neg _ _
  rw [Setting.relabel, mat_flash, back, play_raw, wave_add, kick_wave,
    map_smul, ← Complex.coe_smul (boost w.a l),
    flashNote, flash, smul_apply, ← mul_smul, ← mul_smul]
  congr 1; ring

namespace Fits

variable {w : Job p} {k n G A} (h : w.Fits k n G A)
include h

lemma flashNote_mean (j l z o x) :
    uniform.mean (fun t => w.flashNote j l z o G t x) =
      w.play j l z (duoTool w.a j l o G) x := by
  let band (c : Bool) (t : ℝ) := flash w.a l o t (G c
    (unwind w.a (oddFlag j) x + (frame j c).matrix (-kickShift w.a o t)))
  have hc c : Continuous (band c) := by
    exact (continuous_flash _ _ _).clm_apply ((h.diff c).continuous.comp (by fun_prop))
  have eq c t : G c (unwind w.a (oddFlag j) (x + -kickShift w.a o t)) = _ :=
    unwind_shift w.a (frame j c) (h.seat c) x (by rw [norm_neg]; payfund [shift_size w.a o t])
  simp only [flashNote, raw, Pi.add_apply, map_add, eq, Sampler.smul]
  change _ • uniform.mean (fun t => band false t + band true t) = _
  rw [uniform_good.add (hc _) (hc _), play_raw, raw, Pi.add_apply,
    duoTool, duoTool, tool_actual _ _ _ _ (h.diff _), tool_actual _ _ _ _ (h.diff _)]

lemma flashNote_drift (j l) {z} (hz : ‖z‖ ≤ 1) (o) (hA : A ≤ 1e18) :
    Drifts p (tx o) (w.flashNote j l z o G) where
  cont := ((continuous_const (y := z)).mul ((continuous_wave l).comp continuous_snd)).smul
    (((continuous_flash w.a l o).comp continuous_fst).clm_apply
      ((h.raw_cloth j).cont.comp
        (continuous_snd.add ((continuous_kickShift w.a o).comp continuous_fst).neg)))
  per x t := by
    simp only [flashNote, kickShift_periodic w.a o t, flash, hue,
      plate_periodic w.a o t, (stencil w.a).g.per t]
  cloth t v := by
    have eq r : wave l (v + glide p (tx o) r) = wave l v := by
      have ne : tx o ≠ 0 := Shear.coord_ne (.amplify o)
      simp [wave_as, glide_cross p ne.symm]
    simp_rw [flashNote, eq, add_right_comm v _ (-kickShift w.a o t)]
    have hg : ‖glide p (tx o)‖ * ponder p ≤ envelopeRad p := by
      rw [glide_norm]; payfund []
    apply ((Cloth.const _).smul (((h.raw_cloth j).pull _ _ hg).post _)).relax
    payfund [norm_wave l v, hz, flash_size w.a l o t, h.nn, hA]

end Fits

lemma module_play {k G} (h : w.Fits k 0 G 1e16)
    (j) {l} (hl : Snapped p l) {z} (hz : ‖z‖ ≤ 1) (o x) :
    ‖boost w.a l • Amp.moduleLead w.a o (w.play j l z G) x -
      w.play j l z (duoAmplify w.a j l o G) x‖ ≤ p.V⁻¹ := by
  have h₁ := h.washed j l (by norm_num)
  have h₂ := h₁.tooled j hl o (by norm_num)
  rw [Amp.moduleLead, h.play_wash, duoAmplify, ← h₂.play_wash]
  have g := (h₁.flashNote_drift j l hz o (by norm_num)).averaging (Shear.coord_ne (.amplify o)) x
  simp_rw [w.flashNote_sample, h₁.flashNote_mean] at g
  rwa [scrub_fog, ← Pi.smul_apply, ← fog_smul]

end Job

end VorticityPreparation.LayerGeneration.Purify.Weave

end

end OAI.MathematicalPhysics.NavierStokes
