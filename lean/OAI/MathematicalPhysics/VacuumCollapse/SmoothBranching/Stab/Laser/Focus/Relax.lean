module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Home
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A retarded low-pass

Part of the frequency gap argument of [V] L5. We will isolate
a frequency band using a high power of a first order resolvent,
instead of literally using a Fourier multiplier. This file develops
the ordinary (non-asymptotic) part of the filter calculus.

We use

    relax D f = ∫₀¹ D exp(-Ds) • lag s f ds

(written using an exponential change of variables). `low D n` is its n-th power.
Only the past one unit of time matters. Weighted L² norms with a non-increasing
weight see an exact contraction. Multiplication interacts well with the
filter: see `comm_est`. All of this uses smooth compactly supported functions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open WJ Ultra
open _root_.Filter
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open MeasureTheory Gauge

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [MeasurableSpace A] [OpensMeasurableSpace A]
  {μ : Measure A} [IsFiniteMeasureOnCompacts μ]
  {S : Set A} {f : A → X → E}

lemma cd_integral (hs : IsCompact S) (h : ∀ a ∈ S, ∀ x : X,
    ContDiffAt ℝ ∞ (Function.uncurry f) (a, x)) :
    ContDiff ℝ ∞ (fun x => ∫ a in S, f a x ∂μ) := by
  refine contDiff_iff_contDiffAt.mpr fun x => contDiffAt_setIntegral_compact hs ?_ (by decide)
  intro a ha
  exact (h a ha x).comp (x, a) (contDiffAt_snd.prodMk contDiffAt_fst)

lemma pd_integral (hs : IsCompact S) (h : ∀ a ∈ S, ∀ x : X,
    ContDiffAt ℝ ∞ (Function.uncurry f) (a, x)) (i : Fin 4) (x : X) :
    pd i (fun z => ∫ a in S, f a z ∂μ) x = ∫ a in S, pd i (f a) x ∂μ := by
  unfold pd
  rw [(hasFDerivAt_setIntegral_compact hs (f := fun z a => f a z) _).fderiv]
  · apply ContinuousLinearMap.integral_apply
    apply ContinuousOn.integrableOn_compact hs
    intro a ha
    exact ((h a ha x).fderiv contDiffAt_const (show (∞:ℕ∞ω) + 1 ≤ ∞ by decide)).continuousAt.continuousWithinAt
  · exact fun a ha => ((h a ha x).comp (x, a) (contDiffAt_snd.prodMk contDiffAt_fst)).of_le
      (by decide)

end

variable {a b D h : ℝ} {f g : X → E}

def Past (b : ℝ) (f g : X → E) := ∀ x : X, x 0 < b → f x = g x

protected lemma Past.pd (h : Past b f g) (i : Fin 4) :
    Past b (pd i f) (pd i g) :=
  fun x hx => Filter.EventuallyEq.pd_eq (((continuous_apply 0).continuousAt.eventually_lt continuousAt_const hx).mono
    fun y hy => h y hy : f =ᶠ[𝓝 x] g)

structure Sound (a : ℝ) (f : X → E) : Prop where
  cd : ContDiff ℝ ∞ f
  cp : HasCompactSupport f
  start : Past a f 0

def act (L : X → E →L[ℝ] F) (f : X → E) : X → F := fun x => L x (f x)

namespace Sound

lemma diff (hf : Sound a f) {x : X} : DifferentiableAt ℝ f x :=
  hf.cd.differentiable (by decide) x

lemma zero : Sound a (0 : X → E) :=
  ⟨contDiff_const, HasCompactSupport.zero, fun _ _ => rfl⟩

lemma add (hf : Sound a f) (hg : Sound a g) : Sound a (f + g) :=
  ⟨hf.cd.add hg.cd, hf.cp.add hg.cp, fun x hx => by simp [hf.start x hx, hg.start x hx]⟩

lemma sub (hf : Sound a f) (hg : Sound a g) : Sound a (f - g) :=
  ⟨hf.cd.sub hg.cd, hf.cp.sub hg.cp, fun x hx => by simp [hf.start x hx, hg.start x hx]⟩

lemma by_smooth (hf : Sound a f) {c : X → ℝ} (hc : ContDiff ℝ ∞ c) :
    Sound a (c • f) :=
  ⟨hc.smul hf.cd, hf.cp.smul_left, fun x hx => by simp [hf.start x hx]⟩

lemma smul (hf : Sound a f) (c : ℝ) : Sound a (c • f) :=
  hf.by_smooth contDiff_const

protected lemma act (hf : Sound a f) {L : X → E →L[ℝ] F} (hL : ContDiff ℝ ∞ L) :
    Sound a (act L f) := by
  refine ⟨hL.clm_apply hf.cd, .of_support_subset_isCompact hf.cp ?_, fun x hx => ?_⟩
  · intro x hx
    exact subset_tsupport f fun hz => hx (by simp [act, hz])
  · simp [Focus.act, hf.start x hx]

lemma map (hf : Sound a f) (L : E →L[ℝ] F) :
    Sound a (fun x => L (f x)) :=
  hf.act contDiff_const

protected lemma pd (hf : Sound a f) (i : Fin 4) : Sound a (pd i f) := by
  refine ⟨hf.cd.pd i (by decide), .of_support_subset_isCompact hf.cp ?_,
    fun x hx => (hf.start.pd i x hx).trans pd_zero⟩
  intro x hx
  by_contra hn
  exact hx ((notMem_tsupport_iff_eventuallyEq.mp hn).pd_eq.trans pd_zero)

end Sound

def back (s : ℝ) (x : X) := x - s • tx 1 0

@[simp] lemma back_zero (x : X) : back 0 x = x := by simp [back]

@[simp] lemma back_t (s : ℝ) (x : X) : back s x 0 = x 0 - s := by simp [back]

lemma back_lt {x : X} (hx : x 0 < b) (hh : 0 ≤ h) : back h x 0 < b := by
  rw [back_t]; linarith

def lag (s : ℝ) (f : X → E) (x : X) := f (back s x)

protected lemma Sound.lag (hf : Sound a f) (hh : 0 ≤ h) : Sound a (lag h f) :=
  ⟨hf.cd.comp (contDiff_id.sub contDiff_const),
    hf.cp.comp_homeomorph (Homeomorph.subRight _),
    fun _ hx => hf.start _ (back_lt hx hh)⟩

lemma pd_translate {x z : X} (hf : DifferentiableAt ℝ f (x - z)) (i : Fin 4) :
    pd i (fun y => f (y - z)) x = pd i f (x - z) := by
  unfold pd
  have k := hf.hasFDerivAt.comp (f := fun y => y - z) x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z)
  exact DFunLike.congr_fun k.fderiv _

lemma lag_deriv {s : ℝ} {x : X} (hf : DifferentiableAt ℝ f (back s x)) :
    HasDerivAt (fun t => lag t f x) (-lag s (pd 0 f) x) s := by
  have p : HasDerivAt (fun t => back t x) (-tx 1 0) s := by
    simpa using! (((hasDerivAt_id' s).smul_const (tx 1 0 : X)).const_sub x)
  simpa only [lag, pd, tx_one, map_neg] using! (hf.hasFDerivAt.comp_hasDerivAt s p)

/-- Admissible weight for an exact contraction. -/
structure Fades (w : X → ℝ) : Prop where
  cont : Continuous w
  le (x : X) {s : ℝ} : 0 ≤ s → |w x| ≤ |w (back s x)|

namespace Fades

variable {w : X → ℝ} (hw : Fades w)
include hw

lemma ball (hf : Sound a f) :
    L2 volume (w • f) (wn w f) :=
  wn_ball hw.cont hf.cd.continuous hf.cp

lemma add (hf : Sound a f) (hg : Sound a g) : wn w (f+g) ≤ wn w f + wn w g := by
  refine L_valid.norm_le ((hw.ball hf).lpair (hw.ball hg) fun x => ?_)
  rw [Pi.add_apply, smul_add]
  exact norm_add_le ..

lemma sub (hf : Sound a f) (hg : Sound a g) : wn w (f-g) ≤ wn w f + wn w g := by
  refine L_valid.norm_le ((hw.ball hf).lpair (hw.ball hg) fun x => ?_)
  rw [Pi.sub_apply, smul_sub]
  exact norm_sub_le ..

lemma smul (hf : Sound a f) (c : ℝ) : wn w (c • f) ≤ |c| * wn w f := by
  refine L_valid.norm_le ((hw.ball hf).lscale (abs_nonneg c) fun x => ?_)
  rw [Pi.smul_apply, smul_comm, norm_smul]; exact le_rfl

lemma lag_ball (hf : Sound a f) (hh : 0 ≤ h) :
    L2 volume (w • lag h f) (wn w f) := by
  have p : MeasurePreserving (back h) volume volume :=
    measurePreserving_sub_right volume _
  refine ((hw.ball hf).lmp p).ldom fun x => ?_
  change ‖w x • f _‖ ≤ ‖w _ • f _‖
  rw [norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right (hw.le x hh) (norm_nonneg _)

lemma lag_le (hf : Sound a f) (hh : 0 ≤ h) : wn w (lag h f) ≤ wn w f :=
  L_valid.norm_le (hw.lag_ball hf hh)

end Fades

variable {w : X → ℝ}

def Ends (w : X → ℝ) (b : ℝ) : Prop := ∀ x : X, b ≤ x 0 → w x = 0

lemma Ends.congr (e : Ends w b) (h : Past b f g) : wn w f = wn w g := by
  unfold wn
  congr 1; funext x
  rcases lt_or_ge (x 0) b with l|l
  · rw [h x l]
  · simp only [e x l, zero_smul]

lemma wn_zero (w : X → ℝ) : wn w (0 : X → E) = 0 := by
  apply le_antisymm _ (wn_nonneg ..)
  apply L_valid.norm_le
  simp only [Pi.zero_apply, smul_zero]; exact ball.lzero

/-! ### Time averages -/

abbrev block : Set ℝ := Set.Icc 0 1

lemma prob_block : IsProbabilityMeasure (volume.restrict block) :=
  ⟨by simp [block]⟩

structure Waits (s : ℝ → ℝ) : Prop where
  cont : Continuous s
  cd : ∀ t ∈ block, ContDiffAt ℝ ∞ s t
  nn : ∀ t ∈ block, 0 ≤ s t

def spill (s : ℝ → ℝ) (f : X → E) (x : X) :=
  ∫ t in block, lag (s t) f x

namespace Waits

variable {s : ℝ → ℝ} (hs : Waits s)
include hs

lemma int (hf : Sound a f) (x : X) :
    IntegrableOn (fun t => lag (s t) f x) block :=
  (hf.cd.continuous.comp (continuous_const.sub (hs.cont.smul continuous_const))).continuousOn.integrableOn_compact
    isCompact_Icc

lemma joint (hf : Sound a f) (t) (ht : t ∈ block) (x : X) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun t => lag (s t) f)) (t, x) :=
  hf.cd.contDiffAt.comp (t, x) (contDiffAt_snd.sub
    (((hs.cd t ht).comp (t, x) contDiffAt_fst).smul contDiffAt_const))

lemma past (h : Past b f g) : Past b (spill s f) (spill s g) :=
  fun _ hx => setIntegral_congr_fun measurableSet_Icc fun t ht =>
    h _ (back_lt hx (hs.nn t ht))

lemma sound (hf : Sound a f) : Sound a (spill s f) := by
  refine ⟨cd_integral isCompact_Icc (hs.joint hf), ?_, ?_⟩
  · have hc : Continuous (fun z : X × ℝ => z.1 + s z.2 • tx 1 0) :=
      continuous_fst.add ((hs.cont.comp continuous_snd).smul continuous_const)
    refine .of_support_subset_isCompact
      ((hf.cp.prod (show IsCompact block by exact isCompact_Icc)).image hc) ?_
    intro x hx
    by_contra hn; apply hx
    unfold spill
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht; by_contra he
    exact hn ⟨(back (s t) x, t), ⟨subset_tsupport f he, ht⟩, sub_add_cancel ..⟩
  · intro x hx
    rw [hs.past hf.start x hx]; simp [spill, lag]

lemma pd_spill (hf : Sound a f) (i : Fin 4) :
    pd i (spill s f) = spill s (pd i f) := by
  funext x; unfold spill
  rw [pd_integral isCompact_Icc (hs.joint hf)]
  exact integral_congr_ae (Eventually.of_forall fun t => pd_translate hf.diff i)

lemma contract (hw : Fades w) (hf : Sound a f) : wn w (spill s f) ≤ wn w f := by
  apply L_valid.norm_le
  simp only [spill, ← integral_smul]
  have := prob_block
  refine ball.lminkowski (v := fun t x => w x • lag (s t) f x) ?_
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hw.lag_ball hf (hs.nn t ht))
  apply Continuous.aestronglyMeasurable
  exact (hw.cont.comp continuous_snd).smul (hf.cd.continuous.comp
    (continuous_snd.sub ((hs.cont.comp continuous_fst).smul continuous_const)))

end Waits

lemma block_ftc [CompleteSpace E] (F : ℝ → E) {g : ℝ → E}
    (hint : IntegrableOn g block)
    (h : ∀ t ∈ block, HasDerivAt F (g t) t) :
    ∫ t in block, g t = F 1 - F 0 := by
  rw [block, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
  · rw [Set.uIcc_of_le zero_le_one]; exact h
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]; exact hint

lemma Waits.ftc [CompleteSpace E] {s : ℝ → ℝ} (hs : Waits s)
    (hf : Sound a f) (x : X) (c : ℝ) (F : ℝ → E)
    (h : ∀ t ∈ block, HasDerivAt F (c • lag (s t) f x) t) :
    c • spill s f x = F 1 - F 0 := by
  rw [spill, ← integral_smul]
  exact block_ftc F (Integrable.smul c (hs.int hf x)) h

lemma waits_line (hh : 0 ≤ h) : Waits (fun t => h*t) :=
  ⟨continuous_const.mul continuous_id',
    fun _ _ => contDiffAt_const.mul contDiffAt_id, fun _ ht => mul_nonneg hh ht.1⟩

lemma lag_difference [CompleteSpace E] (hh : 0 ≤ h) (hf : Sound a f) :
    h • spill (fun t => h*t) (pd 0 f) = f - lag h f := by
  funext x; rw [Pi.smul_apply, (waits_line hh).ftc (hf.pd 0) x h
    (fun t => -lag (h*t) f x) ?_]
  · simp [lag, sub_eq_add_neg, add_comm]
  · intro t _
    have hm : HasDerivAt (fun t => h*t) h t := by simpa using (hasDerivAt_id' t).const_mul h
    have k := ((lag_deriv (x := x) hf.diff).scomp t hm).neg
    rw [smul_neg, neg_neg] at k
    exact k

lemma Fades.difference [CompleteSpace E] (hw : Fades w) (hh : 0 ≤ h) (hf : Sound a f) :
    wn w (f - lag h f) ≤ h * wn w (pd 0 f) := by
  rw [← lag_difference hh hf]
  refine (hw.smul ((waits_line hh).sound (hf.pd 0)) h).trans ?_
  rw [abs_of_nonneg hh]
  exact mul_le_mul_of_nonneg_left ((waits_line hh).contract hw (hf.pd 0)) hh

/-! ### Exponential averaging -/

def mass (D : ℝ) := 1 - Real.exp (-D)

/-- `exp(-Ds)` as integration variable, rescaled to [0,1]. -/
def density (D t : ℝ) :=
  max (Real.exp (-D)/2) (Real.exp (-D) + mass D * t)

def delay (D t : ℝ) := -(Real.log (density D t)) * D⁻¹

lemma mass_range (hd : 0 < D) : 0 < mass D ∧ mass D ≤ 1 :=
  ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)),
    sub_le_self _ (Real.exp_pos _).le⟩

lemma density_pos (D t : ℝ) : 0 < density D t :=
  (half_pos (Real.exp_pos _)).trans_le (le_max_left ..)

lemma density_germ (hd : 0 < D) {t : ℝ} (ht : t ∈ block) :
    density D =ᶠ[𝓝 t] fun r => Real.exp (-D) + mass D * r := by
  exact (continuousAt_const.eventually_lt
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
    ((half_lt_self (Real.exp_pos _)).trans_le
      (le_add_of_nonneg_right (mul_nonneg (mass_range hd).1.le ht.1)))).mono
      fun _ hx => max_eq_right hx.le

lemma waits_delay (hd : 0 < D) : Waits (delay D) where
  cont :=
    have hc : Continuous (density D) := continuous_const.max
      (continuous_const.add (continuous_const.mul continuous_id'))
    (hc.log fun _ => (density_pos ..).ne').neg.mul continuous_const
  cd t ht :=
    have hc : ContDiffAt ℝ ∞ (density D) t :=
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).congr_of_eventuallyEq
        (density_germ hd ht)
    (hc.log (density_pos ..).ne').neg.mul contDiffAt_const
  nn t ht := by
    refine mul_nonneg (neg_nonneg.mpr (Real.log_nonpos (density_pos ..).le ?_))
      (inv_nonneg.mpr hd.le)
    rw [(density_germ hd ht).self_of_nhds]
    calc
      _ ≤ Real.exp (-D) + mass D * 1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 (mass_range hd).1.le)
      _ = 1 := by unfold mass; ring

def relax (D : ℝ) (f : X → E) : X → E :=
  mass D • spill (delay D) f

protected lemma Sound.relax (hf : Sound a f) (hd : 0 < D) : Sound a (relax D f) :=
  ((waits_delay hd).sound hf).smul _

lemma Fades.relax_le (hw : Fades w) (hd : 0 < D) (hf : Sound a f) :
    wn w (relax D f) ≤ wn w f := by
  refine (hw.smul ((waits_delay hd).sound hf) (mass D)).trans ?_
  rw [abs_of_pos (mass_range hd).1]
  exact (mul_le_of_le_one_left (wn_nonneg ..) (mass_range hd).2).trans
    ((waits_delay hd).contract hw hf)

def boost (D : ℝ) (f : X → E) := f + D⁻¹ • pd 0 f

protected lemma Sound.boost (hf : Sound a f) (D : ℝ) : Sound a (boost D f) :=
  hf.add ((hf.pd 0).smul _)

private lemma delay_diff (hd : 0 < D) (hf : Sound a f) (x : X) {t : ℝ} (ht : t ∈ block) :
    HasDerivAt (fun r => density D r • lag (delay D r) f x)
      (mass D • lag (delay D t) (boost D f) x) t := by
  have hm : HasDerivAt (density D) (mass D) t := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (density_germ hd ht)
    simpa using ((hasDerivAt_id' t).const_mul (mass D)).const_add (Real.exp (-D))
  have hn := (density_pos D t).ne'
  have hs : HasDerivAt (delay D) (-(mass D / density D t) * D⁻¹) t :=
    (hm.log hn).neg.mul_const _
  have k := hm.smul ((lag_deriv (x := x) hf.diff).scomp t hs)
  rw [← mul_smul, ← mul_assoc, mul_neg, mul_div_cancel₀ _ hn, neg_mul, neg_smul, smul_neg,
      neg_neg, mul_smul, add_comm, ← smul_add] at k
  exact k

lemma relax_boost [CompleteSpace E] (hd : 0 < D) (hf : Sound a f) :
    Past (a+1) (relax D (boost D f)) f := by
  have z : density D 0 = Real.exp (-D) := by
    rw [(density_germ hd (t := 0) ⟨le_rfl, zero_le_one⟩).self_of_nhds]; ring
  have o : density D 1 = 1 := by
    rw [(density_germ hd (t := 1) ⟨zero_le_one, le_rfl⟩).self_of_nhds]; unfold mass; ring
  intro x hx
  rw [relax, Pi.smul_apply, (waits_delay hd).ftc (hf.boost D) x _ _
    (fun t => delay_diff hd hf x), delay, delay, z, o]
  simp only [Real.log_one, neg_zero, zero_mul, one_smul, Real.log_exp, neg_neg,
    mul_inv_cancel₀ hd.ne', lag, back_zero]
  rw [hf.start (back 1 x) (by rw [back_t]; linarith)]
  simp

/-! ### Iteration -/

def low (D : ℝ) (n : ℕ) (f : X → E) : X → E :=
  (relax D)^[n] f

@[simp] lemma low_zero (D : ℝ) (f : X → E) : low D 0 f = f := rfl

lemma low_succ (D : ℝ) (n : ℕ) (f : X → E) :
    low D (n+1) f = relax D (low D n f) :=
  Function.iterate_succ_apply' ..

lemma low_succ' (D : ℝ) (n : ℕ) (f : X → E) :
    low D (n+1) f = low D n (relax D f) :=
  Function.iterate_succ_apply ..

protected lemma Sound.low (hf : Sound a f) (hd : 0 < D) (n : ℕ) :
    Sound a (low D n f) := by induction n; assumption; rw [low_succ]; exact Sound.relax ‹_› hd

lemma Fades.low_le (hw : Fades w) (hd : 0 < D) (hf : Sound a f) (n : ℕ) :
    wn w (low D n f) ≤ wn w f := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [low_succ]; exact (hw.relax_le hd (hf.low hd n)).trans ih

protected lemma Past.low (h : Past b f g) (hd : 0 < D) (n : ℕ) :
    Past b (low D n f) (low D n g) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [low_succ, low_succ]
    intro x hx
    exact congrArg (mass D • ·) ((waits_delay hd).past ih x hx)

lemma low_smul (D : ℝ) (n : ℕ) (c : ℝ) (f : X → E) :
    low D n (c • f) = c • low D n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [low_succ, low_succ, ih]
    simp only [relax, Pi.smul_apply, spill, lag, integral_smul]
    exact smul_comm ..

lemma low_lag (D : ℝ) (n : ℕ) (s : ℝ) (f : X → E) :
    low D n (lag s f) = lag s (low D n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [low_succ, low_succ, ih]
    have e : ∀ x t, back s (back t x) = back t (back s x) :=
      fun _ _ => sub_right_comm ..
    funext x
    simp only [relax, lag, Pi.smul_apply, spill, e]

section
variable (hd : 0 < D)
include hd

lemma low_add (hf : Sound a f) (hg : Sound a g) (n : ℕ) :
    low D n (f + g) = low D n f + low D n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [low_succ, low_succ, low_succ, ih]
    funext x
    simp only [relax, spill, Pi.smul_apply, Pi.add_apply,
      ← smul_add, ← integral_add ((waits_delay hd).int (hf.low hd n) x)
        ((waits_delay hd).int (hg.low hd n) x)]
    rfl

lemma low_sub (hf : Sound a f) (hg : Sound a g) (n : ℕ) :
    low D n (f - g) = low D n f - low D n g := by
  apply eq_sub_of_add_eq
  rw [← low_add hd (hf.sub hg) hg, sub_add_cancel]

lemma pd_low (hf : Sound a f) (n : ℕ) (i : Fin 4) :
    pd i (low D n f) = low D n (pd i f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [low_succ, low_succ, relax, pd_const_smul, (waits_delay hd).pd_spill (hf.low hd n), ih]
    rfl

lemma low_boost (hf : Sound a f) (n : ℕ) :
    low D n (boost D f) = boost D (low D n f) := by
  rw [boost, boost, low_add hd hf ((hf.pd _).smul _), low_smul, pd_low hd hf]

variable [CompleteSpace E]

lemma low_map [CompleteSpace F] (hf : Sound a f) (L : E →L[ℝ] F) (n : ℕ) :
    low D n (fun x => L (f x)) = fun x => L (low D n f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [low_succ, low_succ, ih]
    funext x
    simp only [relax, spill, Pi.smul_apply, map_smul,
      ← L.integral_comp_comm ((waits_delay hd).int (hf.low hd n) x)]
    rfl

lemma boost_relax (hf : Sound a f) : Past (a+1) (boost D (relax D f)) f := by
  change Past _ (boost D (low D 1 f)) _
  rw [← low_boost hd hf]
  exact relax_boost hd hf

end

lemma boost_sub (D : ℝ) (hf : Sound a f) (hg : Sound a g) :
    boost D (f-g) = boost D f - boost D g := by
  have e : pd 0 (f-g) = pd 0 f - pd 0 g := funext fun _ => pd_sub hf.diff hg.diff
  rw [boost, boost, boost, e, smul_sub]
  abel

lemma unboost (hd : 0 < D) (f : X → E) :
    pd 0 f = D • (boost D f - f) := by
  rw [boost, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]

lemma Ends.later (e : Ends w b) {c} (le : b ≤ c) : Ends w c := fun x hx => e x (le.trans hx)

namespace Fades

variable [CompleteSpace E] (hw : Fades w) (e : Ends w (a+1)) (hd : 0 < D)
include hw e hd

lemma unboost_le (hf : Sound a f) :
    wn w f ≤ wn w (boost D f) := by
  rw [← e.congr (relax_boost hd hf)]
  exact hw.relax_le hd (hf.boost D)

lemma pd_le (hf : Sound a f) :
    wn w (pd 0 f) ≤ D * (2 * wn w (boost D f)) := by
  nth_rw 1 [unboost hd f]
  refine (hw.smul ((hf.boost D).sub hf) _).trans ?_
  rw [abs_of_pos hd, two_mul]
  exact mul_le_mul_of_nonneg_left ((hw.sub (hf.boost D) hf).trans
    (add_le_add le_rfl (hw.unboost_le e hd hf))) hd.le

lemma relax_pd (hf : Sound a f) :
    wn w (pd 0 (relax D f)) ≤ D * (2 * wn w f) := by
  have h := hw.pd_le e hd (hf.relax hd)
  rw [e.congr (boost_relax hd hf)] at h
  exact h

end Fades

/-! ### Commutator estimate -/

def lowError (D : ℝ) (n : ℕ) (L : X → E →L[ℝ] F) (f : X → E) : X → F :=
  low D n (act L f) - act L (low D n f)

section

variable {L : X → E →L[ℝ] F} (hd : 0 < D) (hc : ContDiff ℝ ∞ L)

protected lemma Sound.lowError (hf : Sound a f) (hd : 0 < D)
    (hc : ContDiff ℝ ∞ L) (n : ℕ) :
    Sound a (lowError D n L f) :=
  ((hf.act hc).low hd n).sub ((hf.low hd n).act hc)

variable [CompleteSpace E] [CompleteSpace F]
include hd hc

private lemma boost_act_step (hf : Sound a f) :
    Past (a+1) (boost D (relax D (act L f)))
      (boost D (act L (relax D f)) - D⁻¹ • act (pd 0 L) (relax D f)) := by
  intro x hx
  rw [boost_relax hd (hf.act hc) x hx]
  calc
    _ = L x (boost D (relax D f) x) := by rw [boost_relax hd hf x hx]; rfl
    _ = _ := by
      unfold act
      simp only [boost, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        pd_clm_apply (hc.differentiable (by decide) x) (hf.relax hd).diff,
        smul_add, map_add, map_smul]
      abel

private lemma comm_step (hf : Sound a f) (n : ℕ) :
    Past (a+1) (boost D (lowError D (n+1) L f))
      (boost D (lowError D n L (relax D f)) -
        D⁻¹ • low D n (act (pd 0 L) (relax D f))) := by
  have hr := hf.relax hd
  have hl := (hf.act hc).relax hd
  have hp := (boost_act_step hd hc hf).low hd n
  rw [low_sub hd ((hr.act hc).boost _) ((hr.act (hc.pd 0 (by decide))).smul _),
      low_smul, low_boost hd (hr.act hc), low_boost hd hl] at hp
  rw [lowError, lowError, low_succ', low_succ',
      boost_sub _ (hl.low hd _) ((hr.low hd _).act hc),
      boost_sub _ ((hr.act hc).low hd _) ((hr.low hd _).act hc),
      sub_right_comm _ (boost D (act L _)) (_ • _)]
  exact fun x hx => congrArg (· - boost D (act L (low D n (relax D f))) x) (hp x hx)

/-- Cost of commuting through n filters, in terms of an output
with the differentiated coefficient. We retain just one summand
(maximum). -/
lemma comm_est (hw : Fades w) (e : Ends w (a+1)) (hf : Sound a f) (n : ℕ) :
    ∃ k ≤ n, ∃ g : X → E, Sound a g ∧ wn w g ≤ wn w f ∧
      low D k g = low D n f ∧
      wn w (boost D (lowError D n L f)) ≤
        (n:ℝ) * (D⁻¹ * wn w (low D k (act (pd 0 L) g))) := by
  induction n generalizing f with
  | zero =>
    refine ⟨0, le_rfl, f, hf, le_rfl, rfl, ?_⟩
    rw [lowError, low_zero, low_zero, boost_sub _ (hf.act hc) (hf.act hc), sub_self, wn_zero,
      Nat.cast_zero, zero_mul]
  | succ n ih =>
    have hr := hf.relax hd
    have le := hw.relax_le hd hf
    obtain ⟨k, lk, g, hg, lg, eq, prev⟩ := ih hr
    let cost (k : ℕ) (g : X → E) := D⁻¹ * wn w (low D k (act (pd 0 L) g))
    have sum : wn w (boost D (lowError D (n+1) L f)) ≤ n * cost k g + cost n (relax D f) := by
      have h := (hr.act (hc.pd 0 (by decide))).low hd n
      rw [e.congr (comm_step hd hc hf n)]
      refine (hw.sub ((hr.lowError hd hc n).boost D) (h.smul _)).trans
        (add_le_add prev ((hw.smul h D⁻¹).trans ?_))
      rw [abs_of_pos (inv_pos.mpr hd)]
    rcases le_total (cost k g) (cost n (relax D f)) with c|c
    · refine ⟨n, Nat.le_succ _, relax D f, hr, le, (low_succ' ..).symm, sum.trans ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg _)) le_rfl
    · refine ⟨k, lk.trans (Nat.le_succ _), g, hg, lg.trans le,
        eq.trans (low_succ' ..).symm, sum.trans ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      exact add_le_add le_rfl c

end

/-! ### Suppression by parity -/

def tap (h : ℝ) (f : X → E) := (2:ℝ)⁻¹ • (f + lag h f)

protected lemma Sound.tap (hf : Sound a f) (hh : 0 ≤ h) :
    Sound a (tap h f) :=
  (hf.add (hf.lag hh)).smul _

lemma Sound.tap_iter (hf : Sound a f) (hh : 0 ≤ h) (j : ℕ) :
    Sound a ((tap h)^[j] f) := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.tap hh

lemma tap_sub (f : X → E) (h : ℝ) :
    f - tap h f = (2:ℝ)⁻¹ • (f - lag h f) := by
  unfold tap; module

namespace Fades

variable (hw : Fades w) (hh : 0 ≤ h)
include hw hh

lemma tap_le (hf : Sound a f) : wn w (tap h f) ≤ wn w f := by
  refine (hw.smul (hf.add (hf.lag hh)) _).trans ?_
  rw [abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
  linarith [hw.add hf (hf.lag hh), hw.lag_le hf hh]

variable [CompleteSpace E]

lemma tap_back (hf : Sound a f) :
    wn w f ≤ wn w (tap h f) + 2⁻¹ * (h * wn w (pd 0 f)) := by
  calc
    _ ≤ wn w (tap h f) + wn w (f - tap h f) := by
      simpa using hw.add (hf.tap hh) (hf.sub (hf.tap hh))
    _ ≤ _ := by
      rw [tap_sub]
      refine add_le_add le_rfl ((hw.smul (hf.sub (hf.lag hh)) _).trans ?_)
      rw [abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_left (hw.difference hh hf) (by norm_num)

lemma suppress (e : Ends w (a+1)) (hd : 0 < D) {c : ℝ} (hc : 1 ≤ c)
    (small : c*h*D ≤ 2⁻¹)
    (hf : Sound a f) (j n : ℕ) :
    c^n * wn w (low D n f) ≤
      2^j * (wn w f + c^n * wn w ((tap h)^[j] f)) := by
  have c0 : 0 < c := zero_lt_one.trans_le hc
  induction j generalizing n f with
  | zero =>
    rw [pow_zero, one_mul]
    exact (mul_le_mul_of_nonneg_left (hw.low_le hd hf n) (by positivity)).trans
      (le_add_of_nonneg_left (wn_nonneg ..))
  | succ j ih =>
    induction n with
    | zero =>
      rw [pow_zero, one_mul, one_mul, low_zero]
      exact (le_add_of_nonneg_right (wn_nonneg ..)).trans
        (le_mul_of_one_le_left (add_nonneg (wn_nonneg ..) (wn_nonneg ..))
          (one_le_pow₀ (by norm_num)))
    | succ n rec =>
      let cost := 2^j * (wn w f + c^(n+1) * wn w ((tap h)^[j+1] f))
      have first : c^(n+1) * wn w (tap h (low D (n+1) f)) ≤ cost := by
        have z := ih (hf.tap hh) (n+1)
        rw [tap, low_smul, low_add hd hf (hf.lag hh), low_lag] at z
        exact z.trans (mul_le_mul_of_nonneg_left (add_le_add (hw.tap_le hh hf) le_rfl)
          (by positivity))
      have prev : c^n * wn w (low D n f) ≤ cost + cost := by
        refine rec.trans ?_
        rw [← two_mul, show 2 * cost = 2^(j+1) * (wn w f + c^(n+1) * wn w ((tap h)^[j+1] f))
          by unfold cost; rw [pow_succ' (2:ℝ), mul_assoc 2]]
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (Nat.le_succ _)) (wn_nonneg ..)
      refine (mul_le_mul_of_nonneg_left (hw.tap_back hh (hf.low hd (n+1))) (by positivity)).trans ?_
      rw [mul_add, pow_succ' (2:ℝ), mul_assoc 2, two_mul]
      refine add_le_add first ?_
      rw [low_succ]
      calc
        _ ≤ c^(n+1) * (2⁻¹ * (h * (D * (2 * wn w (low D n f))))) := by
          gcongr; exact hw.relax_pd e hd (hf.low hd n)
        _ = c*h*D * (c^n * wn w (low D n f)) := by ring
        _ ≤ 2⁻¹ * (cost + cost) :=
          mul_le_mul small prev (mul_nonneg (by positivity) (wn_nonneg ..)) (by norm_num)
        _ = cost := by ring

end Fades

/-! ### Telescoping primitives -/

namespace Fades
variable (hw : Fades w)
include hw

private lemma telescope (T : (X → E) → X → E) (P : X → Prop)
    (r : ℝ) (hr : 0 ≤ r)
    (step : ∀ f, Sound a f → Sound a (T f) ∧ wn w (T f) ≤ wn w f ∧
      ∃ g, Sound a g ∧ wn w g ≤ r * wn w f ∧ ∀ x, P x → pd 0 g x = f x - T f x)
    (hf : Sound a f) (n : ℕ) :
    ∃ g, Sound a g ∧ wn w g ≤ n * (r * wn w f) ∧
      ∀ x, P x → pd 0 g x = f x - T^[n] f x := by
  induction n generalizing f with
  | zero =>
    exact ⟨0, Sound.zero, by simp [wn_zero], fun x _ => by simp [pd_zero]⟩
  | succ n ih =>
    obtain ⟨ht, lt, g, hg, lg, eg⟩ := step f hf
    obtain ⟨u, hu, lu, eu⟩ := ih ht
    refine ⟨u+g, hu.add hg, (hw.add hu hg).trans ?_, fun x hx => ?_⟩
    · rw [Nat.cast_succ, add_mul, one_mul]
      refine add_le_add (lu.trans ?_) lg
      gcongr
    · rw [pd_add hu.diff hg.diff, eu x hx, eg x hx, Function.iterate_succ_apply]
      abel

variable [CompleteSpace E]

lemma low_primitive (hd : 0 < D) (hf : Sound a f) (n : ℕ) :
    ∃ g, Sound a g ∧ wn w g ≤ n * (D⁻¹ * wn w f) ∧
      Past (a+1) (pd 0 g) (f - low D n f) := by
  have dn := inv_pos.mpr hd
  refine hw.telescope (relax D) _ _ dn.le ?_ hf n
  intro v hv
  refine ⟨hv.relax hd, hw.relax_le hd hv, _, (hv.relax hd).smul D⁻¹, ?_, fun x hx => ?_⟩
  · refine (hw.smul (hv.relax hd) _).trans ?_
    rw [abs_of_pos dn]; exact mul_le_mul_of_nonneg_left (hw.relax_le hd hv) dn.le
  · rw [pd_const_smul]
    exact (eq_sub_iff_add_eq'.mpr (boost_relax hd hv x hx))

lemma tap_primitive (hh : 0 ≤ h) (hf : Sound a f) (n : ℕ) :
    ∃ g, Sound a g ∧ wn w g ≤ n * (h * wn w f) ∧
      pd 0 g = f - (tap h)^[n] f := by
  refine (hw.telescope (tap h) (fun _ => True) h hh ?_ hf n).imp fun g ⟨hg,lg,eg⟩ =>
    ⟨hg, lg, funext fun x => eg x trivial⟩
  · intro v hv
    have s := (waits_line hh).sound hv
    refine ⟨hv.tap hh, hw.tap_le hh hv, _, s.smul ((2:ℝ)⁻¹*h), ?_, fun x _ => ?_⟩
    · refine (hw.smul s _).trans ?_
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith) ((waits_line hh).contract hw hv) (wn_nonneg ..) hh
    · change _ = (v - tap h v) x
      rw [pd_const_smul, (waits_line hh).pd_spill hv, tap_sub, ← lag_difference hh hv,
        Pi.smul_apply, Pi.smul_apply, mul_smul]

end Fades

/-! ### Listening at a frequency -/

open scoped Real

def mixer (K s : ℝ) (f g : X → E) (x : X) :=
  wavelet (f x, g x) (K*x 0 + s)

lemma mixer_add (K s : ℝ) (f g u v : X → E) :
    mixer K s (f+u) (g+v) = mixer K s f g + mixer K s u v :=
  funext fun x => wavelet_add (f x, g x) (u x, v x) _

lemma mixer_sub (K s : ℝ) (f g u v : X → E) :
    mixer K s (f-u) (g-v) = mixer K s f g - mixer K s u v := by
  apply eq_sub_of_add_eq
  rw [← mixer_add, sub_add_cancel, sub_add_cancel]

lemma mixer_smul (K s c : ℝ) (f g : X → E) :
    mixer K s (c • f) (c • g) = c • mixer K s f g :=
  funext fun x => wavelet_smul (f x, g x) _ c

lemma mixer_act (K s : ℝ) (L : X → E →L[ℝ] F) (f g : X → E) :
    mixer K s (act L f) (act L g) = act L (mixer K s f g) :=
  funext fun x => wavelet_map (f x, g x) _ _

lemma mixer_shift (K s : ℝ) (f g : X → E) :
    mixer K (s+π/2) f g = mixer K s g (-f) := by
  funext x
  simp [mixer, wavelet, ← add_assoc, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  exact add_comm ..

lemma mixer_inverse (K s : ℝ) (f g : X → E) (x : X) :
    mixer (-K) s (mixer K 0 f g) (mixer K (π/2) f g) x = wavelet (f x, g x) s := by
  simp only [mixer, add_zero, ← wavelet_shift, neg_mul, add_neg_cancel_left]

lemma cd_phase (K s : ℝ) : ContDiff ℝ ∞ (fun x : X => K*x 0 + s) :=
  (contDiff_const.mul (contDiff_apply ..)).add contDiff_const

protected lemma Sound.mixer (hf : Sound a f) (hg : Sound a g) (K s : ℝ) :
    Sound a (mixer K s f g) :=
  (hf.by_smooth (cd_phase K s).cos).add (hg.by_smooth (cd_phase K s).sin)

lemma pd_mixer (hf : Sound a f) (hg : Sound a g) (K s : ℝ) (i : Fin 4) :
    pd i (mixer K s f g) =
      mixer K s (pd i f) (pd i g) + (if i = 0 then K else 0) • mixer K (s+π/2) f g := by
  funext x
  have p : pd i (fun y : X => K*y 0 + s) x = if i = 0 then K else 0 := by
    rw [pd_add_const]
    have k := pd_const_smul (x := x) (i := i) (f := (ContinuousLinearMap.proj 0 : X →L[ℝ] ℝ)) K
    rw [pd_clm] at k
    exact k.trans (by simp [Pi.single_apply, eq_comm])
  unfold mixer
  rw [pd_wavelet (hf.diff.prodMk hg.diff) ((cd_phase K s).differentiable (by decide) x),
    pd_prodMk hf.diff hg.diff, p, add_assoc]
  rfl

lemma Fades.mixer_le (hw : Fades w) (hf : Sound a f) (hg : Sound a g) (K s : ℝ) :
    wn w (mixer K s f g) ≤ wn w f + wn w g := by
  refine L_valid.norm_le ((hw.ball hf).lpair (hw.ball hg) fun x => ?_)
  unfold mixer wavelet
  rw [smul_add, smul_comm, smul_comm (w x)]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul (Real.sin _)]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))

lemma Fades.mixer_pd_le (hw : Fades w) (hf : Sound a f) (hg : Sound a g) (K s : ℝ) :
    wn w (pd 0 (mixer K s f g)) ≤ wn w (pd 0 f) + wn w (pd 0 g) +
      |K| * (wn w f + wn w g) := by
  rw [pd_mixer hf hg, ite_eq_left rfl]
  refine (hw.add ((hf.pd _).mixer (hg.pd _) ..) ((hf.mixer hg ..).smul _)).trans ?_
  exact add_le_add (hw.mixer_le (hf.pd _) (hg.pd _) ..) ((hw.smul (hf.mixer hg ..) _).trans
    (mul_le_mul_of_nonneg_left (hw.mixer_le hf hg ..) (abs_nonneg _)))

def chime (K s : ℝ) (f : X → E) := mixer (-K) s f 0

lemma chime_eq (K s : ℝ) (f : X → E) (x : X) :
    chime K s f x = Real.cos (s - K * x 0) • f x := by
  simp [chime, mixer, wavelet, sub_eq_add_neg, add_comm]

lemma chime_add (K s : ℝ) (f g : X → E) :
    chime K s (f+g) = chime K s f + chime K s g :=
  funext fun x => by simp [chime_eq]

lemma chime_act (K s : ℝ) (L : X → E →L[ℝ] F) (f : X → E) :
    chime K s (act L f) = act L (chime K s f) :=
  funext fun x => by simp [act, chime_eq]

protected lemma Sound.chime (hf : Sound a f) (K s : ℝ) : Sound a (chime K s f) :=
  hf.mixer Sound.zero ..

protected lemma Past.chime (h : Past b f g) (K s : ℝ) :
    Past b (chime K s f) (chime K s g) :=
  fun x hx => by rw [chime_eq, chime_eq, h x hx]

lemma pd_chime (hf : Sound a f) (K s : ℝ) (i : Fin 4) :
    pd i (chime K s f) =
      chime K s (pd i f) - (if i = 0 then K else 0) • chime K (s+π/2) f := by
  unfold chime
  rw [pd_mixer hf .zero, show pd i (0 : X → E) = 0 from funext fun _ => pd_zero]
  split <;> simp [sub_eq_add_neg]

lemma Fades.chime_le (hw : Fades w) (hf : Sound a f) (K s : ℝ) :
    wn w (chime K s f) ≤ wn w f := by
  refine (hw.mixer_le hf .zero ..).trans ?_
  rw [wn_zero, add_zero]

def listen (K D : ℝ) (n : ℕ) (s : ℝ) (f : X → E) :=
  mixer K s (low D n (chime K 0 f)) (low D n (chime K (π/2) f))

def listenError (K D : ℝ) (n : ℕ) (s : ℝ) (L : X → E →L[ℝ] F) (f : X → E) :=
  listen K D n s (act L f) - act L (listen K D n s f)

lemma listenError_eq (K D : ℝ) (n : ℕ) (s : ℝ) (L : X → E →L[ℝ] F) (f : X → E) :
    listenError K D n s L f =
      mixer K s (lowError D n L (chime K 0 f)) (lowError D n L (chime K (π/2) f)) := by
  simp only [listenError, listen, chime_act, lowError, mixer_sub, mixer_act]

protected lemma Sound.listen (hf : Sound a f) (hd : 0 < D) (K : ℝ) (n : ℕ) (s : ℝ) :
    Sound a (listen K D n s f) :=
  ((hf.chime ..).low hd n).mixer ((hf.chime ..).low hd n) ..

protected lemma Sound.listenError (hf : Sound a f) (hd : 0 < D)
    {L : X → E →L[ℝ] F} (hc : ContDiff ℝ ∞ L) (K : ℝ) (n : ℕ) (s : ℝ) :
    Sound a (listenError K D n s L f) :=
  ((hf.act hc).listen hd ..).sub ((hf.listen hd ..).act hc)

protected lemma Past.listen (h : Past b f g) (hd : 0 < D) (K : ℝ) (n : ℕ) (s : ℝ) :
    Past b (listen K D n s f) (listen K D n s g) := by
  intro x hx
  unfold Focus.listen mixer
  rw [(h.chime K 0).low hd n x hx, (h.chime K (π/2)).low hd n x hx]

lemma Fades.listen_le (hw : Fades w) (hf : Sound a f) (hd : 0 < D)
    (K : ℝ) (n : ℕ) (s : ℝ) :
    wn w (listen K D n s f) ≤ wn w (low D n (chime K 0 f)) +
      wn w (low D n (chime K (π/2) f)) :=
  hw.mixer_le ((hf.chime ..).low hd _) ((hf.chime ..).low hd _) ..

lemma Fades.listen_both (hw : Fades w) (hf : Sound a f) (hd : 0 < D)
    (K : ℝ) (n : ℕ) (s : ℝ) (hs : s = 0 ∨ s = π/2) :
    wn w (low D n (chime K s f)) ≤
      wn w (listen K D n 0 f) + wn w (listen K D n (π/2) f) := by
  have e : mixer (-K) s (listen K D n 0 f) (listen K D n (π/2) f) =
      low D n (chime K s f) := by
    funext x
    unfold listen
    rw [mixer_inverse]
    rcases hs with rfl|rfl <;> simp [wavelet]
  rw [← e]
  exact hw.mixer_le (hf.listen hd ..) (hf.listen hd ..) ..

lemma listen_add (hd : 0 < D) (hf : Sound a f) (hg : Sound a g)
    (K : ℝ) (n : ℕ) (s : ℝ) :
    listen K D n s (f+g) = listen K D n s f + listen K D n s g := by
  unfold listen
  rw [chime_add, chime_add, low_add hd (hf.chime ..) (hg.chime ..),
    low_add hd (hf.chime K (π/2)) (hg.chime ..), mixer_add]

lemma listen_map [CompleteSpace E] [CompleteSpace F]
    (hd : 0 < D) (hf : Sound a f) (L : E →L[ℝ] F) (K : ℝ) (n : ℕ) (s : ℝ) :
    listen K D n s (fun x => L (f x)) = fun x => L (listen K D n s f x) := by
  unfold listen
  rw [show (fun x => L (f x)) = act (fun _ => L) f from rfl, chime_act, chime_act]
  unfold act
  rw [low_map hd (hf.chime ..), low_map hd (hf.chime K (π/2))]
  exact mixer_act _ _ (fun _ => L) ..

lemma low_neg (D : ℝ) (n : ℕ) (f : X → E) :
    low D n (-f) = -low D n f := by simpa using low_smul D n (-1) f

lemma chime_pi (K : ℝ) (f : X → E) : chime K π f = -chime K 0 f := by
  funext x; simp [chime_eq]

lemma pd_listen (hd : 0 < D) (hf : Sound a f)
    (K : ℝ) (n : ℕ) (s : ℝ) (i : Fin 4) :
    pd i (listen K D n s f) = listen K D n s (pd i f) := by
  unfold listen
  rw [pd_mixer ((hf.chime ..).low hd _) ((hf.chime ..).low hd _), mixer_shift]
  have aux (r : ℝ) :
      pd i (low D n (chime K r f)) =
        low D n (chime K r (pd i f)) -
          (if i = 0 then K else 0) • low D n (chime K (r+π/2) f) := by
    rw [pd_low hd (hf.chime ..), pd_chime hf,
      low_sub hd ((hf.pd _).chime ..) ((hf.chime ..).smul _), low_smul]
  rw [aux, aux, zero_add, add_halves, chime_pi, low_neg, mixer_sub, mixer_smul, sub_add_cancel]

/-! ### Exponential testing weight

We will perform an energy estimate with the squared weight below.
Its tail integral gains 1/d, important to absorb commutators.
-/

namespace TestWeight

def raw (δ d t : ℝ) := max (2*δ-t) 0 * Real.exp (-(t+δ)*d)
def weight (δ d : ℝ) (x : X) := √(raw δ d (x 0))
def tail (δ d t : ℝ) := ∫ s in t..2*δ, raw δ d s

lemma raw_nn (δ d t : ℝ) : 0 ≤ raw δ d t := by unfold raw; positivity
lemma raw_cont (δ d : ℝ) : Continuous (raw δ d) := by unfold raw; fun_prop

lemma tail_deriv (δ d t : ℝ) : HasDerivAt (tail δ d) (-raw δ d t) t :=
  intervalIntegral.integral_hasDerivAt_left ((raw_cont ..).intervalIntegrable ..)
    ((raw_cont ..).stronglyMeasurableAtFilter ..) (raw_cont ..).continuousAt

lemma tail_cd (δ d : ℝ) : ContDiff ℝ 1 (tail δ d) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun _ => (tail_deriv ..).differentiableAt, ?_⟩
  rw [show deriv (tail δ d) = -(raw δ d) from funext fun _ => (tail_deriv ..).deriv]
  exact (raw_cont ..).neg

lemma sq (δ d : ℝ) (x : X) : weight δ d x ^ 2 = raw δ d (x 0) :=
  Real.sq_sqrt (raw_nn ..)

variable {δ d t : ℝ}

lemma zero (ht : 2*δ ≤ t) : raw δ d t = 0 := by
  simp [raw, max_eq_right (sub_nonpos.mpr ht)]

lemma mono (δ : ℝ) (hd : 0 < d) : Antitone (raw δ d) := by
  intro x y h; unfold raw; gcongr

lemma fades (δ : ℝ) (hd : 0 < d) : Fades (weight δ d) where
  cont := (raw_cont δ d).sqrt.comp (continuous_apply _)
  le x _ hs := by
    unfold weight
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _), back_t]
    exact Real.sqrt_le_sqrt (mono δ hd (sub_le_self _ hs))

lemma ends (δ d : ℝ) : Ends (weight δ d) (2*δ) :=
  fun x hx => by simp [weight, zero hx]

lemma tail_le (δ : ℝ) (hd : 0 < d) (t : ℝ) :
    0 ≤ tail δ d t ∧ d * tail δ d t ≤ raw δ d t := by
  rcases le_total (2*δ) t with h|h
  · have z : tail δ d t = 0 := by
      refine (intervalIntegral.integral_congr ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_ge h]
      exact fun x hx => zero hx.1
    rw [z, mul_zero]
    exact ⟨le_rfl, raw_nn ..⟩
  refine ⟨intervalIntegral.integral_nonneg h fun _ _ => raw_nn .., ?_⟩
  let e := fun x => Real.exp (-(x+δ)*d)
  have ce : Continuous e := by unfold e; fun_prop
  let c := max (2*δ-t) 0
  have c0 : 0 ≤ c := le_max_right ..
  have de (x : ℝ) : HasDerivAt (fun x => -e x) (d * e x) x := by
    simpa [e, mul_comm d] using! ((((hasDerivAt_id' x).add_const δ).neg.mul_const d).exp).neg
  rw [tail, ← intervalIntegral.integral_const_mul]
  calc
    _ ≤ ∫ x in t..2*δ, c * (d * e x) := by
      refine intervalIntegral.integral_mono_on h
        ((continuous_const.mul (raw_cont ..)).intervalIntegrable ..)
        ((continuous_const.mul (continuous_const.mul ce)).intervalIntegrable ..) ?_
      intro x hx
      unfold c raw e
      rw [mul_left_comm d]
      gcongr
      exact hx.1
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => de x)
          ((continuous_const.mul ce).intervalIntegrable ..)]
      exact mul_le_mul_of_nonneg_left (show -e _ - -e t ≤ e t by
        linarith [show 0 < e (2*δ) from Real.exp_pos _]) c0

end TestWeight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus
