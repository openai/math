module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Geometry
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Tags.Lattice
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AssayBounds.Ticket
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import Mathlib.Analysis.Normed.Operator.Prod
import OAI.Analysis.AsymptoticField.RepOn.IntegralRep
import OAI.Analysis.AsymptoticField.DescendJet
import OAI.Analysis.BoundedVariation.OperatorPairing
import OAI.Analysis.Calculus.JetBounds.Mollify


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.BoundedVariation OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.LocalControl
open Set _root_.MeasureTheory

@[expose] public section
open Analysis.AsymptoticField
open scoped FastCol FastVector

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Agreement to δ under linear tests (sup and Lip up to L). -/
def Weak (L δ s t : ℝ) (g f : ℝ → E) : Prop :=
  ∀ ⦃X : Type⦄ [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (A : ℝ → E →L[ℝ] X),
    (∀ v ∈ uIcc s t, ‖A v‖ ≤ L) →
    (∀ v ∈ uIcc s t, ∀ w ∈ uIcc s t, ‖A v - A w‖ ≤ L * |v - w|) →
    IntervalIntegrable (fun v => A v (g v)) volume s t ∧
    IntervalIntegrable (fun v => A v (f v)) volume s t ∧
    ‖(∫ v in s..t, A v (g v)) - ∫ v in s..t, A v (f v)‖ ≤ δ

end

variable [Params]

/-- Weak approximation, to be used in the model and for LP. Both g and f
are in raw parent units. -/
structure WeakProxy (u : Index) (g f : ℝ → Ports₂) : Prop where
  continuous : Continuous f
  bound : ∀ t, ‖f t‖ ≤ u.P 691
  weak : ∀ s ∈ Icc 0 u.E, ∀ t ∈ Icc 0 u.E,
    Weak (u.P 995) (u.P 1001)⁻¹ s t g f

variable [Scale]

/-- Col stand-in for a Lipschitz target. -/
structure Tune (β : RepresentativeSequence (ℝ → Port)) (b : Ports.Line) : Prop where
  play : LocalProgram.Play b (PressureLaw.cost 548)
  near {T t} : Represents T t → (Ev i, T i ∈ (index i).span) →
    ValNear (fun i => β i (T i)) (b t) (PressureLaw.cost 800)⁻¹

variable [LocalProgram.Clock]

/-- Weak proxy and its injection into Dossier's clean class at **unit** charge.
The singular line J has child velocity scaling. Parent time throughout. -/
structure Tuning (g f : RepresentativeSequence (ℝ → Ports₂)) (H J : Ports.Line) (m : ℝ) : Prop where
  proxy : Ev i, WeakProxy (index i) (g i) (f i)
  repH {T t} : Represents T t → Represents (fun i => (f i (T i)).1) (H t)
  repJ {T t} : Represents T t → Represents (fun i => (index i).n⁻¹ • (f i (T i)).2) (J t)
  fineH : AssayBounds.Fine H
  fineJ : AssayBounds.Fine J
  supportH : Function.support H ⊆ Ioo PressureLaw.start PressureLaw.finish
  supportJ : Function.support J ⊆ Ioo 1 PressureLaw.finish
  clean : LocalProgram.Clean LocalProgram.Clock.parcel H J 0 1 m
  sharper : (Ev i, ∀ t, (g i t).1 = 0) →
    ∃ M : 𝓡, Represents (fun i => ∫ t in (index i).start..(index i).E, ‖(g i t).2‖) M ∧ m ≤ ‖M‖

end

/-! ## Weak testing -/

namespace Weak
open scoped FastNormed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {L δ δ' s t : ℝ} {g g' f f' : ℝ → E}

theorem mono (h : Weak L δ s t g f) (hδ : δ ≤ δ') : Weak L δ' s t g f := by
  intro X _ _ _ A hA hL
  obtain ⟨i, j, k⟩ := h A hA hL
  exact ⟨i, j, k.trans hδ⟩

theorem congr_left (h : Weak L δ s t g f) (he : EqOn g g' (uIcc s t)) :
    Weak L δ s t g' f := by
  intro X _ _ _ A hA hL
  obtain ⟨i, j, k⟩ := h A hA hL
  have e : EqOn (fun v => A v (g v)) (fun v => A v (g' v)) (uIcc s t) :=
    fun _ hv => congrArg _ (he hv)
  exact ⟨i.congr (e.mono uIoc_subset_uIcc), j, by rwa [← intervalIntegral.integral_congr e]⟩

theorem add (h : Weak L δ s t g f) (h' : Weak L δ' s t g' f') :
    Weak L (δ + δ') s t (g + g') (f + f') := by
  intro X _ _ _ A hA hL
  obtain ⟨i, j, k⟩ := h A hA hL
  obtain ⟨i', j', k'⟩ := h' A hA hL
  simp only [Pi.add_apply, map_add]
  refine ⟨i.add i', j.add j', ?_⟩
  rw [intervalIntegral.integral_add i i', intervalIntegral.integral_add j j', add_sub_add_comm]
  exact (norm_add_le ..).trans (add_le_add k k')

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem map (h : Weak L δ s t g f)
    (p : E →L[ℝ] F) (hp : ‖p‖ ≤ 1) :
    Weak L δ s t (p ∘ g) (p ∘ f) := by
  intro X _ _ _ A hA hB
  have cheap (B : F →L[ℝ] X) : ‖B.comp p‖ ≤ ‖B‖ :=
    (B.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) hp)
  exact h (fun v => (A v).comp p)
    (fun v hv => (cheap (A v)).trans (hA _ hv))
    (fun v hv w hw => (cheap (A v - A w)).trans (hB _ hv _ hw))

theorem prod {x y : ℝ → F}
    (h : Weak L δ s t g f) (h' : Weak L δ' s t x y) :
    Weak L (δ + δ') s t (fun v => (g v, x v)) (fun v => (f v, y v)) := by
  convert (h.map (ContinuousLinearMap.inl ℝ E F) (ContinuousLinearMap.norm_inl_le_one ..)).add
    (h'.map (ContinuousLinearMap.inr ℝ E F) (ContinuousLinearMap.norm_inr_le_one ..)) using 1 <;>
    ext <;> simp

public theorem fst {x y : ℝ → E × F} (h : Weak L δ s t x y) :
    Weak L δ s t (fun v => (x v).1) (fun v => (y v).1) :=
  h.map (ContinuousLinearMap.fst ..) (ContinuousLinearMap.norm_fst_le ..)

theorem map_lip {P : ℝ} (h : Weak (2 * L * P) δ s t g f) (hL : 0 ≤ L)
    {p : ℝ → E →L[ℝ] F} (hp : ∀ v, ‖p v‖ ≤ P)
    (hq : ∀ v w, ‖p v - p w‖ ≤ P * |v - w|) :
    Weak L δ s t (fun v => p v (g v)) (fun v => p v (f v)) := by
  have := (norm_nonneg _).trans (hp 0)
  intro X _ _ _ A hA hB
  refine h (fun v => (A v).comp (p v)) (fun v hv => ?_) ?_
  · exact ((A v).opNorm_comp_le _).trans (mul_le_mul
      ((hA _ hv).trans (by linarith only [hL])) (hp v) (norm_nonneg _) (by positivity))
  · intro v hv w hw
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((A w).comp (p v)) _).trans ?_
    rw [← (A w).comp_sub]
    exact ((add_le_add ((A v - A w).opNorm_comp_le _) ((A w).opNorm_comp_le _)).trans
      (add_le_add (mul_le_mul (hB _ hv _ hw) (hp v) (norm_nonneg _) (by positivity))
        (mul_le_mul (hA _ hw) (hq v w) (norm_nonneg _) hL))).trans (le_of_eq (by ring))

open intervalIntegral

theorem symm_interval (h : Weak L δ s t g f) : Weak L δ t s g f := by
  intro X _ _ _ A hA hB
  rw [uIcc_comm] at hA hB
  obtain ⟨i, j, k⟩ := h A hA hB
  refine ⟨i.symm, j.symm, ?_⟩
  rwa [integral_symm s t, integral_symm s t, neg_sub_neg, norm_sub_rev]

/-- Primitive error controls weak error. -/
theorem of_primitive [CompleteSpace E] {P : ℝ} (e : s ≤ t)
    (ig : IntervalIntegrable g volume s t) (if_ : IntervalIntegrable f volume s t)
    (hp : ∀ x ∈ Icc s t, ‖(∫ v in s..x, g v) - ∫ v in s..x, f v‖ ≤ P) :
    Weak L ((L + L * (t - s)) * P) s t g f := by
  intro X _ _ _ A hA hB
  rw [uIcc_of_le e] at hB
  have h := VarTest.of_lip hB
  refine ⟨h.integrable e ig, h.integrable e if_, ?_⟩
  rw [← integral_sub (h.integrable e ig) (h.integrable e if_)]
  simp_rw [← map_sub]
  refine (h.bound (P := P) e (ig.sub if_) ?_).trans ?_
  · intro x hx
    have sub := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hx)
    rw [integral_sub (ig.mono_set sub) (if_.mono_set sub)]
    exact hp x hx
  · rw [← mul_sub]
    gcongr
    · exact (norm_nonneg _).trans (hp t (right_mem_Icc.mpr e))
    · exact hA _ right_mem_uIcc

end Weak

namespace InTune
open Metric

/-! ## Averaging -/

section
open Filter
open scoped FastNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {ε a b M : ℝ}

/-- Integrating a mollification gives an average of translates. -/
theorem interval_mollify (hf : Integrable f) (a b ε : ℝ) :
    ∫ t in a..b, mollify ε f t = mollify ε (fun s => ∫ t in a + s..b + s, f t) 0 := by
  have hg : MeasurePreserving (fun p : ℝ × ℝ => (id p.1, p.2 + ε • p.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun x y => y + ε • x)
      (by unfold Function.uncurry; fun_prop)
      (Eventually.of_forall fun x => (measurePreserving_add_right ..).map_eq)
  unfold mollify
  rw [intervalIntegral_integral_swap]
  · simp_rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_add_right, zero_add]
  · exact (hg.integrable_comp_of_integrable (integrable_mollifier.smul_prod hf)).swap.mono_measure
      (Measure.prod_mono (Measure.restrict_le_self) le_rfl)

omit [NormedSpace ℝ E] in
/-- Two heights: uniform plus spike. -/
theorem interval_norm_of_peaks {C δ : ℝ} {S : Set ℝ}
    (hf : IntervalIntegrable f volume a b) (hb : ∀ t, ‖f t‖ ≤ M)
    (hs : ∀ t ∈ Icc a b, t ∉ S → ‖f t‖ ≤ C)
    (hδ : 0 ≤ δ) (hS : volume S ≤ ENNReal.ofReal δ) (hC : 0 ≤ C) (hab : a ≤ b) :
    (∫ t in a..b, ‖f t‖) ≤ (b - a) * C + δ * M := by
  let U := toMeasurable volume S
  have m : MeasurableSet U := measurableSet_toMeasurable ..
  have u : volume U ≤ ENNReal.ofReal δ := by rwa [measure_toMeasurable]
  let g := U.indicator (fun _ => M)
  have M0 := (norm_nonneg _).trans (hb 0)
  have ig : Integrable g :=
    (integrable_indicator_iff m).mpr (integrableOn_const (u.trans_lt ENNReal.ofReal_lt_top).ne)
  calc
    _ ≤ ∫ t in a..b, C + g t := by
      apply intervalIntegral.integral_mono_on hab hf.norm
        (intervalIntegrable_const.add ig.intervalIntegrable)
      intro t ht; change ‖f t‖ ≤ C + g t; unfold g
      by_cases h : t ∈ U
      · rw [indicator_of_mem h]; exact (hb _).trans (le_add_of_nonneg_left hC)
      · rw [indicator_of_notMem h, add_zero]
        exact hs _ ht fun ht => h (subset_toMeasurable volume S ht)
    _ ≤ _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const ig.intervalIntegrable,
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_of_le hab]
      have hg : 0 ≤ g := indicator_nonneg fun _ _ => M0
      gcongr
      apply (setIntegral_le_integral ig (Eventually.of_forall hg)).trans
      rw [integral_indicator m, setIntegral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hδ u) M0

theorem norm_interval_mollify_error [CompleteSpace E] (hε : 0 < ε) (hf : Integrable f)
    (hb : ∀ t, ‖f t‖ ≤ M) (a b : ℝ) :
    ‖(∫ t in a..b, mollify ε f t) - ∫ t in a..b, f t‖ ≤ 2 * (M * ε) := by
  let p t := ∫ x in (0 : ℝ)..t, f x
  have cp : Continuous p := intervalIntegral.continuous_primitive
    (fun _ _ => hf.intervalIntegrable) 0
  have e (x y) : p y - p x = ∫ t in x..y, f t :=
    intervalIntegral.integral_interval_sub_left hf.intervalIntegrable hf.intervalIntegrable
  rw [interval_mollify hf, ← e, show (fun s => ∫ t in a + s..b + s, f t)
    = (fun s => p (b + s) - p (a + s)) from funext fun _ => (e ..).symm]
  refine norm_mollify_sub_const hε
    ((cp.comp (continuous_const.add continuous_id')).sub
      (cp.comp (continuous_const.add continuous_id'))).locallyIntegrable (fun t ht => ?_)
  rw [mem_closedBall, dist_zero_right] at ht
  rw [Pi.sub_apply, sub_sub_sub_comm, two_mul]
  have h (s) : ‖p (s + t) - p s‖ ≤ M * ε := by
    rw [e]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun y _ => hb y)).trans
      (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hb 0)))
    rwa [add_sub_cancel_left]
  exact (norm_sub_le ..).trans (add_le_add (h _) (h _))

theorem norm_mollify_le_mollify_norm (f : ℝ → E) (ε t : ℝ) :
    ‖mollify ε f t‖ ≤ mollify ε (fun x => ‖f x‖) t := by
  simpa only [mollify, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg (mollifier_nonneg _)] using
    norm_integral_le_integral_norm (μ := volume) (fun y => mollifier y • f (t + ε • y))

theorem interval_norm_mollify_le (hε : 0 < ε) (hf : Integrable f)
    (hab : a ≤ b) (h : ∀ s ∈ closedBall 0 ε, (∫ t in a + s..b + s, ‖f t‖) ≤ M) :
    (∫ t in a..b, ‖mollify ε f t‖) ≤ M := by
  have c := (contDiff_mollify hε hf.locallyIntegrable).continuous
  have d := (contDiff_mollify hε hf.norm.locallyIntegrable).continuous
  refine (intervalIntegral.integral_mono hab (c.norm.intervalIntegrable ..)
    (d.intervalIntegrable ..) (norm_mollify_le_mollify_norm f ε)).trans ?_
  rw [interval_mollify hf.norm]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_mollify_le hε.le (fun s hs => ?_))
  rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg
    (by gcongr) (fun t _ => norm_nonneg _))]
  exact h s hs

/-! ### Preserving support by trimming -/

/-- Trim ends before blurring. -/
def trim (a b ε : ℝ) (f : ℝ → E) : ℝ → E := (Icc (a + 2 * ε) (b - 2 * ε)).indicator f

omit [NormedSpace ℝ E] in
theorem norm_trim (t) : ‖trim a b ε f t‖ ≤ ‖f t‖ := norm_indicator_le_norm_self _ _

theorem support_blur (hε : 0 < ε) :
    Function.support (mollify ε (trim a b ε f)) ⊆ Icc (a + ε) (b - ε) := by
  intro t ht
  by_contra he
  apply ht
  rw [← norm_le_zero_iff]
  apply norm_mollify_le hε.le
  intro s hs
  have hs' : s ∉ Icc (a + 2 * ε) (b - 2 * ε) := by
    intro hx
    rw [mem_closedBall, Real.dist_eq, abs_le] at hs
    exact he ⟨by linarith only [hx.1, hs.2], by linarith only [hx.2, hs.1]⟩
  rw [trim, indicator_of_notMem hs', norm_zero]

theorem norm_interval_trim_error (hε : 0 < ε) {s t : ℝ} (e : s ≤ t) (ht : t ≤ b)
    (hf : IntervalIntegrable f volume s t)
    (hi : IntervalIntegrable (trim a b ε f) volume s t)
    (hb : ∀ t, ‖f t‖ ≤ M) (hs : ∀ t < a, f t = 0) :
    ‖(∫ v in s..t, f v) - ∫ v in s..t, trim a b ε f v‖ ≤ 4 * (M * ε) := by
  have vol : volume (Icc a (a + 2 * ε) ∪ Icc (b - 2 * ε) b) ≤ ENNReal.ofReal (4 * ε) := by
    apply (measure_union_le ..).trans
    rw [Real.volume_Icc, Real.volume_Icc, add_sub_cancel_left, sub_sub_cancel,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact le_of_eq (by ring_nf)
  rw [← intervalIntegral.integral_sub hf hi]
  refine (intervalIntegral.norm_integral_le_integral_norm e).trans
    ((interval_norm_of_peaks (f := f - trim a b ε f) (hf.sub hi) (M := M)
      ?_ ?_ (by positivity) vol le_rfl e).trans (le_of_eq (by ring)))
  · rw [trim, ← indicator_compl]
    exact fun t => (norm_indicator_le_norm_self _ _).trans (hb t)
  · intro v hv hx
    rw [Pi.sub_apply, trim, norm_le_zero_iff, sub_eq_zero]
    rcases lt_or_ge v a with ha | ha
    · simp [indicator, hs v ha]
    · symm
      apply indicator_of_mem
      exact ⟨not_lt.mp fun h => hx (.inl ⟨ha, h.le⟩),
        not_lt.mp fun h => hx (.inr ⟨h.le, hv.2.trans ht⟩)⟩

end

/-!
## The two input cables

Shared, real-variable part of the input tuning construction. Build the smooth shadow
before restoring gauge; the only question about a time-varying projection here is the
effect on weak accuracy. Also the analogous averaging for a Lipschitz target.
-/

open Analysis.AsymptoticField
open scoped FastVector
variable [p : Params]

section
variable (u : Index)

def eps := (u.P 1004)⁻¹
def height := u.F ^ (0.65 : ℝ)
def length := 2 * u.F ^ (-0.9 : ℝ)
def bump := length u * height u

lemma eps_pos : 0 < eps u := inv_pos.mpr (u.P_pos _)
lemma height_pos : 0 < height u := Real.rpow_pos_of_pos u.F_pos _
lemma length_pos : 0 < length u := mul_pos two_pos (Real.rpow_pos_of_pos u.F_pos _)

/-- Common hypotheses, shared by the regular and singular channels. -/
structure Cable (l : ℝ) (f : ℝ → Port) : Prop where
  after_start : u.start ≤ l
  measurable : AEStronglyMeasurable f volume
  onset : ∀ t < l, f t = 0
  bound : ∀ t, ‖f t‖ ≤ height u
  tag : ∀ t ∈ u.tags, ‖f t‖ ≤ 1
  quiet : volume {t | 1 < ‖f t‖} ≤ ENNReal.ofReal (length u)

def mass (f : ℝ → Port) := ∫ t in u.start..u.E, ‖f t‖

def leaf (l : ℝ) (f : ℝ → Port) := trim l u.E (eps u) f

/-- Smoothed line before gauge restoration or unit change. -/
def shadow (l : ℝ) (f : ℝ → Port) := mollify (eps u) (leaf u l f)

lemma start_end : u.start ≤ u.E := (u.start_lt.trans u.one_lt_E).le

variable {u}

section
variable {R : Rig u} {g} (h : R.Inputs g)
include h

lemma channel {l f}
    (hl : u.start ≤ l) (hm : AEStronglyMeasurable f volume)
    (onset : ∀ t < l, f t = 0) (d : ∀ t, ‖f t‖ ≤ ‖g t‖) :
    Cable u l f :=
  ⟨hl, hm, onset, fun t => (d t).trans (h.bound t), fun t ht => (d t).trans (h.tag _ ht),
    (measure_mono (fun t ht => lt_of_lt_of_le ht (d t))).trans h.quiet⟩

lemma fst : Cable u u.start (fun t => (g t).1) :=
  channel h le_rfl h.measurable.fst (fun t ht => congrArg Prod.fst (h.start t ht))
    (fun _ => le_max_left ..)

lemma snd : Cable u 1 (fun t => (g t).2) :=
  channel h u.start_lt.le h.measurable.snd h.singular (fun _ => le_max_right ..)

end

variable {l : ℝ} {f : ℝ → Port}

lemma support_shadow : Function.support (shadow u l f) ⊆ Icc (l + eps u) (u.E - eps u) :=
  support_blur (eps_pos u)

lemma mass_nonneg : 0 ≤ mass u f :=
  intervalIntegral.integral_nonneg (start_end _) (fun _ _ => norm_nonneg _)

namespace Cable
variable (h : Cable u l f)
include h

lemma local_int {s t} : IntegrableOn f (Icc s t) :=
  IntegrableOn.of_bound isCompact_Icc.measure_lt_top h.measurable.restrict _
    (Filter.Eventually.of_forall h.bound)

lemma int {s t} : IntervalIntegrable f volume s t :=
  intervalIntegrable_iff.mpr (h.local_int.mono_set Ioc_subset_Icc_self)

lemma interval {s t} (hst : s ≤ t) : (∫ v in s..t, ‖f v‖) ≤ t - s + bump u := by
  simpa only [mul_one, bump] using interval_norm_of_peaks h.int h.bound
    (fun _ _ ht => not_lt.mp ht) (length_pos u).le h.quiet zero_le_one hst

lemma restricts : Icc (l + 2 * eps u) (u.E - 2 * eps u) ⊆ u.span :=
  Icc_subset_Icc (h.after_start.trans (le_add_of_nonneg_right (by have := eps_pos u; positivity)))
    (sub_le_self _ (by have := eps_pos u; positivity))

lemma leaf_size (t) : ‖leaf u l f t‖ ≤ height u := (norm_trim t).trans (h.bound t)

lemma leaf_int : Integrable (leaf u l f) :=
  (integrable_indicator_iff measurableSet_Icc).mpr h.local_int

lemma shadow_peak {s t} (hst : s ≤ t) :
    (∫ v in s..t, ‖shadow u l f v‖) ≤ t - s + bump u := by
  refine interval_norm_mollify_le (eps_pos _) h.leaf_int hst (fun x _ => ?_)
  exact (intervalIntegral.integral_mono (by gcongr) h.leaf_int.norm.intervalIntegrable
    h.int.norm norm_trim).trans ((h.interval (by gcongr)).trans_eq (by ring))

lemma shadow_mass {s t} (hst : s ≤ t) :
    (∫ v in s..t, ‖shadow u l f v‖) ≤ mass u f := by
  refine interval_norm_mollify_le (eps_pos _) h.leaf_int hst (fun x _ => ?_)
  rw [intervalIntegral.integral_of_le (by gcongr)]
  refine (setIntegral_le_integral h.leaf_int.norm
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans ?_
  simp_rw [leaf, trim, norm_indicator_eq_indicator_norm]
  rw [integral_indicator measurableSet_Icc, mass, intervalIntegral.integral_of_le (start_end _),
    ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_mono_set h.local_int.norm
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall h.restricts)

lemma shadow_bound (t) : ‖shadow u l f t‖ ≤ height u :=
  norm_mollify_le (eps_pos _).le (fun _ _ => h.leaf_size _)

lemma shadow_tag {t} (ht : ∀ s ∈ u.span, dist s t ≤ eps u → s ∈ u.tags) :
    ‖shadow u l f t‖ ≤ 1 := by
  apply norm_mollify_le (eps_pos _).le
  intro s hs
  by_cases he : s ∈ u.span
  · exact (norm_trim s).trans (h.tag _ (ht _ he hs))
  · rw [leaf, trim, indicator_of_notMem (mt (h.restricts (a := s)) he), norm_zero]
    exact zero_le_one

lemma shadow_cont : Continuous (shadow u l f) :=
  (contDiff_mollify (eps_pos _) h.leaf_int.locallyIntegrable).continuous

lemma shadow_weak {L s t} (hL : 0 ≤ L) (hs : s ∈ Icc 0 u.E) (ht : t ∈ Icc 0 u.E) :
    Weak L (18 * (L * height u * eps u)) s t f (shadow u l f) := by
  wlog e : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge e)).symm_interval
  refine (Weak.of_primitive (P := (4 + 2) * (height u * eps u)) e h.int
    (h.shadow_cont.intervalIntegrable ..) ?_).mono ?_
  · intro v hv
    rw [add_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add
      (norm_interval_trim_error (eps_pos _) hv.1 (hv.2.trans ht.2) h.int
        h.leaf_int.intervalIntegrable h.bound h.onset) ?_)
    rw [norm_sub_rev]
    exact norm_interval_mollify_error (eps_pos _) h.leaf_int h.leaf_size s v
  · have := height_pos u; have := eps_pos u
    have : t - s ≤ 2 := (sub_le_self _ hs.1).trans (ht.2.trans u.E_lt_two.le)
    calc
      _ ≤ (L + L * 2) * _ := by gcongr
      _ = _ := by ring

lemma shadow_weak_map {P L s t} (hL : 0 ≤ L)
    {W : ℝ → Port →L[ℝ] Port} (hP : ∀ v, ‖W v‖ ≤ P)
    (hq : ∀ v w, ‖W v - W w‖ ≤ P * |v - w|)
    (hg : ∀ v ∈ u.span, W v (f v) = f v)
    (hs : s ∈ Icc 0 u.E) (ht : t ∈ Icc 0 u.E) :
    Weak L (18 * (2 * L * P * height u * eps u)) s t f (fun v => W v (shadow u l f v)) := by
  have := (norm_nonneg _).trans (hP 0)
  refine ((h.shadow_weak (by positivity) hs ht).map_lip hL hP hq).congr_left ?_
  intro v hv
  change W v (f v) = f v
  rcases lt_or_ge v u.start with hv' | hv'
  · rw [h.onset _ (hv'.trans_le h.after_start), map_zero]
  · exact hg _ ⟨hv', hv.2.trans (max_le hs.2 ht.2)⟩

end Cable

lemma shadow_zero (hf : ∀ t, f t = 0) (t) : shadow u l f t = 0 := by
  rw [← norm_le_zero_iff]
  exact norm_mollify_le (eps_pos _).le (fun _ _ => (norm_trim _).trans (by simp [hf]))

/-! ### Lipschitz target -/

def clip (u : Index) (t : ℝ) : ℝ := projIcc _ _ (start_end u) t

lemma clip_mem (t) : clip u t ∈ u.span := (projIcc _ _ (start_end u) t).property
lemma clip_eq {t} (ht : t ∈ u.span) : clip u t = t := by rw [clip, projIcc_of_mem _ ht]

lemma clip_dist (s t) : dist (clip u s) (clip u t) ≤ dist s t := by
  simpa [clip, Subtype.dist_eq] using (LipschitzWith.projIcc (start_end u)).dist_le_mul s t

/-- Smoothed target (extend by constants rather than by zero). -/
def key (u : Index) (β : ℝ → Port) := mollify (eps u) (β ∘ clip u)

variable {β : ℝ → Port} (h : Target u β)
include h

lemma key_size (t) : ‖key u β t‖ ≤ u.P 547 :=
  norm_mollify_le (eps_pos _).le (fun _ _ => h.size _ (clip_mem _))

lemma target_clip (s t) :
    dist ((β ∘ clip u) s) ((β ∘ clip u) t) ≤ u.P 547 * dist s t :=
  (h.lip _ (clip_mem _) _ (clip_mem _)).trans
    (mul_le_mul_of_nonneg_left (clip_dist s t) (u.P_pos _).le)

lemma target_loc : LocallyIntegrable (β ∘ clip u) volume :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_, (u.P_pos _).le⟩)
    (target_clip h)).continuous.locallyIntegrable

lemma key_lip (s t) : dist (key u β s) (key u β t) ≤ u.P 547 * dist s t :=
  dist_mollify_lip (eps_pos _) (u.P_pos _).le (target_clip h) s t

lemma key_error {t} (ht : t ∈ u.span) : ‖β t - key u β t‖ ≤ u.P 547 * eps u := by
  rw [norm_sub_rev]
  apply norm_mollify_sub_const (eps_pos _) (target_loc h)
  intro s hs
  rw [← clip_eq ht, ← dist_eq_norm]
  exact (target_clip h s t).trans (mul_le_mul_of_nonneg_left hs (u.P_pos _).le)

end

open scoped FastCol

/-!
## Taking shadows and their bills into Dossier

Each cable shadow has uniform width. Lift directly to the Col field. Cover is provided
by the sharp magnitude function, so the interval estimates apply to show the required
sharp local budget.
-/

open scoped ExactCash
attribute [local trop_rule] eps.eq_1 height.eq_1 length.eq_1 bump.eq_1

section
variable [Scale]

lemma represents_eps : Represents (fun i => eps (index i)) (PressureLaw.gap 1004) := by
  rw [PressureLaw.gap, cpowN_neg]
  exact (represents_P _).inv (cpowN_pos _).ne'

abbrev band (Λ : 𝓡) := Icc (Λ + PressureLaw.gap 1004) (PressureLaw.finish - PressureLaw.gap 1004)

lemma band_sub (Λ) : band Λ ⊆ Ioo Λ PressureLaw.finish :=
  fun _ ht => ⟨(lt_add_of_pos_right _ (cpowN_pos _)).trans_le ht.1,
    ht.2.trans_lt (sub_lt_self _ (cpowN_pos _))⟩

variable [Separated p]

/-- A uniform cost for our smoothings suffices to get positive jet width in Col. -/
lemma lift_jet {g : RepresentativeSequence (ℝ → Port)} {M : RepresentativeSequence ℝ}
    (hj : Ev i, LocallyIntegrable (g i) volume ∧ (∀ t, ‖g i t‖ ≤ M i) ∧
      144 * M i ≤ scalePower (p.B 691) i) :
    ∃ f : Ports.Line, SMRep (fun i => mollify (eps (index i)) (g i)) f ∧ AssayBounds.Fine f := by
  have h (k) : Ev i, ∀ z, JetBoundAt k 2 (scalePower (-p.B 1005) i)
      (mollify (eps (index i)) (g i)) z (scalePower (p.B 691) i) := by
    filter_upwards [hj, eventually_funded] with i hi _ z
    have jet := jetOn_mollify_bounded (k := k) (eps_pos (index i)) hi.1 hi.2.1 z trivial
    norm_num at jet
    exact (jet.weaken hi.2.2).shrink (by bank [])
  obtain ⟨f, hf, j⟩ := jetNorm_descend 𝓡 Ports.Jet h
  exact ⟨f, hf, hf.regOn, _, Real.exp_pos _, _, j⟩

/-- Stand-in for a raw Lipschitz target, giving a Col `LocalProgram.Play`. -/
public theorem tune {β} (h : Ev i, Target (index i) (β i)) : ∃ b, Tune β b := by
  obtain ⟨b, hb, _⟩ := lift_jet
    (g := fun i => β i ∘ clip (index i))
    (M := fun i => (index i).P 547) (by
      filter_upwards [h, eventually_funded] with i hi _
      exact ⟨target_loc hi, fun t => hi.size _ (clip_mem t), by bank []⟩)
  change SMRep (fun i => key (index i) (β i)) b at hb
  refine ⟨b, ?_, ?_⟩
  · refine ⟨(Real.exp_pos _).le, hb.regOn, ?_, ?_⟩
    · intro t _
      rw [(hb.repOn trivial (represents_reprSeq t)).norm_le_exp_iff]
      refine Growth.of_le_scalePower ((h.and eventually_funded).mono ?_)
      rintro i ⟨hi, _⟩
      exact (key_size hi _).trans (by bank [])
    · intro s _ t _
      have hs := represents_reprSeq s
      have ht := represents_reprSeq t
      refine (((hb.repOn trivial ht).sub (hb.repOn trivial hs)).norm_le_of_ev
        ((represents_P 547).mul (ht.sub hs).cmag) ?_).trans ?_
      · filter_upwards [h] with i hi
        simpa only [dist_eq_norm] using! key_lip hi (reprSeq t i) (reprSeq s i)
      · rw [norm_mul, norm_cmag]; trop []
  · intro T t ht hw
    rw [PressureLaw.cost, ← Real.exp_neg, ValNear.exp_iff (hb.repOn trivial ht)]
    apply Growth.of_le_scalePower
    filter_upwards [h, hw, eventually_funded] with i hi wi _
    exact (key_error hi wi).trans (by bank [])

lemma peak_budget {i} [Funded i] : bump (index i) ≤ scalePower (p.B 690 * (-0.20)) i := by bank []

lemma mass_budget {i} [Funded i] {l f} (h : Cable (index i) l f) : ‖mass (index i) f‖ ≤ 12 := by
  rw [Real.norm_of_nonneg mass_nonneg]
  refine (h.interval (start_end _)).trans ?_
  have hb : bump (index i) ≤ 1 := peak_budget.trans (by bank [])
  have he : ((index i).e 208)⁻¹ ≤ 1 := by bank []
  unfold Index.start
  linarith only [he, hb, (index i).E_lt_two]

abbrev shadows (l : RepresentativeSequence ℝ)
    (g : RepresentativeSequence (ℝ → Port)) : RepresentativeSequence (ℝ → Port) :=
  fun i => shadow (index i) (l i) (g i)

/-- Col limit for a cable shadow (`b`) and original mass (`M`). -/
structure Lift (g : RepresentativeSequence (ℝ → Port))
    (l : RepresentativeSequence ℝ) (Λ : 𝓡) (b : Ports.Line) (M : 𝓡) : Prop where
  good : Ev i, Cable (index i) (l i) (g i)
  onset : Represents l Λ
  rep {T t} : Represents T t → Represents (fun i => shadows l g i (T i)) (b t)
  fine : AssayBounds.Fine b
  total : Represents (fun i => mass (index i) (g i)) M
  budget : ‖M‖ ≤ 1

variable {l : RepresentativeSequence ℝ} {Λ : 𝓡} {g : RepresentativeSequence (ℝ → Port)}

theorem lift (hl : Represents l Λ) (h : Ev i, Cable (index i) (l i) (g i)) :
    ∃ b M, Lift g l Λ b M := by
  obtain ⟨b, hb, bf⟩ := lift_jet
    (g := fun i => leaf (index i) (l i) (g i))
    (M := fun i => height (index i)) (by
      filter_upwards [h, eventually_funded] with i hi _
      exact ⟨hi.leaf_int.locallyIntegrable, hi.leaf_size, by bank []⟩)
  have hg : Ev i, ‖mass (index i) (g i)‖ ≤ 12 :=
    (h.and eventually_funded).mono fun _ ⟨hi, _⟩ => mass_budget hi
  have hm := (represents_fixed _).capture_norm 𝓡 hg
  exact ⟨b, _, h, hl, hb.repOn trivial, bf, hm.1, hm.2.trans (norm_fixed_le _)⟩

namespace Lift

variable {b : Ports.Line} {M : 𝓡} (h : Lift g l Λ b M)
include h

theorem peak (t) : ‖b t‖ ≤ PressureLaw.peak 0.66 := by
  rw [(h.rep (represents_reprSeq t)).norm_le_exp_iff]
  apply Growth.of_le_scalePower
  filter_upwards [h.good, eventually_funded] with i hi _
  exact (hi.shadow_bound _).trans (by bank [])

section

omit [Separated p]

/-- Even the raw shadow is eventually zero at representatives of exterior points. -/
theorem occupied {T t} (ht : Represents T t) (hne : Ev i, shadows l g i (T i) ≠ 0) :
    t ∈ band Λ := by
  exact ⟨(h.onset.add represents_eps).le ht (hne.mono fun _ hi => (support_shadow hi).1),
    ht.le (represents_E.sub represents_eps) (hne.mono fun _ hi => (support_shadow hi).2)⟩

theorem support : Function.support b ⊆ band Λ :=
  fun t ht => h.occupied (represents_reprSeq t) <| holds_not.mpr fun he =>
    ht ((h.rep (represents_reprSeq t)).eq_of_eq Represents.zero he)

lemma support_of_le {x : Ports.Line} (hx : ∀ t, ‖x t‖ ≤ ‖b t‖) :
    Function.support x ⊆ Ioo Λ PressureLaw.finish :=
  fun t ht => band_sub _ (h.support (norm_pos_iff.mp ((norm_pos_iff.mpr ht).trans_le (hx t))))

theorem zero (hz : Ev i, ∀ t, g i t = 0) : b = 0 :=
  funext fun t => (h.rep (represents_reprSeq t)).eq_of_eq Represents.zero
    (hz.mono fun _ hi => shadow_zero hi _)

end

omit h in
private lemma raw {i} [Funded i] {f a} (hi : Cable (index i) a f) (x y) :
    ‖∫ v in x..y, ‖shadow (index i) a f v‖‖ ≤
      min (‖y - x‖ + scalePower (p.B 690 * (-0.20)) i) (mass (index i) f) := by
  wlog hxy : x ≤ y generalizing x y
  · rw [intervalIntegral.integral_symm, norm_neg, norm_sub_rev]; exact this _ _ (le_of_not_ge hxy)
  rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hxy (fun _ _ => norm_nonneg _)),
    Real.norm_of_nonneg (sub_nonneg.mpr hxy)]
  exact le_min ((hi.shadow_peak hxy).trans (add_le_add le_rfl peak_budget)) (hi.shadow_mass hxy)

/-- Peak bill over an arbitrary interval. -/
theorem bill (s t) :
    ‖intervalIntegral s t (cmag ∘ b)‖ ≤ max ‖t - s‖ (PressureLaw.peak (-0.20)) ∧
    ‖intervalIntegral s t (cmag ∘ b)‖ ≤ ‖M‖ := by
  obtain ⟨x, hx⟩ := exists_represents s
  obtain ⟨y, hy⟩ := exists_represents t
  have w : RepOn (fun i v => ‖shadows l g i v‖) (cmag ∘ b) (uIcc s t) :=
    fun _ _ _ ht => (h.rep ht).cmag
  have hw := w.intervalIntegral hx hy
    (h.good.mono fun _ hi => hi.shadow_cont.norm.continuousOn)
  have hb := (h.good.and eventually_funded).mono fun i ⟨hi, _⟩ =>
    le_min_iff.mp (raw hi (x i) (y i))
  refine ⟨?_, hw.norm_le_of_ev h.total (hb.mono fun _ hi => hi.2)⟩
  refine (hw.norm_le_of_ev ((hy.sub hx).cmag.add (represents_cpowN _))
    (hb.mono fun _ hi => hi.1)).trans (um_add ?_ ?_)
  · rw [norm_cmag]; exact le_max_left ..
  · rw [norm_cpowN]; exact le_max_right ..

/-- The sharp bill works also if the line is subsequently shrunk. -/
theorem tone {x : Ports.Line} (xr : Regular x) (xb : ∀ t, ‖x t‖ ≤ ‖b t‖) {m} (hm : ‖M‖ ≤ m) :
    LocalProgram.Tone PressureLaw.start PressureLaw.finish x 1 m := by
  refine ⟨xr, fun t _ => by rw [mul_one]; exact (xb t).trans (h.peak t), cmag ∘ b,
    ⟨(fun i v => ‖shadows l g i v‖), fun _ _ _ ht => (h.rep ht).cmag⟩, fun _ _ => cmag_nonneg _,
    fun t _ => (xb t).trans (norm_cmag _).ge,
    fun s _ t _ => by rw [mul_one]; exact (h.bill s t).1,
    (h.bill ..).2.trans hm⟩

theorem tag {t} (ha : PressureLaw.Active t) : ‖b t‖ ≤ 1 := by
  have ht := represents_reprSeq t
  rw [← norm_one (α := 𝓡)]
  apply (h.rep ht).norm_le_of_ev Represents.one
  filter_upwards [h.good, Tags.shield ht ha, eventually_funded] with i hi hs _
  refine hi.shadow_tag (fun s hspan hd => hs s hspan ?_)
  rw [Real.dist_eq] at hd
  exact hd.trans (by bank [])

end Lift
end

/-!
## Gauge restoration and units

Postprocess the two cable shadows. On the wide channel, subtract the instantaneous
velocity at the anchor point by removing the corresponding constant jet. On the
singular channel just apply the units conversion required for Dossier.
-/

section

/-- Evaluation-constant projection, argument normalized. -/
def rest (x : R3) : Port →L[ℝ] Port :=
  .id ℝ _ - (VJet.constant degree).comp (VJet.evalL x)

variable {u : Index}

def posn (R : Rig u) (t : ℝ) : R3 := u.Rc⁻¹ • R.anchor (clip u t)

def gauge (R : Rig u) (t : ℝ) := rest (posn R t)

/-- Actual substitute on the paired line, in parent units. -/
def proxy (R : Rig u) (g : ℝ → Ports₂) (t : ℝ) : Ports₂ :=
  (gauge R t (shadow u u.start (fun v => (g v).1) t), shadow u 1 (fun v => (g v).2) t)

variable {R : Rig u}

theorem gauge_input {g} (h : R.Inputs g) {t} (ht : t ∈ u.span) :
    gauge R t (g t).1 = (g t).1 := by
  rw [gauge, posn, clip_eq ht]
  change (g t).1 - VJet.constant _ (R.B.regular (g t).1 (R.anchor t)) = _
  rw [h.gauge t ht, map_zero, sub_zero]

theorem posn_unit (h : GaugeCost u R.anchor) (t) : posn R t ∈ closedBall 0 1 := by
  rw [mem_closedBall, dist_zero_right, posn, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr u.Rc_pos).le, inv_mul_le_iff₀ u.Rc_pos]
  exact (h.anchor_size _ (clip_mem _)).trans (by linarith only [u.Rc_pos])

theorem posn_lip (h : GaugeCost u R.anchor) (s t) :
    dist (posn R s) (posn R t) ≤ u.Rc⁻¹ * (u.P 546 * dist s t) := by
  rw [posn, posn, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr u.Rc_pos).le, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left
    ((h.anchor_lip _ (clip_mem _) _ (clip_mem _)).trans
      (mul_le_mul_of_nonneg_left (clip_dist ..) (u.P_pos _).le)) (inv_nonneg.mpr u.Rc_pos.le)

variable [Scale] [Separated p]

theorem gauge_budget [HarmTheory] :
    Ev i, ∀ R : Rig (index i), GaugeCost (index i) R.anchor →
      (∀ t, ‖gauge R t‖ ≤ (index i).P 547) ∧
      (∀ s t, ‖gauge R s - gauge R t‖ ≤ (index i).P 547 * |s - t|) := by
  have h : ContDiff ℝ ⊤ rest :=
    contDiff_const.sub (contDiff_const.clm_comp (VJet.contDiff_evalL _))
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall 0 1).exists_bound_of_continuousOn h.continuous.continuousOn
  obtain ⟨K, hK⟩ := h.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall ..) (isCompact_closedBall 0 1)
  filter_upwards [holds_le_scalePower (p.B_pos 547) M, holds_le_scalePower (p.B_pos 546) K,
    eventually_funded] with i mi ki _ R hr
  refine ⟨fun t => (hM _ (posn_unit hr t)).trans mi, fun s t => ?_⟩
  rw [gauge, gauge, ← dist_eq_norm, ← Real.dist_eq]
  refine (hK.dist_le_mul _ (posn_unit hr s) _ (posn_unit hr t)).trans ?_
  bank [posn_lip hr s t, ki, dist_nonneg (x := s) (y := t), K.2]

theorem proxy_ok [HarmTheory] :
    Ev i, ∀ R : Rig (index i), GaugeCost (index i) R.anchor → ∀ g, R.Inputs g →
      WeakProxy (index i) g (proxy R g) := by
  filter_upwards [gauge_budget, eventually_funded] with i hi _ R hr g h
  obtain ⟨hs, hl⟩ := hi R hr
  have hc : Continuous (gauge R) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨_, ((index i).P_pos 547).le⟩)
      (fun s t => by rw [dist_eq_norm, Real.dist_eq]; exact hl s t)).continuous
  have a := fst h
  have b := snd h
  refine ⟨(hc.clm_apply a.shadow_cont).prodMk b.shadow_cont, fun t => max_le ?_ ?_, ?_⟩
  · refine ((gauge R t).le_of_opNorm_le (hs t) _).trans
      ((mul_le_mul_of_nonneg_left (a.shadow_bound t) ((index i).P_pos _).le).trans ?_)
    bank []
  · exact (b.shadow_bound t).trans (by bank [])
  · intro s h0 t h1
    have p := ((index i).P_pos 995).le
    refine ((a.shadow_weak_map p hs hl (fun _ => gauge_input h) h0 h1).prod
      (b.shadow_weak p h0 h1)).mono ?_
    bank []

/-! ### Col channels -/

def resize (b : Ports.Line) (t) := HarmonicTransfer.Nscl⁻¹ • b t

omit [Separated p] in
lemma resize_le (b) (t) : ‖resize b t‖ ≤ ‖b t‖ := by
  rw [resize, norm_smul]
  trop []

open LocalProgram.Clock
variable [LocalProgram.Clock]

open AssayBounds

def station (t) := HarmonicTransfer.Rc⁻¹ • parcel t

def restore (b : Ports.Line) (t) := rinse (parcel t) (b t)

variable [HarmCol]

omit [Separated p] in
lemma restore_zero {b : Ports.Line} {t} (hb : b t = 0) : restore b t = 0 := by
  rw [restore, hb, rinse_zero]

variable [Anchor] [Anchor.Valid]

lemma restore_le {b : Ports.Line} (hb : Function.support b ⊆ band PressureLaw.start) (t) :
    ‖restore b t‖ ≤ ‖b t‖ := by
  by_cases hz : b t = 0
  · rw [restore_zero hz, hz]
  have ht := Ioo_subset_Icc_self (band_sub _ (hb hz))
  obtain ⟨_, _, j⟩ := Anchor.Valid.jet
  exact norm_rinse (by trop [(j t ht).norm]) _

omit [Separated p] in
lemma restore_fine {b : Ports.Line} (hf : Fine b)
    (hb : Function.support b ⊆ band PressureLaw.start) : Fine (restore b) := by
  obtain ⟨w, hw, j⟩ := Anchor.Valid.jet
  refine hf.rinse (Anchor.Valid.reg.mono Ioo_subset_Icc_self) ⟨w, hw, 1, fun t ht => ?_⟩
    (fun _ ht => not_not.mp fun hz => ht (hb hz)) (.Ioo ..)
    kSet_Icc.cSet.openRep_compl (band_sub _)
  exact (j t (Ioo_subset_Icc_self (band_sub _ ht))).of_closedBall

/-! ## Matching and assembly -/

open ChamberPackets IV LayerGeneration
wvariable Scenery Cage.Cloud Cache Premiere Width FourierSynthesis.Machine
wvariable ReturnCalibration.Coupon ReturnCalibration.Coins AmbientField.TrajectoryColumnBounds Vent Opening

omit [Separated p] in
/-- Restoring gauge passes to Col since nonzero values are strictly interior. -/
lemma restore_represents {g l b M} (j : Lift g l PressureLaw.start b M) {T t} (ht : Represents T t) :
    Represents (fun i => gauge (rig i) (T i) (shadows l g i (T i))) (restore b t) := by
  by_cases ha : t ∈ band PressureLaw.start
  · have ho := band_sub _ ha
    have hp : VRep (fun i => posn (rig i) (T i)) (station t) := by
      apply ((represents_Rc.inv (cpowN_pos _).ne').smul
        (Anchor.Valid.rep ht (Ioo_subset_Icc_self ho))).congr
      filter_upwards [represents_start.lt ht ho.1, ht.lt represents_E ho.2] with i h₁ h₂
      rw [posn, clip_eq ⟨h₁.le, h₂.le⟩]; rfl
    exact (j.rep ht).sub (VJet.represents_cconstant degree (VJet.represents_ceval (j.rep ht) hp))
  · rw [restore_zero (not_not.mp fun he => ha (j.support he))]
    apply Represents.zero.congr
    have hz : Ev i, shadows l g i (T i) = 0 := by
      by_contra he; exact ha (j.occupied ht (holds_not.mpr he))
    filter_upwards [hz] with i hi
    rw [hi, map_zero]

/-- Supply proxy, clean Col input and sharp budgets for an arbitrary pair of inputs. -/
public theorem input [HarmTheory] {g}
    (hg : Ev i, (rig i).Inputs (g i)) : ∃ f H J m, Tuning g f H J m := by
  obtain ⟨b, M, hb⟩ := lift represents_start (hg.mono fun _ hi => fst hi)
  obtain ⟨c, N, hc⟩ := lift Represents.one (hg.mono fun _ hi => snd hi)
  let H := restore b
  let J := resize c
  have hf := restore_fine hb.fine hb.support
  have jf : Fine J := hc.fine.const_smul _
  have hle := restore_le hb.support
  have hs := hb.support_of_le hle
  have js := hc.support_of_le (resize_le _)
  -- Use the singular budget alone when there is no regular input
  obtain ⟨m, mN, m1, solo, sharp⟩ : ∃ m, ‖N‖ ≤ m ∧ m ≤ 1 ∧ (m < 1 → H = 0) ∧
      ((Ev i, ∀ t, (g i t).1 = 0) → m ≤ ‖N‖) := by
    by_cases z : Ev i, ∀ t, (g i t).1 = 0
    · have hz : H = 0 := funext fun t => restore_zero (by rw [hb.zero z]; rfl)
      exact ⟨_, le_rfl, hc.budget, fun _ => hz, fun _ => le_rfl⟩
    · exact ⟨1, hc.budget, le_rfl, fun e => (lt_irrefl _ e).elim, fun e => (z e).elim⟩
  refine ⟨(fun i => proxy (rig i) (g i)), H, J, m, ?_, restore_represents hb, ?_, hf, jf, hs, js, ?_,
    fun z => ⟨N, hc.total, sharp z⟩⟩
  · filter_upwards [hg, proxy_ok, Anchor.Valid.bound] with i gi hi ri; exact hi _ ri _ gi
  · exact fun ht => (represents_n.inv (cpowN_pos _).ne').smul (hc.rep ht)
  · exact {
      floor := (norm_nonneg _).trans mN
      price := m1
      actuator := LocalProgram.Play.zero zero_le_one
      solo := fun h => ⟨solo h, rfl⟩
      regular := hb.tone hf.reg hle hb.budget
      singular := hc.tone jf.reg (resize_le _) mN
      onset := not_not.mp fun hz => lt_irrefl _ (hs hz).1
      jzero := fun _ _ ht => not_not.mp fun hz => ht.not_gt (js hz).1
      tag := fun t _ ha => ⟨(hle t).trans (hb.tag ha), (resize_le _ t).trans (hc.tag ha)⟩
      anchor := fun t _ => evalWide_rinse _ _
    }

end
end InTune
end PressureFeedback.LocalControl

end

end OAI.MathematicalPhysics.NavierStokes
