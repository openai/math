module

public import OAI.Analysis.HeatKernel.BoundedUniformContinuity
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
public import OAI.Analysis.Volterra.Duhamel
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-! # Heat propagation with a time-dependent viscosity

We package `heatBUC` using the integrated viscosity as a clock. Our viscosities are
uniformly parabolic and sectorial (see `IncompressibleFlow.Vorticity.Chamber.Diffusive`).

* `prop` is heat propagation from s to t, with BUC orders specified at source and target.
  On the diagonal, only used at equal order (or when no gain is required).
* `kernel` is the same operator, restricting scalars, to be used as
  a `Volterra` kernel of order -1/2.

`Duhamel` is the pointwise integral equation with forcing `S`.
We relate it to integration into BUC (including gaining one derivative),
and to both the integral and classical formulations of the heat equation.
See “Integral and mild formulations” for the equivalence argument
handling viscosities and sources merely bounded measurable in time;
it uses right derivatives but only on continuous observables of the
solution combined with primitives.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology Real ContDiff FastVector

namespace Vorticity.Chamber

open scoped FastNormed FastVorticity
open RCLike (re)

variable {𝕜 : Type} [RCLike 𝕜] {ν : ℝ → 𝕜} {a b s t : ℝ}

/-! ## Clock -/
section

def elapsed (ν : ℝ → 𝕜) (t s : ℝ) : 𝕜 := ∫ r in s..t, ν r

@[simp]
theorem elapsed_self (ν : ℝ → 𝕜) (t) : elapsed ν t t = 0 := by simp [elapsed]

/-- Viscosity lower bound for price K (the 2 leaves room for small perturbations). -/
structure Lower (ν : ℝ → 𝕜) (I : Set ℝ) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  bound : ∀ t ∈ I, (2*K)⁻¹ ≤ re (ν t)

variable {I : Set ℝ} {K η ε : ℝ}

theorem Lower.pos (h : Lower ν I K) : 0 < K := zero_lt_one.trans_le h.one_le

theorem Lower.mono (h : Lower ν I K) {J : Set ℝ} (hs : J ⊆ I) : Lower ν J K where
  one_le := h.one_le
  bound t ht := h.bound t (hs ht)

theorem Lower.weaken (h : Lower ν I K) {K' : ℝ} (hle : K ≤ K') : Lower ν I K' where
  one_le := h.one_le.trans hle
  bound t ht := by pay [h.one_le, hle, h.bound t ht]

theorem lower_of_inv (hK : 1 ≤ K) (h : ∀ t ∈ I, K⁻¹ ≤ re (ν t)) :
    Lower ν I K :=
  ⟨hK, fun t ht => by pay [hK, h t ht]⟩

theorem Near.toLower (h : Near ν I η ε) (hK : 1 ≤ K) (hη : η⁻¹ ≤ K) :
    Lower ν I K :=
  ⟨hK, fun t ht => by pay [hK, hη, h.pos, h.lower t ht]⟩

/-- Bounded, measurable, uniformly sectorial and parabolic viscosity. -/
structure Diffusive (ν : ℝ → 𝕜) (I : Set ℝ) : Prop extends HistOn ν I where
  pos : ∃ m > 0, ∀ t ∈ I, m ≤ re (ν t)
  sector : ∀ t ∈ I, ‖ν t‖ ≤ 4 * re (ν t)

lemma Diffusive.of_positive {ν : ℝ → ℝ} (h : HistOn ν I)
    (hp : ∃ m > 0, ∀ t ∈ I, m ≤ ν t) : Diffusive ν I := by
  refine ⟨h, hp, fun t ht => ?_⟩
  obtain ⟨m, hm, hpos⟩ := hp
  change _ ≤ 4 * ν t
  rw [Real.norm_of_nonneg (hm.le.trans (hpos t ht))]
  linarith [hpos t ht]

theorem Diffusive.mono (h : Diffusive ν I) {J : Set ℝ} (hs : J ⊆ I) : Diffusive ν J where
  toHistOn := h.toHistOn.mono hs
  pos := h.pos.imp fun _ hp => ⟨hp.1, fun _ ht => hp.2 _ (hs ht)⟩
  sector _ ht := h.sector _ (hs ht)

theorem Visc.diffusive (h : Visc ν (Icc a b)) : Diffusive ν (Icc a b) where
  toHistOn := h.brcOn.histOn measurableSet_Icc
  pos := h.pos
  sector := h.sector

theorem Diffusive.exists_lower (h : Diffusive ν I) : ∃ K, Lower ν I K := by
  obtain ⟨m, hm, hm'⟩ := h.pos
  exact ⟨_, lower_of_inv (le_max_left 1 m⁻¹) (fun t ht =>
    (inv_le_of_inv_le₀ hm (le_max_right ..)).trans (hm' t ht))⟩

section
variable (h : Diffusive ν (Icc a b))
include h

theorem Diffusive.restrict (hs : a ≤ s) (ht : t ≤ b) : Diffusive ν (Icc s t) :=
  h.mono (Icc_subset_Icc hs ht)

theorem Diffusive.iv (hab : a ≤ b) : IntervalIntegrable ν volume a b :=
  h.toHistOn.intervalIntegrable hab

theorem Diffusive.elapsed_eq (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    elapsed ν t s = elapsed ν t a - elapsed ν s a :=
  (intervalIntegral.integral_interval_sub_left
    ((h.restrict le_rfl ht.2).iv ht.1) ((h.restrict le_rfl hs.2).iv hs.1)).symm

lemma Diffusive.forward (hab : a ≤ b) : ContinuousOn (fun t => elapsed ν t a) (Icc a b) := by
  rw [← uIcc_of_le hab]
  exact intervalIntegral.continuousOn_primitive_interval
    (by rw [uIcc_of_le hab]; exact h.toHistOn.integrableOn isCompact_Icc)

theorem Diffusive.continuousOn_elapsed (hab : a ≤ b) :
    ContinuousOn (fun p => elapsed ν p.1 p.2) (Icc a b ×ˢ Icc a b) :=
  let hc := (h.forward hab)
  ((hc.comp continuousOn_fst (fun _ hp => hp.1)).sub
    (hc.comp continuousOn_snd (fun _ hp => hp.2))).congr
      (fun _ hp => h.elapsed_eq hp.2 hp.1)

private theorem Diffusive.iv_re (hab : a ≤ b) :
    IntervalIntegrable (fun t => re (ν t)) volume a b :=
  (h.toHistOn.map RCLike.reCLM).intervalIntegrable hab

theorem Diffusive.re_elapsed (hab : a ≤ b) :
    re (elapsed ν b a) = ∫ t in a..b, re (ν t) :=
  (RCLike.reCLM.intervalIntegral_comp_comm (h.iv hab)).symm

theorem Diffusive.lower_elapsed (hab : a ≤ b) (hl : Lower ν (Icc a b) K) :
    (b-a) * (2*K)⁻¹ ≤ re (elapsed ν b a) := by
  simpa only [h.re_elapsed hab, intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on hab intervalIntegrable_const (h.iv_re hab) hl.bound

theorem Diffusive.pos_elapsed (hab : a < b) :
    0 < re (elapsed ν b a) := by
  obtain ⟨K, hl⟩ := h.exists_lower
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hab)
    (inv_pos.mpr (mul_pos zero_lt_two hl.pos))) (h.lower_elapsed hab.le hl)

theorem Diffusive.elapsed_mem (hab : a ≤ b) :
    elapsed ν b a ∈ heatSector 4 := by
  refine ⟨?_, (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_⟩
  · rcases hab.lt_or_eq with hlt | rfl
    · exact (h.pos_elapsed hlt).le
    · simp
  · rw [h.re_elapsed hab, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab (h.iv hab).norm ((h.iv_re hab).const_mul _)
      h.sector

end

theorem Visc.restrict (h : Visc ν (Icc a b)) (hs : a ≤ s) (ht : t ≤ b) : Visc ν (Icc s t) :=
  h.mono (Icc_subset_Icc hs ht)

theorem Near.norm_elapsed_sub (h : Near ν (Icc a b) η ε) (hab : a ≤ b) :
    ‖elapsed ν b a - ↑((b-a)*η)‖ ≤ ε * ((b-a)*η) := by
  have he : (↑((b-a)*η) : 𝕜) = ∫ _ in a..b, (η : 𝕜) := by
    rw [intervalIntegral.integral_const, RCLike.ofReal_mul, Algebra.smul_def]
  unfold elapsed
  rw [he, ← intervalIntegral.integral_sub (h.visc.diffusive.iv hab) intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  refine (intervalIntegral.integral_mono_on hab
    ((h.visc.diffusive.iv hab).sub intervalIntegrable_const).norm
    intervalIntegrable_const h.close).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_left_comm]

/-! ## Propagator -/

variable {i k : ℕ}
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]

def prop (ν : ℝ → 𝕜) (i k : ℕ) (t s : ℝ) : BUC i (V d) E →L[𝕜] BUC k (V d) E :=
  heatBUC i k (elapsed ν t s)

def kernel (ν : ℝ → 𝕜) (i k : ℕ) (t s : ℝ) : BUC i (V d) E →L[ℝ] BUC k (V d) E :=
  (prop ν i k t s).restrictScalars ℝ

variable [CompleteSpace E]

omit [CompleteSpace E] in
@[simp] theorem prop_self (ν : ℝ → 𝕜) (f : BUC k (V d) E) (t : ℝ) :
    prop ν k k t t f = f := by simp [prop]

theorem Diffusive.coe_prop_lt (h : Diffusive ν (Icc a b)) (hab : a < b) (k)
    (f : BUC i (V d) E) :
    ⇑(prop ν i k b a f) = heat (elapsed ν b a) ⇑f :=
  coe_heatBUC _ (h.pos_elapsed hab) f

theorem Diffusive.coe_prop (h : Diffusive ν (Icc a b)) (hab : a ≤ b) (hk : k ≤ i)
    (f : BUC i (V d) E) :
    ⇑(prop ν i k b a f) = heat (elapsed ν b a) ⇑f := by
  rcases hab.lt_or_eq with hlt | rfl
  · exact h.coe_prop_lt hlt k f
  · simp [prop, heatBUC_zero_le hk]

theorem Diffusive.prop_comp_lt (h : Diffusive ν (Icc a b)) (has : a < s) (hsb : s ≤ b) (k)
    (f : BUC i (V d) E) :
    prop ν k k b s (prop ν i k s a f) = prop ν i k b a f := by
  rcases hsb.lt_or_eq with hlt | rfl
  · have he := h.elapsed_eq ⟨has.le, hsb⟩ ⟨has.le.trans hsb, le_rfl⟩
    unfold prop
    rw [← heatBUC_add _ _ ((h.restrict has.le le_rfl).pos_elapsed hlt)
      ((h.restrict le_rfl hsb).pos_elapsed has), he, sub_add_cancel]
  · rw [prop_self]

theorem Diffusive.prop_comp (h : Diffusive ν (Icc a b)) (hs : s ∈ Icc a b)
    (f : BUC k (V d) E) :
    prop ν k k b s (prop ν k k s a f) = prop ν k k b a f := by
  rcases hs.1.lt_or_eq with hlt | rfl
  · exact h.prop_comp_lt hlt hs.2 k f
  · rw [prop_self]

theorem Diffusive.continuousOn_free (h : Diffusive ν (Icc a b)) (hab : a ≤ b)
    (f : BUC k (V d) E) :
    ContinuousOn (fun t => prop ν k k t a f) (Icc a b) :=
  (continuousOn_heatBUC 4 f).comp (h.forward hab)
    (fun _ ht => (h.restrict le_rfl ht.2).elapsed_mem ht.1)

/-! ## Bounds -/

/-- Output order equal or one higher. -/
def Gain (i k : ℕ) : Prop := k = i ∨ k = i+1

variable (𝕜 d E) in
/-- A few uniform estimates at one regularity threshold, with a common budget C. -/
structure PropBounds (i : ℕ) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  flat {ν : ℝ → 𝕜} {a b} : Diffusive ν (Icc a b) → a ≤ b →
    ∀ k, ‖prop (d := d) (E := E) ν k k b a‖ ≤ C
  near {ν : ℝ → 𝕜} {a b η ε} : Near ν (Icc a b) η ε → a ≤ b →
    ∀ k, ‖prop (d := d) (E := E) ν k k b a‖ ≤ 1 + C * ε
  gain {ν : ℝ → 𝕜} {a b k K T} : Diffusive ν (Icc a b) → a < b → Gain i k →
    Lower ν (Icc a b) K → 1 ≤ T → b - a ≤ T →
    ‖prop (d := d) (E := E) ν i k b a‖ ≤ C * √K * √T / √(b-a)

variable (𝕜 d E) in
theorem exists_propBounds (i : ℕ) : ∃ C, PropBounds 𝕜 d E i C := by
  obtain ⟨c₀, hc₀, h₀⟩ := norm_heatBUC_le (d := d) (E := E) (𝕜 := 𝕜) 4
  obtain ⟨c₁, hc₁, h₁⟩ := norm_heatBUC_near_real (d := d) (E := E) (𝕜 := 𝕜)
  obtain ⟨c₂, hc₂, h₂⟩ := norm_heatBUC_succ_le (d := d) (E := E) (𝕜 := 𝕜) 4 i
  refine ⟨max (max 1 c₀) (max c₁ (4 * c₂)), le_max_of_le_left (le_max_left ..), ?_, ?_, ?_⟩
  · exact fun h hab k => (h₀ (h.elapsed_mem hab) k).trans (le_max_of_le_left (le_max_right ..))
  · intro ν a b η ε h hab k
    exact (h₁ (mul_nonneg (sub_nonneg.mpr hab) h.pos.le) h.nonneg h.small
      (h.norm_elapsed_sub hab) k).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (le_max_of_le_right (le_max_left ..)) h.nonneg))
  · intro ν a b k K T h hab hg hl hT hd
    rcases hg with rfl | rfl
    · refine (h₀ (h.elapsed_mem hab.le) k).trans ?_
      pay [hc₀, hc₁, hc₂, hl.one_le, sub_pos.mpr hab, hd]
    · refine (h₂ (h.pos_elapsed hab) (h.elapsed_mem hab.le)).trans ?_
      pay [hc₀, hc₁, hc₂, hl.one_le, sub_pos.mpr hab, hd, hT, h.lower_elapsed hab.le hl]

/-! ## Strong continuity and generator -/

lemma Diffusive.backward (h : Diffusive ν (Icc a b)) (hab : a ≤ b) :
    ContinuousOn (elapsed ν b) (Icc a b) :=
  (h.continuousOn_elapsed hab).comp (f := fun s => (b, s))
    (continuousOn_const.prodMk continuousOn_id)
    fun _ ht => ⟨⟨hab, le_rfl⟩, ht⟩

lemma Diffusive.backward_apply (h : Diffusive ν (Icc a b)) (hab : a ≤ b)
    {u : ℝ → BUC k (V d) E} (hu : ContinuousOn u (Icc a b)) :
    ContinuousOn (fun t => prop ν k k b t (u t)) (Icc a b) := by
  obtain ⟨C, hC⟩ := exists_propBounds 𝕜 d E k
  suffices ContinuousOn (fun p => prop (E := E) (d := d) ν k k b p.1 p.2)
      (Icc a b ×ˢ univ) from this.comp (f := fun t => (t, u t))
        (continuousOn_id.prodMk hu) (fun _ ht => ⟨ht, trivial⟩)
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith' _ ⟨C, zero_le_one.trans hC.one_le⟩ ?_ ?_
  · intro t ht
    refine LipschitzWith.lipschitzOnWith ((prop (E := E) (d := d) ν k k b t).lipschitzWith.weaken ?_)
    exact hC.flat (h.restrict ht.1 le_rfl) ht.2 k
  · exact fun f _ => (continuousOn_heatBUC 4 f).comp (h.backward hab)
      (fun _ hs => (h.restrict hs.1 le_rfl).elapsed_mem hs.2)

variable (d E) in
lemma Diffusive.backward_op (h : Diffusive ν (Icc a b)) (ht : t ∈ Ico a b) :
    ContinuousWithinAt (prop (d := d) (E := E) ν k k b) (Icc a b) t := by
  have hp := (differentiableAt_heatBUC (d := d) (E := E) k k
    ((h.restrict ht.1 le_rfl).pos_elapsed ht.2)).continuousAt
  exact hp.comp_continuousWithinAt (f := elapsed ν b)
    (h.backward (ht.1.trans ht.2.le) t ⟨ht.1, ht.2.le⟩)

/-- Off the final endpoint we have an exact difference formula with a coefficient
continuous at the base point, even though the clock speed needn't be continuous. -/
lemma Diffusive.backward_slope (h : Diffusive ν (Icc a b)) (ht : t ∈ Ico a b)
    {u : ℝ → BUC k (V d) E} (hu : ContinuousOn u (Icc a b))
    {g : BUC k (V d) E} (hf : BoundedContDiff 2 ⇑(u t)) (hg : ⇑g = coordLaplacian ⇑(u t)) :
    ∃ A, ContinuousWithinAt A (Icc a b) t ∧ A t = prop ν k k b t g ∧
      ∀ s ∈ Icc a b, prop ν k k b s (u s) - prop ν k k b t (u s) = -(elapsed ν s t • A s) := by
  let z := elapsed ν b
  have hp : 0 < re (z t) := (h.restrict ht.1 le_rfl).pos_elapsed ht.2
  have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  have hab := ht.1.trans ht.2.le
  refine ⟨fun s => dslope (heatBUC k k) (z t) (z s) (u s), ?_,
    by simp only [dslope_same]; exact deriv_heatBUC hp hf hg, ?_⟩
  · have dc : ContinuousAt (dslope (heatBUC (d := d) (E := E) k k) (z t)) (z t) :=
      continuousAt_dslope_same.mpr (differentiableAt_heatBUC k k hp)
    exact (dc.comp_continuousWithinAt (h.backward hab t ht')).clm_apply (hu _ ht')
  · intro s hs
    have he : elapsed ν s t = -(z s - z t) := by
      unfold z
      rw [h.elapsed_eq hs (right_mem_Icc.mpr hab), h.elapsed_eq ht' (right_mem_Icc.mpr hab),
        h.elapsed_eq ht' hs]
      abel
    rw [he, neg_smul, neg_neg, ← smul_apply, sub_smul_dslope]
    rfl

lemma constant_of_right {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f 0 (Ioi t) t) :
    ∀ t ∈ Icc a b, f t = f a :=
  eq_of_has_deriv_right_eq (f' := fun _ => 0) (fun t ht => (hd t ht).Ici_of_Ioi)
    (fun _ _ => hasDerivWithinAt_const ..) hf continuousOn_const rfl

/-- Strong continuity at zero along real times. -/
lemma heat_small (x : BUC k (V d) E) :
    Tendsto (fun r : ℝ => heatBUC k k (r : 𝕜) x) (𝓝[>] 0) (𝓝 x) := by
  have h : Set.MapsTo (fun r : ℝ => (r : 𝕜)) (Ici 0) (heatSector 1) :=
    fun r hr => by simpa [heatSector, abs_of_nonneg (show 0 ≤ r from hr)]
  have hc := (continuousOn_heatBUC 1 x).comp RCLike.continuous_ofReal.continuousOn h
  simpa using! ((hc 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto

/-- Test constancy of f via short amounts of heat.
Assume that at each t < b, for any target time c ∈ (t,b],
the fixed linear map prop(c,t) applied to f has right derivative
zero at t. Apply a fixed amount of heat instead: at each such t
factor the fixed heat through one of these propagators; again get
zero derivative. Conclude f constant by strong continuity at zero. -/
lemma Diffusive.detect (h : Diffusive ν (Icc a b)) {f : ℝ → BUC k (V d) E}
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t c, a ≤ t → t < c → c ≤ b →
      HasDerivWithinAt (fun s => prop ν k k c t (f s)) 0 (Ioi t) t) :
    ∀ t ∈ Icc a b, f t = f a := by
  intro x hx
  refine tendsto_nhds_unique_of_eventuallyEq (heat_small (𝕜 := 𝕜) (f x))
    (heat_small (𝕜 := 𝕜) (f a)) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  refine constant_of_right ((heatBUC k k (r : 𝕜)).continuous.comp_continuousOn hf)
    (fun t ht => ?_) x hx
  have hl : ∀ᶠ c in 𝓝[>] t, re (elapsed ν c t) < r := by
    have hc := (h.restrict ht.1 le_rfl).forward ht.2.le t (left_mem_Icc.mpr ht.2.le)
    have hrc := RCLike.continuous_re.continuousAt.comp_continuousWithinAt hc
    exact (hrc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT ht.2)).eventually
      (gt_mem_nhds (by simpa using hr))
  obtain ⟨c, hc, hc'⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT ht.2)).and hl).exists
  let z := (r : 𝕜) - elapsed ν c t
  have hz : 0 < re z := by simpa [z] using hc'
  let T := (heatBUC (d := d) (E := E) k k z).restrictScalars ℝ
  have he : (heatBUC k k (r : 𝕜)) ∘ f = T ∘ fun s => prop ν k k c t (f s) := by
    funext s
    change heatBUC k k (r : 𝕜) (f s) = heatBUC k k z (heatBUC k k (elapsed ν c t) (f s))
    rw [← heatBUC_add _ _ hz ((h.restrict ht.1 hc.2).pos_elapsed hc.1),
      show z + _ = (r : 𝕜) from sub_add_cancel ..]
  rw [he]
  simpa only [map_zero] using
    T.hasFDerivAt.comp_hasDerivWithinAt t (hd t c ht.1 hc.1 hc.2)

end

/-! ## Duhamel and BUC formulation -/

open Volterra
variable {d i k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]

/-- Pointwise mild heat equation, written for all pairs of times. -/
def Duhamel (ν : ℝ → 𝕜) (S u : ℝ → V d → E) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ∀ x,
    u t x = heat (elapsed ν t s) (u s) x +
      ∫ r in s..t, heat (elapsed ν t r) (S r) x

section
variable {I J : Set ℝ} {S S' u u' : ℝ → V d → E}

theorem Duhamel.mono (h : Duhamel ν S u I) (hs : J ⊆ I) :
    Duhamel ν S u J :=
  fun _ h1 _ h2 => h _ (hs h1) _ (hs h2)

theorem Duhamel.congr (h : Duhamel ν S u (Icc a b))
    (hS : EqOn S' S (Icc a b)) (hu : EqOn u' u (Icc a b)) :
    Duhamel ν S' u' (Icc a b) := by
  intro s hs t ht hst x
  rw [hu ht, hu hs, h s hs t ht hst]
  congr 1
  refine integral_congr_Ioo hst (fun r hr => ?_)
  rw [hS ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩]

end

def response (ν : ℝ → 𝕜) (k : ℕ) (S : ℝ → BUC i (V d) E) (a t : ℝ) : BUC k (V d) E :=
  ∫ s in a..t, prop ν i k t s (S s)

@[simp] theorem response_self (S : ℝ → BUC i (V d) E) : response ν k S a a = 0 := by
  simp [response]

theorem _root_.OAI.Analysis.IncompressibleFlow.Vorticity.HistOn.volterra
    {X : Type} [NormedAddCommGroup X] {u : ℝ → X}
    (h : HistOn u (Icc a b)) : ∃ B, Bound a b B u :=
  h.bdd.imp fun _ hb _ ht => hb _ ht

/-! ## Kernel -/

theorem rpow_neg_half {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1/2) : ℝ) = (√x)⁻¹ := by rw [Real.rpow_neg hx, Real.sqrt_eq_rpow]

variable [CompleteSpace E]

theorem PropBounds.kernelOn {C K T : ℝ} (hc : PropBounds 𝕜 d E i C)
    (h : Diffusive ν (Icc a b)) (hab : a ≤ b) (hg : Gain i k)
    (hl : Lower ν (Icc a b) K) (hT : 1 ≤ T) (hd : b-a ≤ T) :
    KernelOn a b (C * √K * √T) (-(1/2)) (kernel (d := d) (E := E) ν i k) where
  nonneg := mul_nonneg (mul_nonneg (zero_le_one.trans hc.one_le) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)
  order := by norm_num
  bound t s hs hst ht := by
    rw [rpow_neg_half (sub_nonneg.mpr hst.le), ← div_eq_mul_inv]
    exact hc.gain (h.restrict hs ht) hst hg (hl.mono (Icc_subset_Icc hs ht)) hT
      ((sub_le_sub ht hs).trans hd)
  cont f p hp := by
    have hsub : {p : ℝ × ℝ | a ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ b} ⊆ Icc a b ×ˢ Icc a b :=
      fun _ hq => ⟨⟨hq.1.trans hq.2.1.le, hq.2.2⟩, hq.1, hq.2.1.le.trans hq.2.2⟩
    let hz := (h.restrict hp.1 hp.2.2).pos_elapsed hp.2.1
    have hd := differentiableAt_heatBUC (d := d) (E := E) i k hz
    have hc := (hd.continuousAt.comp_continuousWithinAt
      (f := fun p : ℝ × ℝ => elapsed ν p.1 p.2)
      ((h.continuousOn_elapsed hab).mono hsub p hp)).clm_apply
        (continuousWithinAt_const (b := f))
    exact hc

variable (d E) in
theorem Diffusive.kernelOn (h : Diffusive ν (Icc a b)) (hab : a ≤ b) (hg : Gain i k) :
    ∃ M, KernelOn a b M (-(1/2)) (kernel (d := d) (E := E) ν i k) := by
  obtain ⟨_, hc⟩ := exists_propBounds 𝕜 d E i
  obtain ⟨_, hl⟩ := h.exists_lower
  exact ⟨_, hc.kernelOn h hab hg hl (le_max_left ..) (le_max_right ..)⟩

section
variable {S : ℝ → BUC i (V d) E}

theorem Diffusive.integrable_prop (h : Diffusive ν (Icc a b)) (hab : a ≤ b) (hg : Gain i k)
    (hS : HistOn S (Icc a b)) :
    IntervalIntegrable (fun t => prop ν i k b t (S t)) volume a b := by
  obtain ⟨_, hk⟩ := h.kernelOn d E hab hg
  obtain ⟨_, hb⟩ := HistOn.volterra hS
  exact hk.integrable hS.meas hb (right_mem_Icc.mpr hab)

theorem Diffusive.response_split (h : Diffusive ν (Icc a b)) (hs : s ∈ Icc a b) (hg : Gain i k)
    (hS : HistOn S (Icc a b)) :
    response ν k S a b = prop ν k k b s (response ν k S a s) + response ν k S s b := by
  obtain ⟨_, hk⟩ := h.kernelOn d E (hs.1.trans hs.2) hg
  obtain ⟨_, hb⟩ := HistOn.volterra hS
  refine (hk.split hS.meas hb hs.1 hs.2 le_rfl).trans (congrArg (· + _) ?_)
  have hi := (h.restrict le_rfl hs.2).integrable_prop hs.1 hg
    (hS.mono (Icc_subset_Icc_right hs.2))
  refine Eq.trans ?_ ((prop ν k k b s).intervalIntegral_comp_comm hi)
  exact integral_congr_Ioo hs.1 (fun _ hr =>
    ((h.restrict hr.1.le le_rfl).prop_comp_lt hr.2 hs.2 k _).symm)

theorem Diffusive.response_apply (h : Diffusive ν (Icc a b)) (hab : a ≤ b) (hg : Gain i k)
    (hS : HistOn S (Icc a b)) (x : V d) :
    response ν k S a b x = ∫ t in a..b, heat (elapsed ν b t) ⇑(S t) x := by
  refine ((BUC.evalCLM ℝ x).intervalIntegral_comp_comm
    (h.integrable_prop hab hg hS)).symm.trans ?_
  exact integral_congr_Ioo hab (fun _ ht => congrFun
    ((h.restrict ht.1.le le_rfl).coe_prop_lt ht.2 k _) x)

variable {u : ℝ → BUC k (V d) E}

theorem Duhamel.buc (he : Duhamel ν (fun t => ⇑(S t)) (fun t => ⇑(u t)) (Icc a b))
    (h : Diffusive ν (Icc a b)) (hab : a ≤ b) (hg : Gain i k) (hS : HistOn S (Icc a b)) :
    u b = prop ν k k b a (u a) + response ν k S a b := by
  apply BUC.ext
  intro x
  change _ = prop ν k k b a (u a) x + _
  rw [h.response_apply hab hg hS, h.coe_prop hab le_rfl]
  exact he a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab x

theorem duhamel_buc_iff (h : Diffusive ν (Icc a b)) (hg : Gain i k)
    (hS : HistOn S (Icc a b)) :
    Duhamel ν (fun t => ⇑(S t)) (fun t => ⇑(u t)) (Icc a b) ↔
    ∀ t ∈ Icc a b, u t = prop ν k k t a (u a) + response ν k S a t := by
  constructor
  · intro he t ht
    have hsub := Icc_subset_Icc (le_refl a) ht.2
    exact (he.mono hsub).buc (h.mono hsub) ht.1 hg (hS.mono hsub)
  intro he s hs t ht hst x
  have hv := h.restrict le_rfl ht.2
  have hst' : s ∈ Icc a t := ⟨hs.1, hst⟩
  have heq : u t = prop ν k k t s (u s) + response ν k S s t := by
    rw [he t ht, he s hs, map_add, hv.prop_comp hst',
      hv.response_split hst' hg (hS.mono (Icc_subset_Icc_right ht.2)), add_assoc]
  dsimp
  rw [heq]
  change prop ν k k t s (u s) x + _ = _
  have hsub := Icc_subset_Icc hs.1 ht.2
  rw [(h.mono hsub).coe_prop hst le_rfl, (h.mono hsub).response_apply hst hg (hS.mono hsub)]

end

/-! ## Integral and mild formulations

Viscosity and source can be merely measurable, so differentiating at
a given time isn't an option. We compare the two formulations directly.

Fix a target time b, let P(t) propagate from t to b, let S(t) denote
the source and V(t) = ν(t) Δu(t) + S(t). Consider

* `X = u − primitive(V)`, constant for integral-form solutions;
* `Y = Pu − primitive(PS)`, constant for mild solutions.

The key calculation is that for t < b, `Y − P(t)X` has right derivative
zero at t. This suffices in both directions: X constant implies Y constant;
and conversely vary b to show X constant via `Diffusive.detect`.
-/

section Defect

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def defect (a : ℝ) (u V : ℝ → X) (t : ℝ) : X :=
  u t - ∫ r in a..t, V r

variable {u V : ℝ → X}

private lemma defect_cont (hab : a ≤ b) (hu : ContinuousOn u (Icc a b))
    (hV : IntervalIntegrable V volume a b) :
    ContinuousOn (defect a u V) (Icc a b) :=
  hu.sub (by
    rw [← uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval
      (by rwa [← intervalIntegrable_iff']))

omit [NormedSpace ℝ X] in
private lemma sub_iv (hV : IntervalIntegrable V volume a b)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : IntervalIntegrable V volume s t :=
  hV.mono_set (by
    rw [uIcc_of_le (hs.1.trans hs.2)]
    exact uIcc_subset_Icc hs ht)

private lemma defect_sub (u : ℝ → X) (hV : IntervalIntegrable V volume a b)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    defect a u V t - defect a u V s = u t - u s - ∫ r in s..t, V r := by
  have ha := left_mem_Icc.mpr (hs.1.trans hs.2)
  rw [← intervalIntegral.integral_interval_sub_left (sub_iv hV ha ht) (sub_iv hV ha hs)]
  unfold defect
  abel

private lemma corner (ht : t ∈ Ico a b) {F : ℝ → ℝ → X}
    (hc : Tendsto (fun p : ℝ × ℝ => F p.1 p.2)
      (𝓝[Icc a b ×ˢ Icc a b] (t, t)) (𝓝 0))
    (he : ∀ s ∈ Icc a b, u s - u t = ∫ r in t..s, F s r) :
    HasDerivWithinAt u 0 (Ioi t) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hc ε hε
  filter_upwards [Ioc_mem_nhdsGT ht.2, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds t hδ)] with s hs hsδ
  have hs' : s ∈ Icc a b := ⟨ht.1.trans hs.1.le, hs.2⟩
  rw [smul_zero, sub_zero, he _ hs', Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
  rw [uIoc_of_le hs.1.le] at hr
  rw [← dist_zero_right]
  refine (hd (x := (s, r)) ⟨hs', ht.1.trans hr.1.le, hr.2.trans hs.2⟩ ?_).le
  have hle : dist r t ≤ dist s t := by
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1),
      abs_of_pos (sub_pos.mpr hs.1)]
    exact sub_le_sub_right hr.2 _
  rw [Prod.dist_eq]
  exact max_lt hsδ (hle.trans_lt hsδ)

/-- Variational calculation at an arbitrary instant before the endpoint. -/
private lemma balance [NormedSpace 𝕜 X] [CompleteSpace X] (ht : t ∈ Ico a b)
    {P : ℝ → X →L[𝕜] X} {g S A : ℝ → X}
    (hn : HistOn ν (Icc a b)) (hS : HistOn S (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hV : HistOn (fun r => ν r • g r + S r) (Icc a b))
    (hi : IntervalIntegrable (fun r => P r (S r)) volume a b)
    (hc : ContinuousWithinAt P (Icc a b) t)
    (ha : ContinuousWithinAt A (Icc a b) t) (he : A t = P t (g t))
    (hd : ∀ s ∈ Icc a b, P s (u s) - P t (u s) = -(elapsed ν s t • A s)) :
    HasDerivWithinAt (fun s =>
      defect a (fun r => P r (u r)) (fun r => P r (S r)) s -
        P t (defect a u (fun r => ν r • g r + S r) s)) 0 (Ioi t) t := by
  let V r := ν r • g r + S r
  change HistOn V _ at hV
  have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  have hab := ht.1.trans ht.2.le
  -- Exact cancellation leaves the integral of
  -- (P(t)−P(r)) S(r) + ν(r) (P(t)g(r) − A(s)).
  refine corner (F := fun s r => P t (V r) - P r (S r) - ν r • A s) ht ?_ ?_
  · obtain ⟨N, hn'⟩ := hn.bdd
    obtain ⟨M, hM⟩ := hS.bdd
    let B (p : ℝ × ℝ) := ‖P t - P p.2‖ * M + N * ‖P t (g p.2) - A p.1‖
    have cb : ContinuousWithinAt B (Icc a b ×ˢ Icc a b) (t, t) := by
      rw [ContinuousWithinAt, nhdsWithin_prod_eq]
      have d := ((P t).continuous.tendsto _).comp (hg t ht').tendsto
      exact ((tendsto_const_nhds.sub (hc.tendsto.comp tendsto_snd)).norm.mul_const _).add
        (((d.comp tendsto_snd).sub (ha.tendsto.comp tendsto_fst)).norm.const_mul _)
    have eq : B (t, t) = 0 := by simp [B, he]
    refine squeeze_zero_norm' ?_ (eq ▸ cb.tendsto)
    filter_upwards [self_mem_nhdsWithin] with ⟨s, r⟩ hp
    have eq : P t (V r) - P r (S r) - ν r • A s =
        (P t - P r) (S r) + ν r • (P t (g r) - A s) := by
      rw [smul_sub, sub_apply]
      dsimp [V]
      rw [map_add, map_smul]; abel
    rw [eq]
    refine (norm_add_le ..).trans (add_le_add ((P t - P r).le_opNorm_of_le (hM _ hp.2)) ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hn' _ hp.2) (norm_nonneg _)
  · intro s hs
    have iv := hV.intervalIntegrable hab
    have ip := sub_iv ((hV.map (P t)).intervalIntegrable hab) ht' hs
    have iq := sub_iv hi ht' hs
    have im : HistOn (fun r => ν r • A s) (Icc a b) :=
      hn.map (ContinuousLinearMap.smulRight (.id 𝕜 _) (A s))
    rw [intervalIntegral.integral_sub (ip.sub iq) (sub_iv (im.intervalIntegrable hab) ht' hs),
      intervalIntegral.integral_sub ip iq, intervalIntegral.integral_smul_const]
    rw [sub_sub_sub_comm, defect_sub _ hi ht' hs, ← map_sub,
      defect_sub _ iv ht' hs, map_sub, map_sub,
      (P t).intervalIntegral_comp_comm (sub_iv iv ht' hs), ← elapsed,
      sub_eq_iff_eq_add.mp (hd s hs)]
    abel

private lemma transfer {x y : ℝ → X}
    (h : HasDerivWithinAt (x - y) 0 (Ioi t) t) :
    HasDerivWithinAt x 0 (Ioi t) t ↔ HasDerivWithinAt y 0 (Ioi t) t :=
  ⟨fun h' => by simpa using h'.sub h, fun h' => by simpa using h.add h'⟩

private lemma right_zero (ht : t < b) {x : X} (h : ∀ s ∈ Icc t b, u s = x) :
    HasDerivWithinAt u 0 (Ioi t) t :=
  ((hasDerivWithinAt_const _ _ x).congr_of_mem h (left_mem_Icc.mpr ht.le)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGT ht)

private lemma defect_self (a : ℝ) (u V : ℝ → X) : defect a u V a = u a := by simp [defect]

end Defect

section

variable {u g S : ℝ → BUC k (V d) E}

private lemma Diffusive.defect_iff (h : Diffusive ν (Icc a b))
    (hu : ContinuousOn u (Icc a b))
    (hsmooth : ∀ t ∈ Icc a b, BoundedContDiff 2 ⇑(u t))
    (hg : ContinuousOn g (Icc a b)) (he : ∀ t ∈ Icc a b, ⇑(g t) = coordLaplacian ⇑(u t))
    (hS : HistOn S (Icc a b)) (hV : HistOn (fun r => ν r • g r + S r) (Icc a b)) :
    (∀ t ∈ Icc a b, defect a u (fun r => ν r • g r + S r) t = u a) ↔
    Duhamel ν (fun t => ⇑(S t)) (fun t => ⇑(u t)) (Icc a b) := by
  let P := prop (d := d) (E := E) ν k k
  let x := defect a u (fun r => ν r • g r + S r)
  let Y c := defect a (fun r => P c r (u r)) (fun r => P c r (S r))
  have hi {c} (hc : c ∈ Icc a b) :=
    (h.restrict le_rfl hc.2).integrable_prop hc.1 (.inl rfl)
      (hS.mono (Icc_subset_Icc_right hc.2))
  -- Same statement for each choice of target c.
  have tr {c t} (hc : c ∈ Icc a b) (ht : t ∈ Ico a c) :
      HasDerivWithinAt (Y c) 0 (Ioi t) t ↔
      HasDerivWithinAt (fun r => P c t (x r)) 0 (Ioi t) t := by
    have sub := Icc_subset_Icc (le_refl a) hc.2
    have hv := h.mono sub
    have ht' := sub (Ico_subset_Icc_self ht)
    obtain ⟨A, hA, ea, hd⟩ := hv.backward_slope ht (hu.mono sub) (hsmooth _ ht') (he _ ht')
    exact transfer (balance ht hv.toHistOn (hS.mono sub) (hg.mono sub)
      (hV.mono sub) (hi hc) (hv.backward_op d E ht) hA ea hd)
  constructor
  · intro hx
    refine (duhamel_buc_iff h (.inl rfl) hS).mpr (fun c hc => ?_)
    have sub := Icc_subset_Icc (le_refl a) hc.2
    have cy : ContinuousOn (Y c) (Icc a c) :=
      defect_cont hc.1 ((h.mono sub).backward_apply hc.1 (hu.mono sub)) (hi hc)
    -- X constant ⇒ Y constant ⇒ endpoint formula.
    have e := constant_of_right cy
      (fun t ht => (tr hc ht).mpr (right_zero ht.2 (fun s hs =>
        congrArg (P c t) (hx s (sub ⟨ht.1.trans hs.1, hs.2⟩)))))
      c (right_mem_Icc.mpr hc.1)
    dsimp only [Y, P] at e
    rw [defect_self, defect, prop_self] at e
    exact sub_eq_iff_eq_add.mp e
  · intro hm r hr
    have hab := hr.1.trans hr.2
    have cx : ContinuousOn x (Icc a b) := defect_cont hab hu (hV.intervalIntegrable hab)
    -- With each target c, Y is constant by the Duhamel formula up to c.
    refine (h.detect cx ?_ r hr).trans (defect_self ..)
    intro t c hat ht hcb
    have hc : c ∈ Icc a b := ⟨hat.trans ht.le, hcb⟩
    refine (tr hc ⟨hat, ht⟩).mp (right_zero ht (x := Y c c) (fun s hs => ?_))
    have sub := Icc_subset_Icc (hat.trans hs.1) hcb
    symm
    dsimp only [Y, P]
    rw [← sub_eq_zero, defect_sub _ (hi hc) ⟨hat.trans hs.1, hs.2⟩ ⟨hc.1, le_rfl⟩, prop_self,
      (hm.mono sub).buc (h.mono sub) hs.2 (.inl rfl) (hS.mono sub)]
    unfold response
    abel

end

section PrimPath

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Evolution in integral form on [a,b], with bounded measurable RHS. -/
structure PrimPath (a b : ℝ) (f g : ℝ → X) : Prop where
  hist : HistOn g (Icc a b)
  integral : ∀ t ∈ Icc a b, f t - f a = ∫ s in a..t, g s

variable {f g u v : ℝ → X}

lemma PrimPath.iv (h : PrimPath a b f g) (ht : t ∈ Icc a b) :
    IntervalIntegrable g volume a t :=
  (h.hist.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable ht.1

lemma PrimPath.congr (h : PrimPath a b f g) (hf : EqOn u f (Icc a b))
    (hg : EqOn v g (Icc a b)) : PrimPath a b u v where
  hist := h.hist.congr measurableSet_Icc hg
  integral t ht := by
    rw [hf ht, hf (left_mem_Icc.mpr (ht.1.trans ht.2)), h.integral _ ht]
    exact integral_congr_Ioo ht.1 fun _ hs => (hg ⟨hs.1.le, hs.2.le.trans ht.2⟩).symm

lemma PrimPath.add (h : PrimPath a b f g) (h' : PrimPath a b u v) :
    PrimPath a b (fun t => f t + u t) (fun t => g t + v t) where
  hist := h.hist.add h'.hist
  integral t ht := by
    rw [intervalIntegral.integral_add (h.iv ht) (h'.iv ht),
      ← h.integral _ ht, ← h'.integral _ ht]
    abel

lemma PrimPath.sub (h : PrimPath a b f g) (h' : PrimPath a b u v) :
    PrimPath a b (fun t => f t - u t) (fun t => g t - v t) where
  hist := h.hist.sub h'.hist
  integral t ht := by
    rw [intervalIntegral.integral_sub (h.iv ht) (h'.iv ht),
      ← h.integral _ ht, ← h'.integral _ ht]
    abel

lemma primPath_iff [CompleteSpace X] (hg : BRCOn g (Icc a b)) :
    PrimPath a b f g ↔ HasDerivR f g (Icc a b) := by
  constructor
  · intro h
    rcases le_or_gt a b with hab|hab
    · have d := hg.cont.hasDerivR_integral (hg.intervalIntegrable hab)
      exact (d.add (.const (f a) _)).congr
        (fun _ ht => sub_eq_iff_eq_add.mp (h.integral _ ht))
        (fun _ _ => (add_zero _).symm)
    · rw [Icc_eq_empty hab.not_ge]; exact ⟨continuousOn_empty _, fun _ ht => ht.elim⟩
  · intro h
    refine ⟨hg.histOn measurableSet_Icc, fun t ht => ?_⟩
    have sub := Icc_subset_Icc (le_refl a) ht.2
    exact ((h.mono sub).integral_eq_sub ht.1 ((hg.mono sub).intervalIntegrable ht.1)).symm

end PrimPath

section

omit [NormedSpace 𝕜 E] in
private lemma primPath_buc {u f : ℝ → BUC k (V d) E} (hf : HistOn f (Icc a b)) :
    (∀ x, PrimPath a b (u · x) (f · x)) ↔
    (∀ t ∈ Icc a b, defect a u f t = u a) := by
  have e t (ht : t ∈ Icc a b) x :
      u t x - u a x = (∫ s in a..t, f s x) ↔ defect a u f t x = u a x := by
    have iv := (hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable ht.1
    have hi : (∫ s in a..t, f s x) = (∫ s in a..t, f s) x :=
      (BUC.evalCLM ℝ x).intervalIntegral_comp_comm iv
    rw [hi, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add']
    rfl
  refine ⟨fun h t ht => BUC.ext fun x => (e t ht x).mp ((h x).integral _ ht),
    fun h x => ⟨hf.map (BUC.evalCLM ℝ x), fun t ht => (e _ ht _).mpr ?_⟩⟩
  rw [h _ ht]

lemma Diffusive.primPath_iff (h : Diffusive ν (Icc a b))
    {u S : ℝ → V d → E} {L : ℝ}
    (hL : 0 < L) (hu : CxPer 2 L u (Icc a b))
    {F : ℝ → BUC 0 (V d) E} (hF : HistOn F (Icc a b)) (hf : ∀ t ∈ Icc a b, ⇑(F t) = S t) :
    (∀ x, PrimPath a b (u · x) (fun t => ν t • coordLaplacian (u t) x + S t x)) ↔
    Duhamel ν S u (Icc a b) := by
  obtain ⟨U, hc, he⟩ := CxPer.exists_buc (k := 2) hu hL
  let g t := (BUCLin.coordLaplacian 𝕜).lift 0 (U t)
  let V t := ν t • g t + F t
  let U₀ t := BUC.orderCLM ℝ (show 0 ≤ 2 by decide) (U t)
  have hg : ContinuousOn g (Icc a b) :=
    ((BUCLin.coordLaplacian 𝕜).lift 0).continuous.comp_continuousOn hc
  have hv : HistOn V (Icc a b) :=
    (h.toHistOn.bilin (.of_continuousOn hg isCompact_Icc) (.lsmul 𝕜 𝕜)).add hF
  have eu x : EqOn (U₀ · x) (u · x) (Icc a b) :=
    fun t ht => congrFun (he t ht) x
  have ev x : EqOn (V · x) (fun t => ν t • coordLaplacian (u t) x + S t x) (Icc a b) :=
    fun t ht => by dsimp only; rw [← he t ht, ← hf t ht]; rfl
  have hc₀ : ContinuousOn U₀ (Icc a b) :=
    (BUC.orderCLM ℝ (show 0 ≤ 2 by decide)).continuous.comp_continuousOn hc
  refine Iff.trans ?_ <| ((primPath_buc (u := U₀) hv).trans (h.defect_iff hc₀
    (fun t _ => (U t).bc) hg (fun _ _ => rfl) hF hv)).trans ?_
  · exact forall_congr' (fun x => ⟨fun p => p.congr (eu x) (ev x),
      fun p => p.congr (eu x).symm (ev x).symm⟩)
  · exact ⟨fun p => p.congr (fun t ht => (hf t ht).symm) (fun t ht => (he t ht).symm),
      fun p => p.congr hf he⟩

end

omit [NormedSpace 𝕜 E] in
lemma primPath_iff_hasDtR {u S : ℝ → V d → E} {L : ℝ}
    (hL : 0 < L) (hS : CxRPer 0 L S (Icc a b)) :
    (∀ x, PrimPath a b (u · x) (S · x)) ↔ HasDtR u S (Icc a b) := by
  obtain ⟨F, hF, hf⟩ := CxRPer.exists_buc (k := 0) hS hL
  exact forall_congr' fun x => primPath_iff
    ((hF.map (BUC.evalCLM ℝ x)).congr (fun t ht => congrFun (hf t ht).symm x))

theorem Visc.classical_iff (h : Visc ν (Icc a b)) {u S : ℝ → V d → E} {L : ℝ}
    (hL : 0 < L) (hS : CxRPer 0 L S (Icc a b)) (hu : CxPer 2 L u (Icc a b)) :
    HasDtR u (fun t x => ν t • coordLaplacian (u t) x + S t x) (Icc a b) ↔
    Duhamel ν S u (Icc a b) := by
  obtain ⟨F, hF, hf⟩ := CxRPer.exists_buc (k := 0) hS hL
  have hg : CxRPer 0 L (fun t => coordLaplacian (u t)) (Icc a b) :=
    (hu.cxRPer hL isCompact_Icc).lin hL (BUCLin.coordLaplacian 𝕜) (by simp)
  rw [← h.diffusive.primPath_iff hL hu (hF.histOn measurableSet_Icc) hf]
  exact (primPath_iff_hasDtR hL ((hg.smul_time h.brcOn hL).add hS hL)).symm

/-! ## Transport-diffusion -/

def forcing (B : (V d → V d 𝕜) → (V d → E) → V d → E) (v : ℝ → V d → V d 𝕜)
    (F u : ℝ → V d → E) (t : ℝ) : V d → E :=
  -B (v t) (u t) + F t

variable {B : (V d → V d 𝕜) → (V d → E) → V d → E} {v : ℝ → V d → V d 𝕜}
  {F u : ℝ → V d → E} {L : ℝ}

section

omit [CompleteSpace E]

theorem trEq_iff {I : Set ℝ} :
    TransportEquation B ν v F u I ↔
      HasDtR u (fun t x => ν t • coordLaplacian (u t) x + forcing B v F u t x) I := by
  simp only [TransportEquation, forcing, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg, add_assoc]

theorem forcing_cxRPer {I : Set ℝ} (hB : IsTransport B) (hL : 0 < L)
    (hv : CxRPer (k+1 : ℕ) L v I) (hF : CxRPer k L F I)
    (hu : CxRPer (k+1 : ℕ) L u I) :
    CxRPer k L (forcing B v F u) I :=
  ((hv.bil hu hL hB.bucBil (by simp) (by simp)).neg hL).add hF hL

end

theorem forcing_measPer [SecondCountableTopology E]
    {I : Set ℝ} (hB : IsTransport B) (hL : 0 < L) (hI : MeasurableSet I)
    (hv : MeasPer (k+1) L v I) (hF : MeasPer k L F I)
    (hu : MeasPer (k+1) L u I) :
    MeasPer k L (forcing B v F u) I :=
  ((hv.bil hu hL hI hB.bucBil le_rfl le_rfl).neg hL).add hF hL

lemma Diffusive.vorts_iff {v F w : ℝ → R3 → V 3 𝕜}
    (h : Diffusive ν (Icc a b)) (hL : 0 < L)
    (hv : MeasPer 1 L v (Icc a b)) (hF : MeasPer 0 L F (Icc a b))
    (hw : CxPer 2 L w (Icc a b)) :
    (∀ x, PrimPath a b (w · x)
      (fun t => ν t • coordLaplacian (w t) x - lieTwo (v t) (w t) x + F t x)) ↔
    MildVorticityEquation ν v F w (Icc a b) := by
  obtain ⟨_, hS, he⟩ := (forcing_measPer (k := 0) .lieTwo hL measurableSet_Icc hv hF
    (CxPer.measPer (hw.of_le (by decide)) hL isCompact_Icc)).exists_buc hL measurableSet_Icc
  have h' := h.primPath_iff hL hw hS he
  simp only [forcing, Pi.add_apply, Pi.neg_apply] at h'
  simp only [sub_eq_add_neg, add_assoc]
  exact h'

theorem Visc.trEq_iff_duhamel (h : Visc ν (Icc a b)) (hB : IsTransport B) (hL : 0 < L)
    (hv : CxRPer 1 L v (Icc a b)) (hF : CxRPer 0 L F (Icc a b))
    (hu : CxPer 2 L u (Icc a b)) :
    TransportEquation B ν v F u (Icc a b) ↔ Duhamel ν (forcing B v F u) u (Icc a b) :=
  trEq_iff.trans (h.classical_iff hL (forcing_cxRPer (k := 0) hB hL hv hF
    ((hu.cxRPer hL isCompact_Icc).of_le (by decide))) hu)

theorem Visc.vorts_iff {v F w : ℝ → R3 → V 3 𝕜}
    (h : Visc ν (Icc a b)) (hL : 0 < L)
    (hv : CxRPer 1 L v (Icc a b)) (hF : CxRPer 0 L F (Icc a b))
    (hw : CxPer 2 L w (Icc a b)) :
    VorticityEquation ν v F w (Icc a b) ↔ MildVorticityEquation ν v F w (Icc a b) :=
  h.trEq_iff_duhamel .lieTwo hL hv hF hw

end Vorticity.Chamber

end

end OAI.Analysis.IncompressibleFlow
