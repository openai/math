module

public import OAI.Analysis.ODE.CompleteFlow.Basic

/-!
# Regularity of flows

The spatial derivative is the fundamental solution along a trajectory; we
show this using a uniform first order estimate and Duhamel. Lifting to a system
including the linearized equation then lets us bootstrap to any order.
We also consider smoothness in time (including starting time).

## Linear equations
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates

namespace OAI.Analysis.ODE

@[expose] public section
namespace CompleteFlow

open Set Function _root_.MeasureTheory
open scoped Topology ContDiff FastNormed

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {A : ℝ → E →L[ℝ] E} {I : Set ℝ} {s t u : ℝ}

/-- Fundamental solution of a linear ODE. -/
noncomputable def fund (A : ℝ → Op) (s t : ℝ) : Op :=
  flow (fun t B => (A t).comp B) s t (.id ℝ E)

@[simp] lemma fund_self (A : ℝ → Op) (s) : fund A s s = .id ℝ E := by simp [fund]

variable [CompleteSpace E]

lemma vc_linear (hI : I.OrdConnected) (hA : ContinuousOn A I) :
    CompleteVelocity ∞ (fun t x => A t x) I := by
  have hc : SpatialContDiffOn ∞ (fun t x => A t x) (I ×ˢ univ) :=
    (cxOn_param (c := A) (hA.comp continuousOn_fst fun _ h => h.1)).clm_apply cxOn_id
  refine ⟨by simp, le_rfl, hI, hc, ?_⟩
  intro s t hs ht
  have sub := hI.uIcc_subset hs ht
  obtain ⟨K, hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hA.mono sub)
  apply flows_of_growth (C := K) ((hc.of_le (by simp)).mono (prod_mono sub Subset.rfl))
  · exact fun r hr y => ((A r).le_of_opNorm_le (hK r hr) _).trans
      (mul_le_mul_of_nonneg_left (by simp) ((norm_nonneg _).trans (hK r hr)))
  · exact fun _ => ⟨K, fun r hr y _ => by rw [(A r).fderiv]; exact hK r hr⟩

private lemma vc_op (hI : I.OrdConnected) (hA : ContinuousOn A I) :
    CompleteVelocity ∞ (fun t (B : Op) => (A t).comp B) I :=
  vc_linear hI ((ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn hA)

section
variable (hI : I.OrdConnected) (hA : ContinuousOn A I)
include hI hA

theorem fund_deriv (hs : s ∈ I) (ht : t ∈ I) :
    HasDerivWithinAt (fund A s) ((A t).comp (fund A s t)) I t :=
  (vc_op hI hA).flow_deriv hs ht _

theorem fund_start_cont (ht : t ∈ I) : ContinuousOn (fun r => fund A r t) I :=
  (vc_op hI hA).continuousOn_flow continuousOn_id continuousOn_const continuousOn_const
    (fun _ h => h) (fun _ _ => ht)

theorem fund_apply_deriv (hs : s ∈ I) (ht : t ∈ I) (x : E) :
    HasDerivWithinAt (fun r => fund A s r x) (A t (fund A s t x)) I t := by
  simpa using (fund_deriv hI hA hs ht).clm_apply (hasDerivWithinAt_const _ _ x)

lemma flow_linear (hs : s ∈ I) (ht : t ∈ I) (x : E) :
    flow (fun r y => A r y) s t x = fund A s t x :=
  (vc_linear hI hA).flow_eq' hs ht
    (fun _ hr => fund_apply_deriv hI hA hs hr x) (by simp)

theorem fund_comp_apply (hs : s ∈ I) (ht : t ∈ I) (hu : u ∈ I) (x : E) :
    fund A t u (fund A s t x) = fund A s u x := by
  simpa only [flow_linear hI hA hs ht, flow_linear hI hA ht hu, flow_linear hI hA hs hu]
    using (vc_linear hI hA).flow_comp hs ht hu x

theorem fund_start_deriv (hs : s ∈ I) (ht : t ∈ I) :
    HasDerivWithinAt (fun r => fund A r t) (-((fund A s t).comp (A s))) I s := by
  have hc := fund_start_cont hI hA ht
  have h := fund_deriv hI hA hs hs
  rw [fund_self, ContinuousLinearMap.comp_id, hasDerivWithinAt_iff_tendsto_slope] at h
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply ((((hc s hs).mono sdiff_subset).tendsto.mul h).neg).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [slope_def_module, slope_def_module]
  refine ContinuousLinearMap.ext fun x => ?_
  simp [fund_comp_apply hI hA hs hr.1 ht, smul_sub]

variable {f y : ℝ → E}

/-- Variation of constants. -/
theorem duhamel (hs : s ∈ I) (ht : t ∈ I)
    (hf : ContinuousOn f I)
    (hy : ∀ r ∈ I, HasDerivWithinAt y (A r (y r) + f r) I r) :
    y t = fund A s t (y s) + ∫ r in s..t, fund A r t (f r) := by
  have hd (r) (hr : r ∈ I) : HasDerivWithinAt (fun z => fund A z t (y z))
      (fund A r t (f r)) I r := by
    simpa using (fund_start_deriv hI hA hr ht).clm_apply (hy r hr)
  have sub := hI.uIcc_subset hs ht
  have hc := (fund_start_cont hI hA ht).clm_apply hf
  rw [integral_deriv_uIcc hd (hc.mono sub).intervalIntegrable sub]
  simp

theorem duhamel_error (hs : s ∈ I) (ht : t ∈ I) (hf : ContinuousOn f I)
    (hy : ∀ r ∈ I, HasDerivWithinAt y (A r (y r) + f r) I r)
    {M d : ℝ}
    (hm : ∀ r ∈ uIcc s t, ‖fund A r t‖ ≤ M)
    (hd : ∀ r ∈ uIcc s t, ‖f r‖ ≤ d) :
    ‖y t - fund A s t (y s)‖ ≤ M * d * |t - s| := by
  rw [duhamel hI hA hs ht hf hy, add_sub_cancel_left]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  have h := hm r (uIoc_subset_uIcc hr)
  exact ((fund A r t).le_of_opNorm_le h _).trans
    (mul_le_mul_of_nonneg_left (hd _ (uIoc_subset_uIcc hr)) ((norm_nonneg _).trans h))

end

/-- Joint continuity for the fundamental solution of a continuous family of
linear equations. Estimate the perturbation about one fixed solution by Gronwall. -/
theorem continuousOn_fund {P : Type*} [TopologicalSpace P]
    {B : P → ℝ → Op} {S : Set P}
    (hI : I.OrdConnected) (hB : ContinuousOn (uncurry B) (S ×ˢ I))
    {s t : P → ℝ} (hs : ContinuousOn s S) (ht : ContinuousOn t S)
    (ms : MapsTo s S I) (mt : MapsTo t S I) :
    ContinuousOn (fun p => fund (B p) (s p) (t p)) S := by
  intro p hp
  obtain ⟨a, b, sub, -, -, ns, nt⟩ := exists_Icc_nhdsWithin₂ hI (ms hp) (mt hp)
  let X p := fund (B p) (s p)
  have hb {q} (hq : q ∈ S) : ContinuousOn (B q) I :=
    hB.comp (continuousOn_const.prodMk continuousOn_id) (fun _ h => ⟨hq, h⟩)
  let X' q u := (B q u).comp (X q u)
  have hd {q} (hq : q ∈ S) u (hu : u ∈ I) : HasDerivWithinAt (X q) (X' q u) I u :=
    fund_deriv hI (hb hq) (ms hq) hu
  have hc {q} (hq : q ∈ S) : ContinuousOn (X q) I :=
    fun u hu => (hd hq u hu).continuousWithinAt
  have hc' {q} (hq : q ∈ S) : ContinuousOn (X' q) I :=
    (hb hq).clm_comp (hc hq)
  have hv := ((hc hp).comp ht mt p hp).tendsto
  have hw := ((hc hp).comp hs ms p hp).tendsto
  -- Bound coefficients and make the error in the equation for X p uniformly small.
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hb hp).mono sub)
  obtain ⟨C, hC⟩ := exists_gt (max 0 D)
  obtain ⟨hC, hCD⟩ := max_lt_iff.mp hC
  let K := Real.exp (Metric.diam (Icc a b) * C)
  have hK : 0 < K := Real.exp_pos _
  apply hv.congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_between (div_pos hε hK)
  let R q u := X' p u - (B q u).comp (X p u)
  have hr : ContinuousOn (uncurry R) (S ×ˢ I) :=
    ((hc' hp).comp continuousOn_snd (fun _ h => h.2)).sub
      (hB.clm_comp ((hc hp).comp continuousOn_snd (fun _ h => h.2)))
  have he : ∀ᶠ q in 𝓝[S] p, ∀ u ∈ Icc a b, ‖B q u‖ ≤ C ∧ ‖R q u‖ ≤ C * δ := by
    apply eventually_uniformWithin isCompact_Icc
    intro u hu
    have hx : (p, u) ∈ S ×ˢ I := ⟨hp, sub hu⟩
    apply Filter.Eventually.filter_mono (nhdsWithin_mono _ (prod_mono Subset.rfl sub))
    exact ((hB.norm _ hx).tendsto.eventually (ge_mem_nhds ((hD u hu).trans_lt hCD))).and
      ((hr.norm _ hx).tendsto.eventually
        (ge_mem_nhds (by simpa [uncurry, R, X'] using mul_pos hC hδ)))
  filter_upwards [(hs p hp).tendsto_nhdsWithin ms ns, (ht p hp).tendsto_nhdsWithin mt nt,
    hw (Metric.ball_mem_nhds _ (sub_pos.mpr hδε)), self_mem_nhdsWithin, he]
    with q hsq htq hl hq hm
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_eq_norm]
  -- Gronwall for the difference, from s q; the initial difference is also small
  -- by continuity of X p.
  have hs' := uIcc_subset_Icc hsq htq
  have sub' := hs'.trans sub
  refine (gronwall_norm_shift
    (fun u hu => ((hd hp u (sub' hu)).fun_sub (hd hq u (sub' hu))).mono sub')
    (((hc' hp).sub (hc' hq)).mono sub').intervalIntegrable
    (Metric.dist_le_diam_of_mem isCompact_Icc.isBounded htq hsq)
    hC.le hδ.le ?_).trans_lt ((lt_div_iff₀ hK).mp ?_)
  · intro u hu
    obtain ⟨h₁, h₂⟩ := hm u (hs' hu)
    have : X' p u - X' q u = R q u + (B q u).comp (X p u - X q u) := by
      simp [R, X', sub_add_sub_cancel]
    rw [this, mul_add]
    exact (norm_add_le ..).trans (add_le_add h₂ (((B q u).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))))
  · exact lt_sub_iff_add_lt'.mp (by simpa [dist_eq_norm, X] using hl)

end

end CompleteFlow

/-! ## Spatial derivative -/

namespace CompleteFlow

open Set Filter Metric Function
open scoped Topology ContDiff FastNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : ℝ → E → E} {I : Set ℝ} {k : ℕ∞ω} {s t : ℝ}

/-- Linearized coefficients. -/
noncomputable def linField (v : ℝ → E → E) (y : ℝ → E) (t : ℝ) : E →L[ℝ] E :=
  fderiv ℝ (v t) (y t)

lemma CompleteVelocity.lin_cont (hv : CompleteVelocity k v I) {y} (hy : ContinuousOn y I) :
    ContinuousOn (linField v y) I :=
  velocity_cont (v := fun r => fderiv ℝ (v r)) (hv.cx.continuousOn_fderiv hv.one) hy

variable [CompleteSpace E]

namespace CompleteVelocity

private theorem flow_hasFDeriv_compact (hv : CompleteVelocity k v I) (hI : IsCompact I)
    (hs : s ∈ I) (ht : t ∈ I) {y} (hy' : IsIntegralCurveOn y v I) :
    HasFDerivAt (flow v s t) (fund (linField v y) s t) (y s) := by
  have hy := hy'.continuousOn
  let x := y s
  let A := linField v y
  have hA : ContinuousOn A I := hv.lin_cont hy
  obtain ⟨M, hM, R, hR, hl⟩ := hv.flow_lip hI hs x
  obtain ⟨C, hC⟩ := hI.exists_bound_of_continuousOn
    (fund_start_cont hv.ord hA ht)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, C * (δ * M) * |t - s| ≤ ε := by
    have hc : Continuous (fun δ => C * (δ * M) * |t - s|) := by fun_prop
    exact ((eventually_mem_nhdsWithin (s := Ioi 0)).and
      ((hc.continuousAt (x := 0)).continuousWithinAt.tendsto.eventually
        (ge_mem_nhds (by simpa using hε)))).exists
  obtain ⟨r, hr, hrem⟩ := SpatialContDiffOn.linearization (hv.cx.of_le hv.one) hI hy hA
    (C := δ) (fun _ _ => by simpa [A, linField])
  filter_upwards [ball_mem_nhds x hR, closedBall_mem_nhds x (div_pos hr hM)]
    with x' hR' hr'
  simp only [mem_ball, mem_closedBall, dist_eq_norm, le_div_iff₀ hM] at hR' hr'

  let z := fun r => flow v s r x'
  have hz : ContinuousOn z I := (hv.solves hs x').continuousOn
  let f := fun r => v r (z r) - v r (y r) - A r (z r - y r)
  have hf : ContinuousOn f I :=
    ((velocity_cont hv.cont hz).sub (velocity_cont hv.cont hy)).sub (hA.clm_apply (hz.sub hy))
  have hd (r) (hr : r ∈ I) :
      HasDerivWithinAt (fun r => z r - y r) (A r (z r - y r) + f r) I r := by
    simp only [f, add_sub_cancel]
    exact (hv.flow_deriv hs hr x').sub (hy' _ hr)
  have hb (u) (hu : u ∈ I) : ‖f u‖ ≤ δ * (‖x' - x‖ * M) := by
    have h : ‖z u - y u‖ ≤ ‖x' - x‖ * M := by
      simpa [x, hv.flow_eq hs hu hy'] using hl s hs u hu x' (by simpa)
    exact (hrem u hu (z u) (h.trans hr')).trans (mul_le_mul_of_nonneg_left h hδ.le)
  have sub := hv.ord.uIcc_subset hs ht
  have h := duhamel_error hv.ord hA hs ht hf hd (fun r hr => hC r (sub hr))
    (fun r hr => hb r (sub hr))
  rw [show z s - y s = x' - x by simp [z, x]] at h
  rw [hv.flow_eq hs ht hy']
  refine h.trans (?_ : C * _ * _ ≤ ε * ‖x' - x‖)
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hδε (norm_nonneg _))

theorem flow_hasFDeriv_along (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I)
    {y} (hy : IsIntegralCurveOn y v I) :
    HasFDerivAt (flow v s t) (fund (linField v y) s t) (y s) :=
  (hv.mono_uIcc hs ht).flow_hasFDeriv_compact isCompact_uIcc left_mem_uIcc right_mem_uIcc
    (hy.mono (hv.ord.uIcc_subset hs ht))

theorem flow_hasFDeriv (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I) (x : E) :
    HasFDerivAt (flow v s t) (fund (linField v (fun r => flow v s r x)) s t) x := by
  simpa using hv.flow_hasFDeriv_along hs ht (hv.solves hs x)

theorem flow_fderiv (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I) (x : E) :
    fderiv ℝ (flow v s t) x = fund (linField v (fun r => flow v s r x)) s t :=
  (hv.flow_hasFDeriv hs ht x).fderiv

lemma flow_diff (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I) :
    Differentiable ℝ (flow v s t) :=
  fun x => (hv.flow_hasFDeriv hs ht x).differentiableAt

theorem flow_fderiv_deriv (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I) (x : E) :
    HasDerivWithinAt (fun r => fderiv ℝ (flow v s r) x)
      ((fderiv ℝ (v t) (flow v s t x)).comp (fderiv ℝ (flow v s t) x)) I t := by
  rw [hv.flow_fderiv hs ht]
  exact (fund_deriv hv.ord (hv.lin_cont (hv.solves hs x).continuousOn) hs ht).congr_of_mem
    (fun _ hr => hv.flow_fderiv hs hr x) ht

lemma flow_fderiv_cont (hv : CompleteVelocity k v I) :
    ContinuousOn (fun p : (ℝ × ℝ) × E => fderiv ℝ (flow v p.1.1 p.1.2) p.2)
      ((I ×ˢ I) ×ˢ univ) := by
  let A := fun p : (ℝ × ℝ) × E => linField v (fun r => flow v p.1.1 r p.2)
  have hA : ContinuousOn (uncurry A) (((I ×ˢ I) ×ˢ univ) ×ˢ I) :=
    (hv.cx.continuousOn_fderiv hv.one).comp (continuousOn_snd.prodMk
      (hv.continuousOn_flow continuousOn_fst.fst.fst continuousOn_snd continuousOn_fst.snd
        (fun _ h => h.1.1.1) (fun _ h => h.2))) (fun _ h => ⟨h.2, mem_univ _⟩)
  exact (continuousOn_fund hv.ord hA continuousOn_fst.fst continuousOn_fst.snd
    (fun _ h => h.1.1) (fun _ h => h.1.2)).congr (fun _ h => hv.flow_fderiv h.1.1 h.1.2 _)

end CompleteVelocity

/-! ## Higher spatial derivatives -/

/-- Lift to the variational equation. -/
noncomputable def tangentField (v : ℝ → E → E) (t : ℝ) (p : E × (E →L[ℝ] E)) :=
  (v t p.1, (fderiv ℝ (v t) p.1).comp p.2)

namespace CompleteVelocity

lemma tangent_curve (hv : CompleteVelocity k v I) (hs : s ∈ I) (x : E) (L : E →L[ℝ] E) :
    IsIntegralCurveOn (fun t => (flow v s t x, (fderiv ℝ (flow v s t) x).comp L))
      (tangentField v) I :=
  fun _ ht => (hv.flow_deriv hs ht x).prodMk ((hv.flow_fderiv_deriv hs ht x).mul_const L)

lemma tangent (hv : CompleteVelocity k v I) {l : ℕ∞ω} (hl : 1 ≤ l) (hlk : l + 1 ≤ k) :
    CompleteVelocity l (tangentField v) I := by
  have hlk' : l ≤ k := le_self_add.trans hlk
  refine of_exists hl (hlk'.trans hv.order) hv.ord ?_
    (fun s hs p => ⟨_, hv.tangent_curve hs p.1 p.2, by simp⟩)
  have hx : SpatialContDiffOn l (fun _ (p : E × (E →L[ℝ] E)) => p.1) (I ×ˢ univ) :=
    cxOn_space (fun _ _ _ => by fun_prop)
  exact ((hv.cx.of_le hlk').comp hx (fun _ h => ⟨h.1, mem_univ _⟩)).prodMk
    (((hv.cx.fderiv hlk).comp hx (fun _ h => ⟨h.1, mem_univ _⟩)).mul
      (g := fun _ p => p.2) (cxOn_space (fun _ _ _ => by fun_prop)))

lemma flow_fderiv_tangent (hv : CompleteVelocity k v I) (hk : 1 + 1 ≤ k)
    (hs : s ∈ I) (ht : t ∈ I) (x : E) :
    fderiv ℝ (flow v s t) x = (flow (tangentField v) s t (x, .id ℝ E)).2 := by
  rw [(hv.tangent le_rfl hk).flow_eq' hs ht (hv.tangent_curve hs x (.id ℝ E)) (by simp)]
  rfl

omit [CompleteSpace E] [NormedSpace ℝ E] in
private lemma slice_open {T : Type*} {S : Set T} (t : T) :
    IsOpen {x : E | (t, x) ∈ S ×ˢ univ} := by
  by_cases h : t ∈ S <;> simp [h]

private lemma flow_cx_nat (hv : CompleteVelocity k v I) (n : ℕ) (hn : n ≤ k) :
    SpatialContDiffOn n (fun p : ℝ × ℝ => flow v p.1 p.2) ((I ×ˢ I) ×ˢ univ) := by
  induction n generalizing E k with
  | zero => simpa only [Nat.cast_zero] using
      (cxOn_zero_iff slice_open).mpr hv.flow_cont
  | succ n ih =>
    rw [Nat.cast_succ] at hn ⊢
    refine (cxOn_succ_iff slice_open (by simp)).mpr
      ⟨hv.flow_cont, fun p x h => hv.flow_diff h.1.1 h.1.2 x, ?_⟩
    by_cases h : n = 0
    · rw [h, Nat.cast_zero]
      exact (cxOn_zero_iff slice_open).mpr hv.flow_fderiv_cont
    have hn' : (1 : ℕ∞ω) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have tc := ih (hv.tangent hn' hn) le_rfl

    have hk := (add_le_add_left hn' 1).trans hn
    have hx : SpatialContDiffOn n (fun _ (x : E) => (x, ContinuousLinearMap.id ℝ E))
        ((I ×ˢ I) ×ˢ univ) := cxOn_id.prodMk (cxOn_const _)
    exact ((tc.comp hx (fun _ h => ⟨h.1, mem_univ _⟩)).postcomp Prod.snd
      contDiff_snd).congr
        (fun _ _ h => Eventually.of_forall (hv.flow_fderiv_tangent hk h.1.1 h.1.2))

theorem flow_cx_joint (hv : CompleteVelocity k v I) :
    SpatialContDiffOn k (fun p : ℝ × ℝ => flow v p.1 p.2) ((I ×ˢ I) ×ˢ univ) := by
  induction k with
  | top => simpa using hv.order
  | coe k =>
    induction k with
    | top => exact cxOn_infty_iff.mpr fun n => hv.flow_cx_nat n (nat_le_infty _)
    | coe n => exact hv.flow_cx_nat n le_rfl

theorem flow_cx (hv : CompleteVelocity k v I) (hs : s ∈ I) :
    SpatialContDiffOn k (flow v s) (I ×ˢ univ) :=
  hv.flow_cx_joint.param (fun t => (s, t)) (continuousOn_const.prodMk continuousOn_fst)
    (fun _ h => ⟨⟨hs, h.1⟩, h.2⟩)

theorem flow_start_cx (hv : CompleteVelocity k v I) (ht : t ∈ I) :
    SpatialContDiffOn k (fun s => flow v s t) (I ×ˢ univ) :=
  hv.flow_cx_joint.param (fun s => (s, t)) (continuousOn_fst.prodMk continuousOn_const)
    (fun _ h => ⟨⟨h.1, ht⟩, h.2⟩)

theorem flow_contDiff (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I) :
    ContDiff ℝ k (flow v s t) :=
  (hv.flow_cx hs).contDiff ht

/-!
## Joint smoothness

Write a general flow map as composition of two maps, with one fixed time in
between. Upgrade joint smoothness one derivative at a time. For the flow from
the fixed time this follows from its ODE (`Calculus.JointSpatial.SpatialContDiffOn.joint_succ`); then invert its
Jacobian to handle the flow to the fixed time.
-/

theorem flow_start_deriv (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I) (x : E) :
    HasDerivWithinAt (fun r => flow v r t x) (-(fderiv ℝ (flow v s t) x (v s x))) I s := by
  have hi := ((hv.flow_start_cx ht).of_le hv.one).chain_iff hs univ_mem self_mem_nhdsWithin
    (hv.flow_deriv hs hs x) (-(fderiv ℝ (flow v s t) x (v s x)))
  simp only [flow_self, id_eq, neg_add_cancel] at hi
  exact hi.mp ((hasDerivWithinAt_const _ _ (flow v s t x)).congr_of_mem
    (fun _ hr => hv.flow_comp hs hr ht x) hs)

private def PairSmooth (l : ℕ∞ω) (I : Set ℝ) (v : ℝ → E → E) (s : ℝ) : Prop :=
  ContDiffOn ℝ l (uncurry (flow v s)) (I ×ˢ univ) ∧
  ContDiffOn ℝ l (fun p => flow v p.1 s p.2) (I ×ˢ univ)

private lemma flow_J_cancel (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I) (x : E) :
    (fderiv ℝ (flow v t s) (flow v s t x)).comp (fderiv ℝ (flow v s t) x) =
      .id ℝ E := by
  rw [← fderiv_comp x (hv.flow_diff ht hs _) (hv.flow_diff hs ht _),
    show _ ∘ _ = id from funext (hv.flow_cancel hs ht), fderiv_id]

private lemma pair_step (hv : CompleteVelocity k v I) (hs : s ∈ I) (n : ℕ) (hn : n + 1 ≤ k)
    (hc : ContDiffOn ℝ n (uncurry v) (I ×ˢ univ))
    (h : PairSmooth n I v s) :
    PairSmooth (n + 1) I v s := by
  have hf := ((hv.flow_cx hs).of_le hn).joint_succ hv.ord isOpen_univ
    (fun x _ _ ht => hv.flow_deriv hs ht x)
    (hc.comp (contDiffOn_fst.prodMk h.1) (fun _ hp => ⟨hp.1, trivial⟩))
  let J := fun p : ℝ × E => fderiv ℝ (flow v s p.1) (flow v p.1 s p.2)
  have hJ : ContDiffOn ℝ n J (I ×ˢ univ) :=
    (contDiffOn_partial hf isOpen_univ le_rfl).comp
      (contDiffOn_fst.prodMk h.2) (fun _ hp => ⟨hp.1, trivial⟩)
  let L := fun p : ℝ × E => fderiv ℝ (flow v p.1 s) p.2
  have hl : ∀ p ∈ I ×ˢ univ, (J p).IsInvertible ∧ L p = (J p).inverse := by
    intro p hp
    have h₁ := hv.flow_J_cancel hp.1 hs p.2
    have h₂ := hv.flow_J_cancel hs hp.1 (flow v p.1 s p.2)
    rw [hv.flow_cancel hp.1 hs] at h₂
    exact ⟨.of_inverse h₁ h₂, (ContinuousLinearMap.inverse_eq h₁ h₂).symm⟩
  have hL : ContDiffOn ℝ n L (I ×ˢ univ) :=
    (show ContDiffOn ℝ n (ContinuousLinearMap.inverse ∘ J) (I ×ˢ univ) from
      fun p hp => (hl p hp).1.contDiffAt_map_inverse.comp_contDiffWithinAt p (hJ p hp)).congr
        (fun p hp => (hl p hp).2)
  exact ⟨hf, contDiffOn_of_partials ((hv.flow_start_cx hs).of_le hv.one) isOpen_univ
    (fun x _ _ ht => hv.flow_start_deriv ht hs x) (hL.clm_apply hc).neg hL⟩

private theorem pair_nat (hv : CompleteVelocity k v I) (hs : s ∈ I) (n : ℕ) (hn : n + 1 ≤ k)
    (hc : ContDiffOn ℝ n (uncurry v) (I ×ˢ univ)) :
    PairSmooth (n + 1) I v s := by
  induction n with
  | zero =>
    apply hv.pair_step hs 0 hn hc
    rw [Nat.cast_zero, PairSmooth, contDiffOn_zero, contDiffOn_zero]
    exact ⟨(hv.flow_cx hs).continuousOn, (hv.flow_start_cx hs).continuousOn⟩
  | succ n ih =>
    apply hv.pair_step hs _ hn hc
    rw [Nat.cast_succ] at hn hc ⊢
    exact ih (le_self_add.trans hn) (hc.of_le le_self_add)

theorem flow_joint_succ (hv : CompleteVelocity k v I) (n : ℕ) (hn : n + 1 ≤ k)
    (hc : ContDiffOn ℝ n (uncurry v) (I ×ˢ univ)) :
    ContDiffOn ℝ (n + 1) (fun p : ℝ × ℝ × E => flow v p.1 p.2.1 p.2.2) (I ×ˢ I ×ˢ univ) := by
  rcases I.eq_empty_or_nonempty with h | ⟨s, hs⟩
  · simp [h]
  obtain ⟨hf, hb⟩ := hv.pair_nat hs n hn hc
  have hj : ContDiffOn ℝ (n + 1) (fun p : ℝ × ℝ × E => flow v p.1 s p.2.2) (I ×ˢ I ×ˢ univ) :=
    hb.comp (contDiffOn_fst.prodMk contDiffOn_snd.snd) (fun _ h => ⟨h.1, h.2.2⟩)
  exact (hf.comp (contDiffOn_snd.fst.prodMk hj) (fun _ h => ⟨h.2.1, mem_univ _⟩)).congr
    (fun _ h => (hv.flow_comp h.1 hs h.2.1 _).symm)

theorem flow_joint_one (hv : CompleteVelocity k v I) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ × E => flow v p.1 p.2.1 p.2.2) (I ×ˢ I ×ˢ univ) := by
  simpa using hv.flow_joint_succ 0 (by simpa using hv.one)
    (by simpa [contDiffOn_zero] using hv.cont)

theorem flow_joint (hv : CompleteVelocity k v I)
    (hc : ContDiffOn ℝ k (uncurry v) (I ×ˢ univ)) :
    ContDiffOn ℝ k (fun p : ℝ × ℝ × E => flow v p.1 p.2.1 p.2.2) (I ×ˢ I ×ˢ univ) := by
  have hh (n : ℕ) (hn : n ≤ k) :
      ContDiffOn ℝ n (fun p : ℝ × ℝ × E => flow v p.1 p.2.1 p.2.2) (I ×ˢ I ×ˢ univ) := by
    cases n with
    | zero => exact hv.flow_joint_one.of_le (by simp)
    | succ n =>
      rw [Nat.cast_succ] at hn ⊢
      exact hv.flow_joint_succ n hn (hc.of_le (le_self_add.trans hn))
  induction k with
  | top => simpa using hv.order
  | coe k =>
    induction k with
    | top => exact contDiffOn_infty.mpr (fun n => hh n (nat_le_infty _))
    | coe n => exact hh _ le_rfl

theorem flow_joint_univ (hv : CompleteVelocity k v univ) (hc : ContDiff ℝ k (uncurry v)) :
    ContDiff ℝ k (fun p : ℝ × ℝ × E => flow v p.1 p.2.1 p.2.2) := by
  simpa [contDiffOn_univ] using hv.flow_joint hc.contDiffOn

end CompleteVelocity
end CompleteFlow

end

end OAI.Analysis.ODE
