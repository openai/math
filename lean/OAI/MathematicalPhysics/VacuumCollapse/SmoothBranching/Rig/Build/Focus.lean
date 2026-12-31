module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesCylAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.WaveAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Nonstationary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Almost orthogonality of packets

For focusing we use many coherent packets on neighboring rays.
This is the estimate on one dyadic patch once we have the tube footprints
and phase gradient separation. We work with complex fields before
taking real parts, so it is only the difference phase that matters.

Applying: provide `Spray` and use `Spray.average`. Lit points are points of
support at radius comparable to the annular scale up to subpower.
`Mass` controls L² through boosts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Build.Focus

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Ultra.Grow
open Ultra Zoom Gauge Spaces Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate FastInstances

/-! ## Volume from slicing -/

private lemma slice_volume {S : Set (V 4)} (h : MeasurableSet S)
    (hs : S ⊆ closedBall 0 1) {d : ℝ} (hd : 0 ≤ d)
    (hw : ∀ x ∈ S, ∀ y ∈ S, x 0 = y 0 → dist x y ≤ d) :
    volume.real S ≤ (2*d)^3 * 2 := by
  suffices volume S ≤ ENNReal.ofReal ((2*d)^3) * ENNReal.ofReal 2 from by
    rw [← ENNReal.ofReal_mul (by positivity)] at this
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top this).trans
      (ENNReal.toReal_ofReal (by positivity)).le
  rw [← (volume_tx (n := 3)).measure_preimage h.nullMeasurableSet,
    Measure.prod_apply (h.preimage (txCLE 3).continuous.measurable)]
  refine le_trans (lintegral_mono
    (g := (Icc (-1 : ℝ) 1).indicator fun _ => ENNReal.ofReal ((2*d)^3)) ?_) ?_
  · intro t
    let A := Prod.mk t ⁻¹' ((txCLE 3) ⁻¹' S)
    change volume A ≤ _
    rcases A.eq_empty_or_nonempty with e|⟨z, hz⟩
    · simp [e]
    have ht : t ∈ Icc (-1 : ℝ) 1 := by
      apply abs_le.mp
      exact (norm_le_pi_norm (tx t z) 0).trans (mem_closedBall_zero_iff.mp (hs hz))
    rw [indicator_of_mem ht]
    suffices A ⊆ closedBall z d by
      simpa [Real.volume_pi_closedBall _ hd] using measure_mono (μ := volume) this
    intro y hy
    refine mem_closedBall.mpr ((dist_pi_le_iff hd).mpr fun i => ?_)
    simpa using (dist_pi_le_iff hd).mp (hw (tx t y) hy (tx t z) hz rfl) i.succ
  · norm_num

/-! ## Phase rescaling for off-diagonal terms -/

section

variable [Zoom] [Depth]

def pixel : Hy ℝ := r ^ (0.5001 : ℝ)

variable [Early] [Slow]
  {x : Hy (V 4)}

private theorem pixel_tick : Ev (0 < pixel) ∧ pixel ≺[subp] 1 := by
  unfold pixel; tempoR []

lemma pixel_smul (hx : ‖pixel • x‖ ≲[subp] 1) :
    AllJetAt subp 1 (fun z => pixel • z) x :=
  .of_clm (L := pixel • ContinuousLinearMap.id ℝ (V 4))
    (by simp only [norm_smul]; ugrow [pixel_tick]) hx

/-- When dilating a smooth field, positive-order jets are small. -/
private lemma dial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {A : Hy ℝ}
    (hx : ‖pixel • x‖ ≲[subp] 1) (h : AllJetAt subp 1 f (pixel • x))
    (hv : ‖f (pixel • x)‖ ≲[subp] A) (ha : pixel ≲[subp] A) :
    AllJetAt subp A (fun z => f (pixel • z)) x := by
  intro k
  refine JetAt.of_le (j := k) (k := k+1) ?_ (.of_forall (Nat.le_succ _))
  refine JetAt.of_hasFDerivAt ((((pixel_smul hx).comp_left h.fderiv).const_smul ha |>.mono
    (by ugrow [])) k) hv ?_
  filter_upwards [(((pixel_smul hx).comp_left h) 1).cd] with i c
  filter_upwards [c.eventually (by simp)] with z c
  rw [← fderiv_comp_smul]
  exact (c.differentiableAt (by simp)).hasFDerivAt

private lemma phase_dial {φ : Hy (V 4 → ℝ)} (hx : ‖pixel • x‖ ≲[subp] 1)
    (h : AllJetAt subp 1 φ (pixel • x))
    (hv : r ^ (0.4998 : ℝ) ≲[subp] ‖fderiv ℝ φ (pixel • x)‖) :
    let s : Hy ℝ := r ^ (0.0001 : ℝ) / r
    let ψ : Hy (V 4 → ℝ) := s • (fun z => φ (pixel • z))
    Ev (ContDiffAt ℝ 1 ψ x) ∧
    AllJetAt subp ‖fderiv ℝ ψ x‖ (fderiv ℝ ψ) x ∧
    1 ≲[subp] ‖fderiv ℝ ψ x‖ := by
  intro s ψ
  refine ⟨?_, ?_⟩
  · simpa using! ((((pixel_smul hx).comp_left h).const_smul (c := s) .rfl) 1).cd
  have : ∀ [UIdx], fderiv ℝ ψ =
      fun z => (s*pixel) • fderiv ℝ φ (pixel • z) := by
    intro
    funext
    rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul]
  simp_rw [this, norm_smul]
  refine ⟨?_, by unfold s; unfold pixel at *; tempoR [hv]⟩
  exact ((dial hx h.fderiv .rfl (by unfold pixel at *; tempoR [hv])).const_smul .rfl).mono (by ugrow [])

def osc (r t : ℝ) : ℂ := Complex.exp (Complex.I * t / r)

private lemma off_diagonal {φ : Hy (V 4 → ℝ)} {a : Hy (V 4 → ℂ)}
    (hs : Ev (tsupport a ⊆ closedBall 0 1))
    (h : ∀ x : Hy (V 4), Ev (pixel • x ∈ tsupport a) →
      AllJetAt subp 1 φ (pixel • x) ∧
      r ^ (0.4998 : ℝ) ≲[subp] ‖fderiv ℝ φ (pixel • x)‖ ∧
      AllJetAt subp 1 (fun z => a (pixel • z)) x) :
    ‖∫ x, osc r (φ x) * a x‖ ≲[subp] r ^ 4 := by
  let m : Hy ℝ := r ^ (0.0001 : ℝ)
  let ψ : Hy (V 4 → ℝ) := (m / r) • (fun z => φ (pixel • z))
  let f : Hy (V 4 → ℂ) := fun z => a (pixel • z)
  let D : Hy (V 4 → ℂ) := fun z => Complex.exp (Complex.I * (↑(m⁻¹) : ℂ) * ψ z) • f z
  let S : Hy (Set (V 4)) := closedBall 0 pixel⁻¹
  have t : ‖∫ x, D x‖ * |m⁻¹|^40000 ≲[subp] 1 * volume.real S := by
    refine nonstationary_rel volume (φ := ψ) (a := f) _ (.const _) (by
      filter_upwards with i using isCompact_closedBall ..) ?_ ?_
    · filter_upwards [hs, pixel_tick.1] with i hs p z hz
      have k := mem_closedBall_zero_iff.mp (hs
        (subset_tsupport a (show pixel • z ∈ Function.support a from hz)))
      rw [norm_smul, Real.norm_of_nonneg p.le] at k
      exact mem_closedBall_zero_iff.mpr ((le_inv_mul_iff₀ p).mpr k |>.trans (mul_one _).le)
    · intro x hx
      have k : Ev (pixel • x ∈ tsupport a) := by
        filter_upwards [hx] with i hx
        have k : tsupport f ⊆ (fun z => pixel • z) ⁻¹' tsupport a :=
          closure_minimal (fun _ h => subset_tsupport a h)
            ((isClosed_tsupport a).preimage (by fun_prop))
        exact k hx
      have hx' : ‖pixel • x‖ ≲[subp] 1 :=
        .of_le (.of_forall (norm_nonneg _)) ((hs.and k).mono fun h =>
          mem_closedBall_zero_iff.mp (h.1 h.2))
      obtain ⟨p, v, b⟩ := h x k
      obtain ⟨c, g, j⟩ := phase_dial hx' p v
      exact ⟨c, g _, j, b _⟩
  have vol : Ev (volume.real S = (2*pixel⁻¹)^4) := by
    filter_upwards [pixel_tick.1] with i h
    rw [measureReal_def, Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)]
  have eq : Ev (‖∫ x, D x‖ = |(pixel^4)⁻¹| * ‖∫ x, osc r (φ x) * a x‖) := by
    filter_upwards [show Ev (m ≠ 0) by unfold m; tempoR []] with i h
    have e : D = fun z => osc r (φ (pixel • z)) * a (pixel • z) := by
      funext z
      simp only [D, ψ, f, osc, Pi.smul_apply, smul_eq_mul]
      congr 2
      push_cast
      field_simp
      exact mul_div_mul_left _ _ (by exact_mod_cast h)
    rw [e, Measure.integral_comp_smul volume (fun x => osc r (φ x) * a x), norm_smul]
    simp
  dsimp only [m] at t
  tempoR [t, eq, vol, pixel_tick]

end

/-! ## A coherent scalar packet -/

def envelope (r : ℝ) (φ : V 4 → ℝ) (f : V 4 → ℂ) (x : V 4) : ℂ :=
  osc r (-φ x) * f x

lemma osc_mul (r t u : ℝ) : osc r t * osc r u = osc r (t+u) := by
  simp [osc, mul_add, add_div, Complex.exp_add]

lemma osc_conj (r t : ℝ) : conj (osc r t) = osc r (-t) := by
  simp [osc, ← Complex.exp_conj]

lemma norm_osc (r t : ℝ) : ‖osc r t‖ = 1 := by
  simp [osc, Complex.norm_exp]

lemma rebuild (r : ℝ) (φ : V 4 → ℝ) (f : V 4 → ℂ) (x : V 4) :
    osc r (φ x) * envelope r φ f x = f x := by
  rw [envelope, ← mul_assoc, osc_mul]
  simp [osc]

variable [Zoom] [Depth]

structure Coherent (φ : Hy (V 4 → ℝ)) (f : Hy (V 4 → ℂ)) : Prop where
  support : Ev (tsupport f ⊆ closedBall 0 1)
  span {x y : Hy (V 4)} : Ev (x ∈ tsupport f) → Ev (y ∈ tsupport f) →
    Ev (x 0 = y 0) → dist x y ≲[subp] r ^ (0.49995 : ℝ)
  phase {x : Hy (V 4)} : Ev (x ∈ tsupport f) → AllJetAt subp 1 φ x
  wave {x : Hy (V 4)} : Ev (pixel • x ∈ tsupport f) →
    AllJetAt subp 1 (fun z => envelope r φ f (pixel • z)) x

namespace Coherent

variable {φ ψ : Hy (V 4 → ℝ)} {f g : Hy (V 4 → ℂ)} (hf : Coherent φ f)
include hf

theorem compact : Ev (HasCompactSupport f) :=
  hf.support.mono fun h =>
    (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) h

variable [Early] [Slow]

theorem cd (n : ℕ) : Ev (ContDiff ℝ n f) := by
  suffices Ev (∀ x, ContDiffAt ℝ n f x) from this.mono contDiff_iff_contDiffAt.mpr
  refine ev_forall.mpr fun x => ?_
  by_cases h : Ev (x ∈ tsupport f)
  · have e : Ev (pixel • pixel⁻¹ • x ∈ tsupport f) :=
      (h.and pixel_tick.1).mono fun ⟨h,p⟩ => by rwa [smul_inv_smul₀ p.ne']
    filter_upwards [(hf.wave e n).cd,(hf.phase h n).cd,pixel_tick.1]
      with i j k p
    have c : ContDiffAt ℝ n (envelope r φ f) x := by
      simpa only [Function.comp_def, smul_inv_smul₀ p.ne'] using
        j.comp (f := fun y => pixel⁻¹ • y) x (by fun_prop)
    have t : ContDiffAt ℝ n (fun y => osc r (φ y)) x := by
      have _ : ContDiffAt ℝ n (fun y => (φ y : ℂ)) x :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp _ k
      unfold osc; fun_prop
    exact (t.mul c).congr_of_eventuallyEq (.of_forall (fun y => (rebuild ..).symm))
  exact (ev_not.mpr h).mono fun h =>
    contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h)

theorem val (x : Hy (V 4)) : ‖f x‖ ≲[subp] 1 := by
  by_cases h : Ev (x ∈ tsupport f)
  · have e : Ev (pixel • pixel⁻¹ • x = x) :=
      pixel_tick.1.mono fun h => smul_inv_smul₀ h.ne' x
    refine Budget.Bound.trans (.of_ev_eq ?_) (hf.wave (x := pixel⁻¹ • x)
      ((e.and h).mono fun h => h.1.symm ▸ h.2)).val
    filter_upwards [e] with i e
    rw [e, envelope, norm_mul, norm_osc, one_mul]
  · have e : Ev (‖f x‖ = 0) :=
      (ev_not.mpr h).mono fun h => norm_eq_zero.mpr (image_eq_zero_of_notMem_tsupport h)
    ugrow [e]

theorem volume_small : volume.real (tsupport f) ≲[subp] r ^ (1.49985 : ℝ) := by
  obtain ⟨C, hc, hp, h⟩ := subp.uniform
    (fun (p : V 4 × V 4) => p.1 ∈ tsupport f ∧ p.2 ∈ tsupport f ∧ p.1 0 = p.2 0)
    (fun p => dist p.1 p.2) (fun _ => r ^ (0.49995 : ℝ))
    (fun _ e => hf.span e.left e.right.left e.right.right)
  refine Budget.Bound.trans (y := (2 * (C * |r ^ (0.49995 : ℝ)|))^3 * 2)
    (.of_le (.of_forall measureReal_nonneg) ?_) (by tempoR [subp.bound_one.mpr hc])
  filter_upwards [hf.support, hp, h] with i hs hp h
  exact slice_volume (isClosed_tsupport _).measurableSet hs (by positivity) fun x hx y hy he =>
    (le_abs_self _).trans (h (x,y) ⟨hx, hy, he⟩)

theorem diagonal : ‖∫ x, f x * conj (f x)‖ ≲[subp] r ^ (1.49985 : ℝ) := by
  obtain ⟨C, hc, hp, h⟩ := subp.uniform
    (fun _ => True) (fun x => ‖f x‖) (fun _ => 1) (fun x _ => hf.val x)
  refine Budget.Bound.trans (y := (C*C)*volume.real (tsupport f))
    (.of_le (.of_forall (norm_nonneg _)) ?_) (by ugrow [subp.bound_one.mpr hc, hf.volume_small])
  filter_upwards [hf.compact, hp, h] with i k p h
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f)]
  · refine norm_setIntegral_le_of_norm_le_const k.measure_lt_top fun x _ => ?_
    have t : ‖f x‖ ≤ C := by simpa using h x trivial
    rw [norm_mul, Complex.norm_conj]
    exact mul_self_le_mul_self (norm_nonneg _) t
  · intro x hx; rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

theorem pair (hg : Coherent ψ g)
    (h : ∀ x : Hy (V 4), Ev (x ∈ tsupport f) → Ev (x ∈ tsupport g) →
      r ^ (0.4998 : ℝ) ≲[subp] ‖fderiv ℝ (φ - ψ) x‖) :
    ‖∫ x, f x * conj (g x)‖ ≲[subp] r ^ 4 := by
  let a : Hy (V 4 → ℂ) := fun x => envelope r φ f x * conj (envelope r ψ g x)
  have e : ∀ [UIdx], ∀ x : V 4,
      f x * conj (g x) = osc r ((φ - ψ) x) * a x := by
    intro _ x
    dsimp only [a]
    rw [Pi.sub_apply, sub_eq_add_neg, ← osc_mul, ← osc_conj, mul_mul_mul_comm,
      rebuild, ← map_mul, rebuild]
  simp_rw [e]
  have sf : Ev (tsupport a ⊆ tsupport f) :=
    .of_forall (by intro; exact tsupport_mul_subset_left.trans tsupport_mul_subset_right)
  have sg : Ev (tsupport a ⊆ tsupport g) :=
    .of_forall (by
      intro
      exact tsupport_mul_subset_right.trans
        ((tsupport_comp_subset (map_zero conj) _).trans tsupport_mul_subset_right))
  refine off_diagonal ((sf.and hf.support).mono fun h => h.1.trans h.2) fun x hx => ?_
  have t := (sf.and hx).mono fun h => h.1 h.2
  have u := (sg.and hx).mono fun h => h.1 h.2
  exact ⟨(hf.phase t).sub (hg.phase u), h _ t u,
    ((hf.wave t).mul ((hg.wave u).map Complex.conjCLE.toContinuousLinearMap)).mono (by ugrow [])⟩

end Coherent

/-! ## Boosts -/

def boost (r : ℝ) (i : Fin 4) (f : V 4 → ℂ) : V 4 → ℂ :=
  r • pd i f

omit [Zoom] [Depth] in
lemma boost_support (r : ℝ) (i : Fin 4) (f : V 4 → ℂ) :
    tsupport (boost r i f) ⊆ tsupport f :=
  (tsupport_comp_subset
    (g := fun A : V 4 →L[ℝ] ℂ => r • A (Pi.single i 1)) (by simp)
    (fderiv ℝ f)).trans (tsupport_fderiv_subset ℝ)

omit [Zoom] [Depth] in
private lemma boost_formula {r d : ℝ} (hr : r ≠ 0) (hd : d ≠ 0)
    (i : Fin 4) {φ : V 4 → ℝ} {f : V 4 → ℂ} {z : V 4}
    (hφ : DifferentiableAt ℝ φ (d • z)) (hf : DifferentiableAt ℝ f (d • z)) :
    envelope r φ (boost r i f) (d • z) =
      Complex.I * pd i φ (d • z) * envelope r φ f (d • z) +
      (r / d) • pd i (fun x => envelope r φ f (d • x)) z := by
  have e : HasDerivAt (fun t => osc r (-t))
      (osc r (-φ (d • z)) * (Complex.I * (-1) / r)) (φ (d • z)) :=
    by simpa [osc] using
      (((Complex.ofRealCLM.hasFDerivAt (x := φ (d • z))).hasDerivAt.neg.const_mul Complex.I)
        |>.div_const (↑r : ℂ)).cexp
  have u : pd i (fun x => envelope r φ f (d • x)) z =
      d • pd i (((fun t => osc r (-t)) ∘ φ) * f) (d • z) := by
    rw [pd, fderiv_comp_smul]
    rfl
  rw [u, smul_smul, div_mul_cancel₀ _ hd,
    pd_mul (e.differentiableAt.comp _ hφ) hf, pd_comp e.differentiableAt hφ,
    e.hasFDerivAt.fderiv]
  simp [boost, envelope, Complex.real_smul]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  field_simp
  ring

theorem Coherent.boosted [Early] [Slow] {φ : Hy (V 4 → ℝ)} {f : Hy (V 4 → ℂ)}
    (hf : Coherent φ f) (i : Fin 4) : Coherent φ (boost r i f) where
  support := hf.support.mono fun h => (boost_support ..).trans h
  span hx hy := hf.span (hx.mono (boost_support _ _ _ ·)) (hy.mono (boost_support _ _ _ ·))
  phase hx := hf.phase (hx.mono (boost_support _ _ _ ·))
  wave {x} hx := by
    have m := hx.mono (boost_support _ _ _ ·)
    have j := hf.phase m
    have v := hf.wave m
    have p := pixel_smul (.of_le (.of_forall (norm_nonneg _)) ((hf.support.and m).mono
      fun h => mem_closedBall_zero_iff.mp (h.1 h.2)))
    have s := (p.comp_left (j.pd i)).map Complex.ofRealCLM
    have c := AllJetAt.const (x := x) (b := subp)
      (c := Complex.I) (A := 1) (by ugrow [])
    refine ((AllJetAt.mul (c.mul s) v).mono ?_).add
      (((v.pd i).const_smul (c := r / pixel) .rfl).mono ?_) |>.congr ?_
    · ugrow []
    · unfold pixel; tempoR []
    filter_upwards [(j 1).cd, hf.cd 1, pixel_tick.1, r_pos]
      with _ j c d p
    filter_upwards [((continuous_const (y := pixel)).smul continuous_id').continuousAt.eventually
      (j.eventually (by simp))] with z hz using
      boost_formula p.ne' d.ne' i (hz.differentiableAt (by simp)) (c.differentiable (by simp) _)

/-! ## The Gram sum -/

variable {ι : Type} [Nonempty ι]

structure Cloud (s : Hy (Finset ι)) (φ : Hy (ι → V 4 → ℝ)) (f : Hy (ι → V 4 → ℂ)) :
    Prop where
  card : s.card ≐[subp] r ^ (-1.4985 : ℝ)
  packet (i : Hy ι) : Ev (i ∈ s) → Coherent (φ i) (f i)
  separated (i j : Hy ι) : Ev (i ∈ s) → Ev (j ∈ s) → Ev (i ≠ j) →
    ∀ x : Hy (V 4), Ev (x ∈ tsupport (f i)) → Ev (x ∈ tsupport (f j)) →
      r ^ (0.4998 : ℝ) ≲[subp] ‖fderiv ℝ (φ i - φ j) x‖

namespace Cloud
open SmoothBranching.Extensions

omit [Zoom] [Depth] [Nonempty ι] in
private lemma gram (s : Finset ι) (f : ι → V 4 → ℂ)
    (h : ∀ i ∈ s, Continuous (f i) ∧ HasCompactSupport (f i)) :
    let g := fun x => ‖(∑ i ∈ s, f i) x‖^2
    Integrable g ∧
    (∫ x, g x) ≤ ∑ i ∈ s, ∑ j ∈ s, ‖∫ x, f i x * conj (f j x)‖ := by
  intro g
  let t (i j : ι) := fun x => f i x * conj (f j x)
  have a (i) (hi : i ∈ s) (j) (hj : j ∈ s) : Integrable (t i j) :=
    ((h _ hi).1.mul (h _ hj).1.star).integrable_of_hasCompactSupport
      ((h _ hi).2.mul_right)
  have e (x) : (g x : ℂ) = ∑ i ∈ s, ∑ j ∈ s, t i j x := by
    simp [g, t, ← Finset.mul_sum, ← map_sum, ← Finset.sum_mul, Complex.mul_conj']
  have b (i) (hi : i ∈ s) : Integrable (fun x => ∑ j ∈ s, t i j x) := integrable_finsetSum _ (a i hi)
  have c : Integrable (fun x => (g x : ℂ)) := by
    simp_rw [e]; exact integrable_finsetSum _ b
  refine ⟨c.re, ?_⟩
  refine (show (∫ x, g x) ≤ ‖∫ x, (g x : ℂ)‖ by
    rw [integral_complex_ofReal, Complex.norm_real]
    exact le_abs_self _).trans ?_
  simp_rw [e]
  rw [integral_finsetSum _ b]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [integral_finsetSum _ (a i hi)]
  exact norm_sum_le ..

omit [Zoom] [Depth] in
private lemma finSum {β : Budget} {s : Hy (Finset ι)} {f : Hy (ι → ℝ)} {a : Hy ℝ}
    (h : ∀ i : Hy ι, Ev (i ∈ s) → f i ≲[β] a) :
    (∑ i ∈ s, f i) ≲[β] s.card * a := by
  obtain ⟨C, hc, hp, huv⟩ := β.uniform (· ∈ s) f (fun _ => a) h
  refine Budget.Bound.trans (y := s.card * (C * |a|)) (.of_abs_le ?_)
    (by ugrow [β.bound_one.mpr hc])
  filter_upwards [huv,hp] with i h p
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  exact (Finset.sum_le_card_nsmul _ _ _ h).trans (by simp [abs_of_pos p])

variable [Early] [Slow] {s : Hy (Finset ι)} {φ : Hy (ι → V 4 → ℝ)} {f : Hy (ι → V 4 → ℂ)}

theorem bound (h : Cloud s φ f) :
    (∑ i ∈ s, f i) ≲g[subp, L2 volume] r ^ (0.0005 : ℝ) := by
  classical
  let t : Hy (ι → ι → ℝ) := fun i j => ‖∫ x, f i x * conj (f j x)‖
  have row (i : Hy ι) (hi : Ev (i ∈ s)) :
      (∑ j ∈ s, t i j) ≲[subp] r ^ (1.49985 : ℝ) := by
    have a := h.packet i hi
    have v : (∑ j ∈ s.erase i, t i j) ≲[subp] (s.erase i).card * r ^ 4 := by
      refine finSum fun j hj => ?_
      have k := hj.mono Finset.mem_erase.mp
      exact a.pair (h.packet j k.right) (h.separated _ _ hi k.right (k.left.mono Ne.symm))
    have m : (s.erase i).card ≲ s.card :=
      .of_le (.of_forall (Nat.cast_nonneg _))
        (.of_forall (Nat.cast_le.mpr (Finset.card_erase_le ..)))
    have d : t i i ≲[subp] r ^ (1.49985 : ℝ) := a.diagonal
    tempoR [v, m, d, h.card, hi.mono (fun h => s.add_sum_erase (t i) h)]
  have k : Ev (∀ i ∈ s, Continuous (f i) ∧ HasCompactSupport (f i)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi =>
      (((h.packet _ hi).cd 0).mono ContDiff.continuous).and (h.packet _ hi).compact
  have g := k.mono (gram s f)
  refine .lof_integral_sq g.left ?_
  exact Budget.Bound.trans (.of_le (.of_forall (integral_nonneg fun _ => sq_nonneg _)) g.right)
    ((finSum row).trans (by tempoR [h.card]))

omit [Nonempty ι] in
theorem boosted (h : Cloud s φ f) (i : Fin 4) :
    Cloud s φ (fun j => boost r i (f j)) where
  card := h.card
  packet j hj := (h.packet j hj).boosted i
  separated j k hj hk ne x hx hy :=
    h.separated j k hj hk ne x (hx.mono (boost_support _ _ _ ·))
      (hy.mono (boost_support _ _ _ ·))

omit [Zoom] [Depth] [Early] [Slow] [Nonempty ι] in
private lemma step {s : Finset ι} {f : ι → V 4 → ℂ} {n : ℕ}
    (h : ∀ j ∈ s, ContDiff ℝ (n+1 : ℕ) (f j)) (r : ℝ) (x : V 4) :
    let F := ∑ j ∈ s, f j
    ‖zoomJet r (n+1) F x‖ ≤
      ‖F x‖ + ‖∑ i : Fin 4, zoomJet r n (∑ j ∈ s, boost r i (f j)) x‖ := by
  intro F
  have c : ContDiff ℝ (n+1 : ℕ) F := by
    simpa only [← Finset.sum_apply] using ContDiff.sum h
  let G := fun y => F (x + r • y)
  have d : ContDiff ℝ (n+1 : ℕ) G := c.comp (by fun_prop)
  have e (i : Fin 4) : pd i G =
      fun y => (∑ j ∈ s, boost r i (f j)) (x + r • y) := by
    funext y
    rw [pd, fderiv_comp_smul (f := fun z => F (x + z)), fderiv_comp_add_left,
      fderiv_sum (fun j hj => (h j hj).differentiable (by simp) _)]
    simp [boost, pd, Finset.sum_apply, Finset.smul_sum]
  rw [zoomJet, Real.norm_of_nonneg (jnorm_nonneg ..)]
  refine (jnorm_succ_le_of_pd
    (fun i => (d.pd i (by simp)).contDiffAt)).trans (max_le ?_ ?_)
  · rw [show G 0 = F x by simp [G]]
    exact le_add_of_nonneg_right (norm_nonneg _)
  simp_rw [e]
  exact (le_abs_self _).trans (le_add_of_nonneg_left (norm_nonneg _))

theorem jet (h : Cloud s φ f) (n : ℕ) :
    zoomJet r n (∑ j ∈ s, f j) ≲g[subp, L2 volume] r ^ (0.0005 : ℝ) := by
  induction n generalizing f with
  | zero =>
    exact h.bound.lle (.of_forall (by intros; simp [zoomJet, jnorm_zero]))
  | succ n ih =>
    refine h.bound.lpair
      (GBound.lsum (u := fun i => zoomJet r n (∑ j ∈ s, boost r i (f j)))
        (T := Finset.univ) (fun i _ => ih (h.boosted i))) ?_
    have c : Ev (∀ j ∈ s, ContDiff ℝ (n+1 : ℕ) (f j)) :=
      ev_forall.mpr fun j => ev_imp.mpr fun hj => (h.packet j hj).cd _
    exact fun x => .of_le (.of_forall (norm_nonneg _)) (c.mono (fun h => step h _ _))

end Cloud

/-! ## Localized jet norm -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Mass (A : Hy ℝ) (f : Hy (V 4 → E)) : Prop where
  cd (n : ℕ) {x : Hy (V 4)} : Ev (x ∈ ringSet) →
    Ev (ContDiffAt ℝ n (fun y => f (x + r • y)) 0)
  l2 (n : ℕ) : zoomJet r n f ≲g[subp, L2 ringVol] A

namespace Mass
open scoped Ultra.JGrow

omit [Zoom] [Depth] in
lemma region : Ev (∀ᵐ x ∂ringVol, x ∈ ringSet) := ev_const.mpr
  (ae_restrict_mem ring_compact.measurableSet)

variable {f : Hy (V 4 → E)} {A B : Hy ℝ}

lemma mono (h : Mass A f) (hab : A ≲[subp] B) :
    Mass B f :=
  ⟨h.cd, fun n => (h.l2 n).trans hab⟩

lemma congr {g : Hy (V 4 → E)} (h : Mass A f) (he : Ev (∀ x ∈ ringSet, g =ᶠ[𝓝 x] f)) :
    Mass A g := by
  have e : Ev (∀ x ∈ ringSet, (fun y => g (x + r • y)) =ᶠ[𝓝 0]
      (fun y => f (x + r • y))) := by
    filter_upwards [he] with i he x hx
    refine (he x hx).comp_tendsto (g := fun y => x + r • y) ?_
    simpa using (show Continuous (fun y => x + r • y) by fun_prop).tendsto 0
  constructor
  · intro n x hx
    filter_upwards [hx,e,h.cd n hx] with i hx e c using
      c.congr_of_eventuallyEq (e x hx)
  · intro n
    refine (h.l2 n).lcongr ?_
    filter_upwards [e,region] with i e r
    exact r.mono fun x hx => jnorm_congr (e x hx).symm

lemma jet (h : Mass A f) (n : ℕ) {x : Hy (V 4)} (hx : Ev (x ∈ ringSet)) :
    JetAt subp n (zoomJet r n f x) (fun y => f (x + r • y)) 0 := ⟨h.cd n hx, .rfl⟩

lemma of_size {t : Hy (ℕ → V 4 → ℝ)} (ht : ∀ n : ℕ, t n ≲g[subp, L2 ringVol] A)
    (h : ∀ (n : ℕ) (x : Hy (V 4)), Ev (x ∈ ringSet) →
      JetAt subp n (B * t n x) (fun y => f (x + r • y)) 0) :
    Mass (B*A) f := by
  refine ⟨fun n _ hx => (h n _ hx).cd, fun n => ?_⟩
  refine (ht n).lscaleOn (· ∈ ringSet) region (fun x hx => ?_)
  unfold zoomJet
  ugrow [(h n x hx).bound]

lemma of_size_one {t : Hy (ℕ → V 4 → ℝ)} (ht : ∀ n : ℕ, t n ≲g[subp, L2 ringVol] A)
    (h : ∀ (n : ℕ) (x : Hy (V 4)), Ev (x ∈ ringSet) →
      JetAt subp n (t n x) (fun y => f (x + r • y)) 0) : Mass A f :=
  (of_size (B := 1) ht (by simpa)).mono (by ugrow [])

lemma map (h : Mass A f) (L : E →L[ℝ] F) :
    Mass A (fun x => L (f x)) :=
  of_size_one (t := fun n => zoomJet r n f) h.l2 fun n _ hx => (h.jet n hx).map L

lemma smul (h : Mass A f) (c : Hy ℝ) : Mass (c*A) (c • f) := by
  refine of_size (t := fun n => zoomJet r n f) h.l2 fun n _ hx => ?_
  exact ((h.jet n hx).const_smul (c := c) .rfl).mono (by ugrow [])

open scoped ContDiff in
lemma weight [Early] [Slow] (h : Mass A f) (w : V 4 → ℝ)
    (hw : ∀ x ∈ ringSet, ContDiffAt ℝ ∞ w x) : Mass A (w • f) := by
  refine of_size_one (t := fun n => zoomJet r n f) h.l2 fun n x hx => ?_
  have bx : ‖x‖ ≲[subp] 1 := .of_le (.of_forall (norm_nonneg _)) (hx.mono fun h =>
    (ring_norm h).trans (by norm_num))
  have p : AllJetAt subp 1 (fun y => x + r • y) 0 := by jgrow [bx, r_lt, r_pos]
  have j : AllJetAt subp 1 (fun y => w (x + r • y)) 0 :=
    p.comp_left (.of_compact ring_compact hw (by simpa))
  exact ((j n).smul (h.jet n hx) (.const _)).mono (by ugrow [])

lemma sum {s : Hy (Finset ι)} {g : Hy (ι → V 4 → E)} (hc : s.card ≲[subp] 1)
    (h : ∀ i : Hy ι, Ev (i ∈ s) → Mass A (g i)) :
    Mass A (∑ i ∈ s, g i) := by
  refine of_size_one (t := fun n => ∑ i ∈ s, zoomJet r n (g i)) (fun n => ?_) ?_
  · exact (L_ev.sumByCard (x := fun i => zoomJet r n (g i))
      (fun i hi => (h i hi).l2 n)).trans (by ugrow [hc])
  intro n x hx
  have c : Ev (∀ i ∈ s, ContDiffAt ℝ n (fun y => g i (x + r • y)) 0) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (h i hi).cd n hx
  refine JetAt.of_bound .rfl ?_
  filter_upwards [c] with _ c
  exact ⟨by simpa only [Finset.sum_apply] using ContDiffAt.sum c, by
    simpa only [Finset.sum_apply, zoomJet, ← Finset.sum_fn] using jnorm_sum c⟩

lemma pi {κ : Type} [Fintype κ] {g : Hy (V 4 → κ → E)}
    (h : ∀ i, Mass A (fun x => g x i)) : Mass A g := by
  let t : Hy (κ → ℕ → V 4 → ℝ) := fun i n => zoomJet r n (fun x => g x i)
  refine of_size_one (t := fun n x => ∑ i : κ, t i n x)
    (fun n => GBound.lsum (u := fun i => t i n) (fun i _ => (h i).l2 n))
    (fun n x hx => .pi (fun i => ((h i).jet n hx).mono ?_))
  exact .of_le (.of_forall (jnorm_nonneg ..))
    (.of_forall (Finset.single_le_sum (f := fun j => t j n x)
      (fun _ _ => jnorm_nonneg ..) (Finset.mem_univ i)))

end Mass

/-! ## Estimate on the annulus -/

variable {κ : Type} [Fintype κ]
open scoped ContDiff

/-- Support point at the current annular scale. -/
structure Lit (f : Hy (V 4 → κ → ℂ)) (x : Hy (V 4)) : Prop where
  mem : Ev (x ∈ tsupport f)
  size : rad x ≐[subp] 1

structure Sharp (φ : Hy (V 4 → ℝ)) (f : Hy (V 4 → κ → ℂ)) : Prop where
  span {x y : Hy (V 4)} : Lit f x → Lit f y →
    Ev (x 0 = y 0) → dist x y ≲[subp] r ^ (0.49995 : ℝ)
  phase {x : Hy (V 4)} : Lit f x → AllJetAt subp 1 φ x
  wave {x : Hy (V 4)} : Lit f (pixel • x) →
    AllJetAt subp 1 (fun z => osc r (-φ (pixel • z)) • f (pixel • z)) x

structure Spray (s : Hy (Finset ι)) (φ : Hy (ι → V 4 → ℝ)) (f : Hy (ι → V 4 → κ → ℂ)) :
    Prop where
  card : s.card ≐[subp] r ^ (-1.4985 : ℝ)
  packet (i : Hy ι) : Ev (i ∈ s) → Sharp (φ i) (f i)
  separated (i j : Hy ι) : Ev (i ∈ s) → Ev (j ∈ s) → Ev (i ≠ j) →
    ∀ x : Hy (V 4), Lit (f i) x → Lit (f j) x →
      r ^ (0.4998 : ℝ) ≲[subp] ‖fderiv ℝ (φ i - φ j) x‖

namespace Spray

def spill : Set (V 4) := {x | rad x ∈ Ioo (1/256) 1}

private def trim (η : V 4 → ℝ) (k : κ) (f : V 4 → κ → ℂ) (x : V 4) : ℂ :=
  η x • f x k

variable {η : V 4 → ℝ} (hs : tsupport η ⊆ spill)
include hs

omit [Depth] [Fintype κ] in
private lemma lit {k : κ} {f : Hy (V 4 → κ → ℂ)} {x : Hy (V 4)}
    (h : Ev (x ∈ tsupport (trim η k f))) :
    Lit f x := by
  have t : Ev (x ∈ tsupport f ∧ 1/256 < rad x ∧ rad x < 1) := by
    filter_upwards [h] with i h
    refine ⟨?_, hs ((tsupport_smul_subset_left ..) h)⟩
    exact tsupport_comp_subset (g := fun v : κ → ℂ => v k) rfl f
      ((tsupport_smul_subset_right ..) h)
  exact ⟨t.left, by ugrow [t.right]⟩

omit [Zoom] [Depth] [Fintype κ] in
private lemma support (k : κ) (f : V 4 → κ → ℂ) :
    tsupport (trim η k f) ⊆ closedBall 0 1 := by
  intro x hx
  have t := hs ((tsupport_smul_subset_left ..) hx)
  exact mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans t.2.le)

variable [Early] [Slow]
  {s : Hy (Finset ι)} {φ : Hy (ι → V 4 → ℝ)} {f : Hy (ι → V 4 → κ → ℂ)}

omit [Nonempty ι] in
private lemma cloud (he : ContDiff ℝ ∞ η) (h : Spray s φ f) (k : κ) :
    Cloud s φ (fun i => trim η k (f i)) where
  card := h.card
  separated i j hi hj ne x hx hy := h.separated i j hi hj ne x (lit hs hx) (lit hs hy)
  packet i hi := by
    have u := h.packet i hi
    refine ⟨.of_forall (by intro; exact support hs k _),
      fun hx hy => u.span (lit hs hx) (lit hs hy),
      fun hx => u.phase (lit hs hx), ?_⟩
    intro x hx
    have a : Ev (pixel • x ∈ closedBall 0 1) := hx.mono (fun m => support hs k _ m)
    have e : AllJetAt subp 1 (fun z => η (pixel • z)) x :=
      (pixel_smul (.of_le (.of_forall (norm_nonneg _))
        (a.mono mem_closedBall_zero_iff.mp))).comp_left
          (.of_compact (isCompact_closedBall ..) (fun _ _ => he.contDiffAt) a)
    simpa only [one_mul, Pi.smul_apply, smul_eq_mul, envelope, trim, mul_smul_comm]
      using e.smul ((u.wave (lit hs hx)).apply k)

omit hs

theorem average (h : Spray s φ f) :
    Mass (r ^ (1.499 : ℝ)) ((s.card : ℝ)⁻¹ • ∑ i ∈ s, f i) := by
  obtain ⟨η, hd, _, hs, he, _⟩ :=
    Cyl.tile_cutoff ring_compact (U := spill) (isOpen_Ioo.preimage continuous_rad)
      (fun x hx =>
        ⟨lt_of_lt_of_le (by norm_num) hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩)
  suffices m : Mass (r ^ (0.0005 : ℝ)) (∑ i ∈ s, f i) from
    (m.smul _).mono (by tempoR [h.card])
  refine Mass.pi fun k => ?_
  let g : Hy (ι → V 4 → ℂ) := fun i => trim η k (f i)
  have c : Cloud s φ g := cloud hs hd h k
  have m : Mass (r ^ (0.0005 : ℝ)) (∑ i ∈ s, g i) := by
    refine ⟨?_, fun n => (c.jet n).lrestrict⟩
    intro n x _
    have t : Ev (∀ i ∈ s, ContDiff ℝ n (g i)) :=
      ev_forall.mpr fun i => ev_imp.mpr fun hi => (c.packet i hi).cd n
    filter_upwards [t] with _ t
    have u : ContDiff ℝ n (∑ i ∈ s, g i) := by
      simpa only [← Finset.sum_apply] using ContDiff.sum t
    exact u.contDiffAt.comp _ (by fun_prop)
  refine m.congr ?_
  filter_upwards with _ x hx
  filter_upwards [he.filter_mono (nhds_le_nhdsSet hx)] with y ey
  simp [g, trim, ey]

end Spray

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Build.Focus
