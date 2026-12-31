module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.RB.Kernel
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.SolveInnerAPI
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Radiation

Spherical means recover both radiation fields
from an expansion modulo square-integrable and little-o errors. Conversely smooth
incoming radiation is realized using Helmholtz potentials. This gives the required
stationary phase statement too.

Then band control: elementary bandwidth properties, a low-pass estimate in a
slowly-modulated region, and a bandwidth criterion via radiation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.RB

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Ultra.Grow

section

open Set Filter Asymptotics MeasureTheory Ultra
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed
open scoped Real
open Complex (I)

section Error

/-! A periodic function represented at large radii by sphere integrals
of a vanishing + L² error must vanish. -/

private lemma vanishing {f : ℝ → ℝ} {P a : ℝ} (hP : 0 < P) (hc : Continuous f)
    (hp : Function.Periodic f P) (hn : ∀ t, 0 ≤ f t) (hi : IntegrableOn f (Ioi a))
    (t : ℝ) : f t ≤ 0 := by
  by_contra! ht
  have pos := intervalIntegral.integral_pos (lt_add_of_pos_right t hP) hc.continuousOn
    (fun x _ => hn x) ⟨_, left_mem_Icc.mpr (le_add_of_nonneg_right hP.le), ht⟩
  have h := (intervalIntegral_tendsto_integral_Ioi a hi (tendsto_atTop_add_const_right
    atTop P tendsto_id)).sub (intervalIntegral_tendsto_integral_Ioi a hi tendsto_id)
  rw [sub_self] at h
  apply pos.ne'
  exact tendsto_nhds_unique tendsto_const_nhds (h.congr fun s =>
    (intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable ..)
      (hc.intervalIntegrable ..)).trans (hp.intervalIntegral_add_eq s t))

/-- Apply the previous lemma to `max (‖F‖-c) 0`, using `L²` of the error field `e`
to show integrability on a tail. -/
private lemma vanishing_mean {e : V₃ → ℂ} (he : MemLp e 2 volume) (x : V₃)
    {F : ℝ → ℂ} (hc : Continuous F) (hp : Function.Periodic F (2*π))
    (g : ℝ → V₃ → ℂ) (heq : ∀ r : ℝ, 0 < r → F r = ∫ d, g r d ∂σ)
    (s : ℝ → ℝ) (hs : ∀ r : ℝ, 1 ≤ r → |s r| ≤ r)
    (small : ∀ (r : Hy ℝ), Near atTop r → ∀ (d : Hy V₃), Ev (rad d = 1) →
      ‖g r d - s r • e (x + r • d)‖ ≺₀ 1)
    (t : ℝ) : F t = 0 := by
  have l2 : Integrable (fun y => ‖e (x+y)‖^2) :=
    (MemLp.integrable_norm_pow (by simpa using he) (by decide)).comp_add_left x
  let E (r : ℝ) d := ‖e (x + r • d)‖^2
  have slices : ∀ᵐ r ∂(radialLaw 3), Integrable (E r) σ :=
    (Round.polar.integrable_comp_of_integrable l2).prod_right_ae

  suffices H : ∀ ε : ℝ, 0 < ε → ‖F t‖ ≤ (σ).real univ * (ε+ε) by
    have tend : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    apply norm_le_zero_iff.mp
    simpa using ge_of_tendsto
      ((tend.add tend).const_mul ((σ).real univ)) (eventually_mem_nhdsWithin.mono H)
  intro ε hε
  have h : ∀ᶠ r in atTop, ∀ d : V₃, rad d = 1 → ‖g r d - s r • e (x + r • d)‖ ≤ ε :=
    eventually_iff_near.mpr fun r hr => ev_forall.mpr fun d => ev_imp.mpr fun hd => by
      ugrow [small r hr d hd, hε]
  obtain ⟨a, ha, hg⟩ := (eventually_ge_atTop (1:ℝ) |>.and
    (eventually_forall_ge_atTop.mpr h)).exists
  let c := (σ).real univ * (ε+ε)
  let f r := max (‖F r‖-c) 0
  have cf : Continuous f := (hc.norm.sub continuous_const).max continuous_const
  refine sub_nonpos.mp ((le_max_left _ _).trans
    (vanishing (by positivity : 0 < 2*π) cf (hp.comp (fun z => max (‖z‖-c) 0))
      (fun _ => le_max_right ..) (a := a) ?_ t))
  have inc := Ioi_subset_Ioi (zero_le_one.trans ha)
  refine (((polar_integrable l2).mono_set inc).const_mul ε⁻¹).mono' cf.aestronglyMeasurable ?_
  rw [radialLaw, ae_withDensity_iff (by fun_prop)] at slices
  filter_upwards [slices.filter_mono (ae_mono (Measure.restrict_mono inc le_rfl)),
    ae_restrict_mem measurableSet_Ioi] with r hr hr'
  have rp : 0 < r := inc hr'
  have ra := (mem_Ioi.mp hr').le
  have bound := ((hr (by positivity)).const_mul (r^2)).const_mul ε⁻¹
  rw [Real.norm_of_nonneg (show 0 ≤ f r from le_max_right ..), smul_eq_mul]
  refine max_le (sub_le_iff_le_add'.mpr ?_)
    (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ => sq_nonneg _))))
  have ci : c = ∫ _ : V₃, ε+ε ∂σ := by rw [integral_const, smul_eq_mul]
  rw [heq _ rp, ← integral_const_mul, ← integral_const_mul, ci,
    ← integral_add (integrable_const _) bound]
  refine norm_integral_le_of_norm_le ((integrable_const _).add bound) (Round.ae_unit.mono ?_)
  intro d hd
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add_left (hg r ra d hd) _).trans ?_)
  rw [norm_smul, Real.norm_eq_abs]
  refine (add_le_add_right (mul_le_mul_of_nonneg_right (hs r (ha.trans ra)) (norm_nonneg _)) ε).trans ?_
  rw [← mul_pow, add_assoc, add_le_add_iff_left]
  rw [← sub_le_iff_le_add', le_inv_mul_iff₀ hε]
  generalize r * ‖e (x + r • d)‖ = y
  linarith only [sq_nonneg ε, sq_nonneg y, sq_nonneg (ε-y)]

end Error

/-! ## Substitution in shifted means -/

abbrev S : Set V₃ := {d : V₃ | rad d = 1}

lemma rad_delta (x d : V₃) (hd : rad d = 1) {r : ℝ} (hr : 0 < r) :
    (r⁻¹ * (x ⬝ᵥ x) + 2 * (d ⬝ᵥ x)) / (rad (x + r • d) / r + 1)
    = rad (x + r • d) - r := by
  have h := rad_nonneg (x + r • d)
  have e := rad_sq (x + r • d)
  rw [add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    dotProduct_comm x d, ← rad_sq d, hd] at e
  simp only [smul_eq_mul] at e
  field_simp
  linear_combination -e

lemma near_nonzero {x : Hy ℝ} (h : Near (𝓝 1) x) : x ≐ 1 := by
  have := near_nhds_iff.mp h
  simp only [Real.dist_eq] at this
  ugrow [this]

private lemma rad_shift (x : V₃) {r : Hy ℝ} (hr : Near atTop r)
    {d : Hy V₃} (hd : Ev (rad d = 1)) {d₀ : V₃} (hu : rad d₀ = 1)
    (hn : Near (𝓝 d₀) d) :
    let y : Hy V₃ := x + r • d
    Near (cocompact _) y ∧ Near (𝓝 1) (r / rad y) ∧
      Near (𝓝[S] d₀) (dir y) ∧ Near (𝓝 (d₀ ⬝ᵥ x)) (rad y-r) := by
  intro y
  have rp : Ev (0 < r) := hr.eventually (eventually_gt_atTop 0)
  have ri := hr.map tendsto_inv_atTop_zero
  have n : Near (𝓝 d₀) (r⁻¹ • y) := by
    have := (ri.smul (.const x)).add hn
    rw [zero_smul, zero_add] at this
    exact this.congr (rp.mono fun h => by rw [show y = x + r • d from rfl, smul_add, inv_smul_smul₀ h.ne'])
  have f : Near (𝓝 1) (rad y / r) := by
    rw [← hu]
    exact (n.map continuous_rad.continuousAt).congr
      (rp.mono fun h => by rw [rad_smul, abs_of_pos (inv_pos.mpr h), div_eq_inv_mul])
  have g : Near (𝓝 1) (r / rad y) := by simpa using f.inv one_ne_zero
  have l := near_zero.mp ri
  have hy : 1 ≺ ‖y‖ := by ugrow [l, rp, near_nonzero f, rad_cmp y]
  refine ⟨near_cocompact.mpr hy, g, tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · have := g.smul n
    rw [one_smul] at this
    exact this.congr (rp.mono fun h => by rw [dir, smul_smul, div_eq_inv_mul, mul_assoc,
      mul_inv_cancel₀ h.ne', mul_one])
  · have hy' : Ev (‖y‖ ≠ 0) := by ugrow [hy]
    exact hy'.mono fun h => rad_dir (norm_ne_zero_iff.mp h)
  · have p : Near (𝓝 (d₀ ⬝ᵥ x)) (d ⬝ᵥ x) :=
      hn.map (continuous_id'.dotProduct continuous_const).continuousAt
    have := ((ri.mul (.const (x ⬝ᵥ x))).add ((Near.const 2).mul p)).div
      (f.add (.const 1)) (by norm_num)
    rw [zero_mul, zero_add, one_add_one_eq_two, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at this
    exact this.congr ((hd.and rp).mono fun ⟨hd, rp⟩ => rad_delta x _ hd rp)

variable {u e a b : V₃ → ℂ} {k : ℤ}

scoped instance : (cocompact V₃).IsCountablyGenerated := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
  infer_instance

lemma lap_zero (hu : ContDiff ℝ ∞ u) (hh : ∀ x, lap3 u x = 0) (he : MemLp e 2 volume)
    (hr : (fun x => u x - e x) =o[cocompact _] (fun _ => (1 : ℝ))) (x : V₃) :
    u x = 0 := by
  refine (mul_eq_zero.mp (vanishing_mean he x
    (continuous_const (y := (4*π : ℂ)*u x)) (fun _ => rfl)
    (fun r d => u (x + r • d)) ?_
    (fun _ => 1) (fun _ h => by simpa using h) ?_ 0)).resolve_left (by
      exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
  · have h : ContDiff ℝ ∞ (fun z => u (x+z)) := hu.comp (contDiff_const.add contDiff_id)
    intro r hp
    simpa only [spherical, add_zero] using (mean_lap h
      (fun z => by simpa only [add_comm x] using (lap_shift hu x z).trans (hh _)) r hp.ne').symm
  · intro r hp d hd
    simp only [one_smul]
    obtain ⟨_, h₀, hn⟩ := ang_near d hd
    exact little.mp hr _ (rad_shift x hp hd h₀ hn).1

private def plane (k : ℤ) (a : V₃ → ℂ) (x d : V₃) :=
  oscK k (d ⬝ᵥ x) * a d

private lemma plane_int (k) (ha : ContinuousOn a S) (x) :
    Integrable (plane k a x) σ :=
  Round.integrable (((continuous_oscK k).comp
    (continuous_id'.dotProduct continuous_const)).continuousOn.mul ha)

private lemma plane_delta (k : ℤ) (x : V₃)
    (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    {r : Hy ℝ} (hr : Near atTop r) {d : Hy V₃} (hd : Ev (rad d = 1)) :
    let y : Hy V₃ := x + r • d
    ‖r • radWave k a b y -
      (oscK k r * plane k a x d + oscK (-k) r * plane (-k) b x d)‖ ≺ 1 := by
  intro y
  obtain ⟨d₀, h₀, hn⟩ := ang_near d hd
  obtain ⟨_, h, hy, hδ⟩ := rad_shift x hr hd h₀ hn
  have hn' : Near (𝓝[S] d₀) d := tendsto_nhdsWithin_iff.mpr ⟨hn, hd⟩
  have hp : Near (𝓝 (d₀ ⬝ᵥ x)) (d ⬝ᵥ x) :=
    hn.map (continuous_id'.dotProduct continuous_const).continuousAt
  have hh (k) (a) (ha : ContinuousOn a S) :
      ‖(r / rad y) • (oscK k (rad y) * a (dir y)) - oscK k r * plane k a x d‖ ≺ 1 := by
    have near := (h.smul ((hδ.map (continuous_oscK k).continuousAt).mul
      (hy.map (ha _ h₀)))).sub ((hp.map (continuous_oscK k).continuousAt).mul (hn'.map (ha _ h₀)))
    rw [one_smul, sub_self] at near
    let z : Hy ℂ := (r / rad y) • (oscK k (rad y - r) * a (dir y)) - plane k a x d
    have hz : ‖z‖ ≺ 1 := near_zero.mp near
    have he : Ev (‖z‖ = ‖(r / rad y) • (oscK k (rad y) * a (dir y)) -
        oscK k r * plane k a x d‖) := .of_forall (by
      intro _
      calc
        _ = ‖oscK k r * z‖ := by simp
        _ = _ := by rw [show z = _ - _ from rfl, mul_sub, mul_smul_comm,
          ← mul_assoc, ← oscK_add, add_sub_cancel])
    ugrow [he, hz]
  rw [← near_zero, ← add_zero (0:ℂ)]
  refine ((near_zero.mpr (hh k a ha)).add (near_zero.mpr (hh (-k) b hb))).congr ?_
  exact .of_forall (by
    intro _
    rw [sub_add_sub_comm, ← smul_add, radWave, Complex.real_smul, Complex.real_smul,
      Complex.ofReal_div]; ring)

private lemma coefficients {k : ℤ} (hk : k ≠ 0) (p q : ℂ)
    (h : ∀ t, oscK k t * p - oscK (-k) t * q = 0) : p = 0 ∧ q = 0 := by
  have : p = q := by simpa [sub_eq_zero] using h 0
  subst q
  have h0 := (((hasDerivAt_oscK k 0).mul_const p).sub
    ((hasDerivAt_oscK (-k) 0).mul_const p)).unique
      ((hasDerivAt_const (0:ℝ) (0:ℂ)).congr_of_eventuallyEq (.of_forall h))
  simp at h0
  have := h0.resolve_left hk
  exact ⟨this, this⟩

/-- Center the spherical mean formula at `x`. At large r, substitute the wave
expansion into it and use the radius shift asymptotic (`rad_shift`). The
resulting approximate relation is exact by periodicity (`vanishing_mean`);
compare oscillatory coefficients. -/
private lemma mean_repr (hk : k ≠ 0) (hu : ContDiff ℝ ∞ u)
    (hh : ∀ x, helm k u x = 0) (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (he : MemLp e 2 volume)
    (hr : (fun x => u x - radWave k a b x - e x) =o[cocompact _] (fun x => (rad x)⁻¹)) (x : V₃) :
    let c := (4*π * u x) / (2 * (I*k))
    c - ∫ d, plane k a x d ∂σ = 0 ∧
      c + ∫ d, plane (-k) b x d ∂σ = 0 := by
  intro c
  apply coefficients hk
  refine vanishing_mean he x
    (((continuous_oscK _).mul continuous_const).sub
      ((continuous_oscK _).mul continuous_const))
    (fun t => by rw [periodic_oscK k t, periodic_oscK (-k) t])
    (fun r d => r • u (x+r • d) - (oscK k r * plane k a x d +
      oscK (-k) r * plane (-k) b x d)) ?_ (fun x => x)
    (fun _ h => le_of_eq (abs_of_pos (zero_lt_one.trans_le h))) ?_
  · intro r _
    have sm : ContDiff ℝ ∞ (fun z => u (x+z)) := hu.comp (contDiff_const.add contDiff_id)
    have m : r • (∫ d, u (x+r • d) ∂σ) = (oscK k r - oscK (-k) r) * c := by
      have hm := mean_wave sm (k := k) (fun z => by
        simpa only [add_comm x] using (helm_shift k hu x z).trans (hh _)) r
      rw [add_zero] at hm
      unfold c
      rw [← mul_div_assoc, ← hm, mul_div_cancel_left₀ _ (mul_ne_zero
        (by norm_num) (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)))]
      rfl
    have a1 := (plane_int k ha x).const_mul (oscK k r)
    have b1 := (plane_int (-k) hb x).const_mul (oscK (-k) r)
    rw [integral_sub,
      integral_add a1 b1, integral_const_mul, integral_const_mul, integral_smul, m]
    ring
    · exact (spherical_integrable sm.continuous r).smul r
    · exact a1.add b1
  · intro r hp d hd
    obtain ⟨_, h₀, hn⟩ := ang_near d hd
    obtain ⟨hy, h, _⟩ := rad_shift x hp hd h₀ hn
    let y : Hy V₃ := x + r • d
    have hv : ‖r • (u y - radWave k a b y - e y)‖ ≺ 1 := by
      simp only [norm_smul, Real.norm_eq_abs]
      ugrow [near_nonzero h, little.mp hr y hy]
    have hsum := (near_zero.mpr hv).add
      (near_zero.mpr (plane_delta k x ha hb hp hd))
    rw [zero_add] at hsum
    apply StrictBound.little
    exact near_zero.mp (hsum.congr (.of_forall (by intro _; rw [smul_sub, smul_sub]; abel)))

/-! ## Fourier prescription and injectivity -/

open scoped SchwartzMap FourierTransform

private lemma sphere_schwartz (hp : ∀ d, rad d = 1 → ContDiffAt ℝ ∞ a d) :
    ∃ g : 𝓢(V₃, ℂ), ∀ d, rad d = 1 → g d = a d := by
  obtain ⟨w, hw, _, hc, _, hone⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (show Ioo (1/2 : ℝ) 2 ∈ 𝓝 1 from Ioo_mem_nhds (by norm_num) (by norm_num))
  let g (d : V₃) := w (rad d) • a (dir d)
  have bounds d (hd : g d ≠ 0) : rad d ∈ Ioo (1/2) 2 :=
    hw (subset_tsupport w (show w (rad d) ≠ 0 from fun h => hd (by simp [g, h])))
  have compact : HasCompactSupport g := .of_support_subset_isCompact
    (isCompact_rad_le 2) (fun d hd => (bounds d hd).2.le)
  have smooth : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.mpr fun d => ?_
    rcases eq_or_ne d 0 with rfl | h
    · refine (contDiffAt_const (c:=0)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_rad.continuousAt.eventually
        (gt_mem_nhds (show rad (0 : V₃) < 1/2 by norm_num))] with d hd
      exact not_not.mp fun h => (bounds d h).1.not_gt hd
    · exact (hc.contDiffAt.comp d (contDiffAt_rad h)).smul
        ((hp _ (rad_dir h)).comp d (contDiffAt_dir h))
  refine ⟨compact.toSchwartzMap smooth, fun d h => ?_⟩
  show g d = _
  simp [g, dir, h, hone]

private theorem prescribe (hk : k ≠ 0) (hp : ∀ d, rad d = 1 → ContDiffAt ℝ ∞ a d) :
    ∃ f : 𝓢(V₃, ℂ), ∀ d, rad d = 1 → (∫ y, oscK k (d ⬝ᵥ y) * f y) = a d := by
  obtain ⟨g, hg⟩ := sphere_schwartz hp
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  let u := Units.mk0 ((k : ℝ)/(-2*π)) (div_ne_zero
    (by exact_mod_cast hk) (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  let L := u • e
  let G := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L.symm g
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e (𝓕⁻ G), fun d h => ?_⟩
  have t : 𝓕 (𝓕⁻ G) (L d) = a d := by
    rw [FourierTransform.fourier_fourierInv_eq]
    change g (L.symm (L d)) = _
    rw [L.symm_apply_apply, hg d h]
  have mp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp _
  rw [← t, SchwartzMap.fourier_coe, Real.fourier_eq',
    ← mp.integral_comp e.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul]
  refine congrArg (· * (𝓕⁻ G) (e y)) ?_
  have : inner ℝ (e y) (L d) = k/(-2*π) * (d ⬝ᵥ y) := by
    change inner ℝ (e y) (((k : ℝ)/(-2*π)) • e d) = _
    rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  rw [this, ← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
  rw [oscK, Complex.ofReal_mul, Complex.ofReal_intCast]
  exact congrArg Complex.exp (by ring)

/-- Fourier uniqueness on the sphere: if zero against plane waves, then by
`prescribe` also zero against arbitrary smooth tests. -/
private lemma plane_unique (hk : k ≠ 0) (ha : ContinuousOn a S)
    (hz : ∀ x, ∫ d, plane k a x d ∂σ = 0)
    {d : V₃} (hd : rad d = 1) : a d = 0 := by
  have ia := Round.integrable ha
  suffices h : ∀ᵐ x ∂σ, a x = 0 by
    by_contra ne
    obtain ⟨U, hU, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (show {x | a x ≠ 0} ∈ 𝓝[S] d from (ha d hd) (isOpen_ne.mem_nhds ne))
    refine (Round.area_nhds_pos hd hU).ne' (measure_mono_null ?_ (ae_iff.mp (Round.ae_unit.and h)))
    exact fun x hx h' => hs ⟨hx, h'.1⟩ h'.2
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero ia.locallyIntegrable ?_
  intro g hc _
  obtain ⟨f, hf⟩ := prescribe hk (a := fun d => (g d : ℂ)) (fun d _ =>
    (Complex.ofRealCLM.contDiff.comp hc).contDiffAt)
  calc
    _ = ∫ d, ∫ x, plane k a x d * f x ∂volume ∂σ := by
      refine integral_congr_ae (Round.ae_unit.mono fun d hd => ?_)
      dsimp only
      rw [Complex.real_smul, ← hf d hd, ← integral_mul_const]
      simp only [plane, mul_right_comm _ (a d)]
    _ = 0 := by
      rw [integral_integral_swap]
      · simp [integral_mul_const, hz]
      · refine (ia.mul_prod f.integrable).mono
          ((((continuous_oscK k).comp (continuous_fst.dotProduct continuous_snd)).aestronglyMeasurable.mul
            ia.aestronglyMeasurable.comp_fst).mul f.continuous.aestronglyMeasurable.comp_snd)
          (.of_forall fun p => by simp [Function.uncurry, plane])

private lemma reflect (k : ℤ) (a : V₃ → ℂ) (x : V₃) :
    ∫ d, plane k a x d ∂σ = ∫ d, plane (-k) (fun d => a (-d)) x d ∂σ := by
  have mp : MeasurePreserving (fun d => -d) σ σ :=
    Round.orthogonal (-LinearMap.id) fun d => rad_neg d
  rw [← mp.integral_comp (Homeomorph.neg _).measurableEmbedding (plane k a x)]
  simp only [plane, neg_dotProduct, oscK_neg]

private lemma representation (hk : k ≠ 0) (hu : ContDiff ℝ ∞ u)
    (hh : ∀ x, helm k u x = 0) (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (he : MemLp e 2 volume)
    (hr : (fun x => u x - radWave k a b x - e x) =o[cocompact _] (fun x => (rad x)⁻¹)) :
    (∀ d, rad d = 1 → b d = -a (-d)) ∧
    ∀ x, u x = planeWave k (fun d => ((k : ℂ) * I / (2*π)) * a (-d)) x := by
  have H := mean_repr hk hu hh ha hb he hr
  have ha' : ContinuousOn (fun d => a (-d)) S :=
    ha.comp continuous_neg.continuousOn fun d h => (rad_neg d).trans h
  constructor
  · intro d hd
    rw [← add_eq_zero_iff_eq_neg]
    exact plane_unique (neg_ne_zero.mpr hk) (hb.add ha') (fun x => by
      simp only [plane, Pi.add_apply, mul_add]
      change ∫ d, plane (-k) b x d + plane (-k) (fun d => a (-d)) x d ∂σ = 0
      rw [integral_add (plane_int _ hb x) (plane_int _ ha' x), ← reflect, add_comm,
        ← sub_eq_zero.mp (H x).1]
      exact (H x).2) hd
  · intro x
    let c := (k : ℂ) * I / (2*π)
    calc
      _ = c * ((4*π*u x)/(2*(I*k))) := by
        have pk : (k : ℂ) ≠ 0 := by exact_mod_cast hk
        have pp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        dsimp [c]; field_simp; ring
      _ = _ := by
        rw [sub_eq_zero.mp (H x).1, reflect, ← integral_const_mul]
        simp only [planeWave, plane, mul_left_comm c]
        rfl

/-! ## Realization by potential difference -/

lemma schwartz_decay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : 𝓢(E, ℂ))
    {x : Hy E} (hx : 1 ≺ ‖x‖) (n : ℕ) : jnorm n f x ≺[Bgt ‖x‖] 1 := by
  have h (i : ℕ) : ‖iteratedFDeriv ℝ i f x‖ ≺[Bgt ‖x‖] 1 := by
    refine negligible_decay hx fun k => ?_
    obtain ⟨C, hC⟩ := f.decay' k i
    have e : Ev (‖x‖ ^ k * ‖iteratedFDeriv ℝ i f x‖ ≤ C) := .of_forall (hC _)
    have p : Ev (0 ≤ ‖x‖ ^ k) := .of_forall (pow_nonneg (norm_nonneg _) k)
    ugrow [p, e]
  induction n with
  | zero => simpa [jnorm_zero] using h 0
  | succ n ih =>
    simp only [jnorm_succ]
    have e : Ev (jnorm n f x ≤ ‖iteratedFDeriv ℝ (n+1) f x‖ ∨
        ‖iteratedFDeriv ℝ (n+1) f x‖ ≤ jnorm n f x) := .of_forall (le_total _ _)
    rcases ev_or.mp e with e|e
    · ugrow [h (n+1), e.mono (fun h => max_eq_right h)]
    · ugrow [ih, e.mono (fun h => max_eq_left h)]

lemma source_schwartz (f : 𝓢(V₃, ℂ)) : Source (fun p => f p.2) where
  smooth := f.smooth'.comp contDiff_snd
  tiny t ht y hy n := by
    obtain ⟨s, hs, j⟩ := jet_tiny
      (fun i => .of_forall (contDiffAt_infty.mp f.smooth'.contDiffAt i))
      (schwartz_decay f hy)
    have hty : ‖(t, y)‖ ≲[Bgt ‖y‖] 1 := by vgrow [ht, spend ‖y‖]
    have h := ((AllJetAt.id hty).snd.comp_left j n).bound
    ugrow [h, hs]

lemma sharpen_far (k : ℤ) {B : ℝ × V₃ → ℂ} (hc : ContDiff ℝ ∞ B)
    (hB : ∀ d, rad d = 1 → B (0, d) = a d)
    (hu : ∀ r : ℝ, 0 < r → ∀ d, rad d = 1 →
      u (r • d) = r⁻¹ • (oscK k r * B (r⁻¹, d))) :
    (fun x => u x - oscK k (rad x) * a (dir x) / rad x)
      =O[cocompact _] (fun x => (rad x ^ 2)⁻¹) := by
  rw [big]
  intro x hx
  rw [near_cocompact] at hx
  have h : 1 ≺ rad x := by ugrow [hx, rad_cmp x]
  have hx0 : Ev (x ≠ 0) := (show Ev (‖x‖ ≠ 0) by ugrow [hx]).mono norm_ne_zero_iff.mp
  let p : Hy (ℝ × V₃) := (0, dir x)
  let q : Hy (ℝ × V₃) := ((rad x)⁻¹, dir x)
  have d : ‖dir x‖ ≲ 1 :=
    let ⟨_, _, hn⟩ := ang_near (dir x) (hx0.mono rad_dir)
    small hn
  have pp : ‖p‖ ≲ 1 := by unfold p; vgrow [d]
  have pq : ‖q-p‖ ≲ (rad x)⁻¹ := by
    simp [p, q]; ugrow []
  have delta : ‖B q-B p‖ ≲ 1 * ‖q-p‖ := by
    refine mvt fun z hz => ⟨.of_forall (hc.differentiable (by simp) _), ?_⟩
    have hz' : ‖(z-p)+p‖ ≲ 1 := by vgrow [hz, pp, h, pq]
    simp only [sub_add_cancel] at hz'
    obtain ⟨_, hn⟩ := finite_near hz'
    exact small (hn.map (hc.continuous_fderiv (by simp)).continuousAt)
  have e : Ev (‖u x - oscK k (rad x) * a (dir x) / rad x‖ =
      |(rad x)⁻¹| * ‖B q-B p‖) := by
    filter_upwards [hx0] with i hx0
    have hm := hu (rad x) ((rad_nonneg x).lt_of_ne (Ne.symm (rad_eq_zero.not.mpr hx0)))
      (dir x) (rad_dir hx0)
    rw [rad_smul_dir] at hm
    rw [hm, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul, ← hB _ (rad_dir hx0),
      ← mul_sub, ← mul_sub, norm_mul, norm_mul]
    simp [p, q]
  ugrow [e, pq, delta]

/-- The difference of the two potentials, for a suitable source. -/
private theorem realize (hk : k ≠ 0) (ha : ∀ d, rad d = 1 → ContDiffAt ℝ ∞ a d) :
    ∃ u : V₃ → ℂ, ContDiff ℝ ∞ u ∧ (∀ x, helm k u x = 0) ∧
      (fun x => u x - radWave k a (fun d => -a (-d)) x)
        =O[cocompact _] (fun x => (rad x ^ 2)⁻¹) := by
  obtain ⟨f, hf⟩ := prescribe (neg_ne_zero.mpr hk) (a := fun d => cK⁻¹ * a d)
    (fun d h => contDiffAt_const.mul (ha d h))
  have h := source_schwartz f
  let v (k) x := potential k (fun p => f p.2) (0, x)
  have s k : ContDiff ℝ ∞ (v k) := (potential_smooth k h).comp
    (contDiff_const.prodMk contDiff_id)
  refine ⟨v (-k) - v k, (s _).sub (s _), fun x => ?_, ?_⟩
  · have h₁ : helm k (v (-k)) x = f x := by
      simpa [helm, v] using helm_potential (-k) h 0 x
    have h₂ : helm k (v k) x = f x := helm_potential k h 0 x
    rw [helm_sub k (s _) (s _), h₁, h₂, sub_self]
  have aux (k : ℤ) (q : V₃ → ℂ)
      (hq : ∀ d, rad d = 1 → (∫ y, oscK k (d ⬝ᵥ y) * f y) = cK⁻¹ * q d) :
      (fun x => v k x - oscK (-k) (rad x) * q (dir x) / rad x)
        =O[cocompact _] (fun x => (rad x ^ 2)⁻¹) := by
    obtain ⟨B, hc, hB, hv⟩ := potential_far k h
    refine sharpen_far (-k) (B := fun p => B (p.1, 0, p.2))
      (hc.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
      (fun d hd => ?_) (hv 0)
    have np : cK ≠ 0 := neg_ne_zero.mpr (inv_ne_zero
      (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)))
    rw [hB 0 _ hd, hq d hd, mul_inv_cancel_left₀ np]
  have h₁ := aux (-k) a hf
  simp only [neg_neg] at h₁
  have h₂ := aux k (fun d => a (-d)) (fun d hd => by
    rw [← hf (-d) ((rad_neg d).trans hd)]
    simp only [neg_dotProduct, oscK_neg, neg_neg])
  refine (h₁.sub h₂).congr_left (fun x => ?_)
  rw [radWave, mul_neg, ← sub_eq_add_neg, sub_div, Pi.sub_apply]
  abel

theorem radiation : Radiation where
  repr hk := representation hk
  outgoing_zero hk u b e hu hh hb he hr := by
    obtain ⟨h, g⟩ := representation hk hu hh (a := fun _ => 0)
      continuousOn_const hb he (by simpa [radWave])
    exact ⟨fun d hd => by simpa using h d hd, fun x => by rw [g]; simp [planeWave]⟩
  lap_zero := lap_zero
  planeWave_rad {k} hk p hp := by
    intro a
    have ha d (hd : rad d = 1) : ContDiffAt ℝ ∞ a d := contDiffAt_const.mul
      ((hp _ ((rad_neg d).trans hd)).comp d contDiffAt_id.neg)
    have ca : ContinuousOn a S := fun d h => (ha d h).continuousAt.continuousWithinAt
    obtain ⟨u, hu, hh, hr⟩ := realize hk ha
    have little_r : (fun x : V₃ => (rad x ^ 2)⁻¹) =o[cocompact _] (fun x => (rad x)⁻¹) :=
      little.mpr fun x hx => by
        simp only [Real.norm_eq_abs]
        ugrow [near_cocompact.mp hx, rad_cmp x]
    have cb : ContinuousOn (fun d => -a (-d)) S :=
      (ca.comp continuous_neg.continuousOn (fun d hd => (rad_neg d).trans hd)).neg
    obtain ⟨_, g⟩ := representation hk hu hh ca cb (e:=0) MemLp.zero
      (by simpa using hr.trans_isLittleO little_r)
    have eq : (fun d => ((k : ℂ) * I / (2 * π)) * a (-d)) = p := by
      funext d
      simp only [a, neg_neg]
      have pk : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have pp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
      simp [Complex.I_sq]
    rw [eq] at g
    simpa only [g] using hr

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Polar.RB.radiation

end

/-! # Band control -/

open Set Filter MeasureTheory Ultra
open scoped FastInstances FastInstances.Normed
open scoped ContDiff Topology SchwartzMap FourierTransform Real
open Complex (I)

variable {f g m n : ℝ → ℂ} {δ ε : ℝ}

/-! ## Integrability tests -/

lemma integrable_fast {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] {ν : Measure E} [ν.IsAddHaarMeasure]
    {f : E → F} (hc : Continuous f)
    (h : ∀ x : Hy E, 1 ≺ ‖x‖ → ‖f x‖ ≺[Bgt ‖x‖] 1) :
    Integrable f ν := by
  refine integrable_test hc.aestronglyMeasurable integrable_wt fun x => ?_
  rcases fin_cases x with ⟨_, hx⟩|hx
  · have e : wt x ≐[.base] 1 := wt_same (by ugrow [small hx])
    ugrow [e, small (hx.map hc.continuousAt)]
  · ugrow [h x hx, wt_same (spend ‖x‖)]

def pass (m f : ℝ → ℂ) := ∫ s, 𝓕 m s * f s

def low_kernel (hm : LowPass δ m) : 𝓢(ℝ, ℂ) := 𝓕 (hm.compact.toSchwartzMap hm.smooth)

lemma ker_eq (hm : LowPass δ m) : 𝓕 m = ⇑(low_kernel hm) :=
  (SchwartzMap.fourier_coe (hm.compact.toSchwartzMap hm.smooth)).symm

lemma ker_cont (hm : LowPass δ m) : Continuous (𝓕 m) :=
  (ker_eq hm).symm ▸ (low_kernel hm).continuous

lemma ker_bound (hm : LowPass δ m) (x : Hy ℝ) : ‖𝓕 m x‖ ≲ 1 := by
  rw [ker_eq hm]
  have h : Ev (‖(low_kernel hm) x‖ ≤ _) :=
    .of_forall ((low_kernel hm).norm_le_seminorm ℝ _)
  ugrow [h]

lemma ker_tiny (hm : LowPass δ m) {x : Hy ℝ} (hx : 1 ≺ ‖x‖) :
    ‖𝓕 m x‖ ≺[Bgt ‖x‖] 1 := by
  rw [ker_eq hm]
  simpa only [jnorm_zero] using schwartz_decay (low_kernel hm) hx 0

lemma ker_integrable (hm : LowPass δ m) (hc : Continuous f)
    (hf : ∀ x : Hy ℝ, 1 ≺ ‖x‖ → ‖f x‖ ≲[Bgt ‖x‖] 1) :
    Integrable (fun x => 𝓕 m x * f x) :=
  integrable_fast ((ker_cont hm).mul hc) (fun x hx => by
    simp only [norm_mul]
    ugrow [ker_tiny hm hx, hf x hx])

private lemma band_cost (hf : Band1 δ f) {b : Budget} {x : Hy ℝ} (hx : x ≲[b] 1) :
    ‖f x‖ ≲[b] 1 := by
  obtain ⟨n, C, h⟩ := hf.growth
  have e : Ev (‖f x‖ ≤ C * (1 + |x|)^n) := .of_forall (h _)
  have p : (1 + |x|)^n ≲[b] 1 := bpow (by ugrow [hx]) n
  ugrow [e, p]

private lemma band_integrable (hf : Band1 δ f) (hm : LowPass ε m) (t : ℝ) :
    Integrable (fun x => 𝓕 m x * f (t+x)) :=
  ker_integrable hm (hf.continuous.comp (continuous_const.add continuous_id'))
    (fun x _ => band_cost hf (by ugrow [spend ‖x‖]))

/-! ## Moment cancellation -/

def ch (x s : ℝ) := oscK 1 (2 * π * x * s)

@[simp] lemma ch_abs (x s) : ‖ch x s‖ = 1 := by simp [ch]

lemma ch_cont {X : Type} [TopologicalSpace X] {x s : X → ℝ}
    (hx : Continuous x) (hs : Continuous s) :
    Continuous (fun a => ch (x a) (s a)) :=
  (continuous_oscK 1).comp ((continuous_const.mul hx).mul hs)

lemma ch_neg (x s) : star (ch x s) = ch (-x) s := by
  simp [ch, oscK, map_ofNat, ← Complex.exp_conj]

lemma fourier_ch (m : ℝ → ℂ) (s : ℝ) : 𝓕 m s = ∫ x, ch (-x) s * m x := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  simp only [ch, oscK, Real.inner_apply, smul_eq_mul]
  push_cast
  ring_nf

lemma pass_ch (hm : LowPass δ m) (x : ℝ) : pass m (ch x) = m x := by
  have i : 𝓕⁻ (𝓕 m) x = m x := by
    rw [ker_eq hm, ← SchwartzMap.fourierInv_coe, low_kernel, FourierTransform.fourierInv_fourier_eq]
    rfl
  rw [← i, Real.fourierInv_eq']
  unfold pass
  apply integral_congr_ae
  filter_upwards with s
  simp only [ch, oscK, Real.inner_apply, smul_eq_mul]
  push_cast
  ring_nf

private def zeta : ℂ := I * (2 * π)

def mon (n : ℕ) (x s : ℝ) := ch x s * (s:ℂ)^n

private lemma mon_der (n : ℕ) (s x : ℝ) :
    HasDerivAt (fun y => mon n y s) (zeta * mon (n+1) x s) x := by
  have h := ((hasDerivAt_oscK 1 _).scomp x
    (((hasDerivAt_id' x).const_mul (2 * π)).mul_const s)).mul_const ((s : ℂ)^n)
  refine h.congr_deriv ?_
  rw [Complex.real_smul]
  unfold zeta mon ch
  push_cast
  ring

@[simp] lemma mon_abs (n) (x s) : ‖mon n x s‖ = |s|^n := by simp [mon]

lemma ker_mon_int (hm : LowPass δ m) (n : ℕ) (x : ℝ) :
    Integrable (fun s => 𝓕 m s * mon n x s) := by
  refine ker_integrable hm ((ch_cont continuous_const continuous_id').mul
    (Complex.continuous_ofReal.pow n)) ?_
  intro y _
  simp only [mon_abs]
  exact bpow (spend ‖y‖) _

private lemma pass_mon_der (hm : LowPass δ m) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => pass m (mon n y)) (zeta * pass m (mon (n+1) x)) x := by
  have i := (ker_mon_int hm (n+1) x).const_mul zeta
  unfold pass
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun y s => zeta * (𝓕 m s * mon (n+1) y s)) univ_mem
    (.of_forall fun y => (ker_mon_int hm n y).aestronglyMeasurable)
    (ker_mon_int hm n x) i.aestronglyMeasurable ?_ i.norm ?_).2
  · exact .of_forall fun s y _ => by simp only [norm_mul, mon_abs, le_rfl]
  · exact .of_forall fun s y _ => ((mon_der n s y).const_mul _).congr_deriv (mul_left_comm ..)

lemma pass_mon (hm : LowPass δ m) {x : ℝ} {c : ℂ}
    (h : m =ᶠ[𝓝 x] fun _ => c) (n : ℕ) :
    pass m (mon n x) = if n=0 then c else 0 := by
  induction n generalizing x with
  | zero =>
    rw [show mon 0 x = ch x by ext s : 1; simp [mon], pass_ch hm, h.eq_of_nhds, ite_eq_left rfl]
  | succ n ih =>
    rw [ite_eq_right n.succ_ne_zero]
    have eq := (pass_mon_der hm n x).unique
      ((hasDerivAt_const x (if n=0 then c else 0)).congr_of_eventuallyEq
        (h.eventually_nhds.mono fun _ he => ih he))
    exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero Complex.I_ne_zero
      (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)))

lemma low_one (hm : LowPass δ m) {x : ℝ} (hx : |x| ≤ δ) :
    m =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨ε, he, h⟩ := hm.one
  exact (continuous_abs.continuousAt.eventually
    (gt_mem_nhds (hx.trans_lt he))).mono h

lemma low_integral (hm : LowPass 0 m) : ∫ s, 𝓕 m s = 1 := by
  simpa [pass, ch, (low_one hm (x := 0) (by simp)).eq_of_nhds] using pass_ch hm 0

lemma low_exists (hδ : 0 ≤ δ) (h : δ < ε) :
    ∃ m, LowPass δ m ∧ ∀ x, m x ≠ 0 → |x| < ε := by
  obtain ⟨r, hr, h'⟩ := exists_between h
  let w : ContDiffBump (0 : ℝ) := ⟨r, ε, hδ.trans_lt hr, h'⟩
  refine ⟨_, ⟨Complex.ofRealCLM.contDiff.comp w.contDiff,
    w.hasCompactSupport.comp_left (map_zero _), r, hr, ?_⟩, ?_⟩
  · intro x hx
    have : x ∈ Metric.closedBall 0 w.rIn := by simpa using hx.le
    simp [w.one_of_mem_closedBall this]
  · intro x hx
    have h : w x ≠ 0 := by simpa using hx
    change x ∈ Function.support w at h
    rw [w.support_eq] at h
    simpa using h

/-! ## Bandwidth of a product -/

private lemma shift (m : ℝ → ℂ) (y s : ℝ) :
    𝓕 (fun x => m (x+y)) s = 𝓕 m s * ch y s := by
  rw [fourier_ch, fourier_ch, ← integral_mul_const,
    ← integral_add_right_eq_self (fun x => ch (-x) s * m x * ch y s) y]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [mul_right_comm _ (m (x+y))]
  unfold ch
  rw [← oscK_add, show 2*π*(-(x+y))*s + 2*π*y*s = 2*π*(-x)*s by ring]

private lemma modulate (hg : Band1 ε g) (hm : LowPass δ m)
    {r : ℝ} (hr : ∀ v, |v| < r → m v = 1)
    (t x : ℝ) (hx : |x| < r - ε) :
    ∫ s, (𝓕 m s * ch x s) * g (t+s) = g t := by
  simp_rw [← shift]
  refine hg.fixed ⟨hm.smooth.comp (contDiff_id.add contDiff_const),
    hm.compact.comp_homeomorph (Homeomorph.addRight x), r - |x|, by linarith, ?_⟩ t
  intro y hy
  exact hr _ ((abs_add_le ..).trans_lt (lt_sub_iff_add_lt.mp hy))

/-- Multiply `g` by a low-pass kernel, a superposition of exponentials. It too
satisfies a bandwidth bound. -/
private lemma superpose (hg : Band1 ε g) (hm : LowPass (δ+ε) m)
    (hn : LowPass δ n) (r : ℝ) (hr : ∀ v, |v| < r → m v = 1)
    (hs : ∀ x, n x ≠ 0 → |x| < r - ε) (t y : ℝ) :
    ∫ s, (𝓕 m s * g (t+s)) * 𝓕 n (y-s) = g t * 𝓕 n y := by
  let h s := 𝓕 m s * g (t+s)
  simp_rw [fourier_ch n, ← integral_const_mul]
  rw [integral_integral_swap]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rcases eq_or_ne (n x) 0 with e|e
    · simp [e]
    rw [← modulate hg hm hr t x (hs x e), ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun s => ?_)
    have : ch (-x) (y-s) = ch x s * ch (-x) y := by
      unfold ch
      rw [← oscK_add]; congr 1; ring
    dsimp only
    rw [this]
    ring
  · have hc : Continuous h := (ker_cont hm).mul (hg.continuous.comp (continuous_const.add continuous_id'))
    have nc := hn.smooth.continuous
    refine ((band_integrable hg hm t).mul_prod (nc.integrable_of_hasCompactSupport hn.compact)).mono
      ((hc.comp continuous_fst).mul ((ch_cont continuous_snd.neg
        (continuous_const.sub continuous_fst)).mul (nc.comp continuous_snd))).aestronglyMeasurable ?_
    exact .of_forall fun p => by simp [Function.uncurry]

private lemma ker_smaller (hm : LowPass δ m) {a x : Hy ℝ}
    (ha : 1 ≺ a) (hx : a ≲ x) : ‖𝓕 m x‖ ≺[Bgt a] 1 := by
  have b := bgt_le (show a ≲[Bgt ‖x‖] 1 by ugrow [hx, spend ‖x‖])
  ugrow [b, ker_tiny hm (show 1 ≺ ‖x‖ by ugrow [ha, hx])]

/-- The double integrand decays rapidly by considering the larger kernel argument. -/
private lemma pair_integrable (hf : Band1 δ f) (hg : Band1 ε g)
    (hm : LowPass (δ+ε) m) (hn : LowPass δ n) (t : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      (𝓕 m p.1 * g (t+p.1)) * 𝓕 n (p.2-p.1) * f (t+p.2)) := by
  refine integrable_fast ((((ker_cont hm).comp continuous_fst).mul
    (hg.continuous.comp (continuous_const.add continuous_fst))).mul
    ((ker_cont hn).comp (continuous_snd.sub continuous_fst)) |>.mul
    (hf.continuous.comp (continuous_const.add continuous_snd))) ?_
  intro p hp
  have h₁ : t + p.1 ≲[Bgt ‖p‖] 1 := by vgrow [spend ‖p‖]
  have h₂ : t + p.2 ≲[Bgt ‖p‖] 1 := by vgrow [spend ‖p‖]
  have le : Ev (‖(p.1, p.2-p.1+p.1)‖ = ‖p‖) := .of_forall (by intro _; simp)
  simp only [norm_mul]
  rcases bound_total p.1 (p.2-p.1) with h|h
  · have l : ‖p‖ ≲ (p.2-p.1) := by vgrow [le, h]
    ugrow [ker_smaller hn hp l, ker_bound hm p.1, band_cost hf h₂, band_cost hg h₁]
  · have l : ‖p‖ ≲ p.1 := by vgrow [le, h]
    ugrow [ker_smaller hm hp l, ker_bound hn (p.2-p.1), band_cost hf h₂, band_cost hg h₁]

/-- For bandwidth of the product, write `f` as low-pass of `f`, so we can use
`superpose` inside the integral. -/
private lemma mul_band (hf : Band1 δ f) (hg : Band1 ε g) :
    Band1 (δ+ε) (fun s => f s * g s) where
  nonneg := add_nonneg hf.nonneg hg.nonneg
  continuous := hf.continuous.mul hg.continuous
  growth := polynomial_growth (fun x => by
    simp only [norm_mul]
    have h : x ≲[Bgt ‖x‖] 1 := by ugrow [spend ‖x‖]
    vgrow [band_cost hf h, band_cost hg h])
  fixed {m} hm t := by
    obtain ⟨r, rmin, hr⟩ := hm.one
    obtain ⟨n, hn, hs⟩ := low_exists hf.nonneg (lt_sub_iff_add_lt.mpr rmin)
    calc
      _ = ∫ s, ∫ y, (𝓕 m s * g (t+s)) * 𝓕 n (y-s) * f (t+y) := by
        refine integral_congr_ae (.of_forall fun s => ?_)
        dsimp only
        rw [← integral_add_left_eq_self _ s]
        simp only [add_sub_cancel_left, ← add_assoc, mul_assoc (𝓕 m s * _)]
        rw [integral_const_mul, hf.fixed hn]
        ring
      _ = _ := by
        rw [integral_integral_swap]
        · simp_rw [integral_mul_const, superpose hg hm hn r hr hs, mul_assoc,
            integral_const_mul, hf.fixed hn]
          exact mul_comm _ _
        exact pair_integrable hf hg hm hn t

private lemma star_band (hf : Band1 δ f) : Band1 δ (fun x => star (f x)) where
  nonneg := hf.nonneg
  continuous := hf.continuous.star
  growth := by simpa only [norm_star] using hf.growth
  fixed {m} hm t := by
    let n x := star (m (-x))
    obtain ⟨ε, hε, h⟩ := hm.one
    have hn : LowPass δ n :=
      ⟨Complex.conjCLE.contDiff.comp (hm.smooth.comp contDiff_id.neg),
        (hm.compact.comp_homeomorph (Homeomorph.neg _)).comp_left (star_zero _),
        ε, hε, fun x hx => by rw [show n x = star (m (-x)) from rfl,
          h _ (by simpa), star_one]⟩
    have e (s : ℝ) : (starRingEnd ℂ) (𝓕 n s) = 𝓕 m s := by
      rw [fourier_ch, fourier_ch, ← integral_conj, ← integral_neg_eq_self]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [neg_neg, n, map_mul]
      exact congrArg₂ _ (ch_neg ..) (star_star _)
    show _ = (starRingEnd ℂ) (f t)
    rw [← hf.fixed hn, ← integral_conj]
    simp_rw [map_mul, e]; rfl

theorem bandTheory : BandTheory where
  const c := ⟨le_rfl, continuous_const, ⟨0, ‖c‖, fun _ => by simp⟩, fun hm t => by
    rw [integral_mul_const, low_integral hm, one_mul]⟩
  id := by
    refine ⟨le_rfl, Complex.continuous_ofReal, ⟨1, 1, fun _ => by simp⟩, ?_⟩
    intro m hm t
    have h0 := pass_mon hm (low_one hm (x := 0) (by simp)) 1
    simp [pass, mon, ch] at h0
    simp only [Complex.ofReal_add, mul_add]
    rw [integral_add, integral_mul_const, low_integral hm, h0, one_mul, add_zero]
    · rw [ker_eq hm]; exact (low_kernel hm).integrable.mul_const _
    · simpa [mon, ch] using ker_mon_int hm 1 0
  add {δ f g} hf hg := by
    refine ⟨hf.nonneg, hf.continuous.add hg.continuous,
      polynomial_growth (fun x => ?_), fun hm t => ?_⟩
    · have h : x ≲[Bgt ‖x‖] 1 := by ugrow [spend ‖x‖]
      vgrow [band_cost hf h, band_cost hg h]
    · simp only [mul_add]
      rw [integral_add (band_integrable hf hm t) (band_integrable hg hm t),
        hf.fixed hm, hg.fixed hm]
  mul := mul_band
  star := star_band
  derivative {δ f g n C} hf hg hc hb := by
    refine ⟨hf.self_of_nhds.nonneg, hc, ⟨n, C, hb.self_of_nhds⟩, ?_⟩
    intro m hm t
    have b : Integrable (fun s => ‖𝓕 m s‖ * (C * (1 + |t+s|)^n)) := by
      refine integrable_fast ((ker_cont hm).norm.mul (by fun_prop)) (fun x hx => ?_)
      have h : (1 + |t+x|)^n ≲[Bgt ‖x‖] 1 := bpow (by ugrow [spend ‖x‖]) n
      simp only [Real.norm_eq_abs]
      ugrow [h, ker_tiny hm hx]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x s => 𝓕 m s * f x (t+s))
      (F' := fun x s => 𝓕 m s * g x (t+s)) (hg.and hb)
      (hf.mono fun x h => (band_integrable h hm t).aestronglyMeasurable)
      (band_integrable hf.self_of_nhds hm t)
      ((ker_cont hm).mul (hc.comp (continuous_const.add continuous_id'))).aestronglyMeasurable
      ?_ b (.of_forall fun _ _ h => (h.1 _).const_mul _)).2.unique
      ((hg.self_of_nhds t).congr_of_eventuallyEq (hf.mono fun _ h => h.fixed hm t))
    exact .of_forall fun _ _ h =>
      (norm_mul ..).le.trans (mul_le_mul_of_nonneg_left (h.2 _) (norm_nonneg _))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Polar.RB.bandTheory

/-! ## Low-pass estimates near a large radius

Consider a mode line at a given point. Suppose `L≫1` (in applications, square root
of the radius). Beyond the region `|s| ≲ L`, the only requirements are mild growth
and integrability. Inside, assume slow modulation about a frequency x,
i.e. a profile with jet bounds at the single cost A (a power-size weight).
Then the low pass matches multiplication by `m x` with error `A/L`,
negligible to all powers if `m` is locally constant there.
-/

section Slow

structure Tail (L : Hy ℝ) (f : Hy (ℝ → ℂ)) : Prop where
  large : 1 ≺ L
  far (s : Hy ℝ) (hs : L ≲ s) : ‖f s‖ ≲[Bgt s] 1
  integ {δ : ℝ} {m : ℝ → ℂ} (hm : LowPass δ m) : Ev (Integrable (fun s => 𝓕 m s * f s))

def profile (L x : ℝ) (f : ℝ → ℂ) (t : ℝ) := ch (-x) (t*L) * f (t*L)

structure Slow (L x A : Hy ℝ) (f : Hy (ℝ → ℂ)) : Prop extends Tail L f where
  weight : A ≐[Bgt L] 1
  jet (t : Hy ℝ) (ht : t ≲ 1) : AllJetAt .base A (profile L x f) t

private def test (L x : ℝ) (f : ℝ → ℂ) (n : ℕ) (s : ℝ) :=
  ch x s * jpol n (profile L x f) (s/L)

private lemma pass_test (hm : LowPass δ m) (L x : ℝ) (f : ℝ → ℂ)
    (n : ℕ) (h : n ≠ 0 → m =ᶠ[𝓝 x] fun _ => m x) :
    Integrable (fun s => 𝓕 m s * test L x f (n+1) s) ∧
    pass m (test L x f (n+1)) = m x * f 0 := by
  induction n with
  | zero =>
    have t : test L x f (0+1) = fun s => ch x s * f 0 := by
      funext s
      simp [test, jpol, profile, ch]
    rw [t, pass]
    simp only [← mul_assoc, integral_mul_const]
    refine ⟨Integrable.mul_const ?_ _, congrArg (· * f 0) (pass_ch hm x)⟩
    simpa [mon] using ker_mon_int hm 0 x
  | succ n ih =>
    have hc := h (by simp)
    obtain ⟨i, j⟩ := ih fun _ => hc
    let c := ((L⁻¹)^(n+1) / (n+1).factorial) • iteratedDeriv (n+1) (profile L x f) 0
    have t : test L x f (n+1+1) = fun s => test L x f (n+1) s + mon (n+1) x s * c := by
      funext s
      simp only [test, jpol, Finset.sum_range_succ, c, mon, Complex.real_smul, div_eq_mul_inv,
        Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    rw [t, pass]
    simp only [mul_add, ← mul_assoc]
    have i' := (ker_mon_int hm (n+1) x).mul_const c
    refine ⟨i.add i', ?_⟩
    rw [integral_add i i', integral_mul_const]
    change pass _ _ + pass _ _ * _ = _
    rw [j, pass_mon hm hc, ite_eq_right n.succ_ne_zero, zero_mul, add_zero]

variable {L x A : Hy ℝ} {p : Hy (ℝ → ℂ)}

private lemma Slow.polynomial (h : Slow L x A p) (n : ℕ) {s : Hy ℝ} (hs : L ≲ s) :
    ‖test L x p n s‖ ≲[Bgt s] 1 := by
  simp only [test, norm_mul, ch_abs, one_mul]
  have q := bgt_le (show L ≲[Bgt s] 1 by ugrow [hs, spend s])
  induction n with
  | zero => simp only [jpol, Finset.range_zero, Finset.sum_empty, norm_zero]; ugrow []
  | succ n ih =>
    simp only [jpol, Finset.sum_range_succ] at ih ⊢
    vgrow [ih, q, h.weight, it_cost (h.jet 0 (by ugrow [])) n,
      bpow (show s/L ≲[Bgt s] 1 by ugrow [h.large, spend s]) n]

private lemma Slow.taylor (h : Slow L x A p) (n : ℕ) {s : Hy ℝ} (hs : s ≲ L) :
    ‖p s-test L x p n s‖ ≲ A * (s/L)^n := by
  have h₁ := taylor_bound (r := s/L) (fun z hz => h.jet z (by ugrow [hs, h.large, hz])) n
  have e : Ev (p s-test L x p n s =
      ch x s * (profile L x p (s/L) - jpol n (profile L x p) (s/L))) := by
    filter_upwards [show Ev (L ≠ 0) by ugrow [h.large]] with i hi
    rw [mul_sub, profile, div_mul_cancel₀ _ hi, ← mul_assoc, test]
    simp [ch, oscK_mul]
  have e' : Ev (‖p s-test L x p n s‖ =
      ‖profile L x p (s/L) - jpol n (profile L x p) (s/L)‖) :=
    e.mono fun hi => by rw [hi, norm_mul, ch_abs, one_mul]
  ugrow [h₁, e']

private lemma kernel_wt (hm : LowPass δ m) (s : Hy ℝ) (n : ℕ) :
    ‖𝓕 m s‖ * s^n ≲ wt s := by
  rcases fin_cases s with ⟨_, hs⟩|hs
  · have b : s ≲[.base] 1 := by ugrow [small hs]
    ugrow [ker_bound hm s, bpow b n, wt_same (show ‖s‖ ≲[.base] 1 by ugrow [b])]
  · have b : s ≲[Bgt ‖s‖] 1 := by ugrow [spend ‖s‖]
    ugrow [ker_tiny hm hs, bpow b n, wt_same (spend ‖s‖)]

private lemma Slow.error (h : Slow L x A p) (hm : LowPass δ m)
    (n : ℕ) (hc : Ev (n ≠ 0 → m =ᶠ[𝓝 x] fun _ => m x)) :
    ‖pass m p - m x * p 0‖ ≲ A / L^(n+1) := by
  have e : Ev (‖pass m p - m x * p 0‖ =
      ‖∫ s, 𝓕 m s * (p s-test L x p (n+1) s)‖) := by
    filter_upwards [hc, h.integ hm] with i hc hi
    obtain ⟨h₁, h₂⟩ := pass_test hm L x p n hc
    simp only [mul_sub, integral_sub hi h₁]
    rw [← h₂]
    rfl
  suffices H : ‖∫ s, 𝓕 m s * (p s-test L x p (n+1) s)‖ ≲[.base] A / L^(n+1) from
    by ugrow [e, H]
  refine int_bound (.of_forall fun _ => trivial) integrable_wt (fun s _ => ?_)
  simp only [norm_mul]
  rcases bound_total s L with hs|hs
  · have ht := h.taylor (n+1) hs
    simp only [div_pow] at ht
    ugrow [ht, kernel_wt hm s (n+1)]
  · have hp : 1 ≺ s := by ugrow [hs, h.large]
    have hw : ‖s‖ ≲[Bgt s] 1 := by ugrow [spend s]
    have hl : L ≲[Bgt s] 1 := by ugrow [hs, hw]
    have nz : Ev (L^(n+1) ≠ 0) := (show Ev (L ≠ 0) by ugrow [h.large]).mono (pow_ne_zero _)
    vgrow [ker_smaller hm hp .rfl, h.far s hs, h.polynomial (n+1) hs, nz,
      bgt_le hl, h.weight, bpow hl (n+1), wt_same hw]

lemma Slow.leading (h : Slow L x A p) (hm : LowPass δ m) :
    ‖pass m p - m x * p 0‖ ≲ A / L := by
  simpa using h.error hm 0 (.of_forall (fun hc => False.elim (hc rfl)))

lemma Slow.negligible (h : Slow L x A p) (hm : LowPass δ m) {c : ℂ}
    (hc : Ev (m =ᶠ[𝓝 x] fun _ => c)) :
    ‖pass m p - c * p 0‖ ≺[Bgt L] 1 := by
  have S : ‖pass m p - m x * p 0‖ / A ≺[Bgt L] 1 := by
    refine negligible_decay h.large (fun n => ?_)
    have e := h.error hm n (hc.mono fun he _ => by rw [he.eq_of_nhds]; exact he)
    simp only [pow_succ] at e
    ugrow [e, h.large]
  have e : Ev (‖pass m p - m x * p 0‖ = ‖pass m p - c * p 0‖) :=
    hc.mono fun hi => by rw [hi.eq_of_nhds]
  ugrow [S, e, h.weight]

lemma Tail.negligible (h : Tail L p) (hm : LowPass δ m)
    (hnegl : ∀ s : Hy ℝ, s ≲ L → ‖p s‖ ≺[Bgt L] 1) :
    ‖pass m p‖ ≺[Bgt L] 1 := by
  suffices H : ‖pass m p‖ ≺₀[Bgt L] 1 by ugrow [H]
  unfold pass
  refine int_little (.of_forall fun _ => trivial) integrable_wt (fun s _ => ?_)
  simp only [norm_mul, one_mul]
  rcases bound_total s L with hs|hs
  · have k := kernel_wt hm s 0
    simp only [pow_zero, mul_one] at k
    ugrow [k, hnegl s hs]
  · have hp : 1 ≺ s := by ugrow [hs, h.large]
    have hw : ‖s‖ ≲[Bgt s] 1 := by ugrow [spend s]
    have hl : L ≲[Bgt s] 1 := by ugrow [hs, hw]
    ugrow [ker_smaller hm hp .rfl, h.far s hs, bgt_le hl, wt_same hw]

end Slow

/-! ## Low passes on longitudinal mode lines -/

section Filter

def vertical : V₃ := Pi.single 2 1

def ray (k : ℤ) (u : V₃ → ℂ) (x : V₃) (s : ℝ) :=
  oscK k s * u (x + s • vertical)

/-- Jet growth polynomial, through each standard order. -/
structure Moderate (u : V₃ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ u
  jet (x : Hy V₃) : AllJetAt (Bgt ‖x‖) 1 u x

def low (k : ℤ) (m : ℝ → ℂ) (u : V₃ → ℂ) (x : V₃) :=
  pass m (ray k u x)

def high (k : ℤ) (m : ℝ → ℂ) (u : V₃ → ℂ) (x : V₃) :=
  u x - low k m u x

variable {u v : V₃ → ℂ} {k : ℤ}

lemma Moderate.mk' (hu : ContDiff ℝ ∞ u)
    (h : ∀ x : Hy V₃, 1 ≺ ‖x‖ → AllJetAt (Bgt ‖x‖) 1 u x) : Moderate u :=
  ⟨hu, fun x => by
    rcases fin_cases x with ⟨_, hx⟩|hx
    · exact jet_finite hu (small hx)
    · exact h x hx⟩

lemma Moderate.add (hu : Moderate u) (hv : Moderate v) : Moderate (u+v) :=
  ⟨hu.smooth.add hv.smooth, fun x => (hu.jet x).add (hv.jet x)⟩

lemma Moderate.jet_of (hu : Moderate u) {b : Budget} {x : Hy V₃}
    (h : ‖x‖ ≲[b] 1) : AllJetAt b 1 u x :=
  fun n => ⟨(hu.jet x n).cd, by ugrow [bgt_le h, (hu.jet x n).bound]⟩

lemma Moderate.ray_jet (hu : Moderate u) (k : ℤ) {b : Budget}
    {x : Hy V₃} (hx : ‖x‖ ≲[b] 1) {s : Hy ℝ} (hs : s ≲[b] 1) :
    AllJetAt b 1 (fun z => ray k u z s) x := by
  have he : ‖s • vertical‖ ≲[b] 1 := by vgrow [hs]
  have h : AllJetAt b 1 (fun _ : V₃ => oscK k s) x :=
    .const (by simp; ugrow [])
  have j := ((AllJetAt.id hx).add (.const he)).comp_left (hu.jet_of (by vgrow [hx, he]))
  simpa only [one_mul] using! h.mul j

lemma Moderate.ray_cont (hu : Moderate u) (k : ℤ) (x : V₃) :
    Continuous (ray k u x) :=
  (continuous_oscK k).mul (hu.smooth.continuous.comp
    (continuous_const.add (continuous_id'.smul continuous_const)))

private def kernel_ray (k : ℤ) (m : ℝ → ℂ) (u : V₃ → ℂ) (s : ℝ) (x : V₃) :=
  𝓕 m s * ray k u x s

private lemma Moderate.dom (hu : Moderate u) (k : ℤ) (hm : LowPass δ m) (x : V₃) (n : ℕ) :
    JetDominated volume n (kernel_ray k m u) x := by
  refine RB.dom (.of_forall fun y =>
    ((ker_cont hm).mul (hu.ray_cont k y)).aestronglyMeasurable) integrable_wt ?_ n
  intro y hy s
  rcases fin_cases s with ⟨_, hs⟩|hs
  · have b : ‖s‖ ≲[.base] 1 := by ugrow [small hs]
    have j := hu.ray_jet k (show ‖y‖ ≲[.base] 1 by ugrow [small hy]) (s := s) (by ugrow [b])
    exact ((AllJetAt.const (show ‖𝓕 m s‖ ≲[.base] 1 by
      ugrow [ker_bound hm s])).mul j).mono (by ugrow [wt_same b])
  · have j := hu.ray_jet k (show ‖y‖ ≲[Bgt ‖s‖] 1 by ugrow [small hy])
      (s := s) (by ugrow [spend ‖s‖])
    intro n
    have h := ((AllJetAt.const (.refl (‖𝓕 m s‖))).mul j) n
    refine ⟨h.cd, ?_⟩
    change jnorm n (fun z => 𝓕 m s * ray k u z s) y ≲[.base] wt s
    ugrow [h.bound, ker_tiny hm hs, wt_same (spend ‖s‖)]

lemma Moderate.ray_int (hu : Moderate u) (k : ℤ) (hm : LowPass δ m) (x : V₃) :
    Integrable (fun s => 𝓕 m s * ray k u x s) :=
  (hu.dom k hm x 0).integrable

lemma Moderate.tail (hu : Moderate u) (k : ℤ) {L : Hy ℝ}
    (h : 1 ≺ L) {x : Hy V₃} (hx : ‖x‖ ≲[Bgt L] 1) :
    Tail L (ray k u x) where
  large := h
  far s hs :=
    (hu.ray_jet k (by ugrow [hx, bgt_le (show L ≲[Bgt s] 1 by ugrow [hs, spend s])])
      (spend s)).val
  integ hm := .of_forall (hu.ray_int k hm x)

lemma Moderate.low_smooth (hu : Moderate u) (k : ℤ) (hm : LowPass δ m) :
    ContDiff ℝ ∞ (low k m u) :=
  contDiff_iff_contDiffAt.mpr fun x => contDiffAt_infty.mpr fun n =>
    (hu.dom k hm x n).contDiffAt

lemma Moderate.high_add (hu : Moderate u) (hv : Moderate v)
    (k : ℤ) (hm : LowPass δ m) (x : V₃) :
    high k m (u+v) x = high k m u x + high k m v x := by
  unfold high low pass
  rw [sub_add_sub_comm, ← integral_add (hu.ray_int k hm x) (hv.ray_int k hm x)]
  simp only [ray, Pi.add_apply, mul_add]

lemma Moderate.low_helm (hu : Moderate u) (k : ℤ) (hm : LowPass δ m) (x : V₃) :
    helm k (low k m u) x = low k m (helm k u) x := by
  refine (helm_int k (hu.dom k hm x 2)).2.trans ?_
  unfold low pass
  refine integral_congr_ae (.of_forall fun s => ?_)
  change helm k (fun z => 𝓕 m s * (oscK k s * u (z + s • vertical))) x =
    𝓕 m s * (oscK k s * helm k u (x + s • vertical))
  have c : ContDiff ℝ ∞ (fun z => u (z + s • vertical)) :=
    hu.smooth.comp (contDiff_id.add contDiff_const)
  simp only [← mul_assoc]
  rw [helm_mul k c, helm_shift k hu.smooth]

lemma fixed_of_band (h : ModeBand δ k u) (hm : LowPass δ m) (x : V₃) :
    low k m u x = u x := by
  have hx : Band1 δ (ray k u x) := h x
  simpa [low, pass, ray] using hx.fixed hm 0

lemma Moderate.band_of_fixed (hu : Moderate u) (hδ : 0 ≤ δ)
    (h : ∀ m, LowPass δ m → ∀ x, low k m u x = u x) :
    ModeBand δ k u := by
  intro x
  change Band1 δ (ray k u x)
  refine ⟨hδ, hu.ray_cont k x, polynomial_growth (fun s =>
    (hu.ray_jet k (by ugrow []) (by ugrow [spend ‖s‖])).val), ?_⟩
  intro m hm t
  conv_rhs =>
    rw [ray, ← h m hm, low, pass, ← integral_const_mul]
  simp only [ray, oscK_add, add_smul, add_assoc, mul_assoc, mul_left_comm (oscK k t)]

/-- Use radiation to kill the high pass by checking an outgoing asymptotic. -/
lemma Moderate.fixed (hu : Moderate u) (hb : ModeBand δ k (helm k u))
    (hm : LowPass δ m)
    {a : V₃ → ℂ} (ha : ContinuousOn a S)
    (hr : ∀ (r : Hy ℝ) (d : Hy V₃), 1 ≺ r → Ev (0 < r) → Ev (rad d = 1) →
      ‖high k m u (r • d) - oscK (-k) r * a d / r‖ ≺ (r:ℝ)⁻¹) (x : V₃) :
    low k m u x = u x := by
  have c : ContDiff ℝ ∞ (high k m u) := hu.smooth.sub (hu.low_smooth k hm)
  have he (x) : helm k (high k m u) x = 0 := by
    change helm k (u - low k m u) x = _
    rw [helm_sub k hu.smooth (hu.low_smooth k hm), hu.low_helm k hm,
      fixed_of_band hb hm, sub_self]
  apply Eq.symm
  rw [← sub_eq_zero]
  change high k m u x = 0
  have H (y : Hy V₃) (hy : Near (cocompact _) y) :
      ‖high k m u y - oscK (-k) (rad y) * a (dir y) / rad y‖ ≺ (rad y)⁻¹ ∧
      ‖high k m u y‖ ≺ 1 := by
    rw [near_cocompact] at hy
    have hp : 1 ≺ rad y := by ugrow [hy, rad_cmp y]
    have hd : Ev (rad (dir y) = 1) :=
      (show Ev (‖y‖ ≠ 0) by ugrow [hy]).mono fun he => rad_dir (norm_ne_zero_iff.mp he)
    have h := hr _ _ hp (by ugrow [hp, show Ev (0 ≤ rad y) from .of_forall (rad_nonneg _)]) hd
    simp only [rad_smul_dir] at h
    refine ⟨h, ?_⟩
    obtain ⟨_, h₀, hn⟩ := ang_near _ hd
    have haq := small (Near.map ((tendsto_nhdsWithin_iff (s:=S)).mpr ⟨hn, hd⟩) (ha _ h₀))
    have le := show Ev (‖high k m u y‖ ≤ ‖high k m u y -
        oscK (-k) (rad y) * a (dir y) / rad y‖ + ‖a (dir y)‖ / |rad y|) from
      .of_forall (by
        intro _
        simpa using norm_le_norm_sub_add (high k m u y)
          (oscK (-k) (rad y) * a (dir y) / rad y))
    ugrow [hp, le, haq, h]
  rcases eq_or_ne k 0 with rfl | hk
  · refine lap_zero c (fun x => by simpa [helm] using he x) MemLp.zero ?_ x
    exact little.mpr fun y hy => by simpa using (H y hy).2.little
  · let : Radiation := radiation
    refine (Radiation.outgoing_zero hk c he ha MemLp.zero ?_).2 x
    exact little.mpr fun y hy => by simpa using (H y hy).1.little

end Filter

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.RB
