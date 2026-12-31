module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Flat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereIBP -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereDensity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpherePlane

-- internal

/-!
# Spherical means and radiation asymptotics ([V] K3)

With `hel k = Δ+k²`, transmute by spherical mean (`radMean`, weighted by radius)
to the one-dimensional Helmholtz equation, also retaining the flux identity
`Globe.flux`. This is also a key calculation for the outgoing inverse
(see Optics). We give two applications to homogeneous fields:

* At zero frequency, decaying fields vanish (`harmonic_decay`).
* At nonzero frequency, the radiation rule `radiation` for through-focus
  transport. Given the leading two-term radiation, take radii going to ∞
  at fixed phase; compare the mean of those terms with the exact sine
  expression for `radMean`. This gives plane synthesis with amplitude
  determined by the incoming radiation alone. Then leading stationary phase
  (sphere library, specialized to `Globe.incoming_bound`) reads off the outgoing
  radiation. No need to assume a full expansion or do another uniqueness proof.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory

open scoped Real Topology ComplexConjugate

/-! ## Spherical means -/

/-- Spherical integral weighted by radius. -/
@[expose] public def radMean (f : X 3 → ℂ) (x : X 3) (r : ℝ) : ℂ :=
  r • ∫ d, f (x - r • d) ∂area 3

variable {f : X 3 → ℂ}

-- begin internal

lemma radMean_jet (hf : COn ⊤ f Set.univ) (x : X 3) (r) :
    IntJet ⊤ (area 3) (fun r : ℝ => fun d => f (x - r • d)) r :=
  intJet_area (fun _ _ => (hf _ trivial).chain (by unfold CAt; fun_prop))

lemma deriv_radius {g : ℝ → ℂ} {r} (h : DifferentiableAt ℝ g r) :
    deriv (fun t => t • g t) r = g r + r • deriv g r := by
  simpa only [add_comm, one_smul] using! ((hasDerivAt_id' r).smul h.hasDerivAt).deriv

-- end internal

public theorem radMean_smooth (hf : COn ⊤ f Set.univ) (x : X 3) :
    ContDiff ℝ (⊤ : ℕ∞) (radMean f x) := /-impl-/
  contDiff_iff_contDiffAt.mpr fun r => contDiffAt_id.smul (radMean_jet hf x r).reg

public theorem deriv_radMean (hf : COn ⊤ f Set.univ) (x : X 3) (r : ℝ) :
    deriv (radMean f x) r =
      ∫ d, f (x - r • d) - r • (∑ i, d i • pd i f (x - r • d)) ∂area 3 := /-impl-/ by
  have j := radMean_jet hf x r
  unfold radMean
  rw [deriv_radius (j.reg.diff le_top)]
  have i := (j.has_pds [] le_top).add ((j.has_pd le_top ()).smul r)
  refine i.eq.symm.trans (integral_congr_ae (.of_forall fun d => ?_))
  have ht : HasDerivAt (fun t : ℝ => x - t • d) (-d) r := by
    simpa only [one_smul] using! ((hasDerivAt_id' r).smul_const d).const_sub x
  have he := ((hf _ trivial).diff le_top).hasFDerivAt.comp_hasDerivAt r ht
  simp only [pds_nil, pd_real]
  rewrite [show deriv (fun t : ℝ => f (x - t • d)) r = _ from he.deriv, map_neg,
    smul_neg, fderiv_eq_sum]
  rfl

-- begin internal

lemma deriv₂_radius {g : ℝ → ℂ} (h : ∀ t, CAt ⊤ g t) (r) :
    deriv (deriv (fun t => t • g t)) r =
      deriv g r + (deriv g r + r • deriv (deriv g) r) := by
  have hd : DifferentiableAt ℝ (deriv g) r := ((h r).pd () le_top).diff le_top
  rw [show deriv (fun t => t • g t) = (fun t => g t + t • deriv g t) from
      funext fun t => deriv_radius ((h t).diff le_top),
    deriv_fun_add ((h r).diff le_top) (show DifferentiableAt ℝ (fun t => t • deriv g t) r from
      differentiableAt_id.smul hd), deriv_radius hd]

lemma hel_reg (hf : COn ⊤ f Set.univ) (k) : COn ⊤ (hel k f) Set.univ := by
  intro x hx
  have h := hf x hx
  exact (ContDiffAt.sum (fun i _ => (h.pd i le_top).pd i le_top)).add
    ((contDiffAt_const (c := k^2)).smul h)

lemma reflect (hf : COn ⊤ f Set.univ) (x : X 3) (i) :
    pd i (fun y => f (x-y)) = -(fun y => pd i f (x-y)) := by
  funext y
  rw [pd_chain i ((hf _ trivial).diff le_top) (show DifferentiableAt ℝ (fun z => x-z) y by fun_prop)]
  simp only [pd, Pi.neg_apply]
  rw [fderiv_const_sub (f := fun y => y)]; simp

lemma reflect₂ (hf : COn ⊤ f Set.univ) (x : X 3) (i) :
    pd i (pd i (fun y => f (x-y))) = fun y => pd i (pd i f) (x-y) := by
  rw [reflect hf]
  funext y
  change pd i (fun z => -pd i f (x-z)) y = _
  rw [pd_neg, reflect (fun _ h => (hf _ h).pd i le_top), Pi.neg_apply, neg_neg]

lemma polar (hf : COn ⊤ f Set.univ) (k) (x : X 3)
    {r : ℝ} (hr : r ≠ 0) {d} (hd : d ∈ shell 3) :
    let g : ℝ → ℂ := fun t => f (x - t • d)
    r • hel k f (x - r • d) =
      deriv g r + (deriv g r + r • deriv (deriv g) r) +
      k^2 • (r • g r) +
      r⁻¹ • angLap (fun y => f (x - r • y)) d := by
  have hh : CAt 2 (fun y => f (x-y)) (r • d) :=
    ((hf _ trivial).lower le_top).chain (by unfold CAt; fun_prop)
  have e := lap_polar hr hd hh
  simp only [reflect₂ hf] at e
  dsimp only
  rw [hel, e]
  match_scalars <;> field_simp; ring

lemma radMean_hel_ne (hf : COn ⊤ f Set.univ) (k) (x : X 3) {r} (hr : r ≠ 0) :
    deriv (deriv (radMean f x)) r + k ^ 2 • radMean f x r =
      radMean (hel k f) x r := by
  have h : COn 2 (fun d => f (x - r • d)) (shell 3) :=
    fun _ _ => ((hf _ trivial).lower le_top).chain (by unfold CAt; fun_prop)
  have ha : HasIntegral (area 3) (angLap (fun d => f (x - r • d))) 0 :=
    ⟨integrable_area (h.angLap (l := 0) (by simp)).continuousOn, integral_angLap h⟩
  have j := radMean_jet hf x r
  have i1 := j.has_pds [()] le_top
  have i2 := j.has_pds [(), ()] le_top
  have e := (((i1.add (i1.add (i2.smul r))).add
    (((j.has_pds [] le_top).smul r).smul (k^2))).add (ha.smul r⁻¹)).congr
    ((ae_area 3).mono (fun _ hd => (polar hf k x hr hd).symm))
  rw [smul_zero, add_zero] at e
  unfold radMean
  rw [deriv₂_radius (fun t => (radMean_jet hf x t).reg), ← integral_smul r (fun d => hel k f (x - r • d))]
  exact e.eq.symm

lemma dd {g : ℝ → ℂ} (h : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv g) :=
  .deriv' (by simpa using h)

-- end internal

/-- Intertwining with the one-dimensional Helmholtz operator. -/
public theorem radMean_hel (hf : COn ⊤ f Set.univ) (k : ℝ) (x : X 3) (r : ℝ) :
    deriv (deriv (radMean f x)) r + k ^ 2 • radMean f x r =
      radMean (hel k f) x r := /-impl-/ by
  have h := radMean_smooth hf x
  have e : Set.EqOn (fun t => deriv (deriv (radMean f x)) t + k ^ 2 • radMean f x t)
      (radMean (hel k f) x) {0}ᶜ := fun _ ht => radMean_hel_ne hf k x ht
  exact e.closure ((dd (dd h)).continuous.add ((continuous_const (y := k^2)).smul h.continuous))
    (radMean_smooth (hel_reg hf k) x).continuous (dense_compl_singleton 0 r)

namespace Globe

public lemma cis_zero : cis 0 = 1 := /-impl-/ by simp [cis]
public lemma norm_cis (t) : ‖cis t‖ = 1 := /-impl-/ by simp [cis, Complex.norm_exp]
public lemma cis_add (s t) : cis (s+t) = cis s * cis t := /-impl-/ by simp [cis, mul_add, Complex.exp_add]
public lemma conj_cis (t) : conj (cis t) = cis (-t) := /-impl-/ by simp [cis, ← Complex.exp_conj]

public lemma cis_cancel (t) : cis t * cis (-t) = 1 := /-impl-/ by
  rw [← cis_add, add_neg_cancel, cis_zero]

public lemma deriv_cis (t) : HasDerivAt cis (cis t * Complex.I) t := /-impl-/ by
  unfold cis
  simpa using! ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).cexp

public lemma continuous_cis : Continuous cis := /-impl-/ continuous_iff_continuousAt.mpr fun _ =>
  (deriv_cis _).continuousAt

/-- Wronskian identity including forcing. -/
public theorem flux (hf : COn ⊤ f Set.univ) (k) (x) (r) :
    HasDerivAt
      (fun s => cis (-k*s) * (deriv (radMean f x) s + Complex.I*k*radMean f x s))
      (cis (-k*r) * radMean (hel k f) x r) r := /-impl-/ by
  have hg := radMean_smooth hf x
  have d1 := (deriv_cis _).scomp r ((hasDerivAt_id' r).const_mul (-k))
  have d2 := ((dd hg).differentiable (by simp) r).hasDerivAt.add
    ((hg.differentiable (by simp) r).hasDerivAt.const_mul (Complex.I * (k : ℂ)))
  refine (d1.mul d2).congr_deriv ?_
  rw [← radMean_hel hf]
  simp only [Pi.add_apply, Function.comp_apply, mul_one, Complex.real_smul,
    Complex.ofReal_neg, Complex.ofReal_pow]
  linear_combination -cis (-k*r) * (k : ℂ)^2 * radMean f x r * Complex.I_sq

-- begin internal

lemma constant {g : ℝ → ℂ} (h : ∀ t, HasDerivAt g 0 t) (r) : g r = g 0 :=
  is_const_of_deriv_eq_zero (fun _ => (h _).differentiableAt) (fun _ => (h _).deriv) r 0

lemma radMean_axis {k} (hf : COn ⊤ f Set.univ) (eqn : ∀ y, hel k f y = 0) (x r) :
    deriv (radMean f x) r + Complex.I*k*radMean f x r =
      cis (k*r) * (4*π * f x) := by
  have hh (t) := flux hf k x t
  have h0 (t) : radMean (hel k f) x t = 0 := by simp [radMean, eqn]
  simp only [h0, mul_zero] at hh
  have e := constant hh r
  have h : radMean f x 0 = 0 := zero_smul ..
  have init : deriv (radMean f x) 0 = 4*π * f x := by
    simp [deriv_radMean hf, area_three_real, Complex.real_smul]
  rw [init, neg_mul k r, h, mul_zero, cis_zero, mul_zero, add_zero, one_mul] at e
  rw [← e, ← mul_assoc, cis_cancel, one_mul]

lemma radMean_pair {k} (hf : COn ⊤ f Set.univ) (eqn : ∀ y, hel k f y = 0) (x r) :
    2 * Complex.I*k*radMean f x r =
      (cis (k*r) - cis (-(k*r))) * (4*π * f x) := by
  have hm (y) : hel (-k) f y = 0 := by simpa [hel] using eqn y
  have h := radMean_axis hf hm x r
  rw [Complex.ofReal_neg, neg_mul k] at h
  linear_combination radMean_axis hf eqn x r - h

lemma radMean_flat (hf : COn ⊤ f Set.univ) (eqn : ∀ y, hel 0 f y = 0) (x r) :
    radMean f x r = r • (4*π * f x) := by
  have d (t) : HasDerivAt (fun s => radMean f x s - s • (4*π * f x)) 0 t := by
    refine ((((radMean_smooth hf x).differentiable (by simp) t).hasDerivAt).sub
      ((hasDerivAt_id' t).smul_const _)).congr_deriv ?_
    rw [one_smul, sub_eq_zero]
    simpa [cis_zero] using radMean_axis hf eqn x t
  exact sub_eq_zero.mp ((constant d r).trans (by simp [radMean]))

lemma lower (x : X 3) {d} (hd : d ∈ shell 3) {r : ℝ} (hr : 0 ≤ r) :
    r - len x ≤ len (x - r • d) := by
  have h := len_sub_le x (x - r • d)
  rw [sub_sub_cancel, len_smul, abs_of_nonneg hr, len_of_mem_shell hd, mul_one] at h
  exact sub_le_iff_le_add'.mpr h

-- end internal

end Globe

open Globe

/-- Entire harmonic field decaying at infinity is zero. -/
public theorem harmonic_decay {u : X 3 → ℂ} (hu : COn ⊤ u Set.univ)
    (eqn : ∀ x, hel 0 u x = 0) (dec : Tendsto u (cocompact _) (𝓝 0)) :
    u = 0 := /-impl-/ by
  funext x
  by_contra hx
  have hp : 0 < ‖u x‖ := norm_pos_iff.mpr hx
  obtain ⟨K, hK, hs⟩ := mem_cocompact.mp (dec (Metric.ball_mem_nhds 0 (half_pos hp)))
  obtain ⟨R, hR⟩ := hK.bddAbove_image continuous_len.continuousOn
  obtain ⟨r, hr, hr'⟩ := ((eventually_gt_atTop 0).and (eventually_gt_atTop (R + len x))).exists
  have e := radMean_flat hu eqn x r
  rw [radMean, smul_right_inj hr.ne'] at e
  have b : ‖4*π * u x‖ ≤ ‖u x‖ / 2 * (area 3).real Set.univ := by
    rw [← e]
    refine norm_integral_le_of_norm_le_const ((ae_area 3).mono (fun d hd => ?_))
    have h : x - r • d ∈ Kᶜ := fun h => by
      have := (lower x hd hr.le).trans (hR ⟨_, h, rfl⟩)
      linarith only [this, hr']
    simpa using (Metric.mem_ball.mp (hs h)).le
  simp only [Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, area_three_real] at b
  linarith only [b, mul_pos Real.pi_pos hp]

/-! ## Nonzero frequency -/

namespace Globe

-- begin internal

section
variable {a b : X 3 → ℂ} {k : ℝ}

lemma shifts (x : X 3) {d} (hd : d ∈ shell 3) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    let y n := x - r n • d
    Tendsto (fun n => len (y n)) atTop atTop ∧
    Tendsto (fun n => r n / len (y n)) atTop (𝓝 1) ∧
    Tendsto (fun n => ang (y n)) atTop (𝓝 (-d)) ∧
    Tendsto (fun n => len (y n) - r n) atTop (𝓝 (-(d ⬝ᵥ x))) := by
  intro y
  have hp := hr.eventually (eventually_gt_atTop 0)
  -- Renormalize the translated point; use homogeneity and the length derivative.
  let v n := -d + (r n)⁻¹ • x
  have hv : Tendsto v atTop (𝓝 (-d)) := by
    simpa only [zero_smul, add_zero] using!
      ((tendsto_inv_atTop_zero.comp hr).smul_const x).const_add (-d)
  have e n (hn : 0 < r n) : y n = r n • v n := by
    simp [y, v, smul_add, smul_inv_smul₀ hn.ne', sub_eq_add_neg, add_comm]
  have hu := neg_mem_shell.mpr hd
  have ne := ne_zero_of_mem_shell hu
  have hl := (continuous_len.tendsto _).comp hv
  rw [len_of_mem_shell hu] at hl
  have el n (hn : 0 < r n) : len (y n) = r n * len (v n) := by
    rw [e n hn, len_smul, abs_of_pos hn]
  refine ⟨(hr.atTop_mul_pos one_pos hl).congr' ?_, ?_, ?_, ?_⟩
  · exact hp.mono fun n hn => (el n hn).symm
  · have t := hl.inv₀ one_ne_zero
    rw [inv_one] at t
    refine t.congr' (hp.mono fun n hn => ?_)
    simp only [el n hn, Function.comp_apply, ← div_div, div_self hn.ne', one_div]
  · have t := (continuousAt_ang ne).tendsto.comp hv
    rw [ang_of_mem hu] at t
    exact t.congr' (hp.mono fun n hn => by simp only [Function.comp_apply, e n hn, ang_smul hn])
  · have t := ((differentiableAt_len ne).hasFDerivAt.lim_real x).comp hr
    rw [fderiv_len_ang ne, ang_of_mem hu, neg_dotProduct] at t
    refine t.congr' (hp.mono fun n hn => ?_)
    simp only [Function.comp_apply, len_of_mem_shell hu, smul_eq_mul, mul_sub, mul_one, el n hn, v]

lemma err (rad : Radiates k f a b) {y : ℕ → X 3}
    (hy : Tendsto (fun n => len (y n)) atTop atTop) :
    Tendsto (fun n => len (y n) • f (y n) -
      (cis (k*len (y n)) * a (-ang (y n)) + cis (-k*len (y n)) * b (ang (y n))))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R, h⟩ := rad _ (half_pos hε)
  filter_upwards [hy.eventually (eventually_ge_atTop R), hy.eventually (eventually_gt_atTop 0)] with n hn hp
  specialize h _ hn _ (ang_mem (len_pos.mp hp))
  rw [len_smul_ang] at h
  rw [dist_zero_right]
  exact h.trans_lt (half_lt_self hε)

variable (ha : COn ⊤ a (shell 3)) (hb : COn ⊤ b (shell 3)) (rad : Radiates k f a b)
include ha hb rad

lemma moved (x : X 3) {d} (hd : d ∈ shell 3) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {c} (hc : ∀ n, cis (k*r n) = c) :
    Tendsto (fun n => r n • f (x - r n • d)) atTop
      (𝓝 (c * (cis (-k * (d ⬝ᵥ x)) * a d) + conj c * (cis (k * (d ⬝ᵥ x)) * b (-d)))) := by
  let y n := x - r n • d
  obtain ⟨h1, h2, h3, h4⟩ := shifts x hd hr
  have hp : Tendsto (fun n => cis (k * len (y n))) atTop (𝓝 (c * cis (-k * (d ⬝ᵥ x)))) := by
    have p := ((continuous_cis.tendsto _).comp (h4.const_mul k)).const_mul c
    rw [mul_neg, ← neg_mul] at p
    refine p.congr (fun n => ?_)
    rw [← hc n, Function.comp_apply, ← cis_add, ← mul_add, add_sub_cancel]
  have hm : Tendsto (fun n => cis (-k * len (y n))) atTop
      (𝓝 (conj c * cis (k * (d ⬝ᵥ x)))) := by
    simpa only [Function.comp_def, map_mul, conj_cis, neg_mul, neg_neg] using
      (Complex.continuous_conj.tendsto _).comp hp
  have h3' := h3.neg
  rw [neg_neg] at h3'
  have hu := (hp.mul ((ha d hd).continuousAt.tendsto.comp h3')).add
    (hm.mul ((hb _ (neg_mem_shell.mpr hd)).continuousAt.tendsto.comp h3))
  have t := h2.smul ((err rad h1).add hu)
  rw [zero_add, one_smul, mul_assoc, mul_assoc (conj c)] at t
  refine t.congr' ?_
  filter_upwards [h1.eventually (eventually_gt_atTop 0)] with n hn
  simp only [y, Function.comp_apply, sub_add_cancel]
  rw [smul_smul, div_mul_cancel₀ _ hn.ne']

lemma bounded (x : X 3) :
    ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, ∀ d ∈ shell 3, ‖r • f (x - r • d)‖ ≤ C := by
  obtain ⟨A, hA⟩ := (isCompact_shell 3).exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_shell 3).exists_bound_of_continuousOn hb.continuousOn
  obtain ⟨R, hR⟩ := rad 1 one_pos
  use 2*(1+(A+B))
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2*len x),
    eventually_ge_atTop (R+len x)] with r hp hr hu
  intro d hd
  let y := x - r • d
  have hl : r - len x ≤ len y := lower x hd hp.le
  have hr' : r ≤ 2*len y := by linarith only [hl, hr]
  have hd' : ang y ∈ shell 3 := ang_mem (len_pos.mp (by linarith only [hp, hr']))
  have h : ‖len y • f y‖ ≤ 1 + (A+B) := by
    specialize hR (len y) (by linarith only [hu, hl]) _ hd'
    rw [len_smul_ang] at hR
    refine (norm_le_norm_sub_add _ _).trans (add_le_add hR ((norm_add_le ..).trans ?_))
    simp only [norm_mul, norm_cis, one_mul]
    exact add_le_add (hA _ (neg_mem_shell.mpr hd')) (hB _ hd')
  rw [norm_smul, Real.norm_of_nonneg (len_nonneg _)] at h
  rw [norm_smul, Real.norm_of_nonneg hp.le]
  exact (mul_le_mul_of_nonneg_right hr' (norm_nonneg (f y))).trans
    (by rw [mul_assoc]; gcongr)

lemma limit (hf : COn ⊤ f Set.univ) (x : X 3)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {c} (hc : ∀ n, cis (k*r n) = c) :
    Tendsto (fun n => radMean f x (r n)) atTop
      (𝓝 (c * plane k a x + conj c * plane (-k) (fun d => b (-d)) x)) := by
  have ci (c : ℂ) (k : ℝ) (u : X 3 → ℂ) (hu : ContinuousOn u (shell 3)) :
      Integrable (fun d => c * (cis (k * (d ⬝ᵥ x)) * u d)) (area 3) :=
    integrable_area (continuousOn_const.mul
      ((continuous_cis.comp_continuousOn (by unfold dotProduct; fun_prop)).mul hu))
  have cb := hb.continuousOn.comp continuousOn_id.neg (fun _ => neg_mem_shell.mpr)
  rw [plane, plane, neg_neg, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (ci _ _ _ ha.continuousOn) (ci _ _ (fun d => b (-d)) cb)]
  obtain ⟨C, hC⟩ := bounded ha hb rad x
  simp only [radMean, ← integral_smul]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (.of_forall fun n => ?_) ((hr.eventually hC).mono fun _ h => (ae_area 3).mono h)
    (integrable_const C) ((ae_area 3).mono fun _ hd => moved ha hb rad x hd hr hc)
  have cf := continuousOn_univ.mp hf.continuousOn
  exact (show Continuous (fun d => r n • f (x - r n • d)) by fun_prop).aestronglyMeasurable

lemma both (hk : k ≠ 0) (hf : COn ⊤ f Set.univ) (eqn : ∀ y, hel k f y = 0)
    (x : X 3) (θ : ℝ) :
    2*Complex.I*k*(cis θ * plane k a x + conj (cis θ) * plane (-k) (fun d => b (-d)) x) =
      (cis θ - conj (cis θ)) * (4*π * f x) := by
  let p := 2*π/k
  have hp : p ≠ 0 := div_ne_zero (by positivity) hk
  have h1 : Function.Periodic (fun t => cis (k*t)) p := by
    intro t
    have hz : cis (2 * π) = 1 := by
      rw [cis, mul_comm]
      push_cast
      exact Complex.exp_two_pi_mul_I
    dsimp only
    rw [mul_add, show k * p = 2*π by unfold p; field_simp, cis_add, hz, mul_one]
  have h2 : Function.Periodic (fun t => cis (k*t)) |p| := by
    rcases lt_or_gt_of_ne hp with h|h
    · rw [abs_of_neg h]; exact h1.neg
    · rwa [abs_of_pos h]
  let r (n : ℕ) := θ/k + n*|p|
  have hr : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.mpr hp))
  have hc (n) : cis (k*r n) = cis θ :=
    (h2.nat_mul n (θ/k)).trans (by rw [mul_div_cancel₀ _ hk])
  refine tendsto_nhds_unique ((limit ha hb rad hf x hr hc).const_mul _) ?_
  refine tendsto_const_nhds.congr (fun n => ?_)
  rw [radMean_pair hf eqn, ← conj_cis, hc]

lemma incident (hk : k ≠ 0) (hf : COn ⊤ f Set.univ) (eqn : ∀ y, hel k f y = 0) :
    f = plane k (fun d => Complex.I * (↑k / (2 * π)) * a d) := by
  funext x
  have h1 := both ha hb rad hk hf eqn x 0
  have h2 := both ha hb rad hk hf eqn x (π/2)
  have hi : cis (π/2) = Complex.I := by
    rw [cis, mul_comm]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rw [cis_zero, map_one] at h1
  rw [hi, Complex.conj_I] at h2
  have he : 2*π*f x = Complex.I*k*plane k a x := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination -(Complex.I/4)*h1 - h2/4
  calc
    _ = Complex.I * (↑k / (2 * π)) * plane k a x := by
      have : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      field_simp
      linear_combination he
    _ = _ := by
      rw [plane, plane, ← integral_const_mul]
      congr 1
      funext d
      ring

end

-- end internal

/-- Plane synthesis with prescribed incident radiation. -/
@[expose] public def incoming (k : ℝ) (a : X 3 → ℂ) :=
  plane k (fun d => Complex.I * (↑k / (2 * π)) * a d)

variable {a : X 3 → ℂ}

-- begin internal

lemma incoming_eq (k r : ℝ) (d : X 3) :
    r • incoming k a (r • d) = sphereT (k*r) a (-d) := by
  rw [Complex.real_smul, incoming, plane, sphereT, ← integral_const_mul, ← integral_const_mul]
  congr 1
  funext w
  rw [cis, dotProduct_smul, smul_eq_mul, neg_dotProduct, dotProduct_comm w d]
  push_cast
  ring_nf

-- end internal

/-- Stationary phase for the radius-weighted incoming field. -/
public theorem incoming_bound (ha : COn ⊤ a (shell 3)) (k) :
    ∃ C : ℝ, ∀ r, 1 ≤ |k*r| → ∀ d ∈ shell 3,
      ‖r • incoming k a (r • d) - (cis (k*r)*a (-d) - cis (-k*r)*a d)‖ ≤
        C * ((1 + Real.log |k*r|) / |k*r|) := /-impl-/ by
  obtain ⟨B, -, hB⟩ := sphereT_bound
  obtain ⟨A, hA⟩ := (isCompact_shell 3).exists_bound_of_continuousOn
    (ha.angLap (l := 0) le_top).continuousOn
  refine ⟨B*A, fun r hr d hd => ?_⟩
  have e := hB _ hr (ha.lower le_top) hA _ (neg_mem_shell.mpr hd)
  rw [neg_neg] at e
  rw [incoming_eq, sub_sub_eq_add_sub, cis, cis, neg_mul, Complex.ofReal_neg,
    mul_neg, add_sub_right_comm]
  exact e.trans_eq (by ring)

end Globe

/-- Radiation rule through a linear focus. -/
public theorem radiation {k : ℝ} (hk : k ≠ 0)
    {u a b : X 3 → ℂ} (hu : COn ⊤ u Set.univ)
    (eqn : ∀ x, hel k u x = 0)
    (ha : COn ⊤ a (shell 3)) (hb : COn ⊤ b (shell 3))
    (rad : Radiates k u a b) :
    u = plane k (fun d => Complex.I * (↑k / (2 * π)) * a d) ∧
    ∀ d ∈ shell 3, b d = -a d := /-impl-/ by
  have he : u = incoming k a := incident ha hb rad hk hu eqn
  refine ⟨he, fun d hd => ?_⟩
  obtain ⟨C, hC⟩ := incoming_bound ha k
  have ht : Tendsto (fun x : ℝ => C*((1+Real.log x)/x)) atTop (𝓝 0) := by
    simpa [add_div, one_div] using
      (tendsto_inv_atTop_zero.add Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul C
  rw [← add_eq_zero_iff_eq_neg, ← norm_le_zero_iff]
  apply le_of_forall_pos_le_add
  intro ε hp
  obtain ⟨R, hR⟩ := rad _ (half_pos hp)
  have hl : Tendsto (fun r => |k*r|) atTop atTop := by
    simp only [abs_mul]
    exact tendsto_abs_atTop_atTop.const_mul_atTop (abs_pos.mpr hk)
  obtain ⟨r, h1, h2, h3⟩ := ((eventually_ge_atTop R).and ((hl.eventually (eventually_ge_atTop 1)).and
    ((ht.comp hl).eventually (ge_mem_nhds (half_pos hp))))).exists
  have i := hR _ h1 d hd
  have j := (hC _ h2 d hd).trans h3
  rw [he] at i
  rw [← one_mul ‖_‖, ← norm_cis (-k*r), ← norm_mul, zero_add, ← add_halves ε]
  exact (le_of_eq (congrArg norm (by ring))).trans ((norm_sub_le ..).trans (add_le_add j i))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic
