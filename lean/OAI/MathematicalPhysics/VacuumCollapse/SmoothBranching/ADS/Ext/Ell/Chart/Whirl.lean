module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Polar coordinates in the bolt tube

Geometry of the covering used to link fields (`Chart.Base`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.Extensions
open scoped RealArith

open Ax

open Real (sin cos)
open _root_.Filter

/-- Spatial direction (in either chart). -/
def unitDir (p : V 4) : V 3 := dir (sp p)

/-- Point in the bolt tube, with normal plane coordinates v + iu
and (unit) spatial direction n. -/
def point (u v : ℝ) (n : V 3) : V 4 := tx u ((1 + v) • n)

/-- Second normal coordinate function; the first is `y 0`. -/
def height (y : V 4) : ℝ := srad y - 1

variable {p y : V 4} {u v : ℝ} {n : V 3}

lemma srad_pos (hp : p ∈ extDom) : 0 < srad p :=
  lt_trans (by norm_num : (0:ℝ)<2) hp

lemma rad_unitDir (hp : 0 < srad p) : rad (unitDir p) = 1 :=
  rad_dir (rad_pos_iff.mp hp)

lemma cd_unitDir (hp : 0 < srad p) : ContDiffAt ℝ ω unitDir p :=
  (contDiffAt_dir (rad_pos_iff.mp hp)).comp p contDiff_sp.contDiffAt

lemma cd_height (hp : 0 < srad p) : ContDiffAt ℝ ω height p :=
  (contDiffAt_srad hp).sub contDiffAt_const

lemma height_point (hv : 0 < 1+v) (hn : rad n = 1) :
    height (point u v n) = v := by
  rw [height, point, srad, sp_tx, rad_smul, hn, abs_of_pos hv]
  rarith

lemma unitDir_point (hv : 0 < 1+v) (hn : rad n = 1) :
    unitDir (point u v n) = n := by
  rw [unitDir, point, sp_tx, dir_smul hv, dir_eq hn]

lemma point_self (y : V 4) : point (y 0) (height y) (unitDir y) = y := by
  rw [point, height, add_sub_cancel, unitDir, srad, rad_smul_dir, tx_sp]

lemma rho_eq (y : V 4) : rho y = y 0 ^ 2 + height y ^ 2 := rfl

lemma rho_nonneg (y : V 4) : 0 ≤ rho y :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma wick_srad (hy : y ∈ wickDom) : 0 < srad y := by
  have e : rho y < 1 := lt_trans hy (by norm_num)
  rw [rho] at e
  rarith [e, sq_nonneg (y 0), sq_nonneg (srad y)]

lemma rho_zero (y : V 4) : rho y = 0 ↔ y 0 = 0 ∧ height y = 0 := by
  rw [rho_eq, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]

lemma rho_point (hv : 0 < 1+v) (hn : rad n = 1) :
    rho (point u v n) = u^2+v^2 := by
  rw [rho_eq, height_point hv hn]; rfl

lemma point_pos (h : u^2+v^2 < 1) : 0 < 1+v := by
  rarith [h, sq_nonneg u, sq_nonneg (1+v)]

lemma norm_le (y : V 4) : ‖y‖ ≤ rho y + 2 := by
  conv_lhs => rw [← tx_sp y, norm_tx]
  rw [Real.norm_eq_abs, rho]
  refine max_le (abs_le.mpr ⟨?_,?_⟩) ((norm_le_rad _).trans ?_)
  · rarith [sq_nonneg (y 0+1), sq_nonneg (y 0), sq_nonneg (srad y-1)]
  · rarith [sq_nonneg (y 0-1), sq_nonneg (y 0), sq_nonneg (srad y-1)]
  · change srad y ≤ _
    rarith [sq_nonneg (srad y-1), sq_nonneg (y 0), sq_nonneg (srad y-2)]

lemma compact_rho (c : ℝ) : IsCompact {y : V 4 | rho y ≤ c} := by
  refine (isCompact_closedBall (0 : V 4) (c+2)).of_isClosed_subset
    (isClosed_le continuous_rho continuous_const) ?_
  intro y hy
  exact mem_closedBall_zero_iff.mpr ((norm_le y).trans (add_le_add_left hy _))

lemma whirl_eq (p : V 4) :
    whirl p = point (√(srad p - 2) * sin (p 0 / 4))
      (√(srad p - 2) * cos (p 0 / 4)) (unitDir p) := rfl

private lemma sq_trig (hp : p ∈ extDom) :
    (√(srad p - 2) * sin (p 0 / 4))^2 + (√(srad p - 2) * cos (p 0 / 4))^2 =
      srad p - 2 := by
  rw [mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one,
    Real.sq_sqrt (sub_pos.mpr hp).le]

private lemma whirl_pos (hp : p ∈ overlap) : 0 < 1 + √(srad p - 2) * cos (p 0 / 4) :=
  point_pos ((sq_trig hp.1).trans_lt (sub_lt_iff_lt_add.mpr (hp.2.trans (by norm_num))))

lemma rho_whirl (hp : p ∈ overlap) : rho (whirl p) = srad p - 2 := by
  rw [whirl_eq, rho_point (whirl_pos hp) (rad_unitDir (srad_pos hp.1)), sq_trig hp.1]

lemma unitDir_whirl (hp : p ∈ overlap) : unitDir (whirl p) = unitDir p :=
  unitDir_point (whirl_pos hp) (rad_unitDir (srad_pos hp.1))

lemma height_whirl (hp : p ∈ overlap) :
    height (whirl p) = √(srad p - 2) * cos (p 0 / 4) :=
  height_point (whirl_pos hp) (rad_unitDir (srad_pos hp.1))

lemma whirl_mem (hp : p ∈ overlap) : whirl p ∈ wickDom := by
  change rho (whirl p) < _
  rw [rho_whirl hp, sub_lt_iff_lt_add]
  exact hp.2.trans_eq (by norm_num)

lemma cd_whirl (hp : p ∈ extDom) : ContDiffAt ℝ ω whirl p :=
  let t : ContDiffAt ℝ ω (fun p : V 4 => p 0 / 4) p :=
    (contDiff_apply ..).contDiffAt.div_const _
  let r := ((contDiffAt_srad (k := ω) (srad_pos hp)).sub contDiffAt_const).sqrt
    ((sub_pos.mpr hp).ne')
  (r.mul t.sin).tx ((contDiffAt_const.add (r.mul t.cos)).smul (cd_unitDir (srad_pos hp)))

lemma whirl_surj (hy : y ∈ wickDom) (h : 0 < rho y) : ∃ p ∈ overlap, whirl p = y := by
  let z : ℂ := ⟨height y, y 0⟩
  have zn : √(rho y) = ‖z‖ := by
    rw [Complex.norm_def, Complex.normSq_apply, rho_eq]
    congr 1
    change _ = height y * _ + y 0 * _
    rw [add_comm, sq, sq]
  let p := tx (z.arg * 4) ((rho y + 2) • unitDir y)
  have hr : 0 < rho y + 2 := add_pos h (by norm_num)
  have e : srad p = rho y + 2 := by
    simp only [srad, p]
    rw [sp_tx, rad_smul, rad_unitDir (wick_srad hy), abs_of_pos hr, mul_one]
  have f : unitDir p = unitDir y := by
    unfold p unitDir; rw [sp_tx, dir_smul hr, dir_dir]
  refine ⟨p, ⟨?_,?_⟩, ?_⟩
  · rw [e]; exact lt_add_of_pos_left _ h
  · rw [e]
    have h' : rho y < 0.2 := hy
    exact (add_lt_add_left h' _).trans_eq (by norm_num)
  · have t : p 0 / 4 = z.arg := mul_div_cancel_right₀ _ (by norm_num)
    rw [whirl_eq, e, f, t, add_sub_cancel_right, zn, Complex.norm_mul_cos_arg,
      Complex.norm_mul_sin_arg]
    exact point_self y

lemma dense_whirl (hy : y ∈ wickDom) : y ∈ closure (whirl '' overlap) := by
  rcases (rho_nonneg y).eq_or_lt with h|h
  · have hz := (rho_zero y).mp h.symm
    have t : Tendsto (fun u => tx u (sp y)) (𝓝[>] 0) (𝓝 y) := by
      conv_rhs => rw [← tx_sp y, hz.1]
      exact (continuous_id.tx continuous_const).continuousAt.mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto t
    filter_upwards [t.eventually (isOpen_wickDom.eventually_mem hy), self_mem_nhdsWithin] with u hu hpos
    exact whirl_surj hu (by
      rw [rho, tx_zero]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpos) (sq_nonneg _))
  · exact subset_closure (whirl_surj hy h)

/-! ## Tangent formulas -/

def dn (p v : V 4) : V 3 := fderiv ℝ unitDir p v

lemma dn_eq (hp : 0 < srad p) (v : V 4) :
    dn p v = (srad p)⁻¹ • (sp v - (dr p ⬝ᵥ v) • unitDir p) := by
  have hs := rad_pos_iff.mp hp
  change fderiv ℝ (dir ∘ spCLM 3) p v = _
  rw [fderiv_comp p (differentiableAt_dir (show spCLM 3 p ≠ 0 from hs))
    (spCLM 3).differentiableAt, (spCLM 3).fderiv, ContinuousLinearMap.comp_apply,
    spCLM_apply, spCLM_apply, fderiv_dir hs]
  conv_rhs =>
    arg 2; arg 2; arg 1
    rw [dr, dotProduct, Fin.sum_univ_succ, tx_zero, zero_mul, zero_add]
    simp only [tx_succ]
  rfl

lemma tangent_zero (hp : 0 < srad p) {v : V 4}
    (ht : v 0 = 0) (hr : dr p ⬝ᵥ v = 0) (hn : dn p v = 0) : v = 0 := by
  rw [dn_eq hp, hr, zero_smul, sub_zero, smul_eq_zero] at hn
  conv_lhs => rw [← tx_sp v, ht, hn.resolve_left (inv_pos.mpr hp).ne']
  exact tx_zero_zero

lemma curve_srad {p : ℝ → V 4} {v : V 4} {x : ℝ} (d : HasDerivAt p v x)
    (hp : 0 < srad (p x)) :
    HasDerivAt (fun t => srad (p t)) (dr (p x) ⬝ᵥ v) x := by
  rw [← fderiv_srad hp]
  exact ((contDiffAt_srad hp).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x d

lemma curve_dn {p : ℝ → V 4} {v : V 4} {x : ℝ} (d : HasDerivAt p v x)
    (hp : 0 < srad (p x)) :
    HasDerivAt (fun t => unitDir (p t)) (dn (p x) v) x :=
  ((cd_unitDir hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x d

/-- Two 1-forms in the normal plane: the derivative of rho and
the smooth angular form. -/
def radialForm (y : V 4) : V 4 := (2*y 0) • dt + (2*height y) • dr y

def angularForm (y : V 4) : V 4 := height y • dt - y 0 • dr y

lemma curve_rho {y : ℝ → V 4} {w : V 4} {x : ℝ} (d : HasDerivAt y w x)
    (hy : 0 < srad (y x)) :
    HasDerivAt (fun t => rho (y t)) (radialForm (y x) ⬝ᵥ w) x := by
  refine (((hasDerivAt_pi.mp d 0).pow 2).add (((curve_srad d hy).sub_const 1).pow 2)).congr_deriv ?_
  simp [radialForm, height, add_dotProduct]

structure PlaneLink (p v w : V 4) : Prop where
  radial : radialForm (whirl p) ⬝ᵥ w = dr p ⬝ᵥ v
  angular : angularForm (whirl p) ⬝ᵥ w = (srad p - 2) * (v 0 / 4)
  sphere : dn (whirl p) w = dn p v

private lemma angle {r θ : ℝ → ℝ} {r' θ' x : ℝ}
    (hr : HasDerivAt r r' x) (hθ : HasDerivAt θ θ' x)
    {u v : ℝ → ℝ} {u' v' : ℝ} (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x)
    (eu : u =ᶠ[𝓝 x] fun t => r t * sin (θ t))
    (ev : v =ᶠ[𝓝 x] fun t => r t * cos (θ t)) :
    v x * u' - u x * v' = r x ^ 2 * θ' := by
  rw [hu.unique ((hr.mul hθ.sin).congr_of_eventuallyEq eu),
    hv.unique ((hr.mul hθ.cos).congr_of_eventuallyEq ev), eu.self_of_nhds, ev.self_of_nhds]
  rarith [Real.sin_sq_add_cos_sq (θ x) * (r x ^ 2 * θ')]

private lemma via_path {p : ℝ → V 4} {x : ℝ} {v w : V 4} (hp : p x ∈ overlap)
    (d : HasDerivAt p v x) (e : HasDerivAt (fun t => whirl (p t)) w x) :
    PlaneLink (p x) v w := by
  have r := srad_pos hp.1
  have r' := wick_srad (whirl_mem hp)
  have rp : 0 < srad (p x)-2 := sub_pos.mpr hp.1
  have ds := (curve_srad d r).sub_const 2
  have h := d.continuousAt.eventually (isOpen_overlap.eventually_mem hp)
  constructor
  · exact (curve_rho e r').unique (ds.congr_of_eventuallyEq (h.mono fun _ ht => rho_whirl ht))
  · rw [angularForm, sub_dotProduct, smul_dotProduct, smul_dotProduct, dt_dotProduct]
    conv_rhs => rw [← Real.sq_sqrt rp.le]
    exact angle (ds.sqrt rp.ne') ((hasDerivAt_pi.mp d 0).div_const 4)
      (hasDerivAt_pi.mp e 0) ((curve_srad e r').sub_const 1)
      .rfl (h.mono fun _ ht => height_whirl ht)
  · exact (curve_dn e r').unique ((curve_dn d r).congr_of_eventuallyEq
      (h.mono fun _ ht => unitDir_whirl ht))

lemma plane_link (hp : p ∈ overlap) (v : V 4) : PlaneLink p v (jacmat whirl p *ᵥ v) := by
  rw [jacmat_mulVec]
  have d : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  generalize h : (fun t : ℝ => p + t • v) = q at d
  have hq : q 0 = p := by simp only [← h, zero_smul, add_zero]
  subst p
  exact via_path hp d
    (((cd_whirl hp.1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 d)

lemma whirl_ne (hp : p ∈ overlap) : (jacmat whirl p).det ≠ 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v, hv, hz⟩
  have h := plane_link hp v
  rw [hz] at h
  apply hv
  apply tangent_zero (srad_pos hp.1)
  · have hr := h.angular.symm
    rw [dotProduct_zero] at hr
    exact (div_eq_zero_iff.mp
      ((mul_eq_zero.mp hr).resolve_left (sub_pos.mpr hp.1).ne')).resolve_right (by norm_num)
  · rw [← h.radial, dotProduct_zero]
  · rw [← h.sphere, dn, map_zero]

lemma whirl_ne_complex (hp : p ∈ overlap) :
    ((jacmat whirl p).map Complex.ofReal).det ≠ 0 := by
  change (Complex.ofRealHom.mapMatrix (jacmat whirl p)).det ≠ 0
  rw [← RingHom.map_det, Ne, map_eq_zero]
  exact whirl_ne hp

lemma imag_ne : imag.det ≠ 0 := by
  rw [imag, Matrix.det_diagonal, Fin.prod_univ_four]; simp

/-! ## Uniqueness -/

variable {k : Rank} {f g : Pair k}

lemma Linked.iff_eq (hf : Linked f) (hg : Linked g) (hp : p ∈ overlap) :
    f.1 p = g.1 p ↔ f.2 (whirl p) = g.2 (whirl p) := by
  rw [← (k.pull_injective (whirl_ne_complex hp)).eq_iff, hf _ hp, hg _ hp,
    (k.pull_injective imag_ne).eq_iff, k.cast_injective.eq_iff]

lemma Linked.eq_on (hf : Linked f) (hg : Linked g)
    (cf : ContinuousOn f.2 wickDom) (cg : ContinuousOn g.2 wickDom)
    (h : Set.EqOn f.1 g.1 overlap) : Set.EqOn f.2 g.2 wickDom := by
  refine Set.EqOn.of_subset_closure ?_ cf cg ?_ (fun _ => dense_whirl)
  · rintro _ ⟨p,hp,rfl⟩
    exact (hf.iff_eq hg hp).mp (h hp)
  · rintro _ ⟨p,hp,rfl⟩
    exact whirl_mem hp

lemma partner_eq {f : V 4 → k.R} {g : V 4 → k.C}
    (h : Linked (f,g)) (cg : ContinuousOn g wickDom) :
    Set.EqOn (partner k f) g wickDom :=
  have h' : Linked (f,partner k f) ∧ ContinuousOn (partner k f) wickDom :=
    Classical.epsilon_spec (p := fun g => Linked (f, g) ∧ ContinuousOn g wickDom) ⟨g,h,cg⟩
  h'.1.eq_on h h'.2 cg (fun _ _ => rfl)

lemma recover_real (h : Linked f) (hp : p ∈ overlap) :
    f.1 p = k.re (k.pull imag⁻¹ (k.pull ((jacmat whirl p).map Complex.ofReal) (f.2 (whirl p)))) := by
  rw [h p hp, k.inv_pull_pull imag_ne, Rank.re_cast]

lemma recover_wick (h : Linked f) (hp : p ∈ overlap) :
    f.2 (whirl p) = k.pull ((jacmat whirl p).map Complex.ofReal)⁻¹
      (k.pull imag (k.cast (f.1 p))) := by
  rw [← h p hp, k.inv_pull_pull (whirl_ne_complex hp)]

/-! ## Smooth recovery formulas

On overlap one field member is given by the other by composition and
multiplication by a matrix (both fixed and smooth). This is useful for
transferring local estimates. -/

lemma whirl_inverse (hp : p ∈ overlap) :
    ∃ f : V 4 → V 4, f (whirl p) = p ∧ ContDiffAt ℝ ω f (whirl p) ∧
      ∀ᶠ y in 𝓝 (whirl p), whirl (f y) = y := by
  have h := cd_whirl hp.1
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let L : V 4 ≃L[ℝ] V 4 :=
    ((jacmat whirl p).toLinearEquiv'
      (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr (whirl_ne hp))).invertible).toContinuousLinearEquiv
  have d : HasStrictFDerivAt whirl (L : V 4 →L[ℝ] V 4) p := by
    have e : (L : V 4 →L[ℝ] V 4) = fderiv ℝ whirl p :=
      ContinuousLinearMap.ext fun v => jacmat_mulVec _ _ v
    rw [e]
    exact h.hasStrictFDerivAt hn
  exact ⟨_, d.localInverse_apply_image,
    h.to_localInverse d.hasFDerivAt hn, d.eventually_right_inverse⟩

def viaReal (k : Rank) (p : V 4) (t : k.R) : k.C :=
  k.pull (Rank.m.cast (jacmat whirl p)⁻¹) (k.pull imag (k.cast t))

def viaWick (k : Rank) (p : V 4) (t : k.C) : k.R :=
  k.re (k.pull imag⁻¹ (k.pull (Rank.m.cast (jacmat whirl p)) t))

lemma Linked.viaReal (h : Linked f) (hp : p ∈ overlap) :
    viaReal k p (f.1 p) = f.2 (whirl p) := by
  rw [Chart.viaReal, ← h p hp, ← k.pull_mul]
  change k.pull
    (Complex.ofRealHom.mapMatrix (jacmat whirl p) *
      Complex.ofRealHom.mapMatrix (jacmat whirl p)⁻¹) _ = _
  rw [← map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (whirl_ne hp)),
    map_one, Rank.pull_one]

lemma Linked.viaWick (h : Linked f) (hp : p ∈ overlap) :
    viaWick k p (f.2 (whirl p)) = f.1 p :=
  (recover_real h hp).symm

lemma cd_viaReal (k : Rank) (hp : p ∈ overlap) (t : k.R) :
    ContDiffAt ℝ ω (Function.uncurry (viaReal k)) (p,t) := by
  have hd := ((cd_whirl hp.1).jacmat (r := ω) le_top).matrix_inv (whirl_ne hp)
  exact k.contDiffAt_pull (Rank.m.cast.contDiff.contDiffAt.comp _
    (hd.comp (f := Prod.fst) (p,t) contDiffAt_fst))
    (k.contDiffAt_pull contDiffAt_const (k.cast.contDiff.contDiffAt.comp _ contDiffAt_snd))

lemma cd_viaWick (k : Rank) (hp : p ∈ overlap) (t : k.C) :
    ContDiffAt ℝ ω (Function.uncurry (viaWick k)) (p,t) := by
  have hd : ContDiffAt ℝ ω (jacmat whirl) p := (cd_whirl hp.1).jacmat le_top
  exact k.re.contDiff.contDiffAt.comp _ (k.contDiffAt_pull contDiffAt_const
    (k.contDiffAt_pull (Rank.m.cast.contDiff.contDiffAt.comp _
      (hd.comp (f := Prod.fst) (p,t) contDiffAt_fst)) contDiffAt_snd))

lemma Linked.cd_iff (h : Linked f) (hp : p ∈ overlap) (N : ℕ∞ω) :
    ContDiffAt ℝ N f.1 p ↔ ContDiffAt ℝ N f.2 (whirl p) := by
  constructor
  · intro hf
    have r := ((cd_viaReal k hp (f.1 p)).of_le le_top).comp p (contDiffAt_id.prodMk hf)
    have hr : ContDiffAt ℝ N (f.2 ∘ whirl) p :=
      r.congr_of_eventuallyEq
        ((isOpen_overlap.eventually_mem hp).mono fun _ hq => (h.viaReal hq).symm)
    obtain ⟨g, e, dg, l⟩ := whirl_inverse hp
    have r' : ContDiffAt ℝ N (f.2 ∘ whirl) (g (whirl p)) := by rw [e]; exact hr
    exact (r'.comp (whirl p) (dg.of_le le_top)).congr_of_eventuallyEq
      (l.mono fun _ e => congrArg f.2 e.symm)
  · intro hf
    have r := ((cd_viaWick k hp (f.2 (whirl p))).of_le le_top).comp p
      (contDiffAt_id.prodMk (hf.comp p ((cd_whirl hp.1).of_le le_top)))
    exact r.congr_of_eventuallyEq
        ((isOpen_overlap.eventually_mem hp).mono fun _ hq => (h.viaWick hq).symm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart
