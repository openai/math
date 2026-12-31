module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AF.Adjoint
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import Mathlib.Analysis.ODE.Gronwall
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvIntegral

/-!
# Density, part 2: asymptotic translations

A nonzero field q representing an annihilator must tend at infinity
to a **nonzero constant with zero time component**.

1. Use both Newton weights to show *distributional* convergence of
   q(R•) to a constant. This also captures testing with a change of mass,
   which precludes a time component in the limit.
2. Show convergence also pointwise. By the transport bound on all second
   derivatives from the adjoint equations, the tangent affine function
   to q(R•) varies very slowly on balls away from zero. So q(R•) is almost
   affine there; the convergence in distributions pins it down.
3. Show the limit can't be zero. Gronwall, evolving the affine coefficients
   along any ray (this time varying R while holding z fixed).

The next file will then rule out the spatial components too, using
nonzero mass.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AF

set_option autoImplicit false

open scoped Dominance

open Set Filter Gauge AFWeight MeasureTheory
open Global Global.HK Global.Elliptic
open scoped Accelerate FastAdditive FastFD Topology ContDiff

variable {s : State} {T : Rhs →ₗ[ℝ] ℝ}

structure Large (R : ℋ ℝ) : Prop where
  one : Ev (1 ≤ R)
  big : ¬ ordinary.Dom R 1

section Moments

open AFData (g1 mass_profile_contDiff)

/-- On compact test sources with vanishing spatial moment, applying the
*weak-weight* parametrix zpot gives an allowed column. Indeed the
difference from the strong construction is purely the mass tail. -/
theorem weak_column {f : Rhs} (hf : Test f) (hk : (Decay.strong.moment f).2 = 0) :
    ∃ u, Column u ∧ zpot .weak f = inc u := by
  let c := Decay.strong.moment f
  let g x := g1 x • c
  refine ⟨(zpot .strong f, c.1/4), ⟨(zpot_good _ hf.has).2, fun j => ⟨?_, trivial⟩⟩, ?_⟩
  · exact ((zpot_dom .strong (le_max_right j 12)
      (RDom.const hf.has)).dataMono (le_max_left ..) le_rfl).has_std
  have hg := mass_profile_contDiff.differentiable (by simp)
  rw [incAt_apply, zpot_eq _ hf.has, Decay.weak_pot_test hf, zpot_eq _ hf.has, Z_add
    (fun x => (Decay.pot_cAt _ hf.has x).diff (by decide))
    (hg.smul_const c), show 4 * (c.1/4) = c.1 by ring]
  congr 1
  change Z g = _
  apply Prod.ext
  · funext x
    change (g1 x * c.1) • Idm = c.1 • g1 x • Idm
    rw [smul_smul, mul_comm]
  · funext x
    have he (i) : (grad g x i).2 = 0 := by
      have h : pd i g x = pd i g1 x • c :=
        pd_clm i ((ContinuousLinearMap.id ℝ ℝ).smulRight c) (hg x)
      simp [grad, h, c, hk]
    change z1 (grad g x) = c.1 • (0 : M)
    funext i j
    simp [z1_apply, he]

/-- Representation mod an error controlled in the weaker source norm. -/
theorem Annihilator.factor (h : Annihilator s T) :
    ∃ p : Cot, p time = 0 ∧
      ∀ f : Rhs, Test f → T f = (∫ x, p (f x)) - T (error s f) := by
  let A := T + T.comp (err_linear h.ok).lin
  let B := (LinearMap.snd ℝ ℝ (X 3)).comp Decay.strong.moment
  have ha (f) (hf : Test f) : A f = T f + T (error s f) := by
    rw [← (err_linear h.ok).lin_eq hf.has]
    rfl
  let I := (tests Y).subtype
  obtain ⟨P, hP⟩ : A.comp I ∈ (B.comp I).dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    rintro ⟨f, hf⟩ hk
    obtain ⟨u, hu, he⟩ := weak_column hf hk
    change A f = 0
    rw [ha f hf, ← map_add, error, add_sub_cancel, he]
    exact h.kills _ hu
  let p : Cot := (P.comp (charge⁻¹ • LinearMap.snd ℝ _ _)).toContinuousLinearMap
  refine ⟨p, ?_, fun f hf => ?_⟩
  · change P (charge⁻¹ • 0) = _
    simp
  · rw [eq_sub_iff_add_eq, ← ha f hf, p.integral_comp_comm hf.int,
      show A f = P (Decay.strong.moment f).2 from DFunLike.congr_fun hP.symm ⟨f, hf⟩,
      Decay.moment_test _ hf, Decay.momentTest, Decay.tag, one_smul]
    rfl

theorem dilated_test {f : Rhs} (hf : Test f) {R : ℋ ℝ} (hr : Ev (1 ≤ R)) :
    RDom (weakY 12) (fun y => f (R⁻¹ • y)) (R ^ (11/4 : ℝ)) := by
  apply RDom.wloosen (m := .sup) _
    (by norm_num [Decay.d] : -11/4 < Decay.weak.d - 2)
  refine WDom.of_sup fun i x hx => ?_
  by_cases hb : ordinary.Dom (radius i) R
  · apply ((dilated_compact hf.smooth hf.compact le_rfl (a := R⁻¹)
      (by dominance only [hr])).wdyad hx).trans
    have hp : Ev (1 ≤ radius i) := by evt []; exact radius_ge _
    dominance only [hb, hp, hr]
  have hne : x ≠ 0 := hx.resolve_right (fun h => hb (by dominance only [h, hr]))
  refine LDom.zero.congr_cv (fun y hy => ?_)
  have hs := zero_escapes hf.compact
    (escapes_smul (r := R⁻¹ * radius i) (by dominance only [hb, hr]) hy hne)
  evt [hs]
  simpa [mul_smul] using hs.symm

theorem Annihilator.Tdom (h : Annihilator s T) {f : ℋ Rhs} {a : ℋ ℝ}
    (hf : YDom 12 f a) : ordinary.Dom (T f) a :=
  Dom.of_norm (h.bound.dom hf).dom

/-- Distributional convergence under rescaling. -/
def Moment (q : X 3 → Cot) (p : Cot) :=
  ∀ {R : ℋ ℝ}, Large R → ∀ f : Rhs, Test f →
    Cv (∫ x, q (R • x) (f x)) (∫ x, p (f x))

theorem rescale (q : X 3 → Cot) (f : Rhs) {R : ℝ} (hr : 0 < R) :
    ∫ x, q (R • x) (f x) = (R^3)⁻¹ * (∫ x, q x (f (R⁻¹ • x))) := by
  have hdim : Module.finrank ℝ (X 3) = 3 := by simp [X]
  simpa only [inv_smul_smul₀ hr.ne', smul_eq_mul, hdim] using
    volume.integral_comp_smul_of_nonneg (fun x => q x (f (R⁻¹ • x))) R (hR := hr.le)

theorem Witness.moment {q} (h : Witness s T q) : ∃ p : Cot, p time = 0 ∧ Moment q p := by
  obtain ⟨p, h0, hp⟩ := h.factor
  refine ⟨p, h0, ?_⟩
  intro R hr f hf
  let g : ℋ Rhs := fun y => f (R⁻¹ • y)
  apply cv_of_diff
  have hcv : Cv (-((R^3)⁻¹ * T (error s g))) 0 := by
    have hb : ordinary.Dom (T (error s g)) (R ^ (11/4 : ℝ)) :=
      h.Tdom (error_dom h.ok (dilated_test hf hr.one))
    rw [cv_zero_iff]
    dominance only [hb, hr.one, hr.big]
  apply hcv.congr_ev
  evt [hr.one] with hr
  have hr' : 0 < R := zero_lt_one.trans_le hr
  have hg : Test g := ⟨hf.smooth.comp (contDiff_id.const_smul _),
    hf.compact.comp_smul (inv_ne_zero hr'.ne')⟩
  rw [rescale q f hr', rescale (fun _ => p) f hr', ← h.rep hg.has hg.compact, hp _ hg]
  ring

end Moments

/-! ### Compact normalization -/

variable {R : ℋ ℝ} {K : Set (X 3)}

theorem compact_max {f : ℋ (X 3 → ℝ)} (hk : IsCompact K) (hne : K.Nonempty)
    (hf : Ev (Continuous f)) :
    ∃ x : ℋ (X 3), Ev (x ∈ K ∧ IsMaxOn f K x) := by
  refine (Ev.exists_iff (r := fun x => x ∈ K ∧ IsMaxOn f K x)).mp ?_
  evt [hf]
  exact hk.exists_isMaxOn hne hf.continuousOn

/-- A field on K generally not bounded, but with relative derivative O(1/R),
has a normalization converging to a constant on K. -/
theorem normalize {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]
    {f : ℋ (X 3 → U)} (hk : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    (hr : Large R) (hf : Ev (Differentiable ℝ f))
    (hd : ∀ x : ℋ (X 3), Ev (x ∈ K) →
      ordinary.Dom (fderiv ℝ f x) (‖f x‖ / R)) :
    ∃ c : ℋ ℝ, ∃ d : ℝ, ∃ a : U, Cv c d ∧ d + ‖a‖ = 1 ∧
      ∀ x : ℋ (X 3), Ev (x ∈ K) → Cv (c • f x) a := by
  obtain ⟨p, hp⟩ := compact_max (f := fun x => ‖f x‖) hk hne (by
    evt [hf]; exact hf.continuous.norm)
  let c : ℋ ℝ := (1 + ‖f p‖)⁻¹
  obtain ⟨d, hd'⟩ := (show ordinary.Dom c 1 by unfold c; dominance only).exists_cv
  obtain ⟨a, ha⟩ := (show ordinary.Dom (c • f p) 1 by unfold c; dominance only).exists_cv
  refine ⟨c, d, a, hd', ?_, ?_⟩
  · refine tendsto_nhds_unique (hd'.add ha.norm) (cv_const.congr_ev ?_)
    unfold c
    evt []
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  · intro x hx
    have hm : ordinary.Dom (f x - f p) (‖f p‖ / R * ‖x-p‖) := by
      refine dom_segment' fun z hz => ⟨hf.mono (fun h => h _), ?_⟩
      have hz' : Ev (z ∈ K) := by evt [hz, hx, hp]; exact hconv.segment_subset hp.1 hx hz
      have hn : Ev (‖f z‖ ≤ ‖f p‖) := by evt [hz', hp]; exact hp.2 hz'
      exact ((hd z hz').trans (by dominance only [hn])).eval Dom.self_norm
    obtain ⟨_, _, hx'⟩ := exists_cv_mem hk hx
    obtain ⟨_, _, hp'⟩ := exists_cv_mem hk (Ev.and_iff.mp hp).1
    have hdiff : Cv (c • (f x - f p)) 0 := by
      rw [cv_zero_iff]; unfold c
      dominance only [hr.one, hr.big, hm, hx'.dom, hp'.dom]
    simpa only [smul_sub, sub_add_cancel, zero_add] using hdiff.add ha

theorem cv_test (hk : IsCompact K)
    {f : ℋ Scalar} {g : Scalar} (hf : Ev (Continuous f)) (hg : Continuous g)
    (h : ∀ (x : ℋ (X 3)) (x₀ : X 3), Ev (x ∈ K) → Cv x x₀ → Cv (f x) (g x₀))
    {p : Scalar} (hp : Test p) (hs : tsupport p ⊆ K) :
    Cv (∫ x, p x * f x) (∫ x, p x * g x) := by
  have hs' (u : Scalar) (x) (hx : x ∉ K) : p x * u x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx), zero_mul]
  refine cv_integral_of_cvJet (k := 0) hk (fun y hy z _ hc => ?_) (Ev.all (hs' _)) (hs' _)
  refine CvJet.of_zero (.of_ev ?_) ?_
    ((hc.post hp.smooth.continuous.continuousAt).mul (h y z hy hc))
  · exact hf.mono (fun h => (contDiff_zero.mpr (hp.smooth.continuous.mul h)).contDiffAt)
  · exact (contDiff_zero.mpr (hp.smooth.continuous.mul hg)).contDiffAt

section
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Convergence at infinity (in rescaled coordinates). -/
def Limit (q : X 3 → U) (p : U) :=
  ∀ {R : ℋ ℝ}, Large R → ∀ {z₀ : X 3}, z₀ ≠ 0 → ∀ {z : ℋ (X 3)}, Cv z z₀ → Cv (q (R • z)) p

/-- Intermediate criterion, testing continuous normalized blowdown limits
on a compact set. Will follow from distributional convergence;
convenient for separating out a rather general transport argument. -/
def Recognizes (q : X 3 → U) (p : U) :=
  ∀ {R : ℋ ℝ}, Large R → ∀ {K : Set (X 3)}, IsCompact K →
  ∀ {c : ℋ ℝ} {d : ℝ}, Cv c d →
  ∀ {g : X 3 → U}, Continuous g →
    (∀ (z : ℋ (X 3)) (z₀), Ev (z ∈ K) → Cv z z₀ → Cv (c • q (R • z)) (g z₀)) →
      ∀ x ∈ interior K, g x = d • p

theorem Moment.recognizes {q : X 3 → Cot} {p} (hm : Moment q p) (hq : Continuous q) :
    Recognizes q p := by
  intro R hr K hk c d hc g hg hl x hx
  apply ContinuousLinearMap.ext
  intro y
  refine eq_test isOpen_interior (hg.clm_apply continuous_const).continuousOn
    continuousOn_const ?_ hx
  intro φ hφ hs
  apply tendsto_nhds_unique (cv_test hk
    (f := fun z => (c • q (R • z)) y)
    (by evt []; fun_prop) (hg.clm_apply continuous_const)
    (fun z z₀ hz hz' => (hl z z₀ hz hz').post
      (continuous_id.clm_apply continuous_const).continuousAt)
    hφ (hs.trans interior_subset))
  simpa [mul_left_comm, ← integral_const_mul] using hc.mul (hm hr _ (hφ.times y))

theorem exists_large : ∃ R : ℋ ℝ, Large R := by
  obtain ⟨R, hr, h1⟩ := exists_follows (eventually_ge_atTop (1 : ℝ)).frequently
  refine ⟨R, h1, fun hb => ?_⟩
  obtain ⟨_, hc⟩ := hb.exists_cv
  exact (not_tendsto_atTop_of_tendsto_nhds hc) hr

/-! ### The affine frame -/

theorem like_scale (hr : Ev (1 ≤ R)) {z₀ : X 3} (hne : z₀ ≠ 0)
    {z : ℋ (X 3)} (hz : Cv z z₀) : Like (bracket (R • z)) R :=
  GoodPt.like (Or.inl hne) hr (hz.congr_ev (by
    evt [hr]
    rw [inv_smul_smul₀ (zero_lt_one.trans_le hr).ne']))

namespace Transport

abbrev Frame (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U] :=
  U × (X 3 →L[ℝ] U)

def affine (a : Frame U) (z : X 3) := a.1 + a.2 z

def frame (q : X 3 → U) (R : ℝ) (x : X 3) : Frame U :=
  (q x - fderiv ℝ q x x, R • fderiv ℝ q x)

/-- Intercept and slope of the tangent affine function to q(R•) at z. -/
def field (q : X 3 → U) (R : ℝ) (z : X 3) :=
  frame q R (R • z)

variable {q : X 3 → U}

theorem read_field (R : ℝ) (z) : affine (field q R z) z = q (R • z) := by
  simp [affine, field, frame]

theorem read_smul (a : Frame U) (c : ℝ) (z) : affine (c • a) z = c • affine a z := by
  simp [affine, smul_add]

variable (h : Transport q)
include h

theorem dframe (R) : Differentiable ℝ (frame q R) := by
  intro x
  have hq := (h.c x).diff (by decide)
  have hp := ((h.c x).fderiv_c (by decide)).diff1
  exact (hq.sub (hp.clm_apply differentiableAt_id)).prodMk (hp.const_smul R)

theorem dframe_eq (R x v) :
    fderiv ℝ (frame q R) x v =
      (-fderiv ℝ (fderiv ℝ q) x v x, R • fderiv ℝ (fderiv ℝ q) x v) := by
  have hq := ((h.c x).diff (by decide)).hasFDerivAt
  have hp := ((h.c x).fderiv_c (by decide)).diff1.hasFDerivAt
  rw [HasFDerivAt.fderiv (f := frame q R)
    ((hq.sub (hp.clm_apply (hasFDerivAt_id x))).prodMk (hp.const_smul R))]
  simp

theorem dframe_bd (hr : Ev (1 ≤ R)) {z₀ : X 3} (hne : z₀ ≠ 0)
    {z : ℋ (X 3)} (hz : Cv z z₀) :
    ordinary.Dom (fderiv ℝ (frame q R) (R • z))
      (‖field q R z‖ / R^2) := by
  let a : ℋ ℝ := ‖field q R z‖
  have hF : ordinary.Dom (field q R z) a := Dom.self_norm
  have hp : ordinary.Dom (R • fderiv ℝ q (R • z)) a := hF.clm (.snd ..)
  have hq : ordinary.Dom (q (R • z)) a := ((hF.clm (.fst ..)).add
    ((hp.eval hz.dom).trans (by dominance only))).congr
      (by evt []; exact read_field ..)
  have h2 := h.law hr (like_scale hr hne hz) hq (by dominance only [hp, hr])
  change ordinary.Dom _ (a/R^2)
  refine Dom.of_columns fun i => ?_
  simp_rw [h.dframe_eq]
  have hi := Dom.eval h2 (Dom.const (axis _ i))
  exact Dom.prodMk
    (((Dom.eval hi (Dom.refl.smul hz.dom)).neg).trans (by dominance only [hr]))
    ((Dom.refl.smul hi).trans (by dominance only [hr]))

theorem dfield (R) : Differentiable ℝ (field q R) :=
  (h.dframe R).comp (differentiable_id.const_smul R)

omit h in
-- Shortcut to avoid large instance searches for IsBoundedSMul.
theorem times {a : ℋ ℝ} {u : ℋ U} (hu : ordinary.Dom u a) :
    ordinary.Dom (R • u) (R*a) :=
  Dom.refl.smul hu

theorem dfield_bd (hr : Ev (1 ≤ R)) {z₀ : X 3} (hne : z₀ ≠ 0)
    {z : ℋ (X 3)} (hz : Cv z z₀) :
    ordinary.Dom (fderiv ℝ (field q R) z) (‖field q R z‖ / R) := by
  have hd := times (R := R) (h.dframe_bd hr hne hz)
  exact (hd.congr (by evt []; exact (fderiv_comp_smul R).symm)).trans
    (by dominance only [hr])

omit h in
/-- Gronwall from the open end t=0 towards t=1 for ‖F(t,t)‖,
when the growth is controlled freezing the first argument. -/
theorem gronwall (F : ℝ → ℝ → U) (g : ℝ → U)
    (hc : ∀ u, 0 < u → ContinuousAt (fun t => F t t) u)
    (hd : ∀ u, 0 < u → HasDerivAt (F u) (g u) u)
    (hf : ∀ u z, 0 < u → u < z → ‖F z z‖ ≤ ‖F u z‖)
    (hb : ∀ u : ℋ ℝ, Ev (u ∈ Ioc (0 : ℝ) 1) → ordinary.Dom (g u) ‖F u u‖) :
    ∃ C, ∀ t ∈ Ioc (0 : ℝ) 1, ‖F 1 1‖ ≤ C * ‖F t t‖ := by
  let f t := ‖F t t‖
  obtain ⟨K, hK, hg⟩ := Dom.uniform_ordinary (p := fun t => t ∈ Ioc 0 1)
    (x := g) (a := f) hb
  refine ⟨Real.exp K, fun t ht => ?_⟩
  have hbound : f 1 ≤ gronwallBound (f t) K 0 (1-t) := by
    refine le_gronwallBound_of_liminf_deriv_right_le (b := 1) (f' := fun u => ‖g u‖)
      ?_ ?_ le_rfl ?_ 1 ⟨ht.2, le_rfl⟩
    · exact fun u hu => (hc u (ht.1.trans_le hu.1)).norm.continuousWithinAt
    · intro u hu r hr
      have hp := ht.1.trans_le hu.1
      apply ((hd u hp).hasDerivWithinAt.liminf_right_slope_norm_le hr).mp
      filter_upwards [self_mem_nhdsWithin] with z hz
      intro hl
      change u < z at hz
      apply lt_of_le_of_lt _ hl
      apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (sub_pos.mpr hz)).le
      exact sub_le_sub_right (hf u z hp hz) _
    · intro u hu
      rw [add_zero]
      have hu' := Ev.const_iff.mp hg u ⟨ht.1.trans_le hu.1, hu.2.le⟩
      rwa [abs_of_nonneg (norm_nonneg _ : 0 ≤ f u)] at hu'
  apply hbound.trans
  rw [gronwallBound_ε0, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right hK.le (sub_le_self _ ht.1.le))) (norm_nonneg _)

/-- Ray lower bound: if frame nonzero at radius 1, always bounded
away from zero at large radii. Take t = 1/R. Freezing the scale R
in front of the slope gives an upper envelope going forward in t.
Derivative with scale frozen is controlled by the Hessian. -/
theorem ray_lower {x : X 3} (hx : x ≠ 0) :
    ∃ C, ∀ t ∈ Ioc (0 : ℝ) 1, ‖field q 1 x‖ ≤ C * ‖field q t⁻¹ x‖ := by
  let F u (z : ℝ) := frame q u⁻¹ (z⁻¹ • x)
  let g (u : ℝ) := fderiv ℝ (frame q u⁻¹) (u⁻¹ • x) ((-(u^2)⁻¹) • x)
  rw [show field q 1 x = F 1 1 by simp [field, F]]
  apply gronwall F g
  · intro u hu
    have hi := (hasDerivAt_inv hu.ne').continuousAt
    have hx' := hi.smul (continuousAt_const (y := x))
    have hp := ((h.c _).fderiv_c (l := 1) le_rfl).continuousAt.comp hx'
    exact ((h.c.cont.continuousAt.comp hx').sub (hp.clm_apply hx')).prodMk_nhds (hi.smul hp)
  · intro u hu
    exact (h.dframe _ _).hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_inv hu.ne').smul_const x)
  · intro u z hu hz
    simp only [F, frame, Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hu, abs_of_pos (hu.trans hz)]
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_right (inv_anti₀ hu hz.le) (norm_nonneg _))
  · intro u hu
    have hr : Ev (1 ≤ u⁻¹) := by evt [hu]; exact (one_le_inv₀ hu.1).mpr hu.2
    change ordinary.Dom _ ‖field q u⁻¹ x‖
    exact (Dom.eval (h.dframe_bd hr hx cv_const)
      (times (R := -(u^2)⁻¹) (Dom.const x))).trans (by dominance only [hr])

omit h

theorem cv_read {a : ℋ (Frame U)} {a₀} (ha : Cv a a₀)
    {z : ℋ (X 3)} {z₀} (hz : Cv z z₀) :
    Cv (affine a z) (affine a₀ z₀) :=
  Cv.post (ha.prodMk_nhds hz) (f := Function.uncurry affine)
    ((continuous_fst.fst.add (continuous_fst.snd.clm_apply continuous_snd)).continuousAt)

theorem read_const {a : Frame U} {p : U} {x : X 3}
    (he : affine a =ᶠ[𝓝 x] (fun _ => p)) :
    a = (p, 0) := by
  have hz : a.2 = 0 := by
    unfold affine at he
    simpa using he.fderiv_eq (𝕜 := ℝ)
  refine Prod.ext ?_ hz
  simpa [affine, hz] using he.eq_of_nhds

theorem unscale {v : ℋ U} {v₀ a} {c : ℋ ℝ} {d : ℝ} (ha : Cv (c • v) a)
    (hc : Cv c d) (hn : d + ‖a‖ = 1) (he : a = d • v₀) :
    Cv v v₀ := by
  subst a
  have hd : d ≠ 0 := fun hd => by simp [hd] at hn
  have hv := (hc.inv₀ hd).smul ha
  rw [inv_smul_smul₀ hd] at hv
  refine Cv.congr_ev hv ?_
  evt [hc.ev (eventually_ne_nhds hd)] with h
  exact inv_smul_smul₀ h v

variable [FiniteDimensional ℝ U] {p : U}
include h

theorem frame_limit (hm : Recognizes q p) (hr : Large R)
    {x₀ : X 3} (hne : x₀ ≠ 0) {x : ℋ (X 3)} (hx : Cv x x₀) :
    Cv (field q R x) (p, 0) := by
  -- Normalize on a small ball K.
  obtain ⟨r, hr', hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpen_compl_singleton.mem_nhds (x := x₀) hne)
  let K := Metric.closedBall x₀ r
  have hk : IsCompact K := isCompact_closedBall ..
  have hu : K ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds _ hr'
  obtain ⟨c, d, a, hc, hn, ha⟩ := normalize (f := field q R) hk (convex_closedBall ..)
    ⟨x₀, mem_of_mem_nhds hu⟩ hr (by evt []; exact h.dfield _) (fun z hz => by
      obtain ⟨_, hz', he⟩ := exists_cv_mem hk hz
      exact h.dfield_bd hr.one (hs hz') he)
  -- Thus all normalized readouts approach an affine function.
  have hl := hm hr hk hc (g := affine a)
    (continuous_const.add a.2.continuous) (fun z z₀ hz he =>
      Cv.congr_ev (cv_read (ha z hz) he) (by evt []; rw [read_smul, read_field]))
  -- It must be constant d·p, finishing.
  apply unscale (ha x (hx.ev hu)) hc hn
  rw [Prod.smul_mk, smul_zero]
  refine read_const (x := x₀) ?_
  filter_upwards [interior_mem_nhds.mpr hu] using hl

/-- The transport argument. -/
theorem limit (hm : Recognizes q p) (hnz : q ≠ 0) :
    Limit q p ∧ p ≠ 0 := by
  constructor
  · intro R hr z₀ hne z hz
    have hl := cv_read (h.frame_limit hm hr hne hz) hz
    simp_rw [read_field] at hl
    simpa [affine] using hl
  · rintro rfl
    apply hnz
    refine Continuous.ext_on (dense_compl_singleton 0) h.c.cont continuous_const ?_
    intro x hx
    obtain ⟨C, hc⟩ := h.ray_lower hx
    obtain ⟨R, hr⟩ := exists_large
    have hz : Cv (field q R x) 0 := h.frame_limit hm hr hx cv_const
    have hle : ‖field q 1 x‖ ≤ C * ‖(0 : Frame U)‖ := by
      refine ge_of_tendsto (hz.norm.const_mul C) ?_
      evt [hr.one] with hr
      have hp := zero_lt_one.trans_le hr
      simpa only [inv_inv] using hc R⁻¹ ⟨inv_pos_of_pos hp, inv_le_one_of_one_le₀ hr⟩
    have hf : field q 1 x = 0 := by simpa using hle
    simpa [hf, affine] using (read_field (q := q) 1 x).symm

end Transport
end

theorem Witness.limit {q} (h : Witness s T q) (hnz : q ≠ 0) :
    ∃ p : Cot, p time = 0 ∧ Limit q p ∧ p ≠ 0 := by
  obtain ⟨p, hp, hm⟩ := h.moment
  exact ⟨p, hp, h.transport.limit (hm.recognizes h.rq.cont) hnz⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AF
