module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RRays
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WeightCalc

/-!
# Samples in the two chambers

We verify the model asymptotics for all samples and the uniform
collar for the clock chart.

* At the vertex end, the action on connections called boost has an
  apparent singularity, removable by `regBoostA`. On the parallel
  tractor the singularity is also removable: factor out one scale in
  the horizontal slot and recover the scale slot by nullity. This
  proves the vertex estimates, hence `SampleAPI` by the quiet-center
  estimates at spatial infinity.
* `Ends`: Verify bounded geometry of the clock transitions through
  a fixed margin, using homogeneity of the change of spatial direction.
* `Scale`: express the pace and depth coefficient in sampled coordinates
  to control their clock jets and nondegeneracy. In those coordinates
  (`x`), the metric and vacuum scale are both scaled by the constant
  d^(-2), so the raised derivative is unchanged as a vector field.
  In particular pace = d(clock time) applied to it, and at a cylinder
  sample d(depth)=d(sampled scale) if d is the mesh. `end_null` supplies
  asymptotic nondegeneracy. Combining with `Ends` gives `Clock.Band`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section
open SmoothBranching.Extensions
open Cartan Ultra _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ### Smooth division by a scale -/

namespace Dilate

public section

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
  {f : ℝ × E → M} {x₀ : E}

def slope (f : ℝ × E → M) (p : ℝ × E) : M :=
  chord f (p, (0, p.2)) (1, 0)

lemma slope_zero (f : ℝ × E → M) (x : E) :
    slope f (0, x) = fderiv ℝ f (0, x) (1, 0) := by rw [slope, chord_diag]

omit [CompleteSpace M] in
lemma slope_cd (h : ContDiffAt ℝ ∞ f (0, x₀)) :
    ContDiffAt ℝ ∞ (slope f) (0, x₀) := by
  have c : ContDiffAt ℝ ∞ (chord f) ((0, x₀), (0, x₀)) :=
    contDiffAt_chord (by simpa using h) (by decide)
  exact (c.comp (f := fun p : ℝ × E => (p, ((0 : ℝ), p.2))) (0, x₀)
    (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_snd))).clm_apply contDiffAt_const

lemma ev_slope (h : ContDiffAt ℝ ∞ f (0, x₀)) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), p.1 • slope f p = f p - f (0, p.2) := by
  have c : ContinuousAt (fun p => (p, ((0 : ℝ), p.2))) ((0 : ℝ), x₀) := by fun_prop
  have h1 : ContDiffAt ℝ 1 f (0, x₀) := h.of_le (by simp)
  filter_upwards [c.eventually (eventually_chord_apply_sub (f := f) (by simpa using h1))]
    with p hp
  rw [slope, ← map_smul, show p.1 • ((1 : ℝ), (0 : E)) = p - (0, p.2) by ext <;> simp]
  exact hp

variable {x : Hy E} {d : Hy ℝ}

omit [CompleteSpace M] in
lemma slice_jet {d₀ : ℝ} (h : ContDiffAt ℝ ∞ f (d₀, x₀))
    (hd : Near (𝓝 d₀) d) (hx : Near (𝓝 x₀) x) :
    AllJetAt .base 1 (fun y => f (d, y)) x :=
  ((AllJetAt.const (Budget.bound_base.mpr hd.boundOne_norm)).prodMk
    (.id (Budget.bound_base.mpr hx.boundOne_norm))).comp_left (.of_near h (hd.prodMk hx))

omit [NormedSpace ℝ E] in
lemma ev_slice {d₀ : ℝ} (hd : Near (𝓝 d₀) d) (hx : Near (𝓝 x₀) x)
    {P : ℝ × E → Prop} (hp : ∀ᶠ p in 𝓝 (d₀, x₀), P p) :
    Ev (∀ᶠ y in 𝓝 x, P (d, y)) := by
  filter_upwards [(hd.prodMk hx).eventually (eventually_eventually_nhds.mpr hp)] with i hi
  exact (continuousAt_const.prodMk continuousAt_id).eventually hi

lemma slice_diff (h : ContDiffAt ℝ ∞ f (0, x₀))
    (hd : Near (𝓝 0) d) (hx : Near (𝓝 x₀) x) :
    AllJetAt .base d (fun y => f (d, y) - f (0, y)) x := by
  have j : AllJetAt .base d (fun _ => d) x :=
    .const (Budget.bound_base.mpr (Bound.refl _).abs)
  have k := j.smul (slice_jet (slope_cd h) hd hx)
  simp only [mul_one] at k
  refine k.congr ?_
  filter_upwards [ev_slice hd hx (ev_slope h)] with i hi
  exact hi.mono fun _ hy => hy.symm

end
end Dilate

/-! ### Vertex model -/

namespace Vertex

variable {r : Rig}

lemma rs (hr : r.Good) : 0 ∈ r.S := hr.sub (hr.lower Face.apex)

lemma good (hr : r.Good) : Good (r.A0 0) := (hr.regular _ (rs hr)).good

lemma coeff (hr : r.Good) : r.coeff 3.8 ≠ 0 ∧ r.I0 0 = -r.coeff 3.8 • X := by
  obtain ⟨c, hc, e⟩ := hr.I_tip
  simpa [Rig.coeff, e] using hc.ne'

lemma model : r.model 3.8 = regBoostA 0 (r.A0 0) := ite_eq_left rfl

lemma model_all (hr : r.Good) (q : ℝ) :
    Good (r.model q) ∧ metric (r.model q) = eta 4 ∧
    (∀ d : ℝ, 0 < d → boostA d (r.model q) = r.model q) ∧
    r.coeff q ≠ 0 := by
  rcases eq_or_ne q 3.8 with rfl | hn
  · rw [model]
    have g := good_regBoostA 0 (good hr)
    refine ⟨g, (metric_regBoostA _ (good hr).sk).trans hr.g_tip, fun d hd => ?_,
      (coeff hr).1⟩
    rw [← regBoostA_eq hd.ne' g.sk, ← regBoostA_mul, mul_zero]
  · rw [Rig.model, Rig.coeff, ite_eq_right hn, ite_eq_right hn]
    exact ⟨hr.flat_good, hr.flat_metric, hr.flat_boost, one_ne_zero⟩

variable (r) in
def raw (p : ℝ × V 4) := r.I0 (p.1 • p.2)

variable (r) in
def mid (p : ℝ × V 4) := middle (Dilate.slope (raw r) p)

variable (r) in
def bot (p : ℝ × V 4) := raw r p 1

variable (r) in
def extI (p : ℝ × V 4) :=
  tx (-bil (eta 4) (mid r p) (mid r p) / (2 * bot r p))
    (tx (bot r p) (mid r p))

variable (hr : r.Good)

lemma bot_zero (x : V 4) : bot r (0, x) = -r.coeff 3.8 := by
  simp [bot, raw, Rig.coeff]

include hr

lemma raw_cd (x : V 4) : ContDiffAt ℝ ∞ (raw r) (0, x) :=
  (hr.cd_I0 ((0 : ℝ) • x) (by rw [zero_smul]; exact rs hr)).comp
    (f := fun p : ℝ × V 4 => p.1 • p.2) (0, x) (contDiffAt_fst.smul contDiffAt_snd)

lemma mid_zero (x : V 4) :
    mid r (0, x) = r.coeff 3.8 • (coframe (r.A0 0) *ᵥ x) := by
  have d :=
    ((raw_cd hr x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ => (t, x)) 0
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 x))
  have d' : DifferentiableAt ℝ r.I0 ((0 : ℝ) • x) := by
    rw [zero_smul]; exact (hr.cd_I0 _ (rs hr)).differentiableAt (by simp)
  have e := d.unique (ray_deriv d')
  have h := eval_D r.A0 r.I0 0 x
  rw [hr.parallel _ (rs hr), (coeff hr).2, Matrix.mulVec_smul, ← evalOne_e, neg_smul] at h
  have h0 : evalOne (0 : Fin 4 → V 6) x = 0 := by simp [evalOne]
  rw [h0, ← sub_eq_add_neg] at h
  rw [mid, Dilate.slope_zero, e, zero_smul, sub_eq_zero.mp h.symm, middle_smul, coframe_mulVec]

lemma extI_zero (x : V 4) : extI r (0, x) = r.modelI 3.8 x := by
  rw [extI, bot_zero, mid_zero hr, bil_smul_left, bil_smul_right,
    ← bil_pull, ← metric_eq (good hr).sk, show metric (r.A0 0) = _ from hr.g_tip,
    Rig.modelI, model, coframe_regBoostA _ (good hr).sk, Rig.quad]
  congr 1
  field_simp [(coeff hr).1]

lemma bot_ne (x : V 4) : bot r (0, x) ≠ 0 := by rw [bot_zero]; exact neg_ne_zero.mpr (coeff hr).1

lemma extI_cd (x : V 4) : ContDiffAt ℝ ∞ (extI r) (0, x) := by
  have cb : ContDiffAt ℝ ∞ (bot r) (0, x) := contDiffAt_pi.mp (raw_cd hr x) 1
  have cm : ContDiffAt ℝ ∞ (mid r) (0, x) := cd_middle (Dilate.slope_cd (raw_cd hr x))
  exact (((contDiffAt_const.bil cm cm).neg).div (contDiffAt_const.mul cb)
    (mul_ne_zero two_ne_zero (bot_ne hr x))).tx (cb.tx cm)

lemma ev_mem (x : V 4) : ∀ᶠ p : ℝ × V 4 in 𝓝 (0, x), p.1 • p.2 ∈ r.S :=
  (continuousAt_fst.smul continuousAt_snd).eventually (hr.isOpen.eventually_mem (by
    change (0 : ℝ) • x ∈ r.S
    rw [zero_smul]
    exact rs hr))

omit hr in
lemma tx_null (v : V 6) (hv : v 1 ≠ 0) (hz : pair v v = 0) :
    tx (-bil (eta 4) (middle v) (middle v) / (2 * v 1))
      (tx (v 1) (middle v)) = v := by
  refine Eq.trans ?_ (tx_middle v)
  congr 1
  rw [pair_slots] at hz
  field_simp
  linarith

lemma ev_extI (x : V 4) :
    ∀ᶠ p : ℝ × V 4 in 𝓝 (0, x), p.1 ≠ 0 → extI r p = boostI p.1 (raw r p) := by
  have cb : ContinuousAt (bot r) (0, x) :=
    (contDiffAt_pi.mp (raw_cd hr x) 1).continuousAt
  filter_upwards [Dilate.ev_slope (raw_cd hr x), ev_mem hr x, cb.eventually_ne (bot_ne hr x)]
    with p e hp hb hd
  have hz : middle (raw r (0, p.2)) = 0 := by
    rw [raw, zero_smul, (coeff hr).2, middle_smul, middle_X, smul_zero]
  have em : middle (boostI p.1 (raw r p)) = mid r p := by
    have hm := congrArg middle e
    rw [middle_sub, middle_smul, hz, sub_zero] at hm
    rw [middle_boostI, ← hm, inv_smul_smul₀ hd, mid]
  have eb : boostI p.1 (raw r p) 1 = bot r p := boostI_bottom hd _
  rw [extI, ← em, ← eb]
  apply tx_null _ (eb.trans_ne hb)
  rw [pair_boostI hd, raw, hr.null _ hp, mul_zero]

end Vertex

namespace Scale

@[expose] public section

def map (d : ℝ) (f : V 4 → V 4) (x : V 4) := f (d • x)

variable (r : Rig)

def potential (d : ℝ) (f : V 4 → V 4) (x : V 4) : Fiber :=
  boostA d (pullback r.A0 f (d • x))

def vacuum (d : ℝ) (f : V 4 → V 4) (x : V 4) : V 6 :=
  boostI d (r.I0 (map d f x))

def g (d : ℝ) (f : V 4 → V 4) (x : V 4) := metric (potential r d f x)

def omega (d : ℝ) (f : V 4 → V 4) (x : V 4) := r.Ω0 (map d f x) / d ^ 2

lemma top (d : ℝ) (f : V 4 → V 4) (x : V 4) :
    omega r d f x = vacuum r d f x 0 := by
  rw [omega, Rig.Ω0, vacuum, boostI_top, div_eq_mul_inv, inv_pow, mul_comm]

end

open Vertex
variable {r : Rig} {d : Hy ℝ} {x : Hy (V 4)} {f : V 4 → V 4} {q : ℝ}

public lemma rate (hd : d ≺ 1) : Near (𝓝 0) (d ^ (0.8 : ℝ)) := by
  simpa [Real.zero_rpow (by norm_num : (0.8 : ℝ) ≠ 0)] using
    (near_zero_iff.mpr hd).map_nhds (continuousAt_id.rpow_const
      (Or.inr (by norm_num : (0 : ℝ) ≤ 0.8)))

def extA (r : Rig) (p : ℝ × V 4) := regBoostA p.1 (r.A0 (p.1 • p.2))

lemma extA_zero (r : Rig) (x : V 4) : extA r (0, x) = r.model 3.8 := by rw [model, extA, zero_smul]

lemma extA_cd (hr : r.Good) (x : V 4) : ContDiffAt ℝ ∞ (extA r) (0, x) :=
  cd_regBoostA contDiffAt_fst ((hr.regular _ (Vertex.ev_mem hr x).self_of_nhds).cd.comp
    (f := fun p : ℝ × V 4 => p.1 • p.2) (0, x) (contDiffAt_fst.smul contDiffAt_snd))

lemma both_ends (hr : r.Good) (h : Sample r q d f x) (hd : d ≺ 1) :
    AllJetAt .base (d ^ (0.8 : ℝ)) (fun y => potential r d f y - r.model q) x ∧
    AllJetAt .base (d ^ (0.8 : ℝ)) (fun y => vacuum r d f y - r.modelI q y) x := by
  rcases h.cases with ⟨-, rfl, rfl⟩ | ⟨-, rfl, hz, rfl, hg⟩ | hb
  · have hn := near_zero_iff.mpr hd
    have hw : d ≲ d ^ (0.8 : ℝ) := by
      refine .of_le (h.pos.mono fun h => h.le) ?_
      filter_upwards [h.pos, hn.ev_lt (Near.const 1) zero_lt_one] with i hp hle
      exact (Real.rpow_one _).ge.trans
        (Real.rpow_le_rpow_of_exponent_ge hp hle.le (by norm_num))
    obtain ⟨a, ha⟩ := h.unit.1.shadowOne_norm
    constructor
    · refine ((Dilate.slice_diff (extA_cd hr a) hn ha).mono (Budget.bound_base.mpr hw)).congr ?_
      filter_upwards [h.pos, Dilate.ev_slice hn ha (ev_mem hr a)] with i hp he
      filter_upwards [he] with y hy
      rw [potential, pullback_id, extA_zero, extA, regBoostA_eq hp.ne' (hr.regular _ hy).good.sk]
    · refine ((Dilate.slice_diff (extI_cd hr a) hn ha).mono (Budget.bound_base.mpr hw)).congr ?_
      filter_upwards [h.pos, Dilate.ev_slice hn ha (ev_extI hr a)] with i hp he
      filter_upwards [he] with y hy
      rw [extI_zero hr, hy hp.ne']; rfl
  · obtain ⟨ha, hi⟩ := hr.estimates d x h.pos hd hz hg
    have ea : r.model 0.8 = r.flat := ite_eq_right (by norm_num)
    have ec : r.coeff 0.8 = 1 := ite_eq_right (by norm_num)
    have ei : r.modelI 0.8 = r.flatI := by
      funext y
      rw [Rig.modelI, Rig.quad, ec, ea, one_mul, one_smul]
      rfl
    rw [ei, ea]
    exact ⟨ha, hi⟩
  · exact (hd hb.1.2).elim

public lemma near_rate {E : Type} [NormedAddCommGroup E] {x y : Hy E} {a : E}
    (hd : d ≺ 1) (he : ‖x - y‖ ≲[.base] d ^ (0.8 : ℝ)) (hy : Near (𝓝 a) y) :
    Near (𝓝 a) x := by
  have b := (Budget.bound_base.mp he).trans_strict (near_zero_iff.mp (rate hd))
  have hz : Near (𝓝 0) (x - y) := tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr b)
  simpa only [zero_add, sub_add_cancel] using hz.add hy

public lemma end_g (hr : r.Good) (h : Sample r q d f x) (hd : d ≺ 1) :
    Near (𝓝 (eta 4)) (g r d f x) := by
  rw [← (model_all hr q).2.1]
  exact (near_rate hd (both_ends hr h hd).1.val (Near.const _)).map_nhds
    (cd_metric (k := ∞) contDiffAt_id).continuousAt

lemma modelI_cd (r : Rig) (q : ℝ) (x : V 4) :
    ContDiffAt ℝ ∞ (r.modelI q) x :=
  ((contDiffAt_const.mul (contDiffAt_const.bil contDiffAt_id contDiffAt_id)).div_const _).tx
    (contDiffAt_const.tx ((contDiffAt_const.matrix_mulVec contDiffAt_id).const_smul _))

public lemma bound_models (hr : r.Good) (h : Sample r q d f x) :
    AllJetAt .base 1 (potential r d f) x ∧ AllJetAt .base 1 (vacuum r d f) x ∧
      ∃ G, G.det ≠ 0 ∧ Near (𝓝 G) (g r d f x) := by
  obtain ⟨a, ha⟩ := h.unit.1.shadowOne_norm
  by_cases hd : d ≺ 1
  · obtain ⟨ea, ei⟩ := both_ends hr h hd
    have hb := Budget.bound_base.mpr (rate hd).boundOne
    constructor
    · simpa only [sub_add_cancel] using
        (ea.mono hb).add (.of_near (contDiffAt_const (c := r.model q)) ha)
    constructor
    · simpa only [sub_add_cancel] using
        (ei.mono hb).add (.of_near (modelI_cd r q a) ha)
    · refine ⟨_, ?_, end_g hr h hd⟩
      rw [← (model_all hr q).2.1]
      exact (model_all hr q).1.det
  rcases h.cases with he | he | ⟨he, rfl, z, hz, hn⟩
  · exact (hd he.1).elim
  · exact (hd he.1).elim
  obtain ⟨t, ht, ht'⟩ := he.shadowOne
  obtain rfl := hn.unique (ht'.smul ha)
  have c : ContDiffAt ℝ ∞ (fun p => p.1 • p.2) (t, a) := contDiffAt_fst.smul contDiffAt_snd
  have ca : ContDiffAt ℝ ∞ (fun p => potential r p.1 id p.2) (t, a) := by
    unfold potential; rw [pullback_id]
    exact cd_boostA contDiffAt_fst ht
      ((hr.regular _ hz).cd.comp (f := fun p : ℝ × V 4 => p.1 • p.2) (t, a) c)
  have ci : ContDiffAt ℝ ∞ (fun p => vacuum r p.1 id p.2) (t, a) :=
    cd_boostI contDiffAt_fst ht ((hr.cd_I0 _ hz).comp (f := fun p : ℝ × V 4 => p.1 • p.2) (t, a) c)
  refine ⟨Dilate.slice_jet ca ht' ha, Dilate.slice_jet ci ht' ha,
    metric (potential r t id a), ?_, (ht'.prodMk ha).map_nhds (cd_metric ca).continuousAt⟩
  rw [potential, pullback_id, metric_boostA ht]
  exact (hr.regular _ hz).good.det

public lemma omega_jet (hr : r.Good) (h : Sample r q d f x) :
    AllJetAt .base 1 (omega r d f) x :=
  ((bound_models hr h).2.1.apply 0).congr (.of_forall (.of_forall (top r d f)))

public lemma end_omega (hr : r.Good) (h : Sample r q d f x) (hd : d ≺ 1) :
    AllJetAt .base (d ^ (0.8 : ℝ)) (fun y => omega r d f y - r.quad q y) x :=
  ((both_ends hr h hd).2.apply 0).congr (.of_forall (.of_forall fun _ =>
    congrArg (· - _) (top ..)))

public theorem samples : SampleAPI where
  model := model_all
  bounds hr := fun h => by
    obtain ⟨ha, hi, G, hg, hn⟩ := bound_models hr h
    exact ⟨ha, hi, omega_jet hr h, (hn.map_nhds continuousAt_id.matrix_det).orderOne hg⟩
  ends hr := fun h hd =>
    ⟨(both_ends hr h hd).1, (both_ends hr h hd).2, end_omega hr h hd⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.Scale.samples

end Scale

/-! ### Fixed angular charts down to both ends

Both scale charts have an exact homogeneous angular map. At the
late end we need its inverse on a fixed tube. This follows from
the assumed properties of the margin chart, including regularity
on an open sector.
-/

namespace Ends

open Scale Clock

/-- The chart at one end. `false` at the vertex (also compact portions),
`true` at spatial infinity. -/
def chart (r : Rig) : Bool → V 4 → V 4
  | false => id
  | true => r.YZ

def domain (r : Rig) : Bool → Set (V 4)
  | false => {x | 0 < x 0}
  | true => r.zonePlus

def angle (r : Rig) : Bool → V 4 → V 3
  | false => fun x => (x 0)⁻¹ • sp x
  | true => fun x => r.ψ ((1.4 / gap x) • sp x)

def radius : Bool → V 4 → ℝ
  | false => fun x => x 0
  | true => gap

def flip : Bool → ℝ → ℝ
  | false => id
  | true => fun t => topTime - t

lemma flip_flip (j : Bool) (t : ℝ) : flip j (flip j t) = t := by cases j <;> simp [flip]

lemma continuous_radius (j : Bool) : Continuous (radius j) := by
  cases j
  · exact continuous_apply _
  · exact continuous_gap

variable {j : Bool} {r : Rig} {x y : V 4} {t : ℝ}

lemma chart_time (r : Rig) (j : Bool) (x : V 4) :
    chart r j x 0 = flip j (radius j x) := by cases j <;> rfl

lemma chart_tx (hx : x ∈ domain r j) :
    chart r j x = tx (flip j (radius j x)) (flip j (radius j x) • angle r j x) := by
  cases j
  · change 0 < x 0 at hx
    simp [chart, flip, radius, angle, smul_inv_smul₀ hx.ne']
  · rfl

lemma domain_open (r : Rig) (j : Bool) : IsOpen (domain r j) := by
  cases j
  · exact isOpen_lt continuous_const (continuous_apply _)
  · exact r.isOpen_zonePlus

lemma domain_smul (ht : 0 < t) (hx : x ∈ domain r j) : t • x ∈ domain r j := by
  cases j
  · exact mul_pos ht hx
  rw [domain, Rig.zonePlus, mem_ofPred, sp_smul, rad_smul, abs_of_pos ht, Pi.smul_apply, smul_eq_mul,
    mul_left_comm (-(1 + r.κ)), mul_left_comm (r.a + r.κ)]
  exact ⟨mul_pos ht hx.1, mul_lt_mul_of_pos_left hx.2.1 ht, mul_lt_mul_of_pos_left hx.2.2 ht⟩

lemma radius_smul (j : Bool) (ht : 0 < t) (x : V 4) :
    radius j (t • x) = t * radius j x := by
  cases j
  · rfl
  · exact gap_smul ht.le x

lemma angle_smul (r : Rig) (j : Bool) (ht : 0 < t) (x : V 4) :
    angle r j (t • x) = angle r j x := by
  cases j
  · simp [angle, sp_smul, mul_inv_rev, mul_smul, inv_smul_smul₀ ht.ne']
  · simp [angle, sp_smul, gap_smul ht.le, div_eq_mul_inv, mul_inv_rev,
      mul_smul, inv_smul_smul₀ ht.ne']

lemma radius_cd (hx : x ∈ domain r j) : ContDiffAt ℝ ∞ (radius j) x := by
  cases j
  · exact (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt
  · exact contDiffAt_gap (rad_pos_iff.mp hx.1)

variable (hr : r.Good)
include hr

lemma radius_pos (hx : x ∈ domain r j) : 0 < radius j x := by
  cases j
  · exact hx
  exact sub_pos.mpr (hx.2.2.trans (mul_lt_mul_of_pos_right
    (hr.margin.1.trans (by norm_num)) hx.1))

lemma buffer_scale (hx : x ∈ domain r true) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), d • x ∈ r.buffer := by
  have h0 : (0 : ℝ) * gap x < r.cap + r.κ := by simpa using add_pos hr.cap_pos hr.κ_pos
  filter_upwards [self_mem_nhdsWithin,
    (continuous_id'.mul continuous_const).continuousWithinAt.eventually (gt_mem_nhds h0)]
    with d (hd : 0 < d) he
  exact ⟨domain_smul hd hx, (gap_smul hd.le x).trans_lt he⟩

lemma inject (hx : x ∈ domain r j) (hy : y ∈ domain r j)
    (e : radius j x = radius j y) (a : angle r j x = angle r j y) : x = y := by
  cases j
  · change chart r false x = chart r false y
    rw [chart_tx hx, chart_tx hy, e, a]
  obtain ⟨d, (hd : 0 < d), h, k⟩ :=
    ((eventually_mem_nhdsWithin).and ((buffer_scale hr hx).and (buffer_scale hr hy))).exists
  apply smul_right_injective _ hd.ne'
  apply hr.inj_YZ h k
  change chart r true _ = chart r true _
  rw [chart_tx (domain_smul hd hx), chart_tx (domain_smul hd hy),
    radius_smul _ hd, radius_smul _ hd, angle_smul _ _ hd, angle_smul _ _ hd, e, a]

lemma angle_cd (hx : x ∈ domain r j) : ContDiffAt ℝ ∞ (angle r j) x := by
  cases j
  · exact (((contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt.inv (radius_pos hr hx).ne').smul
      contDiff_sp.contDiffAt)
  obtain ⟨d, (hd : 0 < d), hw⟩ := ((eventually_mem_nhdsWithin).and (buffer_scale hr hx)).exists
  let z (y : V 4) := r.YZ (d • y)
  have cz : ContDiffAt ℝ ∞ z x := (hr.cd_YZ _ hw).comp x (contDiffAt_id.const_smul d)
  have ht : z x 0 ≠ 0 := (sub_pos.mpr (hw.2.trans hr.margin.2)).ne'
  have c := contDiffAt_pi.mp cz 0
  refine ((c.inv ht).smul (contDiff_sp.contDiffAt.comp x cz)).congr_of_eventuallyEq ?_
  filter_upwards [c.continuousAt.eventually_ne ht] with y hy
  have e : sp (z y) = z y 0 • angle r true y := by
    rw [← angle_smul _ _ hd y]; exact r.sp_YZ _
  change angle r true y = (z y 0)⁻¹ • sp (z y)
  rw [e, inv_smul_smul₀ hy]

omit hr in
public lemma inverse_local {m : ℕ} {f : V m → V m} {a : V m}
    (c : ContDiffAt ℝ ∞ f a) (hd : (jacmat f a).det ≠ 0) :
    ∃ g, ContDiffAt ℝ ∞ g (f a) ∧ g ∘ f =ᶠ[𝓝 a] id ∧ f ∘ g =ᶠ[𝓝 (f a)] id := by
  have he : (jacmat f a).det = (fderiv ℝ f a).det :=
    LinearMap.det_toMatrix' (fderiv ℝ f a).toLinearMap
  let L := (fderiv ℝ f a).toContinuousLinearEquivOfDetNeZero (he ▸ hd)
  have n : (∞ : ℕ∞ω) ≠ 0 := by simp
  have d : HasFDerivAt f L.toContinuousLinearMap a := (c.differentiableAt n).hasFDerivAt
  have h := c.hasStrictFDerivAt' d n
  exact ⟨_, c.to_localInverse d n, h.eventually_left_inverse, h.eventually_right_inverse⟩

structure Label (r : Rig) (j : Bool) (a : V 3) (x : V 4) : Prop where
  mem : x ∈ domain r j
  one : radius j x = 1
  dir : angle r j x = a

def patch (r : Rig) (j : Bool) : Set (V 3) := {a | ∃ x, Label r j a x}

def link (r : Rig) (j : Bool) (a : V 3) : V 4 :=
  Classical.epsilon (Label r j a)

variable {a : V 3}

omit hr in
lemma link_label (ha : a ∈ patch r j) : Label r j a (link r j a) :=
  Classical.epsilon_spec ha

omit hr in
lemma label_early (r : Rig) (a : V 3) : Label r false a (tx 1 a) :=
  ⟨show (0 : ℝ) < 1 from zero_lt_one, rfl, by simp [angle]⟩

lemma link_eq (h : Label r j a x) : link r j a = x := by
  have k := link_label (show a ∈ patch r j from ⟨x, h⟩)
  exact inject hr k.mem h.mem (k.one.trans h.one.symm) (k.dir.trans h.dir.symm)

lemma branch (ha : a ∈ patch r j) :
    ∃ f, ContDiffAt ℝ ∞ f a ∧ ∀ᶠ b in 𝓝 a, Label r j b (f b) := by
  cases j
  · exact ⟨tx 1, contDiffAt_const.tx contDiffAt_id, .of_forall (label_early r)⟩
  obtain ⟨x, h⟩ := ha
  obtain ⟨t, (ht : 0 < t), w⟩ := ((eventually_mem_nhdsWithin).and (buffer_scale hr h.mem)).exists
  obtain ⟨g, c, left, right⟩ := inverse_local (hr.cd_YZ _ w) (hr.det_YZ _ w)
  let u := topTime - t
  let z (b : V 3) := tx u (u • b)
  have cz : ContDiffAt ℝ ∞ z a := contDiffAt_const.tx (contDiffAt_id.const_smul _)
  have rt : gap (t • x) = t := by
    change radius true _ = _
    rw [radius_smul _ ht, h.one, mul_one]
  have za : r.YZ (t • x) = z a := by
    change chart r true _ = _
    rw [chart_tx (domain_smul ht h.mem), angle_smul _ _ ht, h.dir, radius_smul _ ht, h.one, mul_one]
    rfl
  have e0 : g (r.YZ (t • x)) = t • x := left.eq_of_nhds
  have ew : ∀ᶠ y in 𝓝 (r.YZ (t • x)), g y ∈ r.buffer :=
    c.continuousAt.eventually (r.isOpen_buffer.eventually_mem (e0.symm ▸ w))
  rw [za] at c right ew
  refine ⟨fun b => t⁻¹ • g (z b), (c.comp a cz).const_smul _, ?_⟩
  have tu : 0 < u := sub_pos.mpr (rt.symm.trans_lt (w.2.trans hr.margin.2))
  filter_upwards [cz.continuousAt.eventually right, cz.continuousAt.eventually ew] with b e k
  have te : topTime - gap (g (z b)) = u := congrFun e 0
  have ae : angle r true (g (z b)) = b := by
    have s := congrArg sp e
    change sp (r.YZ _) = sp (tx u (u • b)) at s
    rw [Rig.sp_YZ, late, te, sp_tx] at s
    exact smul_right_injective _ tu.ne' s
  have ge : radius true (g (z b)) = t := sub_right_injective te
  have m : g (z b) ∈ domain r true := k.1
  refine ⟨domain_smul (inv_pos.mpr ht) m, ?_, ?_⟩
  · rw [radius_smul _ (inv_pos.mpr ht), ge, inv_mul_cancel₀ ht.ne']
  · rw [angle_smul _ _ (inv_pos.mpr ht), ae]

lemma patch_open (j : Bool) : IsOpen (patch r j) := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  obtain ⟨f, -, h⟩ := branch hr ha
  exact mem_of_superset h fun _ k => ⟨_, k⟩

lemma link_cd (ha : a ∈ patch r j) : ContDiffAt ℝ ∞ (link r j) a := by
  obtain ⟨f, c, h⟩ := branch hr ha
  exact c.congr_of_eventuallyEq (h.mono fun _ k => link_eq hr k)

lemma sky_patch (j : Bool) (ha : rad a = 1) : a ∈ patch r j := by
  cases j
  · exact ⟨_, label_early r a⟩
  obtain ⟨χ, m, -, -, i⟩ := hr.sky.2.2
  have unit : rad (χ a) = 1 := m ha
  let d := (1.4 : ℝ)⁻¹
  have hd : 0 < d := by unfold d; norm_num
  let x := tx (-d) (d • χ a)
  have t : x 0 = -d := rfl
  have sx : rad (sp x) = d := by rw [sp_tx, rad_smul, abs_of_pos hd, unit, mul_one]
  have e : gap x = 1 := by rw [gap, sx, t]; norm_num [d]
  refine ⟨x, ?_, e, ?_⟩
  · rw [domain, Rig.zonePlus, mem_ofPred, sx, t]
    exact ⟨hd, by nlinarith [hr.κ_pos], by nlinarith [hr.κ_pos, hr.a_pos]⟩
  · change r.ψ ((1.4 / gap x) • sp x) = a
    rw [e, div_one, sp_tx, smul_inv_smul₀ (by norm_num : (1.4 : ℝ) ≠ 0)]
    exact i ha

lemma decompose (hx : x ∈ domain r j) (ha : angle r j x ∈ patch r j) :
    x = radius j x • link r j (angle r j x) := by
  have h := link_label ha
  have hp := radius_pos hr hx
  apply inject hr hx (domain_smul hp h.mem)
  · rw [radius_smul _ hp, h.one, mul_one]
  · rw [angle_smul _ _ hp, h.dir]

omit hr in
lemma section_map (ht : 0 < t) (ha : a ∈ patch r j) :
    chart r j (t • link r j a) = tx (flip j t) (flip j t • a) := by
  have h := link_label ha
  rw [chart_tx (domain_smul ht h.mem), radius_smul _ ht, h.one, mul_one, angle_smul _ _ ht, h.dir]

structure Width (r : Rig) (κ : ℝ) : Prop where
  pos : 0 < κ
  lt : κ < 1
  patch {a : V 3} : |rad a - 1| ≤ κ → ∀ j, a ∈ patch r j
  maps : MapsTo cz (tube κ) r.S

omit hr in
lemma compact_shrink {E : Type} [TopologicalSpace E] {K U : Set E} {f : E → ℝ}
    (hk : IsCompact K) (hu : IsOpen U) (cf : Continuous f)
    (hs : ∀ x ∈ K, f x = 0 → x ∈ U) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ x ∈ K, |f x| ≤ κ → x ∈ U := by
  have h0 : (0 : ℝ) ∈ (f '' (K \ U))ᶜ := by
    rintro ⟨x, ⟨hx, hn⟩, e⟩
    exact hn (hs _ hx e)
  obtain ⟨e, he, h⟩ := Metric.isOpen_iff.mp
    (((hk.diff hu).image cf).isClosed.isOpen_compl) 0 h0
  obtain ⟨κ, k, k'⟩ := exists_between (lt_min he zero_lt_one)
  refine ⟨κ, k, (lt_min_iff.mp k').2, fun x hx hle => ?_⟩
  have b : f x ∈ Metric.ball (0 : ℝ) e := by
    simpa using hle.trans_lt (lt_min_iff.mp k').1
  by_contra hn
  exact (h b) ⟨x, ⟨hx, hn⟩, rfl⟩

lemma width_exists : ∃ κ, Width r κ := by
  let u := topTime - r.cap
  have p : 0 ≤ u := sub_nonneg.mpr hr.cap_lt.le
  have q : u < topTime := sub_lt_self _ hr.cap_pos
  let z (x : ℝ × V 3) := tx x.1 (x.1 • x.2)
  let U := z ⁻¹' r.S ∩ Prod.snd ⁻¹' patch r true
  have o : IsOpen U := (hr.isOpen.preimage
    (continuous_fst.tx (continuous_fst.smul continuous_snd))).inter
    ((patch_open hr true).preimage continuous_snd)
  have k := (isCompact_Icc (a := 0) (b := u)).prod (isCompact_closedBall (0 : V 3) 2)
  obtain ⟨κ, hκ, hκ', hk⟩ := compact_shrink k o
    ((continuous_rad.comp continuous_snd).sub (continuous_const (y := 1))) (by
      intro x hx he
      have ha : rad x.2 = 1 := sub_eq_zero.mp he
      exact ⟨hr.sub (hr.lower ⟨by
        unfold z; rw [sp_tx, rad_smul, abs_of_nonneg hx.1.1, ha, mul_one]; rfl,
        hx.1.2.trans_lt q⟩), sky_patch hr _ ha⟩)
  have good (a : V 3) (ha : |rad a - 1| ≤ κ) t (ht : t ∈ Icc 0 u) : (t, a) ∈ U := by
    refine hk (t, a) ⟨ht, ?_⟩ ha
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith only [norm_le_rad a, le_abs_self (rad a - 1), ha, hκ']
  have patch' {a : V 3} (ha : |rad a - 1| ≤ κ) (j) : a ∈ patch r j := by
    cases j
    · exact ⟨_, label_early r a⟩
    · exact (good a ha 0 ⟨le_rfl, p⟩).2
  refine ⟨κ, hκ, hκ', patch', fun c hc => ?_⟩
  rcases le_or_gt (tick (c 0)) u with h | h
  · exact (good _ hc _ ⟨(tick_pos _).le, h⟩).1
  have ha := patch' hc true
  have ht : 0 < flip true (tick (c 0)) := sub_pos.mpr (tick_lt _)
  have e := section_map ht ha
  rw [flip_flip] at e
  rw [cz, ← e]
  apply hr.maps_YZ
  have w := link_label ha
  refine ⟨domain_smul ht w.mem, ?_⟩
  change radius true _ < _
  rw [radius_smul _ ht, w.one, mul_one]
  exact (sub_lt_comm.mp h).trans (lt_add_of_pos_right _ hr.κ_pos)

end Ends

namespace Ends

open Scale Clock

/-- Change to a sampled scale is smooth in normalized clock time. -/
def inverse (r : Rig) (j : Bool) (d : ℝ) (c : V 4) : V 4 :=
  (flip j (tick (c 0)) / d) • link r j (sp c)

lemma cd_flip (j : Bool) : ContDiff ℝ ∞ (flip j) := by
  cases j
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

lemma flip_pos (j : Bool) (s : ℝ) : 0 < flip j (tick s) := by
  cases j
  · exact tick_pos s
  · exact sub_pos.mpr (tick_lt _)

variable {j : Bool} {r : Rig} (hr : r.Good)

include hr in
lemma inverse_eq {d : ℝ} (hd : 0 < d) {c : V 4} (ha : sp c ∈ patch r j) :
    ContDiffAt ℝ ∞ (inverse r j d) c ∧
    (fun x => chart r j (d • inverse r j d x)) =ᶠ[𝓝 c] cz := by
  have c0 := ((cd_flip j).comp (cd_tick.comp (contDiff_apply ℝ ℝ (0 : Fin 4)))).contDiffAt
    (x := c)
  refine ⟨(c0.div_const d).smul ((link_cd hr ha).comp c contDiff_sp.contDiffAt), ?_⟩
  filter_upwards [continuous_sp.continuousAt.eventually ((patch_open hr j).eventually_mem ha)]
    with x hx
  rw [inverse, smul_smul, mul_div_cancel₀ _ hd.ne', section_map (flip_pos j _) hx, flip_flip, cz]

variable {κ q : ℝ} {d s : Hy ℝ} {c x : Hy (V 4)}

def Position (j : Bool) (s : Hy ℝ) : Prop :=
  (j = false ∧ Near atBot s) ∨
  (j = true ∧ Near atTop s) ∨
  (j = false ∧ ∃ t, Near (𝓝 t) s)

lemma position_exists (s : Hy ℝ) : ∃ j, Position j s := by
  rcases time_cases s with h | h | h
  · exact ⟨_, .inl ⟨rfl, h⟩⟩
  · exact ⟨_, .inr (.inl ⟨rfl, h⟩)⟩
  · exact ⟨_, .inr (.inr ⟨rfl, h⟩)⟩

lemma Position.order (h : Position j s) : flip j (tick s) ≐ mesh s := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, t, h⟩
  · exact tick_mesh h
  · exact tail_mesh h
  · exact ((h.map_nhds (d_tick t).continuousAt).orderOne (tick_pos t).ne').trans
      (mesh_finite h).symm

lemma near_tx {a : Hy (V 3)} {t : ℝ} {n : V 3}
    (hs : Near (𝓝 t) s) (ha : Near (𝓝 n) a) : Near (𝓝 (tx t n)) (tx s a) :=
  (hs.prodMk ha).map_nhds (continuousAt_fst.tx continuousAt_snd)

lemma jets_flip (hp : Ev (0 < d)) (hs : flip j (tick (c 0)) ≐ d) :
    AllJetAt .base 1 (fun y => flip j (tick (y 0)) / d) c := by
  have hj : AllJetAt .base 1 (fun s => flip j (tick s) / flip j (tick (c 0))) (c 0) := by
    cases j
    · exact jets_tick_ratio _
    · exact jets_tail_ratio _
  have h := hj.comp_centered (f := fun x : V 4 => x 0) ((jets_delta c).apply 0)
  have z : AllJetAt .base 1 (fun _ => flip j (tick (c 0)) / d) c :=
    .const (Budget.bound_base.mpr (hs.divOne (hp.mono fun h => h.ne')).1.abs)
  simpa only [one_mul, ← mul_div_assoc, div_mul_cancel₀ _ (flip_pos _ _).ne'] using h.mul z

lemma near_clock {t : ℝ} {n : V 3} (hs : Near (𝓝 t) (c 0)) (ha : Near (𝓝 n) (sp c)) :
    Near (𝓝 (tx t n)) c := by simpa only [tx_sp] using near_tx hs ha

include hr in
lemma sample (hk : Width r κ) (c : Hy (V 4)) (hc : Ev (c ∈ tube κ))
    (q : ℝ) (hq : Fits q (c 0)) (d : Hy ℝ) (hp : Ev (0 < d)) (hd : d ≐ mesh (c 0)) :
    ∃ (F : V 4 → V 4) (x : Hy (V 4 → V 4)),
      Sample r q d F (x c) ∧ AllJetAt .base 1 x c ∧
      Ev (ContDiffAt ℝ ∞ x c ∧ ((fun c' => F (d • x c')) =ᶠ[𝓝 c] cz)) := by
  obtain ⟨j, hj⟩ := position_exists (c 0)
  have hs := hj.order.trans hd.symm
  obtain ⟨a, hk', -, ha⟩ := tube_shadow hk.lt hc
  have hw := hk.patch hk' j
  have cl := link_cd hr hw
  have he : Ev (ContDiffAt ℝ ∞ (inverse r j d) c ∧
      (fun x => chart r j (d • inverse r j d x)) =ᶠ[𝓝 c] cz) := by
    filter_upwards [hp, hc] with i p k
    exact inverse_eq hr p (hk.patch k _)
  refine ⟨chart r j, inverse r j d, ?_, ?_, he⟩
  case refine_2 =>
    unfold inverse
    simpa only [one_mul] using (jets_flip hp hs).smul
      ((jets_sp hk.lt hc).comp_left (.of_near cl ha))
  obtain ⟨t, ht, hnt⟩ := (hs.divOne (hp.mono fun h => h.ne')).shadowOne_pos
    (hp.mono fun h => div_pos (flip_pos _ _) h)
  have m := domain_smul ht (link_label hw).mem
  have nx : Near (𝓝 (t • link r j a)) (inverse r j d c) :=
    hnt.smul (ha.map_nhds cl.continuousAt)
  have hx := radius_pos hr m
  refine ⟨hp, nx.orderOne_norm ?_, ?_⟩
  · intro e
    rw [e] at hx
    cases j <;> simp [radius, gap] at hx
  rcases hj with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, s, hj⟩
  · exact .inl ⟨hd.1.trans_strict (mesh_early hj), rfl, hq.1 hj⟩
  · exact .inr (.inl ⟨hd.1.trans_strict (mesh_late hj), rfl, nx.open r.isOpen_zonePlus m, hq.2 hj,
      (nx.map_nhds continuous_gap.continuousAt).orderOne hx.ne'⟩)
  · have k : tx s a ∈ tube κ := by rw [tube, mem_ofPred, sp_tx]; exact hk'
    have nz := (near_clock hj ha).map_nhds (cd_cz (m := ∞)).continuous.continuousAt
    exact .inr (.inr ⟨hd.trans (mesh_finite hj), rfl, _, hk.maps k,
      nz.congr (he.mono fun h => h.2.eq_of_nhds.symm)⟩)

lemma bot_of_tick (hn : Near (𝓝 0) (tick s)) : Near atBot s := by
  rcases time_cases s with h | h | ⟨t, h⟩
  · exact h
  · exact (top_pos.ne (hn.unique (h.map tick_top))).elim
  · exact ((tick_pos t).ne (hn.unique (h.map_nhds (d_tick t).continuousAt))).elim

lemma top_of_tick (hn : Near (𝓝 topTime) (tick s)) : Near atTop s := by
  rcases time_cases s with h | h | ⟨t, h⟩
  · exact (top_pos.ne' (hn.unique (h.map tick_bot))).elim
  · exact h
  · exact ((tick_lt t).ne' (hn.unique (h.map_nhds (d_tick t).continuousAt))).elim

def sign : Bool → ℝ
  | false => 1
  | true => -1

variable {f : V 4 → V 4}

include hr in
lemma position_of_sample (hk : Width r κ) (hc : Ev (c ∈ tube κ)) (h : Sample r q d f x)
    (he : Ev (f (d • x) = cz c)) :
    Fits q (c 0) ∧ ∃ j, f = chart r j ∧ Ev (x ∈ domain r j) ∧ Position j (c 0) ∧
      (d ≺ 1 → sign j = if q = 3.8 then 1 else -1) := by
  have et := he.mono (fun e => congrFun e 0)
  have dm (ht : Ev (d * x 0 = tick (c 0))) : Ev (0 < x 0) := by
    filter_upwards [ht, h.pos] with i e hp
    exact pos_of_mul_pos_right (e.symm ▸ tick_pos _) hp.le
  rcases h.cases with ⟨hd, rfl, rfl⟩ | ⟨hd, rfl, hx, rfl, -⟩ | ⟨hd, rfl, z, hz, hn⟩
  · have hb := bot_of_tick (s := c 0) (((Sample.near_vertex hd h.unit.1).apply 0).congr et)
    exact ⟨.early hb, false, rfl, dm et, .inl ⟨rfl, hb⟩, fun _ => (ite_eq_left rfl).symm⟩
  · have ht := top_of_tick (s := c 0) ((Sample.near_end hd h.unit.1).congr et)
    exact ⟨.late ht, true, rfl, hx, .inr (.inl ⟨rfl, ht⟩), fun _ => (ite_eq_right (by norm_num)).symm⟩
  · rcases time_cases (c 0) with hb | ht | ⟨s, hs⟩
    · obtain ⟨n, -, -, ha⟩ := tube_shadow hk.lt hc
      have t := hb.map tick_bot
      have e : Near (𝓝 0) (cz c) := by
        unfold cz
        simpa only [zero_smul, tx_zero_zero] using near_tx t (t.smul ha)
      exact ((h.early (e.congr (he.mono fun e => e.symm))).1 hd.2).elim
    · exact ((hr.time_lt _ hz).ne (((hn.apply 0).congr et).unique (ht.map tick_top))).elim
    · exact ⟨.finite hs q, false, rfl, dm et, .inr (.inr ⟨rfl, s, hs⟩), fun h => (h hd.2).elim⟩

/-- Centered log-time transition is regular through zero scale. -/
def reg (r : Rig) (j : Bool) (p : ℝ × V 4) :=
  tx (sign j * (Real.log (radius j p.2) - Real.log (topTime - p.1 * radius j p.2)))
    (angle r j p.2)

section
variable {b : ℝ} {y k : V 4}
include hr

lemma reg_cd (hy : y ∈ domain r j) (h : b * radius j y < topTime) :
    ContDiffAt ℝ ∞ (reg r j) (b, y) := by
  have c := (radius_cd hy).comp (b, y) contDiffAt_snd
  exact (contDiffAt_const.mul ((c.log (radius_pos hr hy).ne').sub
    ((contDiffAt_const.sub (contDiffAt_fst.mul c)).log (sub_pos.mpr h).ne'))).tx
      ((angle_cd hr hy).comp _ contDiffAt_snd)

lemma zc_reg (hy : y ∈ domain r j) (hb : 0 < b) (h : b * radius j y < topTime) :
    zc (chart r j (b • y)) = tx (sign j * Real.log b) 0 + reg r j (b, y) := by
  have ht : 0 < flip j (b * radius j y) := by
    cases j
    · exact mul_pos hb (radius_pos hr hy)
    · exact sub_pos.mpr h
  rw [chart_tx (domain_smul hb hy), angle_smul _ _ hb, radius_smul _ hb,
    zc, sp_tx, tx_zero, inv_smul_smul₀ ht.ne', untick, reg, ← tx_add, zero_add]
  cases j <;>
    simp only [flip, sign, id_eq, sub_sub_cancel, Real.log_mul hb.ne' (radius_pos hr hy).ne']
    <;> congr 1 <;> ring

omit hr in
lemma match_eq (hy : y ∈ domain r j) (hb : 0 < b)
    (he : chart r j (b • y) = cz k) :
    b * radius j y = flip j (tick (k 0)) ∧ angle r j y = sp k := by
  have t := congrFun he 0
  rw [chart_time, radius_smul _ hb, cz_time] at t
  rw [chart_tx (domain_smul hb hy), angle_smul _ _ hb, radius_smul _ hb, t] at he
  have s := congrArg sp he
  rw [sp_tx, sp_cz] at s
  exact ⟨by rw [← t, flip_flip], smul_right_injective _ (tick_pos _).ne' s⟩

omit hr in
lemma flip_lt (j : Bool) (u : ℝ) : flip j (tick u) < topTime := by
  cases j
  · exact tick_lt _
  · exact sub_lt_self _ (tick_pos _)

lemma zc_match (hy : y ∈ domain r j) (hb : 0 < b)
    (he : chart r j (b • y) = cz k) :
    (fun v => zc (chart r j (b • v)) - k) =ᶠ[𝓝 y]
      (fun v => reg r j (b, v) - reg r j (b, y)) := by
  have h := (match_eq hy hb he).1.trans_lt (flip_lt _ _)
  have ev : ∀ᶠ v in 𝓝 y, b * radius j v < topTime :=
    ((continuous_radius j).const_mul b).continuousAt.eventually (gt_mem_nhds h)
  filter_upwards [(domain_open r j).mem_nhds hy, ev] with v hv hv'
  have e := zc_reg hr hy hb h
  rw [he, zc_cz] at e
  rw [zc_reg hr hv hb hv', e, add_sub_add_left_eq_sub]

end

lemma Position.near (h : Position j s) :
    ∃ t, t < topTime ∧ Near (𝓝 t) (flip j (tick s)) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, t, h⟩
  · exact ⟨_, top_pos, h.map tick_bot⟩
  · exact ⟨_, sub_lt_self _ top_pos, (Near.const _).sub (h.map tick_top)⟩
  · exact ⟨_, tick_lt t, h.map_nhds (d_tick t).continuousAt⟩

include hr in
lemma forward (hk : Width r κ) (hc : Ev (c ∈ tube κ)) (h : Sample r q d f x)
    (he : Ev (f (d • x) = cz c)) :
    Fits q (c 0) ∧ d ≐ mesh (c 0) ∧
    AllJetAt .base 1 (fun y => zc (f (d • y)) - c) x := by
  obtain ⟨fits, j, rfl, m, p, -⟩ := position_of_sample hr hk hc h he
  obtain ⟨a, hk', -, ha⟩ := tube_shadow hk.lt hc
  obtain ⟨y, yn, ny⟩ := h.unit.shadowOne_norm
  obtain ⟨b, nb⟩ := h.bound.shadowOne
  have em := ((m.and h.pos).and he).mono
    (fun h => match_eq h.1.1 h.1.2 h.2)
  have n := ny.map_nhds (continuous_radius j).continuousAt
  have pa := hk.patch hk' j
  have dy : y = radius j y • link r j a := by
    apply ny.unique
    refine (n.smul (ha.map_nhds (link_cd hr pa).continuousAt)).congr ?_
    filter_upwards [m, em, hc] with i m e k
    rw [← e.2]
    exact (decompose hr m (e.2.symm ▸ hk.patch k j)).symm
  have ry : 0 < radius j y := by
    apply lt_of_le_of_ne ((Near.const 0).le n (m.mono fun m => (radius_pos hr m).le))
    intro e
    rw [← e, zero_smul] at dy
    exact yn dy
  have dom : y ∈ domain r j := by rw [dy]; exact domain_smul ry (link_label pa).mem
  obtain ⟨t, ht, nt⟩ := p.near
  have e := em.mono fun h => h.1
  have eq := ((nb.mul n).congr e).unique nt
  have k := Dilate.slice_jet (reg_cd hr dom (eq.trans_lt ht)) nb ny
  refine ⟨fits, ?_, (k.sub (.const k.val)).congr ?_⟩
  · have w := ((SameOrder.refl d).mul (n.orderOne ry.ne')).symm
    simpa only [mul_one] using w.trans ((SameOrder.of_ev_eq e).trans p.order)
  · filter_upwards [m, h.pos, he] with i m h e
    exact zc_match hr m h e

def time (b : ℝ) (f : V 4 → V 4) (k y : V 4) := zc (map b f y) 0 - k 0

lemma radial_time_eq {b : ℝ} {k y : V 4} (hb : 0 < b)
    (e : chart r j (b • y) = cz k)
    (diff : DifferentiableAt ℝ (time b (chart r j) k) y) :
    fderiv ℝ (time b (chart r j) k) y y =
      sign j / (1 - flip j (tick (k 0)) / topTime) := by
  let z (t : ℝ) := time b (chart r j) k (t • y) + k 0
  have za : z 1 = k 0 := by
    simp [z, time, Scale.map, e, zc_cz]
  have dz : HasDerivAt z (fderiv ℝ (time b (chart r j) k) y y) 1 := by
    have dd := ray_deriv (t := 1) (x := y) (f := time b (chart r j) k)
      (by rwa [one_smul])
    rw [one_smul] at dd
    exact dd.add_const _
  let u (t : ℝ) := flip j (tick (k 0)) * t
  have du : HasDerivAt u (flip j (tick (k 0))) 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).const_mul (flip j (tick (k 0)))
  have dw : HasDerivAt (flip j ∘ u) (sign j * flip j (tick (k 0))) 1 := by
    cases j
    · rwa [sign, one_mul]
    · rw [sign, neg_one_mul]
      exact du.const_sub _
  have ew : tick ∘ z =ᶠ[𝓝 1] flip j ∘ u := by
    have et : flip j (b * radius j y) = tick (k 0) := by
      rw [← radius_smul _ hb, ← chart_time r, e, cz_time]
    have ey : b * radius j y = flip j (tick (k 0)) := by rw [← et, flip_flip]
    have ev : (flip j ∘ u) 1 ∈ Ioo 0 topTime := by
      simpa [u, flip_flip] using (show tick (k 0) ∈ Ioo 0 topTime from ⟨tick_pos _, tick_lt _⟩)
    filter_upwards [dw.continuousAt.eventually (isOpen_Ioo.eventually_mem ev),
      lt_mem_nhds (zero_lt_one' ℝ)] with t hw ht
    rw [Function.comp_apply]
    unfold z
    rw [time, Scale.map, sub_add_cancel, zc, tx_zero,
      chart_time, radius_smul _ hb, radius_smul _ ht, mul_comm t, ← mul_assoc, ey]
    exact tick_untick hw
  have e1 := ((d_tick _).comp 1 dz).unique (dw.congr_of_eventuallyEq ew)
  have em : mesh (k 0) = flip j (tick (k 0)) * (1 - flip j (tick (k 0)) / topTime) := by
    cases j
    · rfl
    · have := top_pos.ne'
      unfold mesh flip
      dsimp
      field_simp
      ring
  rw [za, em, mul_assoc, mul_comm (sign j)] at e1
  have h := mul_left_cancel₀ (flip_pos _ _).ne' e1
  refine (eq_div_iff ?_).mpr ((mul_comm ..).trans h)
  exact (sub_pos.mpr ((div_lt_one top_pos).mpr (flip_lt _ _))).ne'

lemma radial_mesh_eq {b : ℝ} {k y : V 4}
    (e : f (b • y) = cz k) (diff : DifferentiableAt ℝ (time b f k) y) :
    fderiv ℝ (fun v => mesh (zc (f (b • v)) 0) / mesh (k 0)) y y =
      (1 - 2 * tick (k 0) / topTime) * fderiv ℝ (time b f k) y y := by
  let g := fun v => zc (f (b • v)) 0
  have eg : g = fun v => time b f k v + k 0 := by simp [g, time, Scale.map]
  have gy : g y = k 0 := by simp [g, e, zc_cz]
  have dg : DifferentiableAt ℝ g y := eg.symm ▸ (diff.add_const _)
  have dm := ((d_mesh _).div_const (mesh (k 0))).hasFDerivAt.comp y dg.hasFDerivAt
  change fderiv ℝ ((fun t => mesh t / mesh (k 0)) ∘ g) y y = _
  rw [dm.fderiv, gy, mul_div_cancel_left₀ _ (mesh_pos _).ne', eg, fderiv_add_const]
  exact mul_comm ..

lemma radial_mesh_factor (ht : Near (𝓝 0) (flip j (tick s))) :
    Near (𝓝 (sign j)) (1 - 2 * tick s / topTime) := by
  have h := ht.map_nhds (cd_flip j).continuous.continuousAt
  simp only [flip_flip] at h
  have e : 1 - 2 * flip j 0 / topTime = sign j := by cases j <;> norm_num [topTime, flip, sign]
  rw [← e]
  exact (Near.const _).sub (((Near.const _).mul h).div (Near.const _) top_pos.ne')

include hr

lemma time_jet (hk : Width r κ) (hc : Ev (c ∈ tube κ)) (h : Sample r q d f x)
    (he : Ev (f (d • x) = cz c)) : AllJetAt .base 1 (time d f c) x :=
  (forward hr hk hc h he).2.2.apply 0

lemma radial (hk : Width r κ) (hc : Ev (c ∈ tube κ)) (h : Sample r q d f x)
    (he : Ev (f (d • x) = cz c)) (hd : d ≺ 1) :
    Near (𝓝 (if q = 3.8 then 1 else -1)) (fderiv ℝ (time d f c) x x) ∧
    Near (𝓝 1) (fderiv ℝ (fun y => mesh (zc (f (d • y)) 0) / mesh (c 0)) x x) := by
  obtain ⟨-, j, rfl, -, p, s⟩ := position_of_sample hr hk hc h he
  have hm := (forward hr hk hc h he).2.1
  have ht := near_zero_iff.mpr ((p.order.trans hm.symm).1.trans_strict hd)
  have u : Near (𝓝 1) (1 - flip j (tick (c 0)) / topTime) := by
    simpa using (Near.const 1).sub (ht.div (Near.const _) top_pos.ne')
  have dc := (time_jet hr hk hc h he 1).cd
  have v := (Near.const (sign j)).div u one_ne_zero
  rw [div_one] at v
  have k : Near (𝓝 (sign j)) (fderiv ℝ (time d (chart r j) c) x x) := by
    refine v.congr ?_
    filter_upwards [dc, h.pos, he] with i diff hp e
    exact (radial_time_eq hp e (diff.differentiableAt (by simp))).symm
  rw [← s hd]
  have e2 : sign j * sign j = 1 := by cases j <;> norm_num [sign]
  have m := (radial_mesh_factor ht).mul k
  rw [e2] at m
  exact ⟨k, m.congr ((he.and dc).mono
    (fun h => (radial_mesh_eq h.1 (h.2.differentiableAt (by simp))).symm))⟩

end Ends

/-! ### Scale gradients and the characteristic -/

namespace Face

public lemma grad_eval (u : V 4 → ℝ) (x v : V 4) :
    grad u x ⬝ᵥ v = fderiv ℝ u x v := by
  rw [dotProduct_comm, fderiv_apply_eq_sum_pd]
  rfl

public lemma raise {g : Mat 4 4} (hd : g.det ≠ 0) (u : V 4 → ℝ) (x v : V 4) :
    bil g v (g⁻¹ *ᵥ grad u x) = fderiv ℝ u x v := by rw [bil_raise_right hd, grad_eval]

public lemma exchange {g : Mat 4 4} (hs : g.IsSymm) (hd : g.det ≠ 0)
    (u v : V 4 → ℝ) (x : V 4) :
    fderiv ℝ u x (g⁻¹ *ᵥ grad v x) = fderiv ℝ v x (g⁻¹ *ᵥ grad u x) := by
  rw [← raise hd, bil_comm hs, raise hd]

/-- Cutting by spatial sections, orthogonal null vectors align. -/
public lemma align {g : Mat 4 4} (h : Sliced g) {u v : V 4}
    (hu : bil g u u = 0) (hv : bil g v v = 0) (ho : bil g v u = 0) (hn : v 0 ≠ 0) :
    u = (u 0 / v 0) • v := by
  apply sub_eq_zero.mp
  apply h.spacelikeTime
  · rw [bil_sub_left, bil_sub_right, bil_sub_right, bil_smul_left, bil_smul_left,
      bil_smul_right, bil_smul_right, bil_comm h.isSymm u v, hu, hv, ho]
    simp
  · simp [hn]

end Face

namespace Face

public lemma grad_radial {A : Conn} {I : V 4 → V 6} {x : V 4}
    (hx : x ∈ scri) (hn : x ≠ 0) (ha : Good (A x)) (hs : Sliced (metric (A x)))
    (hi : DifferentiableAt ℝ I x) (hp : D A I x = 0) (hnul : pair (I x) (I x) = 0)
    (hz : ∀ y ∈ scri, omegaOf I y = 0) (hr : bil (metric (A x)) x x = 0) :
    let N := (metric (A x))⁻¹ *ᵥ grad (omegaOf I) x
    N = (N 0 / x 0) • x := by
  apply align hs _ hr _ (pos hx hn).ne'
  · rw [bil_raise_right ha.det, ← bil]
    refine (bil_inverse_pd_omegaOf ha hi hp).trans ?_
    rw [hz x hx, hnul, mul_zero, sub_zero]
  · rw [raise ha.det]
    have d := differentiableAt_pi.mp hi 0
    have d1 : DifferentiableAt ℝ (omegaOf I) ((1 : ℝ) • x) := by rw [one_smul]; exact d
    have e : (fun t => omegaOf I (t • x)) =ᶠ[𝓝[Icc (0 : ℝ) 1] 1] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht using hz _ (smul hx ht)
    have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ) _ (right_mem_Icc.mpr zero_le_one)
    have k := (ray_deriv d1).hasDerivWithinAt.derivWithin hu
    rw [e.derivWithin_eq_of_mem (right_mem_Icc.mpr zero_le_one)] at k
    simpa using k.symm

end Face

namespace CollarCalc
open Clock

public lemma pd_cz (k : V 4) :
    pd 0 cz k = (mesh (k 0) / tick (k 0)) • cz k := by
  have c := ((cd_cz (m := ∞)).contDiffAt (x := k)).differentiableAt (by simp)
  have d := c.hasFDerivAt.comp_hasDerivAt_of_eq (k 0) (hasDerivAt_tx_left' ..) (tx_sp k).symm
  have t := d_tick (k 0)
  have e := t.tx (t.smul_const (sp k))
  have h : cz ∘ (fun s => tx s (sp k)) = fun s => tx (tick s) (tick s • sp k) := by
    funext s; simp [cz]
  rw [h] at d
  rw [pd, d.unique e, cz, ← tx_smul, smul_smul, div_mul_cancel₀ _ (tick_pos _).ne']

variable {r : Rig} (hr : r.Good) {k : V 4}
include hr

lemma mem (hk : k ∈ cyl) : cz k ∈ r.S := hr.sub (hr.lower (cz_mem_scri.mpr hk))

lemma gradient (hk : k ∈ cyl) :
    (r.g0 (cz k))⁻¹ *ᵥ grad r.Ω0 (cz k) = pace r k • pd 0 cz k := by
  have h := mem hr hk
  have s := cz_mem_scri.mpr hk
  rw [pd_cz, pace, smul_smul, ← mul_div_assoc, div_mul_cancel₀ _ (mesh_pos _).ne']
  exact Face.grad_radial s (ne_zero (cz_mem k)) (hr.regular _ h).good (hr.sliced _ h)
    ((hr.cd_I0 _ h).differentiableAt (by simp)) (hr.parallel _ h) (hr.null _ h) hr.zero
    (hr.ruled _ s)

lemma pace_ne (hk : k ∈ cyl) : pace r k ≠ 0 := by
  intro e
  apply hr.dΩ _ (cz_mem_scri.mpr hk) (ne_zero (cz_mem k))
  ext v
  rw [← Face.raise (hr.sliced _ (mem hr hk)).det_ne, gradient hr hk, e, zero_smul, bil_zero_right]
  rfl

lemma cd_Ω {z : V 4} (hz : z ∈ r.S) : ContDiffAt ℝ ∞ r.Ω0 z :=
  cd_omegaOf (hr.cd_I0 _ hz)

omit hr in
lemma cd_mesh_k (k : V 4) : ContDiffAt ℝ ∞ (fun y => mesh (y 0)) k :=
  (cd_mesh.comp (contDiff_apply ..)).contDiffAt

lemma cd_depth (hk : cz k ∈ r.S) : ContDiffAt ℝ ∞ (depth r) k :=
  ((cd_Ω hr hk).comp k cd_cz.contDiffAt).div ((cd_mesh_k k).pow 2)
    (pow_ne_zero _ (mesh_pos _).ne')

lemma cd_pace (hk : cz k ∈ r.S) : ContDiffAt ℝ ∞ (pace r) k := by
  have cg : ContDiffAt ℝ ∞ r.g0 (cz k) := cd_metric (hr.regular _ hk).cd
  have c : ContDiffAt ℝ ∞ (grad r.Ω0) (cz k) :=
    contDiffAt_pi.mpr fun _ => (cd_Ω hr hk).pd _ (by simp)
  have cp := contDiffAt_pi.mp ((cg.matrix_inv (hr.sliced _ hk).det_ne).matrix_mulVec c) 0
  exact (cp.comp k cd_cz.contDiffAt).div (cd_mesh_k k) (mesh_pos _).ne'

lemma depth_zero (hk : k ∈ cyl) : depth r k = 0 := by
  rw [depth, hr.zero _ (cz_mem_scri.mpr hk), zero_div]

end CollarCalc

namespace Scale

open Clock CollarCalc

variable {r : Rig} {f : V 4 → V 4}

@[expose] public section

structure Point (r : Rig) (d : ℝ) (f : V 4 → V 4) (x : V 4) : Prop where
  rig : r.Good
  pos : 0 < d
  cd : ContDiffAt ℝ ∞ f (d • x)
  det : (jacmat f (d • x)).det ≠ 0
  mem : map d f x ∈ r.S

lemma point (hr : r.Good) {d : Hy ℝ} {x : Hy (V 4)} {q} (h : Sample r q d f x) :
    Ev (∀ᶠ y in 𝓝 x, Point r d f y) := by
  filter_upwards [h.pos, h.local_chart hr, h.mem hr] with i p c m
  have cd : ContinuousAt (fun y => d • y) x := continuousAt_id.const_smul d
  filter_upwards [cd.eventually c, (c.self_of_nhds.1.continuousAt.comp cd).eventually
    (hr.isOpen.eventually_mem m)] with y cy my
  exact ⟨hr, p, cy.1, cy.2, my⟩

def sharp (r : Rig) (d : ℝ) (f : V 4 → V 4) (u : V 4 → ℝ) (x : V 4) :=
  (g r d f x)⁻¹ *ᵥ grad u x

def nullVector (r : Rig) (d : ℝ) (f : V 4 → V 4) :=
  sharp r d f (omega r d f)

namespace Point

variable {d : ℝ} {x : V 4} (h : Point r d f x)
include h

lemma diff_map : DifferentiableAt ℝ (map d f) x :=
  (h.cd.differentiableAt (by simp)).comp (f := fun y => d • y) x (differentiableAt_id.const_smul d)

lemma g_eq : g r d f x = pull (r.g0 (map d f x)) (jacmat f (d • x)) := by
  rw [g, potential, metric_boostA h.pos.ne', metric_pullback]
  rfl

lemma g0 : Sliced (r.g0 (map d f x)) := h.rig.sliced _ h.mem

lemma symm : (g r d f x).IsSymm := by rw [h.g_eq]; exact h.g0.isSymm.pull _

lemma det_g : (g r d f x).det ≠ 0 := by
  rw [h.g_eq, det_pull]
  exact mul_ne_zero (pow_ne_zero _ h.det) h.g0.det_ne

lemma dmap (v : V 4) :
    fderiv ℝ (map d f) x v = d • (jacmat f (d • x) *ᵥ v) := by
  change fderiv ℝ (f ∘ (d • id)) x v = _
  have k : DifferentiableAt ℝ f ((d • id) x) := by
    simp only [Pi.smul_apply, id_eq]
    exact h.cd.differentiableAt (by simp)
  rw [fderiv_comp x k
    (differentiableAt_id.const_smul d), fderiv_const_smul_field,
    ContinuousLinearMap.comp_apply, jacmat_mulVec]
  simp

lemma omega_diff : DifferentiableAt ℝ (omega r d f) x := by
  have c := ((cd_Ω h.rig h.mem).differentiableAt (by simp)).comp (f := map d f) x h.diff_map
  unfold omega
  simp only [div_eq_mul_inv]
  exact c.mul_const _

lemma domega (v : V 4) :
    d ^ 2 * fderiv ℝ (omega r d f) x v =
      fderiv ℝ r.Ω0 (map d f x) (fderiv ℝ (map d f) x v) := by
  have e : d ^ 2 • omega r d f = r.Ω0 ∘ map d f := funext fun _ =>
    mul_div_cancel₀ _ (pow_ne_zero _ h.pos.ne')
  have k := congrArg (fun g => fderiv ℝ g x v) e
  rw [fderiv_const_smul_field,
    fderiv_comp x ((cd_Ω h.rig h.mem).differentiableAt (by simp)) h.diff_map] at k
  exact k

lemma push_null :
    fderiv ℝ (map d f) x (nullVector r d f x) =
      (r.g0 (map d f x))⁻¹ *ᵥ grad r.Ω0 (map d f x) := by
  have surj : Function.Surjective (fderiv ℝ (map d f) x) := by
    intro u
    obtain ⟨v, hv⟩ := mulVec_surjective_iff_det_ne.mpr h.det (d⁻¹ • u)
    exact ⟨v, by rw [h.dmap, hv, smul_inv_smul₀ h.pos.ne']⟩
  apply mulVec_injective_iff_det_ne.mpr h.g0.det_ne
  ext i
  rw [← bil_single_left, ← bil_single_left]
  obtain ⟨v, e⟩ := surj (Pi.single i 1)
  rw [← e, Face.raise h.g0.det_ne, ← h.domega, h.dmap, h.dmap,
    bil_smul_left, bil_smul_right, ← bil_pull, ← h.g_eq,
    nullVector, sharp, Face.raise h.det_g, sq, mul_assoc]

end Point

end

open Ends

def speed (r : Rig) (d : ℝ) (f : V 4 → V 4) (k x : V 4) :=
  fderiv ℝ (time d f k) x (nullVector r d f x)

variable {d : ℝ} {x k : V 4}

lemma Point.speed_eq (h : Point r d f x) (hx : map d f x = cz k) (c : V 4) :
    speed r d f c x = pace r k := by
  let u := fun y => zc (map d f y) 0
  have hm : map d f x ∈ slab := hx.symm ▸ cz_mem k
  have du : DifferentiableAt ℝ u x := differentiableAt_pi.mp
    (((cd_zc (m := ∞) hm).differentiableAt (by simp)).comp x h.diff_map) 0
  have e : tick ∘ u =ᶠ[𝓝 x] (fun y => map d f y 0) := by
    filter_upwards [h.diff_map.continuousAt.eventually (isOpen_slab.eventually_mem hm)]
      with y hy using tick_untick hy
  have ux : u x = k 0 := by unfold u; rw [hx, zc_cz]
  have dt := (((d_tick _).hasFDerivAt.comp x du.hasFDerivAt).congr_of_eventuallyEq e.symm).fderiv
  rw [ux] at dt
  rw [speed, pace, eq_div_iff (mesh_pos _).ne', ← hx, ← h.push_null]
  change fderiv ℝ (fun y => u y - c 0) _ _ * _ = _
  rw [fderiv_sub_const]
  rw [fderiv_apply h.diff_map] at dt
  exact congrArg (fun L : V 4 →L[ℝ] ℝ => L (nullVector r d f x)) dt.symm

end Scale

namespace Scale

open Ends Clock

public lemma shadow {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [ProperSpace M]
    {f : Hy (E → M)} {x : Hy E} (h : AllJetAt .base 1 f x) :
    ∃ a, Near (𝓝 a) (f x) := (Budget.bound_base.mp h.val).shadowOne_norm

variable {r : Rig} {f : V 4 → V 4} {d : Hy ℝ} {c x : Hy (V 4)} {κ q : ℝ}

public lemma g_jet (hr : r.Good) (h : Sample r q d f x) : AllJetAt .base 1 (g r d f) x := by
  have k := (bound_models hr h).1
  obtain ⟨a, ha⟩ := shadow k
  exact k.comp_left (.of_near (cd_metric contDiffAt_id) ha)

public lemma sharp_jet (hr : r.Good) (h : Sample r q d f x) {u : Hy (V 4 → ℝ)}
    (hu : AllJetAt .base 1 u x) :
    AllJetAt .base 1 (sharp r d f u) x := by
  obtain ⟨G, hg, hn⟩ := (bound_models hr h).2.2
  have v : AllJetAt .base 1 (grad u) x := .pi fun i => hu.pd i
  obtain ⟨a, ha⟩ := shadow v
  have cd : ContDiffAt ℝ ∞ (fun p => p.1⁻¹ *ᵥ p.2) (G, a) :=
    (contDiffAt_fst.matrix_inv hg).matrix_mulVec contDiffAt_snd
  exact ((g_jet hr h).prodMk v).comp_left (.of_near cd (hn.prodMk ha))

lemma grad_quad (r : Rig) (q : ℝ) (y : V 4) :
    grad (r.quad q) y = eta 4 *ᵥ (r.coeff q • y) := by
  rw [Matrix.mulVec_smul]
  ext i
  change pd i (fun z => r.coeff q * bil (eta 4) (id z) (id z) / 2) y = _ * _
  simp only [div_eq_inv_mul]
  rw [pd_const_mul, pd_const_mul,
    pd_bil (differentiableAt_const _) differentiableAt_id differentiableAt_id,
    pd_const, pd_id, id_eq, bil_comm (isSymm_eta _) y, bil_single_left,
    bil, Matrix.zero_mulVec, dotProduct_zero]
  ring

lemma diff_quad (r : Rig) (q : ℝ) (y : V 4) : DifferentiableAt ℝ (r.quad q) y :=
  (contDiffAt_pi.mp (modelI_cd r q y) 0).differentiableAt (by simp)

public lemma end_null (hr : r.Good) (h : Sample r q d f x) (hd : d ≺ 1)
    {y : V 4} (ny : Near (𝓝 y) x) :
    Near (𝓝 (r.coeff q • y)) (nullVector r d f x) := by
  have k : AllJetAt .base (d ^ (0.8 : ℝ)) (grad (omega r d f - r.quad q)) x :=
    .pi fun i => (end_omega hr h hd).pd i
  have z : Near (𝓝 (0 : V 4)) (grad (omega r d f - r.quad q) x) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr
      ((Budget.bound_base.mp k.val).trans_strict (near_zero_iff.mp (rate hd))))
  have t := ny.map_nhds (continuousAt_const.matrix_mulVec
    (continuousAt_id.const_smul (r.coeff q)) (A := fun _ => eta 4))
  have n : Near (𝓝 (eta 4 *ᵥ (r.coeff q • y))) (grad (omega r d f) x) := by
    have a := z.add t
    rw [zero_add] at a
    apply a.congr
    filter_upwards [point hr h] with i p
    rw [Pi.smul_apply, id_eq, ← grad_quad]
    funext i
    rw [Pi.add_apply, grad, pd_sub p.self_of_nhds.omega_diff (diff_quad r q x)]
    exact sub_add_cancel _ _
  have det := (sliced_eta 4).det_ne
  rw [← inv_mulVec_mulVec₀ det (r.coeff q • y)]
  exact ((end_g hr h hd).prodMk n).map_nhds
    ((continuousAt_fst.matrix_inv det).matrix_mulVec continuousAt_snd)

lemma pace_end (hr : r.Good) (hk : Width r κ) (hc : Ev (c ∈ tube κ)) (h : Sample r q d f x)
    (he : Ev (f (d • x) = cz c)) (hd : d ≺ 1) :
    Near (𝓝 (if q = 3.8 then r.coeff q else -r.coeff q)) (pace r c) := by
  obtain ⟨y, ny⟩ := h.unit.1.shadowOne_norm
  obtain ⟨L, l⟩ := shadow (time_jet hr hk hc h he).fderiv
  have t := (l.clm_apply ny).unique (radial hr hk hc h he hd).1
  have e : L (r.coeff q • y) = if q = 3.8 then r.coeff q else -r.coeff q := by
    rw [map_smul, t]
    split <;> simp
  rw [← e]
  exact (l.clm_apply (end_null hr h hd ny)).congr
    (((point hr h).and he).mono fun h => h.1.self_of_nhds.speed_eq h.2 _)

lemma speed_jet (hr : r.Good) (hk : Width r κ) (hc : Ev (c ∈ tube κ)) (h : Sample r q d f x)
    (he : Ev (f (d • x) = cz c)) :
    AllJetAt .base 1 (speed r d f c) x := by
  have k := (time_jet hr hk hc h he).fderiv.clm_apply (sharp_jet hr h (omega_jet hr h))
  simp only [mul_one] at k
  exact k

lemma collar_jets (hr : r.Good) (hk : Width r κ) (hc : Ev (c ∈ tube κ)) :
    AllJetAt .base 1 (pace r) c ∧ AllJetAt .base 1 (depth r) c := by
  obtain ⟨q, hq⟩ := exists_fits (c 0)
  obtain ⟨f, v, h, j, e⟩ := sample hr hk c hc q hq (mesh (c 0)) (.of_forall (mesh_pos _)) .rfl
  have he := e.mono fun k => k.2.eq_of_nhds
  constructor
  · refine (j.comp_left (speed_jet hr hk hc h he)).congr ?_
    filter_upwards [point hr h, e] with i p k
    filter_upwards [k.2, k.1.continuousAt.eventually p] with u eu pu
    exact (pu.speed_eq eu c).symm
  · have k := j.comp_left (omega_jet hr h)
    obtain ⟨a, ha⟩ := shadow k
    have cd : ContDiffAt ℝ ∞ (fun p => p.1 / p.2 ^ 2) (a, (1 : ℝ)) :=
      contDiffAt_fst.div (contDiffAt_snd.pow _) (by simp)
    have wm : Near (𝓝 (1 : ℝ)) (mesh (c 0) / mesh (c 0)) :=
      (Near.const _).congr (.of_forall (div_self (mesh_pos _).ne').symm)
    refine ((k.prodMk (jets_mesh_c c)).comp_left (.of_near cd (ha.prodMk wm))).congr ?_
    filter_upwards [e] with i k
    filter_upwards [k.2] with u eu
    dsimp only [depth, omega, map]
    rw [eu, div_pow, div_div_div_cancel_right₀ (pow_ne_zero _ (mesh_pos _).ne')]

lemma pace_bound (hr : r.Good) (hk : Width r κ) (hc : Ev (c ∈ cyl)) :
    pace r c ≐ 1 := by
  have ht := hc.mono fun h => cyl_subset_tube hk.pos.le h
  by_cases hd : mesh (c 0) ≺ 1
  · obtain ⟨q, hq⟩ := exists_fits (c 0)
    obtain ⟨f, v, h, -, e⟩ := sample hr hk c ht q hq (mesh (c 0)) (.of_forall (mesh_pos _)) .rfl
    apply (pace_end hr hk ht h (e.mono fun k => k.2.eq_of_nhds) hd).orderOne
    have k := (Vertex.model_all hr q).2.2.2
    split
    · exact k
    · exact neg_ne_zero.mpr k
  rcases time_cases (c 0) with h | h | ⟨t, h⟩
  · exact (hd (mesh_early h)).elim
  · exact (hd (mesh_late h)).elim
  obtain ⟨n, -, -, hn⟩ := tube_shadow hk.lt ht
  have e := (hn.map_nhds continuous_rad.continuousAt).unique
    ((Near.const 1).congr (hc.mono fun k => Eq.symm k))
  have m : tx t n ∈ cyl := by rw [cyl, mem_ofPred, sp_tx]; exact e
  exact ((near_clock h hn).map_nhds (CollarCalc.cd_pace hr
    (CollarCalc.mem hr m)).continuousAt).orderOne (CollarCalc.pace_ne hr m)

end Scale

namespace Face

public lemma cylinder_normal {f : V 4 → ℝ} {p : V 4} (hp : p ∈ cyl)
    (df : DifferentiableAt ℝ f p) (h : ∀ x ∈ cyl, f x = 0) (v : V 4) :
    fderiv ℝ f p v = fderiv ℝ f p (tx 0 (sp p)) * (sp p ⬝ᵥ sp v) := by
  have r := mem_cyl.mp hp
  have n := cyl_sp_ne hp
  let a (t : ℝ) := p 0 + t * v 0
  let b (t : ℝ) := sp p + t • sp v
  have da : HasDerivAt a (v 0) 0 := by
    simpa [a] using ((hasDerivAt_id' (0 : ℝ)).mul_const (v 0)).const_add (p 0)
  have db : HasDerivAt b (sp v) 0 := by
    simpa [b] using ((hasDerivAt_id' (0 : ℝ)).smul_const (sp v)).const_add (sp p)
  have b0 : b 0 = sp p := by simp [b]
  let y (t : ℝ) := tx (a t) (dir (b t))
  have y0 : y 0 = p := by simp [y, b0, dir_eq r, a]
  have dy : HasDerivAt y (tx (v 0) (fderiv ℝ dir (sp p) (sp v))) 0 :=
    da.tx ((differentiableAt_dir n).hasFDerivAt.comp_hasDerivAt_of_eq 0 db b0.symm)
  have u := df.hasFDerivAt.comp_hasDerivAt_of_eq 0 dy y0.symm
  have z : HasDerivAt (f ∘ y) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [db.continuousAt.eventually_ne (b0.trans_ne n)] with t ht
    exact h (y t) (by simpa [y, mem_cyl] using rad_dir ht)
  have e := u.unique z
  rw [fderiv_dir n, r, inv_one, one_smul, dir_eq r] at e
  have eq : tx (v 0) (sp v - (sp p ⬝ᵥ sp v) • sp p) =
      v - (sp p ⬝ᵥ sp v) • tx 0 (sp p) := by
    rw [← tx_smul, mul_zero, show v 0 = v 0 - 0 by simp, tx_sub, tx_sp]
  rw [eq, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at e
  exact e.trans (mul_comm ..)

end Face

namespace Scale

open Clock Ends CollarCalc

variable {r : Rig} {f : V 4 → V 4}

lemma depth_identity {c x : V 4} (hc : c ∈ cyl) {d : ℝ} (hd : d = mesh (c 0))
    (h : Point r d f x) (he : map d f x = cz c) :
    pace r c = fderiv ℝ (depth r) c (tx 0 (sp c)) *
      (sp c ⬝ᵥ sp (fderiv ℝ (fun y => zc (map d f y) - c) x
        (sharp r d f (time d f c) x))) := by
  let z := zc ∘ map d f
  have k : map d f x ∈ slab := he.symm ▸ cz_mem c
  have e : z x = c := (congrArg zc he).trans (zc_cz c)
  have dz : DifferentiableAt ℝ z x :=
    ((cd_zc (m := ∞) k).differentiableAt (by simp)).comp _ h.diff_map
  have dp := (cd_depth h.rig (mem h.rig hc)).differentiableAt (by simp)
  let w (y : V 4) := mesh (z y 0) ^ 2 / d ^ 2
  have ew : omega r d f =ᶠ[𝓝 x] fun y => depth r (z y) * w y := by
    filter_upwards [h.diff_map.continuousAt.eventually (isOpen_slab.eventually_mem k)] with y hy
    rw [depth, show cz (z y) = _ from cz_zc hy, omega]
    unfold w
    rw [← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (mesh_pos _).ne')]
  have dw : DifferentiableAt ℝ w x := by
    unfold w
    simp only [div_eq_mul_inv]
    exact ((((cd_mesh_k (z x)).differentiableAt (by simp)).comp _ dz).pow _).mul_const _
  have w0 : w x = 1 := by
    unfold w; rw [e, ← hd, div_self (pow_ne_zero _ h.pos.ne')]
  have dp' : DifferentiableAt ℝ (depth r) (z x) := by rw [e]; exact dp
  rw [← h.speed_eq he c, speed, nullVector, sharp,
    Face.exchange h.symm h.det_g, fderiv_sub_const]
  change fderiv ℝ (omega r d f) x (sharp r d f (time d f c) x) = _
  generalize sharp r d f (time d f c) x = v
  have ew' : omega r d f =ᶠ[𝓝 x] (depth r ∘ z) * w := ew
  rw [ew'.fderiv_eq, fderiv_mul (dp'.comp x dz) dw, fderiv_comp x dp' dz,
    Function.comp_apply, e, depth_zero h.rig hc, w0, zero_smul, one_smul, zero_add,
    ContinuousLinearMap.comp_apply, Face.cylinder_normal hc dp (fun _ k => depth_zero h.rig k)]
  rfl

variable {κ : ℝ} {c : Hy (V 4)}

lemma depth_bound (hr : r.Good) (hk : Width r κ) (hc : Ev (c ∈ cyl)) :
    fderiv ℝ (depth r) c (tx 0 (sp c)) ≐ 1 := by
  have ht := hc.mono fun h => cyl_subset_tube hk.pos.le h
  obtain ⟨n, -, -, hn⟩ := tube_shadow hk.lt ht
  obtain ⟨D, hD⟩ := shadow (collar_jets hr hk ht).2.fderiv
  have U := hD.clm_apply (near_tx (Near.const 0) hn)
  apply U.orderOne
  obtain ⟨q, hq⟩ := exists_fits (c 0)
  obtain ⟨f, v, h, -, e⟩ := sample hr hk c ht q hq (mesh (c 0)) (.of_forall (mesh_pos _)) .rfl
  have he := e.mono fun k => k.2.eq_of_nhds
  obtain ⟨w, hw⟩ := shadow (sharp_jet hr h (time_jet hr hk ht h he))
  obtain ⟨L, hL⟩ := shadow (forward hr hk ht h he).2.2.fderiv
  have V := (hn.prodMk (hL.clm_apply hw)).map_nhds (continuousAt_fst.dotProduct
    (continuous_sp.comp continuous_snd).continuousAt)
  have p : Near (𝓝 (D (tx 0 n) * (n ⬝ᵥ sp (L w)))) (pace r c) :=
    (U.mul V).congr (by
      filter_upwards [hc, point hr h, he] with i hc p e
      exact (depth_identity hc rfl p.self_of_nhds e).symm)
  exact left_ne_zero_of_mul (p.orderOne_iff.mp (pace_bound hr hk hc))

lemma sample_null (hr : r.Good) {d : Hy ℝ} {q : ℝ} {x : Hy (V 4)} (h : Sample r q d f x)
    (hx : Ev (f (d • x) ∈ scri)) : Ev (bil (eta 4) x x = 0) := by
  have k : Ev (bil (eta 4) (d • x) (d • x) = 0) := by
    have early (z : V 4) (hz : id z ∈ scri) : bil (eta 4) z z = 0 := by
      change z ∈ scri at hz
      rw [bil_eta, ← rad_sq, hz.1, sq, neg_add_cancel]
    rcases h.cases with ⟨-, rfl, -⟩ | ⟨hd, rfl, m, -⟩ | ⟨-, rfl, -⟩
    · exact hx.mono fun hz => early _ hz
    · filter_upwards [Sample.buffer hr h.pos hd h.unit.1 m, hx] with i b k
      rw [bil_eta, ← rad_sq, ← (hr.scri_YZ _ b).mp k, sq, neg_mul_neg, neg_add_cancel]
    · exact hx.mono fun hz => early _ hz
  filter_upwards [k, h.pos] with i k hp
  rwa [bil_smul_left, bil_smul_right, mul_eq_zero_iff_left hp.ne', mul_eq_zero_iff_left hp.ne'] at k

public theorem band (hr : r.Good) : ∃ κ, Band r κ := by
  obtain ⟨κ, hk⟩ := width_exists hr
  refine ⟨κ, {
    pos := hk.pos
    lt_one := hk.lt
    maps := hk.maps
    cd_depth := fun _ h => cd_depth hr (hk.maps h)
    cd_pace := fun _ h => cd_pace hr (hk.maps h)
    depth_zero := fun _ => depth_zero hr
    depth_simple := fun k h => ?_
    pace_ne := fun _ => pace_ne hr
    gradient := fun _ => gradient hr
    forward := fun h _ hc => forward hr hk hc h
    sample := sample hr hk
    depth_jets := fun c hc => ⟨(collar_jets hr hk
      (hc.mono fun h => cyl_subset_tube hk.pos.le h)).2, depth_bound hr hk hc⟩
    pace_jets := fun c hc => ⟨(collar_jets hr hk
      (hc.mono fun h => cyl_subset_tube hk.pos.le h)).1, pace_bound hr hk hc⟩
    ends := fun c hc _ _ _ h he hd => ?_ }⟩
  · exact (Near.const _).orderOne_iff.mp (depth_bound hr hk (c := k) (.of_forall h))
  · have ht := hc.mono fun k => cyl_subset_tube hk.pos.le k
    refine ⟨sample_null hr h ((he.and hc).mono fun k => k.1.symm ▸ cz_mem_scri.mpr k.2),
      near_zero_iff.mp ?_, near_zero_iff.mp ?_⟩
    · rename_i q _ _
      simpa only [sub_self] using (pace_end hr hk ht h he hd).sub
        (Near.const (if q = 3.8 then r.coeff q else -r.coeff q))
    · simpa only [sub_self] using (radial hr hk ht h he hd).2.sub (Near.const 1)

end Scale

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
