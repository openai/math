module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF.Angular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Quiet-box rays catch at Scri

AD ray marker, quiet case. In a quiet box, departing null rays of
the compact disk reach Scri and do so at finite retarded times with
uniform bounds. Use the affine geodesic flow for the compact metric.

* While still in the core, uniform bounds on speed and affine time:
  the velocity equation is a transport along a causal curve in
  a compact temporal region.
* Use this for attainment of Scri.
* Along such a ray Ω satisfies a homogeneous second-order linear
  equation by the Hessian formula. Thus uniform transversality.
  The time coordinate at arrival is also uniformly positive.
* Hence a compact set of possible arrival points away from the top
  point and the bottom. Get bounds by the compact form of calibration
  on this set.

Also deduce the QuietLens criterion with the specific time bound
`catchBound`, by translating the endpoints and verifying the
full rank property at arrival.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Cartan
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section
namespace Seek

abbrev Phase := Tangent (flat 4)

def sea (m : Model) : Set (V 4) :=
  {p | ∀ᶠ q in 𝓝 p, m.f.Exact 8 q}

def g (m : Model) := Lor.ofSlice m.f.g
def evolve (m : Model) := (g m).geoEvolution (sea m)

def p (m : Model) (x : Phase) (t : ℝ) : V 4 := ((evolve m).flow 0 x t).base
def v (m : Model) (x : Phase) (t : ℝ) := ((evolve m).flow 0 x t).vec

structure Start (m : Model) (x : Phase) : Prop where
  base : x.base ∈ m.K
  bottom : (x.base : V 4) 0 = 0
  one : m.f.Ω x.base = 1
  norm : x.vec 0 = 1
  null : bil (m.f.g x.base) x.vec x.vec = 0

structure Run (m : Model) (x : Phase) (t : ℝ) : Prop extends Start m x where
  nonneg : 0 ≤ t
  reach : Tide.Reach (evolve m) 0 x {y | y.base ∈ m.K} t

variable {m : Model} {x : Phase} {s t : ℝ} {q : V 4}

lemma p_zero : p m x 0 = x.base := congrArg Tangent.base ((evolve m).flow_self 0 x)
lemma v_zero : v m x 0 = x.vec := congrArg Tangent.vec ((evolve m).flow_self 0 x)

lemma Run.mem (r : Run m x t) : p m x t ∈ m.K := r.reach.mem

lemma Run.lives (r : Run m x t) : (g m).Lives (sea m) x t := r.reach.lives

lemma Run.seg (r : Run m x t) (hs : s ∈ uIcc 0 t) : Run m x s :=
  ⟨r.toStart, (uIcc_subset_Icc (left_mem_Icc.mpr r.nonneg)
    (right_mem_Icc.mpr r.nonneg) hs).1, r.reach.seg hs⟩

lemma regular (m : Model) : (g m).Regular 2 (sea m) := by
  have f {q} (hq : q ∈ sea m) : m.f.Exact 8 q := Eventually.self_of_nhds hq
  exact Lor.regular_ofSlice (fun _ hq => (f hq).sliced)
    (isOpen_iff_mem_nhds.mpr fun _ hq => eventually_eventually_nhds.mpr hq)
    (fun _ hq => ((f hq).cd_g.of_le (by decide)).contDiffWithinAt)

def accel (m : Model) (q w z : V 4) : V 4 := -Coord.christApply m.f.g q w z

section
variable [Lor.GeoAPI]

lemma Run.deriv (r : Run m x t) : HasDerivAt (p m x) (v m x t) t ∧
    HasDerivAt (v m x) (accel m (p m x t) (v m x t) (v m x t)) t := by
  have e := (Lor.geoOn_flat_iff _).mp ((regular m).geoOn_flow x) t r.lives
  have ht : (g m).life (sea m) x ∈ 𝓝 t := r.lives.eventually_time (regular m)
  exact ⟨e.1.hasDerivAt ht, e.2.hasDerivAt ht⟩

lemma Run.null_v (r : Run m x t) :
    bil (m.f.g (p m x t)) (v m x t) (v m x t) = 0 :=
  (r.lives.normSq_flow (regular m)).trans r.null

lemma Run.tc (r : Run m x t) : HasDerivAt (fun s => p m x s 0) (v m x t 0) t :=
  hasDerivAt_pi.mp r.deriv.1 0

end

/-! ## Bounds -/

lemma mvt (a : ℝ) (ha : 0 ≤ a) (f d : ℝ → ℝ)
    (h : ∀ r ∈ uIcc 0 a, HasDerivAt f (d r) r) :
    ∃ r ∈ uIcc 0 a, d r * a = f a - f 0 := by
  rcases ha.eq_or_lt with rfl | hp
  · exact ⟨_, left_mem_uIcc, by simp⟩
  obtain ⟨r, hr, e⟩ := exists_hasDerivAt_eq_slope f d hp
    (fun _ hs => (h _ (Icc_subset_uIcc hs)).continuousAt.continuousWithinAt)
    (fun _ hs => h _ (Icc_subset_uIcc (Ioo_subset_Icc_self hs)))
  exact ⟨r, Icc_subset_uIcc (Ioo_subset_Icc_self hr),
    by rw [e, sub_zero, div_mul_cancel₀ _ hp.ne']⟩

structure Calm (m : Model) : Prop where
  model : m.Valid 8
  quiet : m.quiet = true

namespace Calm
variable (h : Calm m)
include h

lemma field (hq : q ∈ m.K) : m.f.Exact 8 q := (h.model.exact_ hq).self_of_nhds
lemma sliced (q) (hq : q ∈ m.K) : Sliced (m.f.g q) := (h.field hq).sliced
lemma cont : ContinuousOn m.f.g m.K :=
  fun _ hq => (h.field hq).cd_g.continuousAt.continuousWithinAt

lemma domain (s) (x : Phase) (hx : x.base ∈ m.K) : (s, x) ∈ (evolve m).domain :=
  h.model.exact_ hx

lemma cont_accel (q) (hq : q ∈ m.K) (w z) :
    ContinuousAt (fun a : V 4 × V 4 × V 4 => accel m a.1 a.2.1 a.2.2) (q, w, z) := by
  have gm : Coord.IsMetricAt 8 m.f.g q :=
    ⟨(h.field hq).cd_g, (h.model.exact_ hq).mono fun _ f => f.sliced.isSymm,
      (h.field hq).sliced.det_ne⟩
  exact (gm.christApply_contDiffAt (x := (q, w, z)) (f := Prod.fst) (s := 0)
    (by decide) contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd).continuousAt.neg

variable [Lor.GeoAPI]

lemma forward (r : Run m x t) : 0 ≤ v m x t 0 := by
  have hx : (g m).IsCausal x :=
    (h.sliced _ r.base).causal_iff.mpr ⟨r.null.le, by rw [r.norm]; exact zero_le_one⟩
  have hy := (r.lives.flow_causal_iff (regular m)).mpr hx
  exact ((h.sliced _ r.mem).causal_iff.mp hy).2

lemma speed :
    ∃ A, ∃ c > 0, ∀ {x t}, Run m x t → ‖v m x t‖ ≤ A ∧ c ≤ v m x t 0 := by
  obtain ⟨S, hS, bd⟩ := Tide.speed h.model.compact h.cont h.sliced
  obtain ⟨C, hC, tr⟩ := Tide.transport h.model.compact h.cont h.sliced (accel m) h.cont_accel (by
    intros
    rw [accel, accel, Coord.christApply_smul_left, Coord.christApply_smul_right, smul_smul,
      smul_neg])
  refine ⟨C * S, 1 / (C * S), by positivity, ?_⟩
  intro x t r
  have trail {a b} (hab : uIcc a b = uIcc 0 t) : ‖v m x b‖ ≤ C * ‖v m x a‖ := by
    apply tr (p := p m x) (w := v m x) (s := 1) abs_one <;> rw [hab] <;> intro s hs
    · have u := r.seg hs
      exact ⟨u.mem, u.deriv.1, u.null_v.le, by rw [one_mul]; exact h.forward u⟩
    · exact (r.seg hs).deriv.2
  constructor
  · refine (trail rfl).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [v_zero]
    simpa [r.norm] using bd _ r.base _ r.null.le
  · rw [div_le_iff₀ (mul_pos hC hS), mul_comm, mul_assoc]
    calc
      1 = ‖v m x 0 0‖ := by rw [v_zero, r.norm, norm_one]
      _ ≤ ‖v m x 0‖ := norm_le_pi_norm ..
      _ ≤ C * ‖v m x t‖ := trail (uIcc_comm _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa [abs_of_nonneg (h.forward r)] using bd _ r.mem _ r.null_v.le) hC.le

end Calm

structure Bounds (m : Model) (A c T : ℝ) : Prop where
  pos : 0 < c
  speed {x : Phase} {t : ℝ} : Run m x t → ‖v m x t‖ ≤ A ∧ c ≤ v m x t 0
  advance {x : Phase} {t : ℝ} : Run m x t → c * t ≤ p m x t 0
  time {x : Phase} {t : ℝ} : Run m x t → t ≤ T

lemma Calm.bounds [Lor.GeoAPI] (h : Calm m) : ∃ A c T, Bounds m A c T := by
  obtain ⟨A, c, hc, speed⟩ := h.speed
  have adv {x t} (r : Run m x t) : c * t ≤ p m x t 0 := by
    obtain ⟨s, hs, e⟩ := mvt t r.nonneg _ _ (fun _ hs => (r.seg hs).tc)
    rw [p_zero, r.bottom, sub_zero] at e
    rw [← e]
    exact mul_le_mul_of_nonneg_right (speed (r.seg hs)).2 r.nonneg
  obtain ⟨C, hC⟩ := h.model.compact.exists_bound_of_continuousOn
    (continuous_apply 0).continuousOn
  refine ⟨A, c, C / c, hc, speed, adv, ?_⟩
  intro x t r
  rw [le_div_iff₀ hc, mul_comm]
  exact (adv r).trans ((le_abs_self _).trans (hC _ r.mem))

/-! ## Attaining Scri -/

lemma phase_cont : Continuous (fun z : V 4 × V 4 => (⟨z.1, z.2⟩ : Phase)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  rw [ContinuousAt, Tangent.tendsto_iff z.1 ((flat 4).mem _)]
  refine ⟨continuousAt_fst, ?_⟩
  have e : Tangent.coord (flat 4) ((flat 4).chart z.1) = Tangent.vec := by
    funext x
    change jac (flat 4) (flat 4) id _ *ᵥ _ = _
    rw [jac_id, Matrix.one_mulVec]
  rw [e]
  exact continuousAt_snd

def harbor (m : Model) (A : ℝ) := m.K ×ˢ Metric.closedBall (0 : V 4) A

variable {A c T : ℝ}

lemma Calm.compact (h : Calm m) (A) : IsCompact (harbor m A) :=
  h.model.compact.prod (isCompact_closedBall _ _)

lemma Bounds.mem (b : Bounds m A c T) (r : Run m x t) : (p m x t, v m x t) ∈ harbor m A :=
  ⟨r.mem, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (b.speed r).1)⟩

namespace Calm

variable [Lor.GeoAPI] (h : Calm m) (b : Bounds m A c T)
include h b

lemma progress (r : Run m x t) (hp : 0 < m.f.Ω (p m x t)) : ∃ s > t, Run m x s := by
  have nv : ¬ m.Tip (p m x t) := by
    intro tip
    rw [tip.2, (h.model.cone h.quiet).Ω_zero] at hp
    exact lt_irrefl _ hp
  have ct := r.deriv.1.continuousAt
  have e : ∀ᶠ s in 𝓝[>] t, (evolve m).Lives 0 x s ∧ p m x s ∈ m.K := by
    have a := (r.lives.eventually_time (regular m)).and
      (ct.eventually ((h.model.local_iff r.mem nv).and
        ((h.field r.mem).cd_Ω.continuousAt.eventually (lt_mem_nhds hp))))
    filter_upwards [a.filter_mono nhdsWithin_le_nhds,
      next_lt r.tc.neg (neg_neg_of_pos (b.pos.trans_le (b.speed r).2))]
      with s ⟨hs, iff, hΩ⟩ ht
    refine ⟨hs, iff.mpr ⟨(h.model.nonneg r.mem).1.trans (neg_lt_neg_iff.mp ht).le,
      hΩ.le, ?_⟩⟩
    rw [h.model.no_top h.quiet]
    exact zero_le_one
  obtain ⟨u, hu, stay⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp e
  obtain ⟨s, hs, hs'⟩ := exists_between (mem_Ioi.mp hu)
  refine ⟨s, hs, r.toStart, r.nonneg.trans hs.le, fun a ha => ?_⟩
  rw [uIcc_of_le (r.nonneg.trans hs.le)] at ha
  rcases le_or_gt a t with l|l
  · exact r.reach a (Icc_subset_uIcc ⟨ha.1, l⟩)
  exact stay ⟨l, ha.2.trans_lt hs'⟩

lemma hit (hx : Start m x) :
    ∃ t, Run m x t ∧ m.f.Ω (p m x t) = 0 := by
  let S := {y : Phase | y.base ∈ m.K}
  let R := {t ∈ Ici 0 | Tide.Reach (evolve m) 0 x S t}
  have good : (evolve m).Good := (regular m).good_geoEvolution
  have cl : IsClosed R := by
    refine Tide.closed_reach good isClosed_Ici ((h.compact A).image phase_cont) ?_ ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hz.1
    · rintro t - _ ⟨z, hz, rfl⟩
      exact h.domain t _ hz.1
    · intro t ht reach
      exact ⟨_, b.mem ⟨hx, ht, reach⟩, rfl⟩
  have ne : R.Nonempty :=
    ⟨0, mem_Ici.mpr le_rfl, Tide.reach_self good (h.domain _ _ hx.base) hx.base⟩
  have bd : BddAbove R := ⟨T, fun _ ht => b.time ⟨hx, ht.1, ht.2⟩⟩
  obtain ⟨ht, max⟩ := cl.isGreatest_csSup ne bd
  have r : Run m x (sSup R) := ⟨hx, ht.1, ht.2⟩
  refine ⟨_, r, ?_⟩
  apply le_antisymm _ (h.model.nonneg r.mem).2.1
  by_contra! pos
  obtain ⟨s, hs, r⟩ := h.progress b r pos
  exact hs.not_ge (max ⟨r.nonneg, r.reach⟩)

end Calm

/-! ## Oscillator

Ω'' = −sch(v,v) Ω on the null ray. -/

def flux (m : Model) (q w : V 4) := fderiv ℝ m.f.Ω q w
def mass (m : Model) (q w : V 4) := -bil (sch m.f.A q) w w

namespace Calm

variable (h : Calm m)
include h

lemma dcd (hq : q ∈ m.K) : ContDiffAt ℝ 1 (fderiv ℝ m.f.Ω) q :=
  (h.field hq).cd_Ω.fderiv_right (by decide)

lemma cont_flux (A) : ContinuousOn (fun z => flux m z.1 z.2) (harbor m A) :=
  fun _ hz => (((h.dcd hz.1).continuousAt.comp continuousAt_fst).clm_apply
    continuousAt_snd).continuousWithinAt

lemma cont_mass (A) : ContinuousOn (fun z => mass m z.1 z.2) (harbor m A) := by
  intro z hz
  have det : (metric (m.f.A z.1)).det ≠ 0 :=
    (m.f.metric_A z.1).symm ▸ (h.sliced z.1 hz.1).det_ne
  have a := cd_sch (k := 0) ((h.field hz.1).cd_A.of_le (by decide)) det
  exact ((a.continuousAt.comp continuousAt_fst).bil continuousAt_snd
    continuousAt_snd).neg.continuousWithinAt

variable [Lor.GeoAPI]

lemma spin (r : Run m x t) : HasDerivAt (m.f.Ω ∘ p m x) (flux m (p m x t) (v m x t)) t :=
  ((h.field r.mem).cd_Ω.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t r.deriv.1

lemma nonpos (r : Run m x t) (hz : m.f.Ω (p m x t) = 0) :
    flux m (p m x t) (v m x t) ≤ 0 := by
  have ht : 0 < t := r.nonneg.lt_of_ne (by
    rintro rfl
    rw [p_zero, r.one] at hz
    exact one_ne_zero hz)
  apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp (h.spin r)).mono_left
    (nhdsLT_le_nhdsNE t))
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  have nn := (h.model.nonneg (r.seg (Icc_subset_uIcc ⟨hs.1.le, hs.2.le⟩)).mem).2.1
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, hz, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos nn (sub_nonpos.mpr hs.2.le)

lemma separated (b : Bounds m A c T) :
    ∃ a > 0, ∀ {x t}, Run m x t → m.f.Ω (p m x t) = 0 → 0 < t ∧ a ≤ p m x t 0 := by
  obtain ⟨M, hM⟩ := (h.compact A).exists_bound_of_continuousOn (h.cont_flux A)
  have hp : 0 < max M 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨c * (1 / max M 1), mul_pos b.pos (one_div_pos.mpr hp), fun {x t} r hz => ?_⟩
  obtain ⟨s, hs, e⟩ := mvt _ r.nonneg _ _ (fun _ hs => h.spin (r.seg hs))
  rw [Function.comp_apply, Function.comp_apply, p_zero, r.one, hz, zero_sub] at e
  have le : 1 / max M 1 ≤ t := by
    rw [div_le_iff₀ hp, mul_comm t]
    calc
      _ = -flux m (p m x s) (v m x s) * t := by rw [neg_mul, e, neg_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans
        ((hM _ (b.mem (r.seg hs))).trans (le_max_left _ _))) r.nonneg
  exact ⟨(one_div_pos.mpr hp).trans_le le,
    (mul_le_mul_of_nonneg_left le b.pos.le).trans (b.advance r)⟩

variable [CEFE.BridgeAPI] [GeometryAPI]

lemma spring (r : Run m x t) :
    HasDerivAt (fun s => flux m (p m x s) (v m x s))
      (mass m (p m x t) (v m x t) * m.f.Ω (p m x t)) t := by
  have d := ((h.dcd r.mem).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t r.deriv.1
  refine (d.clm_apply r.deriv.2).congr_deriv ?_
  rw [Function.comp_apply, accel, map_neg, ← sub_eq_add_neg,
    ← Coord.bil_hessian ((h.field r.mem).cd_Ω.of_le (by decide)),
    AF.Hess (h.model.exact_ r.mem) (by decide), neg_bil, add_bil, smul_bil,
    r.null_v, mul_zero, zero_add, smul_bil, mass, neg_mul, mul_comm]

lemma uniform (b : Bounds m A c T) :
    ∃ ε > 0, ∀ {x t}, Run m x t → m.f.Ω (p m x t) = 0 →
      flux m (p m x t) (v m x t) ≤ -ε := by
  obtain ⟨M, hM⟩ := (h.compact A).exists_bound_of_continuousOn (h.cont_mass A)
  let N := max M 1
  have np : 0 ≤ N := zero_le_one.trans (le_max_right _ _)
  refine ⟨1 / Real.exp (N * T), by positivity, ?_⟩
  intro x t r hz
  let u (s) := m.f.Ω (p m x s)
  let w (s) := flux m (p m x s) (v m x s)
  let d (s) := mass m (p m x s) (v m x s) * u s
  have grow := Tide.growth (a := t) (b := 0) (u := fun s => (u s, w s))
    (d := fun s => (w s, d s)) (k := fun s => N * s) (v := fun _ => N)
    (by
      rw [uIcc_comm]
      intro s hs
      exact (h.spin (r.seg hs)).prodMk (h.spring (r.seg hs)))
    (fun s _ => by simpa using (hasDerivAt_id' s).const_mul N)
    (by
      rw [uIcc_comm]
      intro s hs
      have bd := (hM _ (b.mem (r.seg hs))).trans (le_max_left M 1)
      unfold d
      simp only [Prod.norm_def, norm_mul]
      exact max_le ((le_max_right ..).trans (le_mul_of_one_le_left (by positivity)
          (le_max_right M 1)))
        (mul_le_mul bd (le_max_left ..) (norm_nonneg _) np))
  rw [mul_zero, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg np r.nonneg)] at grow
  have neg : w t ≤ 0 := h.nonpos r hz
  change w t ≤ _
  rw [← neg_le_neg_iff, neg_neg, div_le_iff₀ (Real.exp_pos _), mul_comm (-w t)]
  calc
    1 ≤ ‖(u 0, w 0)‖ := by simp [Prod.norm_def, u, p_zero, r.one]
    _ ≤ _ := grow
    _ = Real.exp (N * t) * (-w t) := by
      simp [Prod.norm_def, u, hz, abs_of_nonpos neg, neg]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (b.time r) np)) (neg_nonneg.mpr neg)

lemma arrivals :
    ∃ S : Set (V 4), IsCompact S ∧
      (∀ q ∈ S, 0 < q 0 ∧ fderiv ℝ m.f.Ω q ≠ 0) ∧
      ∀ x, Start m x → ∃ t > 0, Run m x t ∧ p m x t ∈ S ∧
        m.f.Ω (p m x t) = 0 ∧ flux m (p m x t) (v m x t) < 0 := by
  obtain ⟨A, c, T, b⟩ := h.bounds
  obtain ⟨a, ha, sep⟩ := h.separated b
  obtain ⟨ε, hε, neg⟩ := h.uniform b
  let F (z : V 4 × V 4) := (z.1 0, flux m z.1 z.2)
  let K := harbor m A ∩ F ⁻¹' (Ici a ×ˢ Iic (-ε))
  have cf : ContinuousOn F (harbor m A) :=
    ((continuous_apply 0).comp continuous_fst).continuousOn.prodMk (h.cont_flux A)
  have hc : IsCompact K :=
    (h.compact A).of_isClosed_subset (cf.preimage_isClosed_of_isClosed (h.compact A).isClosed
      (isClosed_Ici.prod isClosed_Iic)) inter_subset_left
  refine ⟨_, hc.image continuous_fst, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have n : flux m z.1 z.2 < 0 := lt_of_le_of_lt hz.2.2 (neg_neg_of_pos hε)
    refine ⟨ha.trans_le hz.2.1, fun eq => n.ne ?_⟩
    rw [flux, eq, zero_apply]
  · intro x hx
    obtain ⟨t, r, hz⟩ := h.hit b hx
    obtain ⟨ht, hp⟩ := sep r hz
    have n := neg r hz
    exact ⟨t, ht, r, ⟨_, ⟨b.mem r, hp, n⟩, rfl⟩, hz, n.trans_lt (neg_neg_of_pos hε)⟩

end Calm

lemma Run.geo [Lor.GeoAPI] (r : Run m x t) :
    (g m).GeoOn ((evolve m).flow 0 x) (Icc 0 t) :=
  ((regular m).geoOn_flow x).mono (fun _ hs => (r.seg (Icc_subset_uIcc hs)).lives)

end Seek
end

/-! ## Uniform retarded-time bounds away from tip and bottom -/

variable {m : Model} {k : ℕ∞ω} {b : Box}

def plate : Set (V 4) := {c | c 0 ∈ Icc 0 1 ∧ rad (sp c) = 1}

lemma plate_compact : IsCompact plate := by
  have e : plate = (fun z => tx z.1 z.2) '' (Icc 0 1 ×ˢ {x : V 3 | rad x = 1}) := by
    ext c
    refine ⟨fun h => ⟨(c 0, sp c), h, tx_sp c⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    exact ⟨hz.1, by rw [sp_tx]; exact hz.2⟩
  rw [e]
  exact (isCompact_Icc.prod (isCompact_rad_eq 1)).image (continuous_fst.tx continuous_snd)

lemma interval (hm : m.Valid k) (hc : m.Coast k) (hq : m.quiet = true)
    (S : Set (V 4)) (hs : IsCompact S) (h : ∀ q ∈ S, 0 < q 0 ∧ fderiv ℝ m.f.Ω q ≠ 0) :
    ∃ lo > m.sl.early, ∃ C : ℝ,
      ∀ u x, Day m u x → land m u x ∈ S → lo < u ∧ |u| < C := by
  let K := plate ∩ m.line.pos ⁻¹' S
  have face : plate ⊆ m.Face := by
    intro c hp
    have ne := ne_of_unit hp.2
    exact ⟨ne, by rw [(hc.edge_zero ne).mpr hq]; exact hp.1⟩
  have cp : ContinuousOn m.line.pos plate := fun _ hp =>
    (hc.margin (face hp)).self_of_nhds.cd_pos.continuousAt.continuousWithinAt
  have ck : IsCompact K :=
    plate_compact.of_isClosed_subset
      (cp.preimage_isClosed_of_isClosed plate_compact.isClosed hs.isClosed) inter_subset_left
  have pos (c) (hp : c ∈ K) : 0 < c 0 := by
    apply hp.1.1.1.lt_of_ne
    intro e
    have tip := (hc.tip (face hp.1)).mpr e.symm
    apply (h _ hp.2).2
    rw [tip.2]
    exact (hm.cone hq).crit
  let f (c : V 4) := m.sl.ret (c 0)
  have cf : ContinuousOn f K := fun c hp =>
    ((m.sl.cd_ret (k := 0) (pos c hp).ne').continuousAt.comp (f := fun z : V 4 => z 0)
      (continuous_apply 0).continuousAt).continuousWithinAt
  have low : ∀ c ∈ K, m.sl.early < f c := by
    intro c hp
    have lt : c 0 < 1 := hp.1.1.2.lt_of_ne
      (fun e => (h _ hp.2).1.ne' ((hc.bottom (face hp.1)).mpr e))
    have ilt : (1 : ℝ) < (c 0)⁻¹ := (one_lt_inv₀ (pos c hp)).mpr lt
    unfold f Sleeve.ret
    linarith
  obtain ⟨a, ha, lower⟩ := ck.exists_forall_le' cf low
  obtain ⟨C, upper⟩ := ck.exists_bound_of_continuousOn cf
  obtain ⟨lo, hlo, gap⟩ := exists_between ha
  refine ⟨lo, hlo, C + 1, fun u x d hm => ?_⟩
  have hk : slot m u (dir x) ∈ K := by
    obtain ⟨hf, ht⟩ := (day_iff hc).mp d.dir
    refine ⟨⟨⟨ht.le, hf.2.2⟩, by rw [slot_sp, rad_dir d.ne]⟩, ?_⟩
    change land m u (dir x) ∈ S
    rw [dir, land_smul m u x (inv_pos.mpr (rad_pos_iff.mpr d.ne))]
    exact hm
  rw [← show f (slot m u (dir x)) = u from m.sl.ret_tick u]
  exact ⟨gap.trans_le (lower _ hk), (upper _ hk).trans_lt (lt_add_one C)⟩

/-! ## Applying to the full model -/

lemma large_one (h : Large b) : 1 < b.R :=
  lt_trans (by norm_num : (1 : ℝ) < 20000 * 1) h

structure QuietPortrait (b : Box) : Prop extends Portrait b true ∞ where
  disk (y : V 3) (hy : rad y ≤ 10 * b.R) : tx 0 y ∈ b.K

lemma quiet_portrait [Quiet.EdgeAPI] [Static.API] [Align.WarpAPI] [Align.EndAPI]
    [CEFE.BridgeAPI] {d : Data} (h : b.Past d) : QuietPortrait b :=
  ⟨(startPast h).portrait, fun _ hy => h.1.bottom.mpr hy⟩

namespace QuietPortrait

variable (h : QuietPortrait b) {y : V 3}
include h

lemma radius : 1 < 10 * b.R := (large_one h.large).trans h.large.ten

lemma center (hy : rad y ≤ 1) : tx 0 y ∈ b.K :=
  h.disk y (hy.trans h.radius.le)

lemma calm : Seek.Calm (full b true) :=
  ⟨h.model.of_le (by decide) le_rfl, rfl⟩

lemma start (hy : rad y ≤ 1) (v : V 4) (hv : v 0 = 1)
    (null : bil (b.c.g (tx 0 y)) v v = 0) :
    Seek.Start (full b true) ⟨tx 0 y, v⟩ := by
  refine ⟨h.center hy, rfl, ?_, hv, ?_⟩
  · rw [full_Ω]
    exact h.inner (h.center hy) (hy.trans (large_one h.large).le)
  · rw [← (h.metric (h.center hy)).self_of_nhds] at null
    exact null

omit h in
lemma all_day {x : V 3} {u} (hx : x ≠ 0) (hu : b.early ≤ u) :
    Day (full b true) u x :=
  ⟨hx, hu, fun e => by cases e⟩

variable [CoastAPI] [FrameAPI] [CEFE.BridgeAPI] [GeometryAPI]

lemma runs {x : V 3} {u} (hx : x ≠ 0) (hu : b.early ≤ u) : b.Runs u x :=
  h.toPortrait.runs (all_day hx hu)

variable [Lor.GeoAPI]

lemma catches_some : ∃ C, b.Catches C := by
  obtain ⟨S, hs, hs', hits⟩ := h.calm.arrivals
  obtain ⟨lo, hlo, C, window⟩ := interval h.model h.coast rfl S hs hs'
  refine ⟨C, lo, hlo, fun y hy v hv null => ?_⟩
  obtain ⟨t, ht, r, hp, hz, neg⟩ := hits _ (h.start hy v hv null)
  have ne := (hs' _ hp).2
  rw [full_Ω] at hz ne
  obtain ⟨u, x, hx, r', e⟩ := h.cover r.mem hz ne
  have d := h.day hx r'
  obtain ⟨lower, upper⟩ := window u x d (by rw [← (h.one d).cut, e]; exact hp)
  have mem := fun s (hs : s ∈ Icc 0 t) => (r.seg (Icc_subset_uIcc hs)).mem
  refine ⟨u, x, lower, upper, hx, (Seek.evolve (full b true)).flow 0 ⟨tx 0 y, v⟩, t, ht,
    r.geo.congr_metric (fun s hs => h.metric (mem s hs)), Evolution.flow_self .., mem,
    e.symm, ?_⟩
  rw [e, ← full_Ω b true]
  exact neg

lemma catches : b.Catches b.catchBound := by
  obtain ⟨lo, hlo, caught⟩ := Classical.epsilon_spec h.catches_some
  refine ⟨lo, hlo, fun y hy v hv null => ?_⟩
  obtain ⟨u, x, lower, upper, e⟩ := caught y hy v hv null
  exact ⟨u, x, lower, upper.trans_le (le_max_right _ _), e⟩

lemma past_calibration : b.PastCalibration where
  toCalibration := h.calibration le_rfl
  runs := h.runs
  catches := h.catches
  news_cd {u _} hx :=
    (h.regularity le_rfl hx ((lt_or_ge u b.early).imp_right (h.runs hx))).2

lemma quietLens : QuietLens (full b true) b.catchBound where
  quiet := rfl
  bottom _ := h.center
  radius := h.radius
  follow y hy v hv null := by
    rw [(h.metric (h.center hy)).self_of_nhds] at null
    obtain ⟨lo, hlo, caught⟩ := h.catches
    obtain ⟨u, x, lower, upper, hx, γ, t, ht, geo, init, mem, arr, neg⟩ :=
      caught y hy v hv null
    have hu := hlo.trans lower
    have d := all_day hx hu.le
    have eq : b.cut u x = land (full b true) u (dir x) := by
      rw [(h.one d).cut, dir, land_smul _ _ _ (inv_pos.mpr (rad_pos_iff.mpr hx))]
    rw [eq] at arr neg
    rw [← full_Ω b true] at neg
    refine ⟨tx u (dir x), ?_⟩
    rw [sp_tx, track_tx]
    exact ⟨hu, upper, rad_dir hx, γ, t, ht,
      geo.congr_metric (fun s hs => (h.metric (mem s hs)).symm),
      init, mem, arr, (h.one d.dir).arrival (rad_dir hx) neg⟩

end QuietPortrait

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF
