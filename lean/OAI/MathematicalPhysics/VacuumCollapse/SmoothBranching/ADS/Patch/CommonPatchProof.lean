module

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeAPI

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatchTorus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ConstraintRadial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Adj
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Ell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESobolevBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds

/-!
# Transporting the patch solver to Euclidean patches

We need supported repair in ordinary coordinate patches, allowing residual
columns and symmetry. We reduce to the torus by rescaling into the center of
a cube and periodizing. The hypotheses here include a criterion on the
*classical* adjoint kernel; using the density results from Zd1 we turn this
into column density on the torus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Constraint PDE Set Function Filter MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise

local notation "X" => V 3
local notation "MM" => Mat 3 3 × Mat 3 3
local notation "VS" => ℝ × V 3

/-! ## Localization setup -/

/-- Scale and cutoff for packing into the torus. -/
structure Stamp (D U : Set X) where
  region : Region D
  opened : IsOpen U
  sub : D ⊆ U
  χ : X → ℝ
  smooth : ContDiff ℝ ∞ χ
  range : ∀ x, χ x ∈ Icc 0 1
  compact : HasCompactSupport χ
  tsupp : tsupport χ ⊆ U
  plateau : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, χ y = 1
  even : Central U → ∀ x, χ (-x) = χ x
  a : ℝ
  pos : 0 < a
  fits : ∀ y, a • y ∈ tsupport χ → ‖y‖ < 1/4

namespace Stamp
open scoped VacuumCollapse.Extensions.Matrix
variable {D U : Set X}

lemma get (hd : Region D) (hu : IsOpen U) (hs : D ⊆ U) : Nonempty (Stamp D U) := by
  obtain ⟨χ, hχ, hr, hc, ht, hp, he⟩ := exists_even_cutoff hd.compact hu hs
  obtain ⟨r, rpos, h⟩ := hc.isBounded.exists_pos_norm_le
  have ha : 0 < 5*r := by positivity
  refine ⟨hd, hu, hs, χ, hχ, hr, hc, ht, hp, he, 5*r, ha, fun y hy => ?_⟩
  have b := h _ hy
  rw [norm_smul, Real.norm_of_nonneg ha.le] at b
  exact lt_of_mul_lt_mul_left (b.trans_lt (by linarith)) ha.le

variable (s : Stamp D U)

lemma one {x} (hx : x ∈ D) : s.χ x = 1 := (s.plateau _ hx).self_of_nhds

lemma in_tsupp {x} (hx : x ∈ D) : x ∈ tsupport s.χ :=
  subset_tsupport _ (mem_support.mpr (by rw [s.one hx]; exact one_ne_zero))

lemma tiny (y) (hy : s.a • y ∈ D) : ‖y‖ < 1/2 :=
  (s.fits y (s.in_tsupp hy)).trans (by norm_num)

def island : Set X := copies ((s.a • ·) ⁻¹' D)

lemma mem {y} (hy : ‖y‖ < 1/2) : y ∈ s.island ↔ s.a • y ∈ D := by
  rw [island, mem_copies_iff, reduce_eq hy, mem_preimage]
  exact s.tiny

lemma cone : ConeFamily {s.island} := by
  refine coneFamily_copies s.tiny
    ((Homeomorph.smulOfNeZero s.a s.pos.ne').isCompact_preimage.mpr s.region.compact) ?_
  intro y hy
  obtain ⟨v, h⟩ := s.region.cone _ hy
  have t : Tendsto (fun z : X × X => (s.a • z.1, s.a • z.2))
      (𝓝 (y,s.a⁻¹ • v)) (𝓝 (s.a • y, v)) := by
    simpa only [Pi.smul_apply, smul_inv_smul₀ s.pos.ne'] using
      (((continuous_fst.const_smul s.a).prodMk (continuous_snd.const_smul s.a)).tendsto
        (y,s.a⁻¹ • v))
  refine ⟨_, (t.eventually h).mono ?_⟩
  intro z hz hy b hb
  rw [mem_preimage, smul_add, smul_comm s.a b]
  exact hz hy b hb

lemma interior_mem {y} (hy : ‖y‖ < 1/2) :
    y ∈ interior s.island ↔ s.a • y ∈ interior D := by
  let e : X ≃ₜ X := .smulOfNeZero s.a s.pos.ne'
  change _ ↔ e y ∈ interior D
  rw [← mem_preimage (f := e), e.preimage_interior, mem_interior_iff_mem_nhds,
      mem_interior_iff_mem_nhds]
  exact eventually_congr ((continuous_norm.continuousAt.eventually (gt_mem_nhds hy)).mono
    fun _ hz => s.mem hz)

/-! ## Transplanting fields -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def put (M : E →L[ℝ] E) : (X → E) →ₗ[ℝ] X → E where
  toFun f := periodize fun y => M (s.χ (s.a • y) • f (s.a • y))
  map_add' f g := by funext; simp [periodize]
  map_smul' b f := by funext; simp only [periodize, Pi.smul_apply, RingHom.id_apply,
    smul_comm _ b, map_smul]

lemma per (M : E →L[ℝ] E) (f) : IsPeriodic (s.put M f) :=
  isPeriodic_periodize (fun y => M (s.χ (s.a • y) • f (s.a • y)))

lemma norm_reduce {y : X} (hy : ‖y‖ ≤ 1/2) : ‖reduce y‖ = ‖y‖ := by
  have h : EqOn (fun z : X => ‖reduce z‖) (‖·‖) (Metric.ball 0 (1/2)) :=
    fun z hz => congrArg _ (reduce_eq (mem_ball_zero_iff.mp hz))
  apply h.closure continuous_norm_reduce continuous_norm
  rw [closure_ball _ (by norm_num)]
  exact mem_closedBall_zero_iff.mpr hy

variable (M : E →L[ℝ] E) (f : X → E)

lemma outer {y} (hy : 1/4 < ‖y‖) : s.χ (s.a • y) = 0 :=
  notMem_support.mp fun e => hy.not_ge (s.fits y (subset_tsupport _ e)).le

lemma center_near {y} (hy : ‖y‖ ≤ 1/2) :
    s.put M f =ᶠ[𝓝 y] fun z => M ((s.χ • f) (s.a • z)) := by
  change (periodize (fun z => M ((s.χ • f) (s.a • z)))) =ᶠ[_] _
  by_cases h : ‖y‖ < 1/2
  · filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with z hz
    exact periodize_eq _ hz
  have b : 1/4 < ‖y‖ := lt_of_lt_of_le (by norm_num) (not_lt.mp h)
  have b' : 1/4 < ‖reduce y‖ := by rwa [norm_reduce hy]
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds b),
    continuous_norm_reduce.continuousAt.eventually (lt_mem_nhds b')] with z hz hz'
  simp [periodize, s.outer hz, s.outer hz']

lemma center {y} (hy : ‖y‖ ≤ 1/2) :
    s.put M f y = M (s.χ (s.a • y) • f (s.a • y)) :=
  (s.center_near M f hy).self_of_nhds

lemma plateau_put {y} (hy : s.a • y ∈ D) :
    s.put M f =ᶠ[𝓝 y] fun z => M (f (s.a • z)) := by
  refine (s.center_near M f (s.tiny _ hy).le).trans ?_
  filter_upwards [(continuous_const_smul _ |>.tendsto y).eventually (s.plateau _ hy)]
    with z hz
  rw [Pi.smul_apply', hz, one_smul]

variable {f}

lemma mask_est (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : X → E} {r}, CBall k (tsupport s.χ) f r →
      CBall k univ (s.χ • f) (C * r) := by
  obtain ⟨B, b⟩ := exists_cBall s.compact
    (fun _ _ => (contDiff_infty.mp s.smooth k).contDiffAt)
  have := b.nonneg
  refine ⟨2^k*(B+1), by positivity, fun hf => cBall_univ
    ⟨mul_nonneg (by positivity) hf.nonneg,
      fun x hx => (b.contDiffAt x hx).smul (hf.contDiffAt x hx), fun x hx => ?_⟩
    (isClosed_tsupport _)
    ((support_smul_subset_left ..).trans (subset_tsupport _))⟩
  exact (jnorm_smul (b.contDiffAt x hx) (hf.contDiffAt x hx)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left
      ((b.bound x hx).trans (le_add_of_nonneg_right zero_le_one)) (by positivity))
      (hf.bound x hx) (jnorm_nonneg ..) (by positivity))

lemma dil_est (a : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : X → E} {r}, CBall k univ f r →
      CBall k univ (fun y => M (f (a • y))) (C*r) := by
  let A := a • ContinuousLinearMap.id ℝ X
  refine ⟨(‖M‖+1)*(max 1 ‖A‖)^k, by positivity, fun hf => ?_⟩
  rw [mul_assoc]
  exact (hf.comp_clm A).clm_of_le M (le_add_of_nonneg_right zero_le_one)

lemma put_est (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : X → E} {r}, CBall k (tsupport s.χ) f r →
      CBall k univ (s.put M f) (C*r) := by
  obtain ⟨A, ha, h⟩ := s.mask_est (E := E) k
  obtain ⟨B, hb, h'⟩ := dil_est M s.a k
  refine ⟨B*A, mul_pos hb ha, ?_⟩
  intro f r hf
  rw [mul_assoc]
  refine (h' (h hf)).of_translates ?_
  intro x _
  obtain ⟨n, hn⟩ := exists_reduce x
  refine ⟨latt n, trivial, ?_⟩
  have b : ‖x + latt n‖ ≤ 1/2 := hn ▸ norm_reduce_le x
  filter_upwards [((continuous_id.add continuous_const).tendsto x).eventually
    (s.center_near M f b)] with y hy
  exact ((s.per M f).add_latt y n).symm.trans hy

lemma put_H (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : X → E} {r}, CBall k U f r →
      HBall k (s.put M f) (C*r) := by
  obtain ⟨A, ha, h⟩ := s.put_est M k
  refine ⟨2^k*A, by positivity, fun hf => ?_⟩
  rw [mul_assoc]
  exact (h (hf.restrict s.tsupp)).hBall (s.per M _)

lemma put_smooth (hf : ContDiffOn ℝ ∞ f U) : ContDiff ℝ ∞ (s.put M f) := by
  refine contDiff_infty.mpr fun k => ?_
  obtain ⟨_, _, h⟩ := s.put_est M k
  obtain ⟨_, b⟩ := exists_cBall s.compact (fun x hx =>
    contDiffAt_infty.mp (hf.contDiffAt (s.opened.mem_nhds (s.tsupp hx))) k)
  exact (h b).contDiff

/-! ## Lifting data and source -/

open scoped FastInstances.Normed
sb_fix_matrix

def mark (a : ℝ) : (MM) →L[ℝ] MM :=
  (ContinuousLinearMap.fst ℝ _ _).prod (a • ContinuousLinearMap.snd ℝ _ _)

lemma mark_zero (a) : mark a (1,0) = (1,0) :=
  Prod.ext rfl (smul_zero a)

def raw (v : Data) : Pair :=
  s.put (mark s.a) (v - Data.euclidean) + Data.euclidean

def source : Source →ₗ[ℝ] Source :=
  s.put (s.a^2 • ContinuousLinearMap.id ℝ (VS))

lemma raw_sub (v w) :
    s.raw v - s.raw w = s.put (mark s.a) (v-w) := by
  rw [raw, raw, add_sub_add_right_eq_sub, ← map_sub, sub_sub_sub_cancel_right]

lemma raw_near (v) {y} (hy : s.a • y ∈ D) :
    s.raw v =ᶠ[𝓝 y] dilatePair s.a v := by
  filter_upwards [s.plateau_put (mark s.a) (v-Data.euclidean) hy] with z hz
  rw [raw, Pi.add_apply, hz, Pi.sub_apply, map_sub, Data.euclidean, mark_zero,
      Data.euclidean, sub_add_cancel]
  rfl

lemma raw_per (v) : IsPeriodic (s.raw v) :=
  (s.per (mark s.a) (v - Data.euclidean)).add (isPeriodic_const _)

lemma datum {v} (hv : Good U v) : Tor.Datum (s.raw v) where
  smooth := (s.put_smooth _ (hv.smooth.sub contDiffOn_const)).add contDiff_const
  periodic := s.raw_per _
  valid := by
    suffices h : ∀ y, (s.raw v y).1.PosDef ∧ (s.raw v y).2.IsSymm from
      ⟨fun y => ⟨Matrix.isHermitian_iff_isSymm.mp (h y).1.isHermitian, (h y).2⟩,
        fun y => (h y).1⟩
    intro y
    let x := s.a • reduce y
    rw [show s.raw v y = s.χ x • mark s.a (v x) + (1-s.χ x) • (1,0) by
      change mark s.a (s.χ x • (v x - (1,0))) + (1,0) = _
      rw [map_smul, map_sub, mark_zero, smul_sub, sub_add_eq_add_sub,
          sub_smul, one_smul, ← add_sub_assoc]]
    by_cases z : s.χ x = 0
    · rw [z, zero_smul, sub_zero, one_smul, zero_add]
      exact ⟨.one, Matrix.isSymm_zero⟩
    have vx := hv.valid x (s.tsupp (subset_tsupport _ z))
    exact ⟨(vx.pos.smul ((s.range x).1.lt_of_ne (Ne.symm z))).add_posSemidef
      (Matrix.PosSemidef.one.smul (sub_nonneg.mpr (s.range x).2)),
      ((vx.symm.smul s.a).smul (s.χ x)).add (Matrix.isSymm_zero.smul _)⟩

lemma source_center {g} (hg : support g ⊆ D) {y} (hy : ‖y‖ ≤ 1/2) :
    s.source g y = s.a^2 • g (s.a • y) := by
  rw [source, s.center _ _ hy]
  by_cases z : g (s.a • y) = 0
  · rw [z, smul_zero, map_zero, smul_zero]
  · rw [s.one (hg z), one_smul]; rfl

lemma source_per (g) : IsPeriodic (s.source g) := s.per _ g

lemma source_smooth {g} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (s.source g) :=
  s.put_smooth _ hg.contDiffOn

lemma source_at {g y} (h : y ∈ support (s.source g)) :
    s.a • reduce y ∈ support g := by
  intro e
  apply h
  change s.a ^ 2 • (s.χ (s.a • reduce y) • g (s.a • reduce y)) = 0
  rw [e, smul_zero, smul_zero]

lemma source_supp {g} (hg : support g ⊆ D) : support (s.source g) ⊆ s.island := by
  intro y hy
  obtain ⟨n, hn⟩ := exists_reduce y
  exact ⟨n, by rw [← hn]; exact hg (s.source_at hy)⟩

lemma source_tsupp {g} (hg : tsupport g ⊆ interior D) :
    tsupport (s.source g) ⊆ interior s.island := by
  let e : X ≃ₜ X := .smulOfNeZero s.a s.pos.ne'
  have kc := s.region.compact.of_isClosed_subset (isClosed_tsupport g)
    (hg.trans interior_subset)
  have kc' := e.isCompact_preimage.mpr kc
  refine (closure_minimal ?_ (isClosed_copies kc')).trans ?_
  · intro y hy
    obtain ⟨n, hn⟩ := exists_reduce y
    exact ⟨n, by rw [← hn]; exact subset_tsupport _ (s.source_at hy)⟩
  rintro y ⟨n, hn⟩
  have h := hg hn
  exact ((isPeriodicSet_copies _).interior y n).mp
    ((s.interior_mem (s.tiny _ (interior_subset h))).mpr h)

/-! ## Column density -/

variable {w : Data} {S : Submodule ℝ Source} {Λ₀ : ℝ}

def columns (S : Submodule ℝ Source) := S.map s.source

lemma cols (h : Detects Λ₀ w D S) : Columns s.island (s.columns S) := by
  rintro g ⟨f, hf, rfl⟩
  exact ⟨s.source_per f, s.source_smooth (h.cols _ hf).1,
    s.source_tsupp (h.cols _ hf).2⟩

lemma integrate {f g : X → ℝ} (hf : IsPeriodic f)
    (he : ∀ y, ‖y‖ ≤ 1/2 → f y = g y)
    (hg : ∀ y, ¬ ‖y‖ ≤ 1/2 → g y = 0) :
    ∫ y, f y ∂vol = ∫ y, g y := by
  let v : X := fun _ => -(1/2)
  have h y : ‖y+v‖ ≤ 1/2 ↔ y ∈ cube := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_le, v, cube, mem_Icc, Pi.le_def,
      Pi.zero_apply, Pi.one_apply, ← forall_and]
    exact forall_congr' fun i => and_congr (by constructor <;> intro <;> linarith)
      (by constructor <;> intro <;> linarith)
  rw [← hf.integral_translate v, vol, ← integral_add_right_eq_self g v]
  exact (setIntegral_congr_fun isCompact_cube.measurableSet
    (show EqOn _ (fun y => g (y+v)) cube from fun y hy => he _ ((h y).mpr hy))).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => hg _ (mt (h y).mp hy)))

lemma orthogonal {z g : Source} (hz : IsPeriodic z) (hg : support g ⊆ D)
    (ho : ∫ y, Adj.pair z (s.source g) y ∂vol = 0) :
    ∫ x, Adj.pair (fun x => z (s.a⁻¹ • x)) g x = 0 := by
  let f := Adj.pair (fun x => z (s.a⁻¹ • x)) g
  suffices ∫ y, s.a^2 • f (s.a • y) = 0 by
    rw [integral_smul, Measure.integral_comp_smul] at this
    simpa [smul_eq_mul, s.pos.ne'] using this
  rw [← ho]
  symm
  refine integrate ?_ ?_ ?_
  · intro y n
    simp only [Adj.pair, Adj.sc, Adj.vec, hz y n, s.source_per g y n]
  · intro y hy
    simp only [f, Adj.pair, Adj.sc, Adj.vec, inv_smul_smul₀ s.pos.ne', s.source_center hg hy,
      Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, ← smul_add]
  · intro y hy
    have e : g (s.a • y) = 0 := by
      by_contra h
      exact hy (s.tiny _ (hg h)).le
    simp [f, Adj.pair, Adj.sc, Adj.vec, e]

lemma kernel {z}
    (hz : AdjKernel (s.a^2 * Λ₀) (s.raw w) z (interior s.island)) :
    AdjKernel Λ₀ w (fun x => z (s.a⁻¹ • x)) (interior D) := by
  have hz' : AdjKernel (s.a^2 * Λ₀) (dilatePair s.a w) z ((s.a • ·) ⁻¹' interior D) := by
    refine (hz.mono ?_).congr (isOpen_interior.preimage (continuous_const_smul _))
      (fun y hy => (s.raw_near _ (interior_subset hy)).self_of_nhds)
    exact fun y hy => (s.interior_mem (s.tiny _ (interior_subset hy))).mpr hy
  have h := hz'.dilate (inv_ne_zero s.pos.ne')
  rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ s.pos.ne'), ← dilate_mul,
      inv_mul_cancel₀ s.pos.ne', dilate_one] at h
  refine h.mono ?_
  intro x hx
  rwa [mem_preimage, mem_preimage, smul_inv_smul₀ s.pos.ne']

lemma density [Ell.API] [Change.API] (hw : Good U w) (h : Detects Λ₀ w D S) :
    ColumnDensity (DN (s.a^2 * Λ₀) (encode (s.raw w))) s.island (s.columns S) := by
  by_contra fail
  have p := s.raw_per w
  have sm := (s.datum hw).smooth.of_le (by decide : (48 : ℕ∞ω) ≤ ∞)
  have v := (s.datum hw).valid
  have per : IsPeriodicSet s.island := isPeriodicSet_copies _
  have per' : IsPeriodic (fun x => x ∈ s.island) := fun x n => propext (per x n)
  obtain ⟨z, zp, zc, ⟨y, hy, nz⟩, weak, orth⟩ :=
    Ell.column_failure p sm v per' (s.cols h) fail
  have vanish := h.detects _
    (s.kernel (Adj.of_weak' p sm v per' zp zc weak))
    (fun g hg => s.orthogonal zp
      ((subset_tsupport _).trans ((h.cols _ hg).2.trans interior_subset))
      (orth _ ⟨g, hg, rfl⟩))
  obtain ⟨n, hn⟩ := interior_subset hy
  have hxy := (s.interior_mem (s.tiny _ hn)).mp ((per.interior y n).mpr hy)
  have e := vanish hxy
  simp only [inv_smul_smul₀ s.pos.ne', zp.add_latt] at e
  exact nz e

/-! ## Symmetries of the lifted problem -/

variable (r : Flip)

lemma norm_x (x) : ‖r.x x‖ = ‖x‖ := by cases r <;> simp [Flip.x]

lemma lattice_x (x n) : ∃ m, r.x (x + latt n) = r.x x + latt m := by
  cases r
  · exact ⟨n, rfl⟩
  · exact ⟨-n, by rw [latt_neg]; exact neg_add _ _⟩

lemma island_flip (hd : MapsTo r.x D D) : MapsTo r.x s.island s.island := by
  rintro x ⟨n, hn⟩
  obtain ⟨m, e⟩ := lattice_x r x n
  exact ⟨m, by rw [← e, mem_preimage, r.smul_x]; exact hd hn⟩

lemma χ_flip (hu : MapsTo r.x U U) (x) : s.χ (r.x x) = s.χ x := by
  cases r
  · rfl
  · exact s.even hu x

lemma mark_pair (a) (z) : r.pairVal (mark a z) = mark a (r.pairVal z) := by
  cases r
  · exact Prod.ext rfl (smul_neg a z.2).symm
  · rfl

lemma pair_euc : r.pair Data.euclidean = Data.euclidean := by
  cases r
  · exact funext fun _ => Prod.ext rfl neg_zero
  · rfl

lemma put_flip (hu : MapsTo r.x U U) (e : E ≃L[ℝ] E)
    (comm : ∀ z, e (M z) = M (e z)) {f g : X → E}
    (h : EqOn (fun x => e (f (r.x x))) g U) (y) :
    e (s.put M f (r.x y)) = s.put M g y := by
  obtain ⟨n, hn⟩ := exists_reduce y
  obtain ⟨m, hm⟩ := lattice_x r y n
  have b := norm_reduce_le y
  have b' : ‖r.x (reduce y)‖ ≤ 1/2 := by rwa [norm_x]
  rw [← (s.per M f).add_latt (r.x y) m, ← hm, ← hn, ← (s.per M g).reduce y,
      s.center _ _ b', s.center _ _ b, r.smul_x, s.χ_flip r hu, comm, map_smul]
  by_cases z : s.χ (s.a • reduce y) = 0
  · rw [z, zero_smul, zero_smul]
  · rw [← h (s.tsupp (subset_tsupport _ z))]

lemma raw_flip (hu : MapsTo r.x U U) {v v'} (hv : EqOn (r.pair v) v' U) :
    r.pair (s.raw v) = s.raw v' := by
  rw [raw, raw, map_add, pair_euc]
  congr 1
  funext y
  refine s.put_flip _ r hu _ (mark_pair r s.a) ?_ y
  change EqOn (r.pair _) _ _
  rw [map_sub, pair_euc]
  exact fun _ hx => congrArg (· - _) (hv hx)

lemma source_flip (hu : MapsTo r.x U U) (g) :
    r.source (s.source g) = s.source (r.source g) :=
  funext (s.put_flip (f := g) (s.a^2 • ContinuousLinearMap.id ℝ (VS)) r hu Flip.sourceVal
    (fun z => map_smul Flip.sourceVal (s.a^2) z) (eqOn_refl ..))

/-! ## Extracting a torus response -/

def extract : Pair →ₗ[ℝ] Data where
  toFun v := s.χ • dilatePair s.a⁻¹ v
  map_add' v w := by funext; simp [dilatePair, smul_add]
  map_smul' b v := by
    funext x
    change s.χ x • mark s.a⁻¹ (b • _) = b • (s.χ x • mark s.a⁻¹ _)
    rw [map_smul, smul_comm]

lemma extract_est (m : ℕ) : ∃ C > 0, ∀ {z : Pair} {r}, HBall (m+2) z r →
    CBall m univ (s.extract z) (C*r) := by
  obtain ⟨A, ha, h⟩ := s.mask_est (E := MM) m
  obtain ⟨B, hb, d⟩ := dil_est (mark s.a⁻¹) s.a⁻¹ m
  have := embConst_pos
  refine ⟨A*(B*(3^m*embConst)), by positivity, fun hz => ?_⟩
  rw [mul_assoc, mul_assoc]
  exact h ((d (hz.cBall le_rfl)).restrict (subset_univ _))

lemma extract_flip (hu : MapsTo r.x U U) (z) :
    r.pair (s.extract z) = s.extract (r.pair z) := by
  funext x
  change r.pairVal (s.χ _ • mark _ (z (_ • r.x x))) = _
  rw [map_smul, mark_pair, r.smul_x, s.χ_flip r hu]; rfl

lemma dil_smooth {v} (hv : ContDiff ℝ ∞ v) (a : ℝ) :
    ContDiff ℝ ∞ (dilatePair a v) :=
  (mark a).contDiff.comp (hv.comp (contDiff_id.const_smul a))

lemma extract_smooth {v} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (s.extract v) :=
  s.smooth.smul (dil_smooth hv _)

lemma extract_supp {v} (hv : support v ⊆ s.island) : support (s.extract v) ⊆ D := by
  intro x hx
  change s.χ x • mark s.a⁻¹ (v (s.a⁻¹ • x)) ≠ 0 at hx
  have hn : s.χ x ≠ 0 := fun h => hx (by rw [h, zero_smul])
  have b : ‖s.a⁻¹ • x‖ < 1/2 := (s.fits _ (by
    rw [smul_inv_smul₀ s.pos.ne']
    exact subset_tsupport _ hn)).trans (by norm_num)
  have := (s.mem b).mp (hv fun h => hx (by rw [h, map_zero, smul_zero]))
  rwa [smul_inv_smul₀ s.pos.ne'] at this

lemma raw_pull {x} (hx : x ∈ D) (v) :
    v =ᶠ[𝓝 x] dilatePair s.a⁻¹ (s.raw v) := by
  have h := s.raw_near v (y := s.a⁻¹ • x) (by rwa [smul_inv_smul₀ s.pos.ne'])
  filter_upwards [((continuous_const_smul _).tendsto x).eventually h] with z hz
  have e : v = dilatePair s.a⁻¹ (dilatePair s.a v) := by
    rw [← dilate_mul, inv_mul_cancel₀ s.pos.ne', dilate_one]
  exact (congrFun e z).trans (congrArg (mark s.a⁻¹) hz.symm)

lemma extract_pull {x} (hx : x ∈ D) (v z) :
    v + s.extract z =ᶠ[𝓝 x] dilatePair s.a⁻¹ (s.raw v + z) := by
  filter_upwards [s.raw_pull hx v, s.plateau _ hx] with y ey hy
  rw [Pi.add_apply, ey]
  change _ + s.χ y • _ = mark s.a⁻¹ (_ + _)
  rw [hy, one_smul, map_add]
  rfl

lemma validAt_dil {v} (hv : Valid v) (a : ℝ) (x) : Data.ValidAt (dilatePair a v) x :=
  ⟨(hv.dilate a).2 x, ((hv.dilate a).1 x).2⟩

lemma residual_pull [Change.API] [SecondAPI] {x u v} (hu : Tor.Datum u)
    (h : v =ᶠ[𝓝 x] dilatePair s.a⁻¹ u) (Λ) :
    Res Λ v x = s.a⁻¹ ^ 2 • Res (s.a^2 * Λ) u (s.a⁻¹ • x) := by
  have vg : Good univ (dilatePair s.a⁻¹ u) :=
    ⟨(dil_smooth hu.smooth _).contDiffOn, fun x _ => validAt_dil hu.valid _ x⟩
  have e : Λ = s.a⁻¹^2 * (s.a^2 * Λ) := by
    rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 s.pos.ne')]
  rw [res_congr Λ h, vg.res_eq _ isOpen_univ (mem_univ x),
      Change.API.identity (s.a^2 * Λ) hu.valid (hu.pair 6).choose_spec,
      encode_dilate, L_dilate]
  nth_rw 1 [e]
  rw [N_dilate, Pi.add_apply, smul_add]

/-- The residual column relation descends. Outside D we do not need the torus
equation: use support of the correction and locality, with no regularity
assumption. -/
lemma extract_column [Change.API] [SecondAPI]
    (det : Detects Λ₀ w D S) {Λ v f z} (hv : Good U v) (hf : support f ⊆ D)
    (hz : support z ⊆ s.island) (hd : Tor.Datum (s.raw v + z))
    (col : Res (s.a^2 * Λ) (s.raw v + z) - Res (s.a^2 * Λ) (s.raw v) - s.source f ∈
      s.columns S) :
    Res Λ (v + s.extract z) - Res Λ v - f ∈ S := by
  obtain ⟨g, hg, e⟩ := col
  have gs := (subset_tsupport g).trans ((det.cols g hg).2.trans interior_subset)
  suffices Res Λ (v + s.extract z) - Res Λ v - f = g from this.symm ▸ hg
  funext x
  rw [Pi.sub_apply, Pi.sub_apply]
  by_cases hx : x ∈ D
  · have b := (s.tiny (s.a⁻¹ • x) (by rwa [smul_inv_smul₀ s.pos.ne'])).le
    have k := congrFun e (s.a⁻¹ • x)
    rw [s.source_center gs b, Pi.sub_apply, Pi.sub_apply, s.source_center hf b,
        smul_inv_smul₀ s.pos.ne'] at k
    rw [s.residual_pull hd (s.extract_pull hx _ _), s.residual_pull (s.datum hv)
      (s.raw_pull hx v), ← smul_sub, ← eq_sub_iff_add_eq.mp k, smul_add, inv_pow,
      inv_smul_smul₀ (pow_ne_zero _ s.pos.ne'), inv_smul_smul₀ (pow_ne_zero _ s.pos.ne'),
      add_sub_cancel_right]
  · have eq : v + s.extract z =ᶠ[𝓝 x] v := by
      filter_upwards [s.region.compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
      have : s.extract z y = 0 := not_not.mp (fun h => hy (s.extract_supp hz h))
      rw [Pi.add_apply, this, add_zero]
    have f0 : f x = 0 := not_not.mp (fun h => hx (hf h))
    have g0 : g x = 0 := not_not.mp (fun h => hx (gs h))
    rw [res_congr _ eq, sub_self, f0, sub_zero, g0]

/-! ## Assembly -/

abbrev Pack (Λ₀ : ℝ) (w : Data) (S : Submodule ℝ Source) :=
  Tor.Solver (s.a^2 * Λ₀) (s.raw w) s.island (s.columns S)

abbrev lift (Λ : ℝ) (v : Data) (f : Source) : Tor.Request :=
  ⟨s.a^2 * Λ, s.raw v, s.source f⟩

def reply (p : s.Pack Λ₀ w S) : Map :=
  fun Λ v f => s.extract (p.corr (s.lift Λ v f))

/-- Constants for lifting costs. -/
structure Costs (s : Stamp D U) (m : ℕ) (b : ℝ) : Prop where
  pos : 0 < b
  raw {v w : Data} {r : ℝ} (h : CBall m U (v-w) r) : HBall m (s.raw v - s.raw w) (b*r)
  src {f : Source} {r : ℝ} (h : CBall m univ f r) : HBall m (s.source f) (b*r)
  cosmo {Λ Λ' r : ℝ} (h : |Λ - Λ'| ≤ r) : |s.a^2*Λ - s.a^2*Λ'| ≤ b*r

lemma costs (m : ℕ) : ∃ b, Costs s m b := by
  obtain ⟨A, ha, hr⟩ := s.put_H (mark s.a) m
  obtain ⟨B, _, hf⟩ := s.put_H (s.a^2 • ContinuousLinearMap.id ℝ (VS)) m
  refine ⟨max A (max B (s.a^2)), by positivity, ?_, ?_, ?_⟩
  · intro v w r h
    rw [s.raw_sub]
    exact (hr h).mono (mul_le_mul_of_nonneg_right (le_max_left ..) h.nonneg)
  · intro f r h
    exact (hf (h.restrict (subset_univ _))).mono (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left ..) (le_max_right ..)) h.nonneg)
  · intro Λ Λ' r h
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg ((le_max_right ..).trans (le_max_right ..)) h
      (sq_nonneg _) ((abs_nonneg _).trans h)

variable {s}

lemma input (p : s.Pack Λ₀ w S) {b} (c : Costs s 10 b)
    {Λ v f} (h : Small Λ₀ w D U (p.δ/b) Λ v f) :
    Tor.Input (s.a^2 * Λ₀) (s.raw w) s.island p.δ (s.lift Λ v f) := by
  rw [← mul_div_cancel₀ p.δ c.pos.ne']
  refine ⟨c.cosmo h.cosmo, s.datum h.good, (c.raw h.near).lower (by decide),
    s.source_smooth h.smooth, (c.src h.low).lower (by decide), s.source_supp h.supp⟩

lemma equiv (p : s.Pack Λ₀ w S) {b} (c : Costs s 10 b)
    {Λ v v' f} (h : Small Λ₀ w D U (p.δ/b) Λ v f)
    (h' : Small Λ₀ w D U (p.δ/b) Λ v' (r.source f))
    (hd : MapsTo r.x D D) (hu : MapsTo r.x U U)
    (hw : EqOn (r.pair w) w U) (hs : ∀ g ∈ S, r.source g ∈ S)
    (hv : EqOn (r.pair v) v' U) :
    r.pair (s.reply p Λ v f) = s.reply p Λ v' (r.source f) := by
  have inv : Tor.Invariant r s.island (s.columns S) (s.raw w) := by
    refine ⟨s.island_flip r hd, ?_, s.raw_flip r hu hw⟩
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, hs g hg, (s.source_flip r hu g).symm⟩
  have eq : s.lift Λ v' (r.source f) = (s.lift Λ v f).flip r := by
    rw [lift, ← s.raw_flip r hu hv, ← s.source_flip r hu]; rfl
  have ih' := input p c h'
  rw [eq] at ih'
  rw [reply, reply, eq, s.extract_flip r hu, p.flip inv (input p c h) ih']

lemma price [Change.API] (p : s.Pack Λ₀ w S) {b} (c : Costs s 10 b) (m : ℕ) :
    ∃ C > 0, Lip Λ₀ w D U (p.δ/b) (s.reply p) m C := by
  obtain ⟨A, a⟩ := s.costs (m+10)
  obtain ⟨B, hb, est⟩ := p.estimate m a.pos c.pos
  obtain ⟨C, hc, bound⟩ := s.extract_est m
  refine ⟨C*B, mul_pos hc hb, ?_⟩
  intro Λ Λ' v v' f f' h h' Q hQ vQ fQ v'Q f'Q d dl dv df dv' df'
  let z : p.Test m A b := {
    x := s.lift Λ v f
    y := s.lift Λ' v' f'
    Q := Q
    d := d
    large := hQ
    nonneg := dv.nonneg
    left := input p c h
    right := input p c h'
    vx := a.raw vQ
    fx := a.src fQ
    vy := a.raw v'Q
    fy := a.src f'Q
    dl := c.cosmo dl
    dv := c.raw dv
    df := (map_sub s.source f f').symm ▸ c.src df
    dv' := a.raw dv'
    df' := (map_sub s.source f f').symm ▸ a.src df' }
  rw [reply, reply, ← map_sub, mul_assoc, mul_assoc]
  exact bound (est z)

-- Specialize `column` to constructed requests. Explicit cast to avoid
-- expensive definitional equality under `Res`.

lemma cast_output (i : Tor.Request) (z : Pair)
    (h₁ : Tor.Datum (i.v + z))
    (h₂ : Res i.Λ (i.v + z) - Res i.Λ i.v - i.f ∈ S)
    {Λ v g} (e₁ : i.Λ = Λ) (e₂ : i.v = v) (e₃ : i.f = g) :
    Tor.Datum (v+z) ∧ Res Λ (v+z) - Res Λ v - g ∈ S := by
  subst Λ v g
  exact ⟨h₁, h₂⟩

lemma output [Change.API] {D' : Set X} (p : Tor.Solver Λ₀ w D' S)
    {Λ v g} (h : Tor.Input Λ₀ w D' p.δ ⟨Λ,v,g⟩) :
    Tor.Datum (v + p.corr ⟨Λ,v,g⟩) ∧
      Res Λ (v + p.corr ⟨Λ,v,g⟩) - Res Λ v - g ∈ S :=
  cast_output ⟨Λ,v,g⟩ _ (p.corrected h) (p.column h) rfl rfl rfl

lemma solves [SecondAPI] [Change.API] (det : Detects Λ₀ w D S)
    (p : s.Pack Λ₀ w S) {b} (c : Costs s 10 b) :
    Solves Λ₀ w D U S (p.δ/b) (s.reply p) where
  zero h := by
    rw [reply, p.zero (input p c h) (map_zero s.source), map_zero]
  smooth h := s.extract_smooth (p.smooth (input p c h))
  good {Λ v f} h := by
    let z := p.corr (s.lift Λ v f)
    have hi := input p c h
    refine ⟨h.good.smooth.add (s.extract_smooth (p.smooth hi)).contDiffOn, fun x hx => ?_⟩
    by_cases hxd : x ∈ D
    · exact (validAt_dil (output p hi).1.valid s.a⁻¹ x).congr
        (s.extract_pull hxd v z).self_of_nhds
    · refine (h.good.valid x hx).congr ?_
      have e : s.extract z x = 0 := not_not.mp (fun h => hxd (s.extract_supp (p.supp hi) h))
      exact add_eq_left.mpr e
  supp h := s.extract_supp (p.supp (input p c h))
  col {Λ} _ _ h := by
    have hi := input p c h
    exact s.extract_column det (Λ := Λ) h.good h.supp (p.supp hi) (output p hi).1 (output p hi).2
  time h h' := equiv .time p c h h' (mapsTo_id _) (mapsTo_id _)
  parity h h' hd hu := equiv .parity p c h h' hd hu
  estimate := price p c

end Stamp

theorem patchAPI [SecondAPI] [Change.API] [Ell.API] : API where
  solve hd hu hs hw det := by
    obtain ⟨s⟩ := Stamp.get hd hu hs
    obtain ⟨p⟩ := Tor.solver (s.datum hw) s.cone (s.cols det) (s.density hw det)
    obtain ⟨b, c⟩ := s.costs 10
    exact ⟨_, div_pos p.pos c.pos, _, Stamp.solves det p c⟩
  none := detects_bot
  flat := exists_flat
  cancellation := moments_L
  flat_cancellation := moments_flatL
  flat_estimate := flat_estimate
  parity_cancellation := moments_even
  shell := region_shell
  excise := region_excise
  hollow := region_hollow
  res_turn Λ _ _ hu hv := Flip.time.Res_pair Λ hu hv
  res_mirror Λ _ _ hu hv := Flip.parity.Res_pair Λ hu hv

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Patch.patchAPI

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch
