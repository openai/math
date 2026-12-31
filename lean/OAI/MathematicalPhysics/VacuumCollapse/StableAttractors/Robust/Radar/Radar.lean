module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Mor.Morawetz
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.RobustSingular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCholesky
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Morawetz charts for robust propagation

[V] L2.1. Work on an infinitesimal time interval near `t₀`. For a fixed
spatial center `y₀` use moving coordinates `(σt, B(y-z(t)))`, where
`z` is its spine. `B` is fixed, normalizing the limiting principal part;
`σ` is either sign to allow forward-only energy arguments. We take a
spatial cutoff in these coordinates, so errors from localization
are bounded by the ordinary energy there.

This file constructs each chart and applies `Mor.estimateSlab`. See
`Radar.chart_estimate`. The change of coordinates is bounded through order
two; coefficient errors in normalized coordinates admit the Morawetz
weight `W`. This works over a small but fixed spatial patch, by overspill.

The chart moves with the spine, so its radar-like picture sees the
singularity at the origin. In the sequel we'll combine the estimates and
get the stability of the energy and its microlocal propagation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Radar

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate FastAdditive
open Set Filter Topology

open scoped Est PD Price
open Wave Mor

/-! ### Single chart -/

abbrev Frame := X 3 ≃L[ℝ] X 3

section
variable (B : Frame) (σ : ℝ) (z : ℝ → X 3)

def chart (x : X 4) : X 4 := X.cons (σ * x 0) (B (x.tail - z (x 0)))

def back (x : X 4) : X 4 := X.cons (σ * x 0) (B.symm x.tail + z (σ * x 0))

lemma two {σ : ℝ} (h : σ^2 = 1) (t : ℝ) : σ * (σ * t) = t := by rw [← mul_assoc, ← sq, h, one_mul]

lemma chart_back (h : σ^2 = 1) (x) : chart B σ z (back B σ z x) = x := by
  simp [chart, back, two h]

lemma back_chart (h : σ^2 = 1) (x) : back B σ z (chart B σ z x) = x := by
  simp [back, chart, two h]

lemma chart_reg {k x} (hz : CAt k z (x 0)) : CAt k (chart B σ z) x := by
  unfold chart
  est

lemma back_reg {k x} (hz : CAt k z (σ * x 0)) : CAt k (back B σ z) x := by
  unfold back
  est

def beta (v : X 3) : Mat 4 := fun i j =>
  X.cons (σ * (axis (X 4) j) 0) (B ((axis (X 4) j).tail - (axis (X 4) j 0) • v)) i

lemma jac_chart {x : X 4} (hz : CAt 1 z (x 0)) :
    jac (chart B σ z) x = beta B σ (deriv z (x 0)) := by
  funext i j
  change pd j (chart B σ z) x i = _
  unfold beta chart
  pdiff
  rw [Fintype.sum_unique]; rfl

lemma beta_c (v) : CAt ⊤ (beta B σ) v := by
  unfold beta
  est

private def dual (B : Frame) : Mat 3 := (Mat.ofCLM B.toContinuousLinearMap).tp

private lemma beta_tp (v) (s : ℝ) (w : X 3) :
    (beta B σ v).tp.mv (X.cons s w) =
      X.cons (σ*s - v ⬝ᵥ (dual B).mv w) ((dual B).mv w) := by
  have he (y) : B y ⬝ᵥ w = y ⬝ᵥ (dual B).mv w := by
    rw [dual, Mat.dot_tp_mv, Mat.mv_ofCLM, dotProduct_comm]; rfl
  funext j
  let z := axis (X 4) j
  calc
    _ = X.cons (σ*z 0) (B (z.tail - z 0 • v)) ⬝ᵥ X.cons s w := rfl
    _ = X.cons (z 0) z.tail ⬝ᵥ X.cons (σ*s - v ⬝ᵥ (dual B).mv w) ((dual B).mv w) := by
      rw [X.dot_cons, X.dot_cons, he, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    _ = _ := by rw [X.cons_tail, show z = Pi.single j 1 from rfl, single_dotProduct, one_mul]

/-- Effect on principal part. -/
def push (p : WP × Mat 4) : Mat 4 := p.1.ell.pull p.2.tp

private lemma flat_symm : Mat.Symm flat := by
  intro i j; by_cases h : i = j
  · subst j; rfl
  simp [flat, h, Ne.symm h]

private lemma flat_bil (s : ℝ) (w : X 3) :
    Mat.bil flat (X.cons s w) (X.cons s w) = s^2 - w ⬝ᵥ w := by
  rw [Mat.bil_eq_dot, show Mat.mv flat (X.cons s w) = X.cons s (-w) by
    funext i
    cases i using Fin.cases <;> simp [Mat.mv, flat]]
  simp [X.dot_cons, sq, sub_eq_add_neg]

lemma normalize (q : WP) (hq : q.Good) :
    ∃ B : Frame, ∀ σ : ℝ, σ^2 = 1 → push (q, beta B σ (-q.d)) = flat := by
  have hp := WP.good_iff.mp hq
  let A := (Mat.chol q.a).inv
  let B := A.tp.equiv (by simp [A, hp.det_chol_pos.ne'])
  have hB : dual B = A := by
    unfold dual
    rw [show B.toContinuousLinearMap = A.tp.clm from rfl, Mat.ofCLM_clm, Mat.tp_tp]
  refine ⟨B, fun σ hs => Mat.ext_bil ?_⟩
  have e (s : ℝ) (w : X 3) :
      (push (q, beta B σ (-q.d))).bil (X.cons s w) (X.cons s w) =
        Mat.bil flat (X.cons s w) (X.cons s w) := by
    rw [push, Mat.pull_bil, beta_tp, hB, WP.bil_ell, WP.quad_bil,
      X.cons_zero, X.tail_cons, ← Mat.pull_bil, flat_bil, neg_dotProduct,
      sub_neg_eq_add, add_sub_cancel_right, mul_pow, hs, one_mul]
    rw [show Mat.pull q.a A = _ from hp.pull_chol_inv, Mat.one_bil]

  have e' (x : X 4) := e (x 0) x.tail
  simp only [X.cons_tail] at e'
  intro x y
  have hp' : (push (q, beta B σ (-q.d))).Symm := hq.ell_symm.pull _
  have h := e' (x+y)
  simp only [Mat.bil_add_left, Mat.bil_add_right] at h
  linarith only [h, e' x, e' y, hp'.bil y x, flat_symm.bil y x]

lemma push_c (p) : CAt ⊤ push p := by
  have := p.1.cAt_ell
  unfold push Mat.pull Mat.mm Mat.tp
  est

end

/-! ### Building the patches -/

variable {ι : Type} [Fintype ι] {K : Scale} {I : ℋ (Set ℝ)}
variable {a : ℋ (LinearEq ι)} {L : LinearEq ι}

lemma cv_wp (h : Singular K I a L) {p} {x : ℋ (X 4)} (hx : Cv x p) (ht : Ev (x 0 ∈ I)) :
    Cv (a.wp x) (L.wp p) := by
  have hz : Cv ((a x).p - (L x).p) 0 := by
    rw [cv_zero_iff]
    intro hn
    apply h.contrast.wp p x ht hx
    apply Scale.Lo.of_dom
    simp only [Real.rpow_zero]
    exact hn.of_ordinary
  have he : Cv ((L x).p) ((L p).p) := hx.post (h.ref.smooth _ trivial).continuousAt.fst
  simpa [LinearEq.wp] using hz.add he

/-- Chart data: standard center and frame; moving spine. -/
structure Patch where
  y : X 3
  B : Frame
  r : ℝ
  z : ℋ (ℝ → X 3)

def rel (B : Frame) (z : ℝ → X 3) (x : X 4) := B (x.tail - z (x 0))

def coeff (a : LinearEq ι) (x) := (fderiv ℝ a.wp x, (a x).low)

structure Box (k : ℝ) (a L : LinearEq ι) (B : Frame) (z : ℝ → X 3) (r : ℝ) (x : X 4) : Prop where
  wp : ‖(a x).p - (L x).p‖ ≤ k^(-r)
  node : ‖wrad k z x • (coeff a x - coeff L x)‖ ≤ k^(-r)
  gap (σ : ℝ) (hs : σ^2 = 1) : ‖push (a.wp x, jac (chart B σ z) x) - flat‖ ≤ 1/100

variable {t₀ : ℝ} {P : Patch}

/-- The fixed patch containing the cutoff has the stated contrast bound. -/
structure Valid (K : Scale) (I : ℋ (Set ℝ)) (a : ℋ (LinearEq ι))
    (L : LinearEq ι) (t₀ : ℝ) (P : Patch) : Prop where
  base : Singular K I a L
  spine : Spine (X.cons t₀ P.y) (-(L.wp (X.cons t₀ P.y)).d) P.z
  frame (σ : ℝ) (hs : σ^2 = 1) :
    push (L.wp (X.cons t₀ P.y), beta P.B σ (-(L.wp (X.cons t₀ P.y)).d)) = flat
  radius : 0 < P.r
  small {y} : ‖y‖ ≤ P.r → ‖P.B.symm y‖ ≤ 1
  region (x : ℋ (X 4)) : Cv (x 0) t₀ → Ev (x 0 ∈ I) → Ev (‖rel P.B P.z x‖ ≤ P.r) →
    Ev (Box K.val a L P.B P.z P.r x)

lemma cv_rel {x : ℋ (X 4)} {z : ℋ (ℝ → X 3)} {B : Frame} {y d : X 3}
    (ht : Cv (x 0) t₀) (hz : Cv (z (x 0)) y) (hr : Cv (rel B z x) d) :
    Cv x (X.cons t₀ (B.symm d + y)) := by
  have hs := (hr.post B.symm.continuous.continuousAt).add hz
  have hp : Cv (x 0, B.symm (rel B z x) + z (x 0)) (t₀, B.symm d + y) := ht.prodMk_nhds hs
  simpa [rel] using hp.post X.continuous_cons.continuousAt

lemma infinitesimal_pow {E : Type} [Norm E] {x : ℋ E} {r : ℋ ℝ} (hx : ¬ K.Lo 0 x) (hr : Cv r 0) :
    Ev (‖x‖ ≤ K.val ^ (-r)) := by
  unfold Scale.Lo at hx
  push Not at hx
  obtain ⟨d, hd, e⟩ := hx
  evt [Ev.not_iff.mpr e, hr.ev (eventually_le_nhds (neg_pos.mpr hd))] with he hre
  exact (not_le.mp he).le.trans (Real.rpow_le_rpow_of_exponent_le K.one_lt.le (le_neg.mp hre))

lemma cv_push (h : Singular K I a L) {p v} {z : ℋ (ℝ → X 3)} (hz : Spine p v z)
    {B : Frame} {σ} (hb : push (L.wp p, beta B σ v) = flat)
    {x : ℋ (X 4)} (hx : Cv x p) (hi : Ev (x 0 ∈ I)) :
    Cv (push (a.wp x, jac (chart B σ z) x)) flat := by
  have ht : Cv (x 0) (p 0) := hx.post (continuous_apply _).continuousAt
  have hj : Cv (jac (chart B σ z) x) (beta B σ v) := by
    refine ((hz.vel _ ht).post (beta_c B σ _).continuousAt).congr_ev ?_
    evt [hz.reg _ ht] with e
    exact (jac_chart _ _ _ (x := x) (e.lower (by decide))).symm
  rw [← hb]
  exact Cv.post ((cv_wp h hx hi).prodMk_nhds hj) (push_c _).continuousAt

/-- Patch existence. Uniformize all conditions by overspill from infinitesimal radius
(the radius also plays the role of the contrast power). -/
lemma build (h : Singular K I a L) (t₀ : ℝ) (y : X 3) :
    ∃ P, Valid K I a L t₀ P ∧ P.y = y := by
  let p := X.cons t₀ y
  obtain ⟨B, hB⟩ := normalize (L.wp p) (h.ref.good p)
  obtain ⟨z, hz, hn⟩ := h.contrast.node p
  let F : ℋ (ℝ → Prop) := fun r => (∀ y, ‖y‖ ≤ r → ‖B.symm y‖ ≤ 1) ∧
    ∀ x : X 4, x 0 ∈ I → dist (x 0) t₀ ≤ r → ‖rel B z x‖ ≤ r → Box K.val a L B z r x
  have hf (r : ℋ ℝ) (hr : Cv r 0) : Ev (F r) := by
    apply Ev.and_iff.mpr
    constructor
    · refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
      have hy' : Cv y 0 := squeeze_zero_norm' hy hr
      exact (hy'.post B.symm.continuous.norm.continuousAt).ev (eventually_le_nhds (by simp))
    · simp only [Ev.forall_iff, Ev.imp_iff]
      intro x hx hd hb
      have ht : Cv (x 0) t₀ := tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hd hr)
      have hp : Cv x p := by
        simpa [p] using cv_rel ht (hz.has _ ht) (squeeze_zero_norm' hb hr)
      have close (σ) (hs : σ^2 = 1) :
          Ev (‖push (a.wp x, jac (chart B σ z) x) - flat‖ ≤ 1/100) := by
        have hm := cv_push h hz (hB σ hs) hp hx
        exact hm.ev (Metric.closedBall_mem_nhds _ (by norm_num))
      evt [infinitesimal_pow (h.contrast.wp p x hx hp) hr, infinitesimal_pow (hn x hx hp) hr,
        close 1 (by norm_num), close (-1) (by norm_num)] with hw hn h1 h2
      refine ⟨hw, hn, ?_⟩
      intro σ hs
      rcases sq_eq_one_iff.mp hs with rfl|rfl
      · exact h1
      · exact h2

  obtain ⟨r, hr, e⟩ := Spillover.right (p := F) (fun r hr _ => hf r hr)
  refine ⟨⟨y, B, r, z⟩, ⟨h, hz, hB, hr, ?_, ?_⟩, rfl⟩
  · exact fun hx => Ev.const_iff.mp (e.mono fun he => he.1 _ hx)
  · intro x ht hx hy
    evt [e, hx, hy, ht.ev (Metric.closedBall_mem_nhds t₀ hr)] with he hx hy ht
    exact he.2 _ hx ht hy

def bump (r : ℝ) (x : X 4) := Real.smoothTransition (2 - 2 * len x.tail ^ 2 / r^2)

lemma bump_reg (r : ℝ) (x : X 4) : CAt 2 (bump r) x := by
  refine Real.smoothTransition.contDiff.contDiffAt.comp x ?_
  simp only [len_sq, div_eq_mul_inv]
  exact show CAt 2 _ _ by est

lemma bump_zero {r : ℝ} (hr : 0 < r) {x} (hx : r ≤ ‖x.tail‖) : bump r x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  field_simp
  price [norm_le_len x.tail]

lemma bump_one {r : ℝ} (hr : 0 < r) {x} (hx : ‖x.tail‖ ≤ r/4) : bump r x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  field_simp
  price [len_le_double x.tail, norm_le_len x.tail]

lemma bump_support {r : ℝ} (hr : 0 < r) {x} (hx : r < ‖x.tail‖) :
    bump r =ᶠ[𝓝 x] 0 :=
  (X.continuous_tail.norm.continuousAt.eventually (eventually_ge_nhds hx)).mono
    fun _ hy => bump_zero hr hy

lemma bump_germ {r : ℝ} (hr : 0 < r) {x} (hx : ‖x.tail‖ < r/4) :
    bump r =ᶠ[𝓝 x] 1 :=
  (X.continuous_tail.norm.continuousAt.eventually (eventually_le_nhds hx)).mono
    fun _ hy => bump_one hr hy

/-! ### The localized equation -/

abbrev WaveField (ι : Type) := X 4 → ι → ℂ

/-- Classical wave field assumptions at time `t`. -/
structure AtTime (a : LinearEq ι) (u : WaveField ι) (t : ℝ) : Prop where
  reg (x : X 4) (hx : x 0 = t) : CAt 2 u x
  eqn (x : X 4) (hx : x 0 = t) : pd 0 (pd 0 u) x = (a x).acc u x
  per : Torus.Per (slice u t)
  per_d (i : Fin 4) : Torus.Per (slice (pd i u) t)

namespace Patch
variable [Cur]

abbrev inMap (P : Patch) (σ : ℝ) := chart P.B σ P.z
abbrev out (P : Patch) (σ : ℝ) := back P.B σ P.z

variable (P : Patch) (σ : ℝ)

def g (a : LinearEq ι) : Princip :=
  (fun x => push (a.wp x, jac (P.inMap σ) x)) ∘ P.out σ

def raw (u : WaveField ι) := u ∘ P.out σ

def cut (u : WaveField ι) (y) := bump (P.r/4) y • P.raw σ u y

/-- Budget for localization errors, based on a wider cutoff. -/
def force (u : WaveField ι) (y) := bump P.r y * plain u (P.out σ y)

lemma force_nn (u : WaveField ι) (y) : 0 ≤ P.force σ u y :=
  mul_nonneg (Real.smoothTransition.nonneg _) plain_nonneg

omit [Fintype ι] in
lemma cut_zero {u : WaveField ι} (hr : 0 < P.r)
    {y} (hy : P.r/4 < ‖y.tail‖) : P.cut σ u =ᶠ[𝓝 y] 0 :=
  (bump_support (by positivity) hy).mono fun y h => by
    change bump _ y = 0 at h
    rw [cut, h, zero_smul]; rfl

omit [Fintype ι] in
lemma cut_germ {u : WaveField ι} (hr : 0 < P.r)
    {y} (hy : ‖y.tail‖ < P.r/16) : P.cut σ u =ᶠ[𝓝 y] P.raw σ u := by
  filter_upwards [bump_germ (r := P.r/4) (by positivity) (x := y) (by price)] with y h
  change bump _ y = 1 at h
  rw [cut, h, one_smul]

end Patch

variable {u : ℋ (WaveField ι)} {σ ε : ℝ}

namespace Valid

lemma row (hp : Valid K I a L t₀ P)
    (τ : ℋ ℝ) (ht : Cv (σ*τ) t₀) (hi : Ev (σ*τ ∈ I))
    (hu : Ev (AtTime a u (σ*τ))) :
    Ev (Row τ (P.g σ a) (P.cut σ u) (P.force σ u)) := by
  have hr := hp.radius
  evt [hi, hu, hp.spine.reg (σ*τ) ht, hp.base.cost.smooth] with hi hu hz ha
  have e (y) : (P.out σ (X.cons τ y)) 0 = σ*τ := rfl
  have hb (y) : CAt 2 (P.out σ) (X.cons τ y) := back_reg _ _ _ hz
  refine ⟨fun y => ?_, fun y => ?_, ?_, ⟨?_, fun y => ?_⟩, P.force_nn σ u⟩
  · let x := P.out σ (X.cons τ y)
    have hw : CAt 1 a.wp x := ((ha x hi).lower (by decide : (1 : ℕ∞) ≤ 5)).fst
    have hr : CAt 2 (P.inMap σ) x := chart_reg _ _ _ hz
    have hj : CAt 1 (jac (P.inMap σ)) x := by unfold jac; est
    have hp := ((push_c _).lower (le_top : (1 : ℕ∞) ≤ _)).chain (hw.prodMk hj)
    exact (hp.chain ((hb y).lower (by decide : (1 : ℕ∞) ≤ 2)) :)
  · exact (bump_reg _ _).smul ((hu.reg _ (e y)).chain (hb y))
  · refine ⟨_, isCompact_closedBall 0 (P.r/4), fun y hy => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    exact (P.cut_zero σ hr hy).self_of_nhds
  · refine ⟨_, isCompact_closedBall 0 P.r, fun y hy => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    rw [Patch.force, bump_zero hr hy.le, zero_mul]
  · exact ((bump_reg _ _).lower (by decide : 0 ≤ (2 : ℕ∞))).mul
      ((plain_reg (hu.reg _ (e y))).chain ((hb y).lower (by decide)))

end Valid

lemma rel_out [Cur] (P : Patch) (σ) (y) : rel P.B P.z (P.out σ y) = y.tail := by
  simp [Patch.out, rel, back]

lemma R_rel (K : Scale) (B : Frame) (y : ℋ (X 4)) (d : ℋ (X 3))
    (he : Ev (B d = y.tail)) :
    ordinary.Dom (R K.val y) (K.val⁻¹ + ‖d‖) := by
  have hr : ordinary.Dom (R K.val y) (K.val⁻¹ + ‖y.tail‖) := by
    refine ⟨2, Ev.all ?_⟩
    intro
    rw [Real.norm_of_nonneg (R_pos K.one_lt.le y).le]
    linarith only [(radii K.one_lt.le y).2.2.2.1, (rad_bound K.one_lt.le y).2, len_le_double y.tail,
      inv_pos.mpr K.pos, le_abs_self (K.val⁻¹ + ‖y.tail‖)]
  refine hr.trans (.add (.of_le (Ev.all (by intro; price [inv_pos.mpr K.pos]))) ?_)
  have hd : ordinary.Dom d (K.val⁻¹ + ‖d‖) :=
    .of_le (Ev.all (by intro; price [inv_pos.mpr K.pos]))
  exact ((hd.clm B.toContinuousLinearMap).congr he).norm

lemma tail_R (K : Scale) (M : ℝ) (y : ℋ (X 4)) (hy : Ev (‖y.tail‖ ≤ M)) :
    ordinary.Dom y.tail (R K.val y) := by
  refine ⟨2 + 2*M, ?_⟩
  evt [hy]
  price [radii K.one_lt.le y, rad_bound K.one_lt.le y, norm_le_len y.tail, len_le_double y.tail,
    inv_le_one_of_one_le₀ K.one_lt.le]

/-! ### Pointwise comparison -/

lemma post_sym {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 4 → E)} {x : ℋ (X 4)} {c : ℋ (Fin 4 → ℝ)} {k}
    (hf : ordinary.Sym k f x c 1) (g : E → F) (hg : ∀ y, CAt k g y) :
    ordinary.Sym k (g ∘ f) x c 1 := by
  refine hf.smooth (S := univ) (fun y _ => hg y) ?_
  obtain ⟨c, hc⟩ := hf.val
  simp only [abs_one, mul_one] at hc
  exact .of_norm_le (.const (mem_univ c)) hc

variable {y : ℋ (X 4)} {b : X 3}

/-- Arbitrary point in the chart region, carrying its standard part.
Throughout, `y` denotes a point in chart coordinates; `P.out σ y` is physical. -/
structure Here (K : Scale) (I : ℋ (Set ℝ)) (a : ℋ (LinearEq ι)) (L : LinearEq ι)
    (t₀ : ℝ) (P : Patch) (σ : ℝ) (u : ℋ (WaveField ι)) (y : ℋ (X 4)) (b : X 3) : Prop where
  v : Valid K I a L t₀ P
  sign : σ^2 = 1
  time : Cv (σ*y 0) t₀
  mem : Ev (σ*y 0 ∈ I)
  near : Ev (‖y.tail‖ ≤ P.r)
  tail : Cv y.tail b
  wave : Ev (AtTime a u (σ*y 0))

namespace Here
open scoped Dominance

lemma p1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} {r : ℋ ℝ}
    (hf : ordinary.Sym 1 f y (fun _ => 1) r) (i) :
    ordinary.Dom (pd i f y) r := by simpa only [mul_one] using hf.drift.p1 le_rfl i

lemma scalar {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℋ E} {w r : ℋ ℝ} (hw : ordinary.Dom w 1) (hx : ordinary.Dom x r) :
    ordinary.Dom (w • x) r :=
  (hw.smul hx).congr_right (Ev.all (one_mul _))

variable (h : Here K I a L t₀ P σ u y b)
include h

lemma lim : Cv y (X.cons (σ*t₀) b) := by
  have ht : Cv (y 0) (σ*t₀) := by
    simpa [two h.sign] using h.time.const_mul σ
  have hp : Cv (y 0, y.tail) (σ*t₀, b) := ht.prodMk_nhds h.tail
  simpa using hp.post X.continuous_cons.continuousAt

lemma lim_out : Cv (P.out σ y) (X.cons t₀ (P.B.symm b + P.y)) := by
  refine cv_rel (z := P.z) (B := P.B) h.time (h.v.spine.has _ h.time) ?_
  simpa only [rel_out] using h.tail

/-! #### The change of coordinates is bounded through two derivatives. -/

lemma z_sym : ordinary.Sym 2 P.z (σ*y 0) (fun _ => 1) 1 := by
  refine Gauge.Drift.sym (.build2 (.of_ev (h.v.spine.reg _ h.time)) ?_ ?_)
    (h.v.spine.has _ h.time).dom
  · intro _
    simp only [one_mul]
    exact (h.v.spine.vel _ h.time).dom
  · intro _ _
    simp only [one_mul]
    exact h.v.spine.acc _ h.time

lemma in_sym : ordinary.Sym 2 (P.inMap σ) (P.out σ y) (fun _ => 1) 1 := by
  have hi := (CvJet.id (k := 2) h.lim_out).sym
  have hz := h.z_sym.comp (x := P.out σ y) (f := fun x => x 0) (hi.apply 0).drift.fits_one
  exact post_sym (hi.prodMk hz)
    (fun p => X.cons (σ*p.1 0) (P.B (p.1.tail - p.2))) (by intro; est)

lemma out_sym : ordinary.Sym 2 (P.out σ) y (fun _ => 1) 1 := by
  have hi := (CvJet.id (k := 2) h.lim).sym
  have ht := post_sym hi (fun y => σ*y 0) (by intro; est)
  have hz := h.z_sym.comp (x := y) (f := fun y => σ*y 0) ht.drift.fits_one
  exact post_sym (hi.prodMk hz)
    (fun p => X.cons (σ*p.1 0) (P.B.symm p.1.tail + p.2)) (by intro; est)

lemma jac_sym : ordinary.Sym 1 (jac (P.inMap σ)) (P.out σ y) (fun _ => 1) 1 := by
  refine .pi fun i => .pi fun j => ?_
  simpa only [one_mul] using! (h.in_sym.pd j (l := 1) le_rfl).apply i

/-! #### Principal coefficient and lower-term estimates -/

lemma region : Ev (Box K.val a L P.B P.z P.r (P.out σ y)) :=
  h.v.region _ h.time h.mem (by simpa only [rel_out] using h.near)

lemma wp_lim : Cv (a.wp (P.out σ y)) (L.wp (X.cons t₀ (P.B.symm b + P.y))) :=
  cv_wp h.v.base h.lim_out h.mem

lemma center (hr : Cv (R K.val y) 0) : Cv (P.g σ a y) flat := by
  have hb := tendsto_nhds_unique h.tail ((tail_R K _ y h.near).cv_zero hr)
  subst b
  exact cv_push h.v.base h.v.spine (h.v.frame σ h.sign) (by simpa using h.lim_out) h.mem

lemma symm : Ev (Mat.Symm (P.g σ a y)) := by
  evt [h.mem, h.v.base.cost.symm] with hm hs
  have he : (a.wp (P.out σ y)).ell.Symm := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [WP.ell, Fin.isValue, Fin.cons_zero, Fin.cons_succ, X.cons_zero, X.cons_succ,
        Pi.neg_apply, neg_inj]
    exact hs _ hm _ _
  exact he.pull _

omit h in
lemma oneW (K : Scale) (y : ℋ (X 4)) (ε) : ordinary.Dom (1 : ℋ ℝ) (W K.val ε y) := by
  exact .of_le (Ev.all (by intro; price [W_one K.one_lt.le ε y]))

omit h in
lemma coeff_size {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℋ E} {w : ℋ ℝ} {δ} (he : ε ≤ δ)
    (hg : ordinary.Dom g 1)
    (hr : ordinary.Dom (R K.val y) w) (hw : Ev (0 < w))
    (hd : Ev (‖w • (f - g)‖ ≤ K.val ^ (-δ))) :
    ordinary.Dom f (W K.val ε y) := by
  have hp : ordinary.Dom (f - g) (W K.val ε y) := by
    unfold W
    dominance only [hr, hd, hw, he, (Mor.radius K y).mono fun h => h.1]
  exact (hp.add (hg.trans (oneW K y ε))).congr (Ev.all (sub_add_cancel ..))

lemma coeff_est (he : ε ≤ P.r) :
    ordinary.Dom (coeff a (P.out σ y)) (W K.val ε y) := by
  let x : ℋ (X 4) := P.out σ y
  let w : ℋ ℝ := wrad K.val P.z x
  have hL (x) : ContinuousAt (coeff L) x := by
    have hL := h.v.base.ref.smooth x trivial
    have hw : CAt 1 L.wp x := (hL.lower (by decide : (1 : ℕ∞) ≤ 101)).fst
    exact (hw.fderiv_c (l := 0) le_rfl).continuousAt.prodMk hL.continuousAt.snd
  have hr : ordinary.Dom (R K.val y) w := R_rel K P.B y _ (Ev.all (rel_out ..))
  refine coeff_size he (h.lim_out.post (hL _)).dom hr (Ev.all ?_) (h.region.mono Box.node)
  intro
  unfold w wrad
  have := K.pos
  positivity

lemma g_sym (he : ε ≤ P.r) : ordinary.Sym 1 (P.g σ a) y (fun _ => W K.val ε y) 1 := by
  have hw : ordinary.Drift 1 a.wp (P.out σ y) (fun _ => 1) (W K.val ε y) := by
    refine .build1 (.of_ev ?_) fun i => ?_
    · evt [h.v.base.cost.smooth, h.mem] with ha hm
      exact ((ha (P.out σ y) hm).lower (by decide : (1 : ℕ∞) ≤ 5)).fst
    · exact (h.coeff_est he).fst.clm_apply (.const (axis _ i))
  have ho := (h.out_sym.drift.lower (by decide : (1 : ℕ∞) ≤ 2)).fits_one
  have hw' : ordinary.Sym 1 (a.wp ∘ P.out σ) y (fun _ => W K.val ε y) 1 :=
    Gauge.Drift.sym (.build1 (hw.comp ho).uc (fun i => by
      simpa only [one_mul, mul_one] using (hw.comp ho).p1 le_rfl i)) h.wp_lim.dom
  have hj := (h.jac_sym.comp ho).cost (fun _ => oneW K y ε)
  exact post_sym (hw'.prodMk hj) push fun _ => (push_c _).lower le_top

/-! #### Changing coordinates and cutting
The plain energy densities compare both ways for raw vs. physical, also
for cut vs. physical in the inner core. -/

lemma uReg : Ev (CAt 2 u (P.out σ y)) := h.wave.mono fun hu => hu.reg _ rfl

lemma rawReg : Ev (CAt 2 (P.raw σ u) y) := by
  evt [h.uReg, h.out_sym.uc.ev_nat] with hu hb
  exact hu.chain hb

lemma u_sym : ordinary.Sym 1 u (P.out σ y) (fun _ => 1) (√(plain u (P.out σ y))) :=
  jet_sym (Ev.all ⟨zero_lt_one, le_rfl⟩) (h.uReg.mono fun hu => hu.lower (by decide))

lemma raw_sym : ordinary.Sym 1 (P.raw σ u) y (fun _ => 1) (√(plain u (P.out σ y))) :=
  h.u_sym.comp ((h.out_sym.lower (by decide)).drift.fits_one)

lemma bump_sym (r : ℝ) : ordinary.Sym 2 (bump r) y (fun _ => 1) 1 :=
  (CvJet.fixed (bump_reg _ _) h.lim).sym

lemma cut_sym : ordinary.Sym 1 (P.cut σ u) y (fun _ => 1) (√(plain u (P.out σ y))) := by
  simpa only [one_mul] using! ((h.bump_sym (P.r/4)).lower (by decide)).smul h.raw_sym

lemma plain_cut : ordinary.Dom (plain (P.cut σ u) y) (plain u (P.out σ y)) := by
  refine (jet_dom h.cut_sym ?_).congr_right (Ev.all (Real.sq_sqrt plain_nonneg))
  simpa only [div_one] using h.cut_sym.val.norm

lemma source : ordinary.Dom (P.force σ u y)
    (plain u (P.out σ y)) :=
  ((h.bump_sym P.r).val.mul_right _).congr_right (Ev.all (one_mul _))

omit h [Fintype ι] in
lemma recompose [Cur] (P : Patch) (σ : ℝ) (hs : σ^2 = 1) (u : WaveField ι) :
    P.raw σ u ∘ P.inMap σ = u := by
  ext
  simp [Patch.raw, Patch.inMap, Patch.out, back_chart _ _ _ hs]

lemma reverse (hin : Ev (‖y.tail‖ < P.r/16)) {r : ℋ ℝ} (hr : ordinary.Dom (R K.val y) r) :
    ordinary.Dom (jetSq r u (P.out σ y)) (strong K.val (P.cut σ u) y) := by
  have he : Ev (P.raw σ u =ᶠ[𝓝 y] P.cut σ u) :=
    hin.mono fun hi => (P.cut_germ σ h.v.radius hi).symm
  have hj := (jet_sym (Mor.radius K y) h.cut_sym.uc.ev_nat).congr he
  have hc : ordinary.Sym 1 (P.raw σ u ∘ P.inMap σ) (P.out σ y)
      (fun _ => 1) (√(strong K.val (P.cut σ u) y)) :=
    .comp (by simpa [Patch.inMap, Patch.out, chart_back _ _ _ h.sign] using! hj)
      ((h.in_sym.lower (by decide)).drift.fits_one)
  simp only [recompose, h.sign] at hc
  refine (jet_dom hc ?_).congr_right (Ev.all (Real.sq_sqrt strong_nonneg))
  refine Gauge.Dom.trans ?_ jet_val
  simp only [div_eq_mul_inv]
  exact ((hr.inv_real (Ev.all (R_pos K.one_lt.le y).ne')).mul_left _).congr
    (he.mono fun e => congrArg (fun v => ‖v‖ * r⁻¹) e.eq_of_nhds.symm)

/-! #### Equation in the chart -/

def extra [Cur] (P : Patch) (σ : ℝ) (a : LinearEq ι) (x : X 4) (k) :=
  ∑ i, ∑ j, (a.wp x).ell i j * pd i (jac (P.inMap σ)) x k j

lemma trace :
    Ev (principal (P.g σ a) (P.raw σ u) y =
      (a (P.out σ y)).lower (jet u (pd 0 u) (P.out σ y)) -
        ∑ k, extra P σ a (P.out σ y) k • pd k (P.raw σ u) y) := by
  evt [h.in_sym.uc.ev_nat, h.uReg, h.rawReg, h.wave] with hi hu hr hw
  let x := P.out σ y
  have e : P.inMap σ x = y := chart_back _ _ _ h.sign y
  have hc := trace_comp (a.wp x).ell (by rw [e]; exact hr) hi
  rw [e, recompose _ _ h.sign] at hc
  apply eq_sub_of_add_eq
  refine hc.symm.trans ?_
  refine ((a.wp x).acc_eq_trace hu).symm.trans ?_
  rw [hw.eqn _ rfl, Coeff.acc, Coeff.vel]
  exact add_sub_cancel_left _ _

lemma extra_dom (k) : ordinary.Dom (extra P σ a (P.out σ y) k) 1 := by
  have hg := (h.wp_lim.post (WP.cAt_ell _).continuousAt).dom
  exact .sum Finset.univ fun i _ => .sum Finset.univ fun j _ =>
    (scalar ((hg.coord i).coord j) (((p1 h.jac_sym i).coord k).coord j) :)

lemma leg_dom (k) :
    ordinary.Dom (jet u (pd 0 u) (P.out σ y) k) (√(plain u (P.out σ y))) := by
  cases k with
  | none => exact h.u_sym.val
  | some i => simpa only [jet_pd] using p1 h.u_sym i

lemma wave_raw (he : ε ≤ P.r) :
    ordinary.Dom (principal (P.g σ a) (P.raw σ u) y)
      (W K.val ε y * √(plain u (P.out σ y))) := by
  refine Gauge.Dom.congr (Gauge.Dom.sub ?_ ?_) (h.trace.mono Eq.symm)
  · have hl := (h.coeff_est he).snd
    exact .tuple fun i => .sum Finset.univ fun k _ => .sum Finset.univ fun j _ =>
      (((hl.coord k).coord i).coord j).smul ((h.leg_dom k).coord j)
  · exact .sum _ fun k _ => ((h.extra_dom k).trans (oneW K y ε)).smul (p1 h.raw_sym k)

def comm (b : X 4 → ℝ) (u : WaveField ι) (y : X 4) (i j) :=
  pd i (pd j b) y • u y + pd i b y • pd j u y + pd j b y • pd i u y

omit h in
lemma comm_eq (G : Princip) (b : X 4 → ℝ) (u : WaveField ι) (y)
    (hb : CAt 2 b y) (hu : CAt 2 u y) :
    principal G (fun y => b y • u y) y =
      b y • principal G u y + ∑ i, ∑ j, G y i j • comm b u y i j := by
  unfold principal comm
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm (b y), ← smul_add]
  congr 1
  simp only [pds_cons, pds_nil]
  pdiff
  abel

lemma wave_cut (he : ε ≤ P.r) :
    ordinary.Dom (principal (P.g σ a) (P.cut σ u) y)
      (W K.val ε y * √(plain u (P.out σ y))) := by
  have hb := h.bump_sym (P.r/4)
  have hh (i j) : ordinary.Dom (comm (bump (P.r/4)) (P.raw σ u) y i j)
      (√(plain u (P.out σ y))) := by
    have d := p1 (hb.lower (by decide))
    have db := hb.drift.p2 le_rfl i j
    simp only [one_mul] at db
    exact ((scalar db h.raw_sym.val).add (scalar (d i) (p1 h.raw_sym j))).add
      (scalar (d j) (p1 h.raw_sym i))
  have hg := (h.g_sym he).val.trans (oneW K y ε)
  refine Gauge.Dom.congr ?_ (h.rawReg.mono fun hr =>
    (comm_eq (P.g σ a) (bump (P.r/4)) _ _ (bump_reg _ _) hr).symm)
  exact .add (scalar hb.val (h.wave_raw he))
    (.sum _ fun i _ => .sum _ fun j _ => ((hg.coord i).coord j).smul (hh i j))

omit h in
lemma W_far (hfar : ¬ Cv (R K.val y) 0) (he : 0 ≤ ε) :
    ordinary.Dom (W K.val ε y) 1 := by
  rw [cv_zero_iff, not_not] at hfar
  simp only [Real.norm_eq_abs] at hfar
  unfold W
  dominance only [hfar, he]

/-- Finish verifying the Morawetz hypotheses. In the core we can absorb
into strong energy; outside, the `force` budget pays. -/
lemma point (he : 0 ≤ ε) (he' : ε ≤ P.r) (hy : Ev (‖y.tail‖ ≤ P.r/4)) :
    Mor.Here K ε (P.g σ a) (P.cut σ u) y (P.force σ u y) := by
  refine ⟨h.symm, h.region.mono (fun hx => hx.gap σ h.sign), h.center, fun i => ?_, ?_⟩
  · simpa only [one_mul] using (h.g_sym he').drift.p1 le_rfl i
  refine ((h.wave_cut he').norm.pow 2).trans ?_
  simp only [mul_pow, Real.sq_sqrt plain_nonneg]
  by_cases hc : Cv (R K.val y) 0
  · have ht := (tail_R K _ y h.near).cv_zero hc
    have hi : Ev (‖y.tail‖ < P.r/16) :=
      ht.ev (continuous_norm.continuousAt (gt_mem_nhds (by rw [norm_zero]; price [h.v.radius])))
    have hr : ordinary.Dom (R K.val y) 1 := hc.dom
    have hd : ordinary.Dom (plain u (P.out σ y)) _ := h.reverse hi hr
    refine (hd.mul_left _).mono (Ev.all ?_)
    intro
    unfold strong
    price [jetSq_nonneg (R K.val y) (P.cut σ u) y, P.force_nn σ u y, W_one K.one_lt.le ε y]

  · refine (((W_far hc he).pow 2).mul_right _).mono ?_
    evt [hy]
    rw [one_pow, one_mul, Patch.force, bump_one h.v.radius hy, one_mul]
    price [jetSq_nonneg (R K.val y) (P.cut σ u) y, plain_nonneg (u := u) (x := P.out σ y),
      W_one K.one_lt.le ε y]

end Here

lemma Valid.here (h : Valid K I a L t₀ P)
    (hs : σ^2 = 1) (ht : Cv (σ*y 0) t₀) (hi : Ev (σ*y 0 ∈ I))
    (hu : Ev (AtTime a u (σ*y 0))) (hy : Ev (‖y.tail‖ ≤ P.r)) :
    ∃ b, Here K I a L t₀ P σ u y b := by
  have hy' : Ev (y.tail ∈ Metric.closedBall 0 P.r) := by simpa using hy
  obtain ⟨b, -, hb⟩ := exists_cv_mem (isCompact_closedBall ..) hy'
  exact ⟨b, h, hs, ht, hi, hy, hb, hu⟩

/-! ### Applying the slab estimate -/

lemma span {s t : ℋ ℝ} (hs : σ^2 = 1) (hs' : Cv (σ*s) t₀) (ht' : Cv (σ*t) t₀) :
    Cv (t-s) 0 := by
  simpa [two hs] using (ht'.const_mul σ).sub (hs'.const_mul σ)

private lemma subpower_pair (K : Scale) {r : ℝ} (hr : 0 < r) {x y z : ℋ ℝ}
    (h : ∀ ε ∈ Ioc 0 1, ε ≤ r → ordinary.Dom x z ∧ ordinary.Dom (K.val^(-ε) * y) z) :
    ordinary.Dom x z ∧ K.g.Dom y z := by
  have hm := lt_min zero_lt_one hr
  refine ⟨(h _ ⟨hm, min_le_left ..⟩ (min_le_right ..)).1, subpower hm ?_⟩
  rintro ε ⟨he, he'⟩
  exact (h ε ⟨he, he'.trans (min_le_left ..)⟩ (he'.trans (min_le_right ..))).2

/-- Chart energy estimate. Chart time is `σ` times physical time. -/
lemma chart_estimate (h : Valid K I a L t₀ P)
    (hs : σ^2 = 1) {s t : ℋ ℝ} (hst : Ev (s ≤ t))
    (hu : ∀ τ : ℋ ℝ, Ev (τ ∈ Icc s t) → Cv (σ*τ) t₀ ∧ Ev (σ*τ ∈ I) ∧ Ev (AtTime a u (σ*τ))) :
    let cost : ℋ ℝ := row (plain (P.cut σ u)) s + ∫ τ in Ioc s t, row (P.force σ u) τ
    ordinary.Dom (row (strong K.val (P.cut σ u)) t) cost ∧
    K.g.Dom (∫ τ in Ioc s t, row (sink K.val (P.cut σ u)) τ) cost := by
  refine subpower_pair K h.radius fun ε he hr => ?_
  refine estimateSlab (G := P.g σ a) he hst ?_ ?_ ?_
  · have hd := span hs (hu s (hst.mono left_mem_Icc.mpr)).1 (hu t (hst.mono right_mem_Icc.mpr)).1
    exact ⟨1, hd.ev (eventually_le_nhds zero_lt_one)⟩
  · refine Ev.forall_iff.mpr fun τ => Ev.imp_iff.mpr fun hτ => ?_
    obtain ⟨ht, hi, ha⟩ := hu τ hτ
    exact h.row τ ht hi ha
  · intro y hy hys
    obtain ⟨ht, hi, ha⟩ := hu (y 0) hy
    have hnear : Ev (‖y.tail‖ ≤ P.r/4) := by
      evt [hys]
      exact not_lt.mp fun hn =>
        notMem_tsupport_iff_eventuallyEq.mpr (P.cut_zero σ h.radius hn) hys
    obtain ⟨b, hb⟩ := h.here (y := y) hs ht hi ha (hnear.mono fun _ => by price [h.radius])
    exact hb.point he.1.le hr hnear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Radar
