module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Glass.Program
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Stroke.PressureForSparseAggregates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Passive.EntropySetupAndLabelEquation
import OAI.Analysis.Fourier.RectangularTorus.Periodize
public import OAI.Analysis.Calculus.JetBounds.Special

/-!
# Pairings with a passenger

* Reduction to curl on the meter site, via the localized potential.
* Change of frame.
* Differentiate the pairing in stroke labels and integrate the
  second-order Lie derivative by parts twice. This will let us handle
  an observable with nonconstant curl.
* Construction of meters; following them through transitions.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Glass

open scoped Finance StrokePay ContDiff Topology

section
open _root_.MeasureTheory

/-- Pair with a one-form, in cell units. -/
def pair (v : Venue) (w f : VF) : ℂ :=
  (v.h ^ 4)⁻¹ • samplePair v.c.L f w

variable {v : Venue} {u w f g : VF}

abbrev Silk (v : Venue) (f : VF) := SpatiallyPeriodic ∞ v.c.L f

/-- A passenger localized in labels. -/
structure Sample (v : Venue) (y : R3) (w : VF) : Prop extends WellField v.c.L w where
  site : v.Site y
  sup : SupLe w (v.E ^ (0.00002 : ℝ))
  tail : ∀ x, v.h * v.E ^ (0.0002 : ℝ) ≤ perDist v.c.L y x →
    ‖w x‖ ≤ Real.exp (-(v.E ^ (0.00002 : ℝ)))

lemma Venue.Site.seated {y} (h : v.Site y) : v.p.SeatedIn v.gate y where
  loc := h.loc.trans (by pay)
  buffer := (closedBall_subset_closedBall (by pay)).trans h.room

lemma Silk.one (hf : Silk v f) : ContDiff ℝ 1 f := hf.smooth.of_le (by decide)

lemma pair_smul_left (c : ℂ) : pair v (c • w) f = c * pair v w f := by
  rw [pair, pair, samplePair.smul_right, mul_smul_comm]

lemma pair_smul (c : ℂ) : pair v w (c • f) = c * pair v w f := by
  rw [pair, pair, samplePair.smul, mul_smul_comm]

lemma pair_sum_left {ι : Type*} [Fintype ι] {w : ι → VF}
    (hw : ∀ i, Continuous (w i)) (hf : Continuous f) :
    pair v (∑ i, w i) f = ∑ i, pair v (w i) f := by
  unfold pair
  rw [samplePair.sum_right _ _ (fun i _ => hw i) hf, Finset.smul_sum]

namespace Sample

variable [ImpulseTheory]
variable {y : R3}

open scoped Stroke.Still in
/-- Testing price: through localization, a rough envelope everywhere
and a sharp local bound on curl. -/
lemma weak (witness : Sample v y w) (hf : Silk v f)
    (hb : SupLe f (v.c.V ^ (2000 : ℝ))) {D}
    (h : ∀ x ∈ v.inner y, ‖curl f x‖ ≤ D) :
    ‖pair v w f‖ ≤ v.E ^ (0.01 : ℝ) * D + v.E ^ (-1000 : ℝ) := by
  have hd : 0 ≤ D :=
    (norm_nonneg _).trans (h y (mem_closedBall_self (by pay)))
  obtain ⟨m, hm⟩ := Stroke.Clip.potential witness.site.seated
    witness.toWellField (fun x _ => witness.sup x)
  have tail : SupLe (w - curl m) (v.c.V ^ (-3000 : ℝ)) := by
    have fee : Real.exp (-(v.E ^ (0.00002 : ℝ))) ≤ v.c.V ^ (-3001 : ℝ) := by
      rw [Real.rpow_def_of_pos (by pay : 0 < v.c.V), Real.exp_le_exp]
      rw [mul_neg, neg_le_neg_iff]
      pay
    rw [hm.curl]
    intro x
    exact (Stroke.Clip.residual witness.site.seated witness.toWellField (Real.exp_pos _).le
        (fun z hz => witness.tail z (by pay [hz]))
        x).trans (by pay [fee])
  have err : ‖pair v w f - pair v (curl m) f‖ ≤ v.E ^ (-1000 : ℝ) := by
    have hc : Continuous (curl m) := (contDiff_curl hm.smooth (k := 0) (by decide)).continuous
    rw [pair, pair, ← smul_sub, ← samplePair.sub_right _ hf.continuous witness.cont hc, norm_smul]
    pay [samplePair.norm_bound (show 0 < v.c.L by pay) (fun x _ => hb x) (fun x _ => tail x)]
  refine (norm_le_norm_sub_add _ (pair v (curl m) f)).trans ?_
  rw [add_comm]
  refine add_le_add ?_ err
  rw [pair, ← samplePair.curl_adj (by pay) hf.one hm.smooth hf.per hm.per, norm_smul]
  rw [samplePair]
  have price := hm.near.integral witness.site.seated
    (g := fun x => dot (curl f x) (m x))
    (fun x e => by simp [e])
    (fun x hx => (norm_dot_le _ _).trans (mul_le_mul
      (h x hx) (hm.size x) (norm_nonneg _) hd))
  pay [price, hd]

lemma compare (witness : Sample v y w) (hf : Silk v f) (hg : Silk v g)
    (hb : SupLe f (v.c.V ^ (1000 : ℝ))) (hc : SupLe g (v.c.V ^ (1000 : ℝ))) {D}
    (h : ∀ x ∈ v.inner y, ‖curl f x - curl g x‖ ≤ D) :
    ‖pair v w f - pair v w g‖ ≤ v.E ^ (0.01 : ℝ) * D + v.E ^ (-1000 : ℝ) := by
  rw [pair, pair, ← smul_sub, ← samplePair.sub _ hf.continuous hg.continuous witness.cont]
  apply witness.weak (hf.sub hg)
  · intro x
    pay [hb x, hc x]
  · intro x hx
    rw [curl_op.sub (hf.one.differentiable (by decide) x) (hg.one.differentiable (by decide) x)]
    exact h x hx

end Sample

/-! ## Change of frame -/

/-- If a test in physical coordinates is compatible on curl locally
with a label test, we can use the label test instead at low cost. -/
lemma Sample.transfer [ImpulseTheory]
    {F : Motion} {t} {y} (s : Sample v y (pullVec (F t) w))
    (per : F.Per v.c.L) (stretch : ∀ x, ‖F.D t x‖ ≤ v.c.V ^ (100 : ℝ))
    (hf : Silk v f) (hg : Silk v g)
    (hb : SupLe f (v.c.V ^ (100 : ℝ))) (hc : SupLe g (v.c.V ^ (100 : ℝ)))
    (h : ∀ x ∈ v.inner y, ofRealMat ℂ (F.D t x) (curl g x) = curl f (F t x)) :
    ‖pair v w f - pair v (pullVec (F t) w) g‖ ≤ v.E ^ (-1000 : ℝ) := by
  have hw : IsPer v.c.L w := by simpa using per.symm.pullVec t s.per
  rw [pair, ← per.samplePair_pull (t := t) (by pay) hf.per hw]
  refine (s.compare (D := 0)
    ⟨F.contDiff_pullOne t hf.smooth, per.pullOne t hf.per⟩ hg
    (fun x => ?_) (fun x => (hc x).trans (by pay)) (fun x hx => ?_)).trans (by simp)
  · rw [Motion.pullOne_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_ofRealMat, norm_transp]
    pay [stretch x, hb (F t x)]
  · rw [F.curl_pullOne t hf.one, Motion.pullVec_apply, ← h x hx,
      ← mul_apply_eq_comp, ← ofRealMat_mul]
    simp

/-! ## Lie derivatives in a pure-diffusion stroke -/

lemma Silk.form (hu : Silk v u) (hf : Silk v f) : Silk v (lieOne u f) :=
  hu.bil hf (by pay) (IsTrAdv.bucBil lieOne_op) (by decide) (by decide)

lemma Silk.bracket (hu : Silk v u) (hw : Silk v w) : Silk v (lieBracket u w) :=
  hu.bil hw (by pay) (IsTrAdv.bucBil lieBracket_op) (by decide) (by decide)

private lemma ibp (hu : Silk v u) (hd : coordDivergence u = 0) (hw : Silk v w) (hf : Silk v f) :
    pair v (lieBracket u w) f = -pair v w (lieOne u f) := by
  rw [pair, pair, samplePair.lie_adj (by pay) hu.one hf.one hw.one hu.per hf.per hw.per
    (congrFun hd), smul_neg, neg_neg]

private lemma differentiate {a b} {w g : ℝ → VF} (hf : Silk v f)
    (cw : CxPer ∞ v.c.L w (Icc a b))
    (cg : CxRPer ∞ v.c.L g (Icc a b))
    (h : HasDtR w g (Icc a b)) :
    HasDerivR (fun t => pair v (w t) f) (fun t => pair v (g t) f) (Icc a b) := by
  have d := samplePair.time_left (by pay) (cw.of_le bot_le) (cg.of_le bot_le) h (hf.of_le bot_le)
  simp_rw [pair, samplePair.comm v.c.L f]
  exact d.map ((v.h ^ 4)⁻¹ • ContinuousLinearMap.id ℝ ℂ)

open LocalizedVorticity.Passive

namespace Program

variable (P : Program v)

/-- A diffusion vector in labels. -/
def Y (n : ℕ) (t : ℝ) (i : Fin 3) : VF :=
  fun x => ofRealVec ℂ (noise v.c.V (P.F n) t x (unitVec i))

/-- When following a passenger `w` in labels, the weak equation
in a constant relative viscosity, pure-diffusion stroke. -/
structure Diffuses (n : ℕ) (w : ℝ → VF) (c : ℂ) : Prop where
  viscosity : ‖c‖ ≤ 4
  fields (t i) : WellField v.c.L (P.Y n t i)
  rule {f : VF} : Silk v f →
    HasDerivR (fun t => pair v (w t) f)
      (fun t => c * ∑ i, pair v (w t) (lieOne (P.Y n t i) (lieOne (P.Y n t i) f))) (interval n)

private def room (v : Venue) : Passive.Room where
  M := v.c.V ^ 20
  q := Stroke.q0 v.p
  pos := by unfold Stroke.q0; pay
  small := by unfold Stroke.q0; pay
  inv_le := by unfold Stroke.q0; pay
  slow := by
    have h : 64 * (20000 * (20 * Real.log v.c.V)) ≤ (Stroke.q0 v.p)⁻¹ := by
      unfold Stroke.q0
      pay
    pay [lin% h, Real.exp_log (by pay : 0 < v.c.V)]

lemma diffusion {n u k}
    (setup : Setup v.c.L v.c.V (P.F n) u k (tick n) (tick (n+1))
      (Stroke.q0 v.p) (v.c.V ^ 20))
    {w : ℝ → VF} (evolves : Evolves v.c.L v.c.V (P.F n) u k (tick n) (tick (n+1)) w)
    {c} (constant : ∀ t ∈ interval n, k t = c ∧ drift (P.F n) u t = 0) :
    P.Diffuses n w c := by
  let T : Trial := ⟨room v, _, _, _, _, _, _, _, _, le_refl _, setup⟩
  have path := T.truePath evolves
  have silk t i : Silk v (T.X t i) :=
    (T.per_Y _ le_rfl t i).lin0 setup.L_pos (.map (ofRealVec ℂ))
  have hd t i : coordDivergence (T.X t i) = 0 := by
    funext x
    change coordDivergence (fun y => ofRealVec ℂ (T.Y t i y)) x = 0
    simp [coordDivergence_ofRealVec, T.sol_Y]
  refine ⟨?_, fun t i => .of_perX (silk t i) (hd t i), fun {f} hf =>
    (differentiate hf path.reg path.vel path.dt).congr (fun _ _ => rfl) (fun t ht => Eq.symm ?_)⟩
  · rw [← (constant _ (left_mem_Icc.mpr T.ab)).1]; exact T.norm_c _
  dsimp only
  have hw : Silk v (w t) := path.reg.slice t ht
  obtain ⟨ck, hu⟩ : T.c t = c ∧ T.U t = 0 := constant t ht
  rw [T.op_eq, ck, hu, lieBracket_op.zero_left, sub_zero, pair_smul_left, pair_sum_left
    (fun i => ((silk t i).bracket ((silk t i).bracket hw)).continuous) hf.continuous]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ibp (silk t i) (hd t i) ((silk t i).bracket hw) hf,
    ibp (silk t i) (hd t i) hw ((silk t i).form hf), neg_neg]
  rfl

end Program

end

/-!
## The two meters

Forms for testing horizontal and vertical moments, in labels of
each stroke. They only need to be accurate on a small ball around
the site, and only their curl needs to be right there. We record
these curls as real fields `field` in this file.
-/

namespace Meter

/-- 1 for the vertical (bending) meter. -/
def bit : Meter → ℝ
  | horizontal => 0
  | vertical => 1

lemma bit_le (m) : |bit m| ≤ 1 := by cases m <;> simp [bit]

variable (m : Meter) (v : Venue) (y : R3) (n : ℕ)

def coef := bit m * bend n / v.H ^ 2

/-- Local form. -/
def localForm (x : R3) : R3 :=
  (bit m * (x 0 - y 0) + (bit m - 1) * (x 2 - y 2) -
    m.coef v n * (x 2 - y 2) ^ 3) • unitVec 1

/-- Its curl on the meter site. -/
def field (x : R3) : R3 :=
  unitVec m.axis +
    (3 * m.coef v n * (x 2 - y 2) ^ 2) • unitVec 0

def raw (x : R3) : C3 := cutBall 0 (1/2) 1 x • ofRealVec ℂ (m.localForm v 0 n x)

/-- Global test form. -/
def test (x : R3) := periodize v.c.L (m.raw v n) (-y + x)

/-! ### Coordinate calculus -/

private abbrev proj (i : Fin 3) : R3 →L[ℝ] ℝ := PiLp.proj _ _ i

private lemma offset (x) (i) :
    HasFDerivAt (fun p : R3 => p i - y i) (proj i) x :=
  (proj i).hasFDerivAt.sub_const _

private lemma derivative (x z : R3) :
    fderiv ℝ (m.localForm v y n) x z =
      (bit m * z 0 + (bit m - 1) * z 2 -
        3 * m.coef v n * (x 2 - y 2) ^ 2 * z 2) • unitVec 1 := by
  unfold localForm
  rw [((((offset y x 0).const_mul _).fun_add ((offset y x 2).const_mul _)).fun_sub
    (((offset y x 2).pow 3).const_mul _)).smul_const (unitVec 1 : R3) |>.fderiv]
  simp
  congr 1
  ring

lemma local_curl (x) :
    curl (m.localForm v y n) x = m.field v y n x := by
  simp [curl, partialDeriv, derivative]
  cases m <;> ext i <;> fin_cases i <;>
    simp [field, bit, axis, add_comm]

/-- The final component stays constant. -/
lemma field_last (x) : (m.field v y n x) 2 = m.bit := by
  cases m <;> simp [field, bit, axis]

private lemma push (h s : ℝ) (x z) :
    fderiv ℝ (cubic h s y) x z =
      z + (s * (3 * (x 2 - y 2) ^ 2 * z 2) / h ^ 2) • unitVec 0 := by
  unfold cubic
  simp only [div_eq_inv_mul]
  have I : HasFDerivAt (fun x => x) (ContinuousLinearMap.id ℝ R3) x := hasFDerivAt_id x
  rw [(I.fun_add
    (((((offset y x 2).pow 3).const_mul s).const_mul _).smul_const (unitVec 0 : R3))).fderiv]
  simp

lemma endpoint (P : Program v) (hy : v.Site y) {x} (hx : x ∈ v.inner y) :
    (P.F n).D (tick (n+1)) x (m.field v y n x) =
      m.field v y (n+1) (P.F n (tick (n+1)) x) := by
  have last : P.F n (tick (n+1)) x 2 = x 2 := by
    rw [(P.cubic_local hy n hx).eq_of_nhds]
    simp [cubic]
  rw [Motion.D, (P.cubic_local hy n hx).fderiv_eq, push, field_last, field, field, last,
    add_assoc, ← add_smul]
  congr 2
  unfold coef turn
  ring

/-- Curvature in a frozen diffusion direction. -/
lemma curvature (x z : R3) :
    lieBracket (fun _ => z) (lieBracket (fun _ => z) (m.field v y n)) x =
      (6 * m.coef v n * (z 2) ^ 2) • unitVec 0 := by
  have once : lieBracket (fun _ => z) (m.field v y n) =
      fun p => (6 * m.coef v n * z 2 * (p 2 - y 2)) • unitVec 0 := by
    funext p
    rw [lieBracket_op.const_left, advect_eq_fderiv]
    unfold field
    rw [((((offset y p 2).pow 2).const_mul _).smul_const (unitVec 0 : R3) |>.const_add _).fderiv]
    simp
    congr 1
    ring
  rw [once, lieBracket_op.const_left, advect_eq_fderiv,
    (((offset y x 2).const_mul _).smul_const (unitVec 0 : R3)).fderiv]
  simp
  congr 1
  ring

/-! ### Jet estimates

At the mesoscopic scale `v.H` the field has bounded jet throughout
the meter site. For global estimates the test jet need only be
polynomially bounded.
-/

lemma coef_le : |m.coef v n| ≤ 1 / v.H ^ 2 := by
  unfold coef
  pay [bend_le n, bit_le m]

private lemma offset_jet (x : R3) (k i) :
    JetBoundAt k 2 v.H (fun p : R3 => p i - y i) x (dist x y + v.H) := by
  have shift : JetBoundAt k 2 v.H (fun p : R3 => p - y) x (dist x y + v.H) := by
    rw [show (fun p : R3 => p - y) = (fun p => -y + p) from funext fun p => by abel]
    refine JetBoundAt.shift (f := id) (JetBoundAt.id.weaken ?_)
    rw [neg_add_eq_sub, ← dist_eq_norm, max_eq_right (by pay : 0 ≤ v.H)]
  exact shift.coord i

lemma field_jet {x} (hx : x ∈ v.inner y) (k) :
    JetBoundAt k 2 v.H (m.field v y n) x 100 := by
  refine ((JetBoundAt.const _).add (((JetBoundAt.const _).mul
    ((offset_jet v y x k 2).pow 2)).smul (.const _))).weaken ?_
  rw [norm_unitVec, norm_unitVec]
  pay [mem_closedBall.mp hx, m.coef_le v n]

private lemma zero {x} (hx : x ∉ closedBall 0 1) : m.raw v n x = 0 := by
  unfold raw
  rw [cutBall_zero (by norm_num) (by norm_num) (le_of_not_ge hx), zero_smul]

private lemma raw_jet (k) : JetBoundOn k 2 v.H (m.raw v n) univ (v.c.V ^ (10 : ℝ)) := by
  intro x _
  by_cases hx : x ∈ closedBall 0 1
  · have shape : JetBoundAt k 2 v.H (m.localForm v 0 n) x (v.c.V ^ (9 : ℝ)) := by
      have r := offset_jet v 0 x k
      refine (((((JetBoundAt.const _).mul (r 0)).add ((JetBoundAt.const _).mul (r 2))).sub
        ((JetBoundAt.const _).mul ((r 2).pow 3))).smul (.const _)).weaken ?_
      rw [norm_unitVec]
      pay [mem_closedBall.mp hx, bit_le m, m.coef_le v n]
    refine (((jetAt_cutBall (by norm_num) (by norm_num)).shrink ?_).smul
      (shape.map_of_le_one _ norm_ofRealVec_le_one)).weaken ?_
    · norm_num
      pay
    · pay
  · exact (JetBoundAt.zero.weaken (by pay)).congr
      (Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hx) fun _ => m.zero v n)

private lemma compact : Function.support (m.raw v n) ⊆ closedBall 0 1 :=
  fun _ hx => by_contra fun a => hx (m.zero v n a)

lemma jet (k) : JetBoundOn k 2 v.H (m.test v y n) univ (v.c.V ^ (10 : ℝ)) :=
  (JetBoundOn.periodize (hj := (m.raw_jet v n k)) (by pay) (by pay) (m.compact v n)).shift _

lemma silk : Silk v (m.test v y n) :=
  ⟨contDiff_infty.mpr (fun k => (m.jet v y n k).contDiff), (isPer_periodize _ _).comp_add_left _⟩

lemma sup : SupLe (m.test v y n) (v.c.V ^ (100 : ℝ)) :=
  fun x => (m.jet v y n 0 x trivial).norm_le.trans (by pay)

lemma shape {x} (hx : x ∈ ball y (1/2)) :
    m.test v y n x = ofRealVec ℂ (m.localForm v y n x) := by
  have h : -y + x ∈ ball 0 (1/2) := by simpa [mem_ball, dist_eq_norm, neg_add_eq_sub] using hx
  refine (periodize_eventuallyEq (by pay) (by pay) (m.compact v n)
    (ball_subset_perBox _ (ball_subset_ball (by pay) h))).eq_of_nhds.trans ?_
  rw [raw, cutBall_one (by norm_num) (mem_ball.mp h).le, one_smul]
  simp [localForm, neg_add_eq_sub]

lemma identity {x} (hx : x ∈ ball y (1/2)) :
    curl (m.test v y n) x = ofRealVec ℂ (m.field v y n x) := by
  rw [← local_curl, ← curl_ofRealVec]
  exact curl_op.congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx)
    (fun _ hx => m.shape v y n hx))

lemma interior {v : Venue} {y x} (hx : x ∈ v.inner y) : x ∈ ball y (1/2) :=
  closedBall_subset_ball (by pay) hx

lemma model {x} (hx : x ∈ v.inner y) :
    curl (m.test v y n) =ᶠ[𝓝 x] fun z => ofRealVec ℂ (m.field v y n z) :=
  Filter.eventually_of_mem (isOpen_ball.mem_nhds (interior hx)) fun _ h' => m.identity v y n h'

end Meter

/-! ### Transition of readings -/

open Meter

variable {v : Venue}

/-- Tip test in local coordinates. -/
structure ProbeForm (v : Venue) (φ : VF) : Prop where
  silk : Silk v φ
  sup : SupLe φ v.c.V
  curl : ∀ x ∈ closedBall (0 : R3) v.rig.work, curl φ x = unitVec 0

variable {y : R3} {w φ : VF}
variable [ImpulseTheory]

lemma Sample.read (s : Sample v y w) (m : Meter) (n) :
    ‖pair v w (m.test v y n)‖ ≤ v.E ^ (0.02 : ℝ) := by
  refine (s.weak (m.silk v y n)
    (fun x => (m.sup v y n x).trans (by pay)) (D := 100)
    (fun x hx => ?_)).trans (by pay)
  rw [m.identity v y n (interior hx), norm_ofRealVec]
  exact (m.field_jet v y n hx 0).norm_le

namespace Program
variable (P : Program v)

lemma endpoint_read (m : Meter) (n)
    (s : Sample v y (pullVec (P.F n (tick (n+1))) w)) :
    ‖pair v w (m.test v y (n+1)) -
      pair v (pullVec (P.F n (tick (n+1))) w) (m.test v y n)‖ ≤ v.E ^ (-1000 : ℝ) := by
  have h := s.site
  refine s.transfer (P.play n).per (fun x => ((P.cue n).stretch x).trans (by pay))
    (m.silk v y _) (m.silk v y _) (m.sup v y _) (m.sup v y _) (fun x hx => ?_)
  have close : P.F n (tick (n+1)) x ∈ ball y (1/2) :=
    (dist_triangle _ x _).trans_lt (by pay [P.close h n hx, mem_closedBall.mp hx])
  rw [m.identity v y n (interior hx), m.identity v y _ close, ofRealMat_ofRealVec,
    m.endpoint v y n P h hx]

/-- Normalized physical probe reading. -/
def reading (w φ : VF) : ℂ := (P.K : ℂ) * pair v w φ

lemma tip_read (test : ProbeForm v φ) (j) {t} (ht : t ∈ tips j)
    (s : Sample v y (pullVec (P.F (atTip j) t) w)) :
    ‖P.reading w φ -
      pair v (pullVec (P.F (atTip j) t) w) ((meter (atTip j)).test v y (atTip j))‖ ≤
      v.E ^ (-1000 : ℝ) := by
  rw [reading, ← pair_smul]
  refine s.transfer (P.play _).per
    (fun x => ((P.core _).framed.frameOK.stretch t (tips_interval _ ht) x).trans (by pay))
    (show Silk v ((P.K : ℂ) • φ) from test.silk.smul (P.K : ℂ))
    (Meter.silk _ v y _) (fun x => ?_) (Meter.sup _ v y _) (fun x hx => ?_)
  · rw [Pi.smul_apply, norm_smul]
    pay [test.sup x]
  · have g := s.site.inner hx
    rw [Meter.identity _ v y _ (interior hx), ofRealMat_ofRealVec, curl_op.const_smul_pi,
      Pi.smul_apply, test.curl _ ((P.play _).reach t (v.seat g))]
    simp [field, coef, atTip_bend, P.tip j ht g]

lemma tip_bound (test : ProbeForm v φ) (j) {t} (ht : t ∈ tips j)
    (s : Sample v y (pullVec (P.F (atTip j) t) w)) :
    ‖P.reading w φ‖ ≤ v.E ^ (0.1 : ℝ) :=
  (norm_le_norm_sub_add _ _).trans
    ((add_le_add (P.tip_read test j ht s) (s.read _ _)).trans (by pay))

end Program

end VorticityPreparation.LocalizedVorticity.Glass

end

end OAI.MathematicalPhysics.NavierStokes
