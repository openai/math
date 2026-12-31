module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.PulseProps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Gauge for placing the spherical cap

PRS I.D; SB Ra. Starting from the two-sided pulse construction in raw seam
coordinates `(t,y)`, in each half we change retarded time by a diffeomorphism
`σ`, changing radius affinely to preserve EF gauge:

`(t,y) ↦ (σ t, (y − b t) / σ' t)`

This allows in particular passage to the center normalization, in which the
central vacuum collar is precisely `Pulse.flat`. This file treats covariance
of the radial system and positivity/regularity under these transformations.

* `Fwd`: combinators for tangent calculations.
* `Dial`: gauge parameters.
* `Dial.adjust`: new pulse in the new coordinates.
* `Dial.Good.solves`: preservation of the radial system.
* `Echo`: exponential averaging as used to find the new retarded time.
* `Loom.Post.flat`: construction of a gauge normalized on a central vacuum collar.
* `Face.extend`, `Echo.cd_face`: compactification lemmas in preparation
  for tracking exponential convergence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped RealArith

open Set Filter
open scoped Topology ContDiff FastInstances

/-! ## Tangent calculations

For streamlined chain rules we package differentiability, value, and tangent.
-/

section Tangents

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Fwd (f : E → F) (x dx : E) (y dy : F) : Prop where
  df : DifferentiableAt ℝ f x
  eq : f x = y
  fd : fderiv ℝ f x dx = dy

namespace Fwd

variable {x dx : E} {y dy : F} {z dz : G} {f : E → F}

lemma of_df (h : DifferentiableAt ℝ f x) (d : fderiv ℝ f x dx = dy) :
    Fwd f x dx (f x) dy := ⟨h, rfl, d⟩

lemma result (h : Fwd f x dx y dy) {y' dy' : F} (e : y = y') (e' : dy = dy') :
    Fwd f x dx y' dy' := by cases e; cases e'; exact h

lemma gives (h : Fwd f x dx y dy) {dy' : F} (e : dy = dy') :
    Fwd f x dx y dy' := h.result rfl e

lemma congr (h : Fwd f x dx y dy) {g : E → F} (e : g =ᶠ[𝓝 x] f) :
    Fwd g x dx y dy :=
  ⟨h.df.congr_of_eventuallyEq e, e.self_of_nhds.trans h.eq, by rw [e.fderiv_eq, h.fd]⟩

lemma zero (h : DifferentiableAt ℝ f x) : Fwd f x 0 (f x) 0 :=
  of_df h (map_zero _)

lemma scale (h : Fwd f x dx y dy) (c : ℝ) : Fwd f x (c • dx) y (c • dy) :=
  ⟨h.df, h.eq, by rw [map_smul, h.fd]⟩

lemma thenDo (h : Fwd f x dx y dy) {g : F → G} (k : Fwd g y dy z dz) :
    Fwd (fun t => g (f t)) x dx z dz := by
  obtain rfl := h.eq
  refine ⟨k.df.comp x h.df, k.eq, ?_⟩
  change fderiv ℝ (g ∘ f) x dx = _
  rw [(k.df.hasFDerivAt.comp x h.df.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, h.fd, k.fd]

lemma self (x dx : E) : Fwd (fun t => t) x dx x dx :=
  ⟨differentiableAt_id, rfl, by simp⟩

lemma const (y : F) : Fwd (fun _ => y) x dx y 0 :=
  ⟨differentiableAt_const _, rfl, by simp⟩

lemma fst {f : E → F × G} {y dy : F × G} (h : Fwd f x dx y dy) :
    Fwd (fun t => (f t).1) x dx y.1 dy.1 :=
  h.thenDo (g := Prod.fst) ⟨differentiableAt_fst, rfl, by rw [fderiv_fst]; rfl⟩

lemma snd {f : E → F × G} {y dy : F × G} (h : Fwd f x dx y dy) :
    Fwd (fun t => (f t).2) x dx y.2 dy.2 :=
  h.thenDo (g := Prod.snd) ⟨differentiableAt_snd, rfl, by rw [fderiv_snd]; rfl⟩

lemma prod (h : Fwd f x dx y dy) {g : E → G} (k : Fwd g x dx z dz) :
    Fwd (fun t => (f t, g t)) x dx (y, z) (dy, dz) := by
  have d := h.df.hasFDerivAt.prodMk k.df.hasFDerivAt
  refine ⟨d.differentiableAt, Prod.ext h.eq k.eq, ?_⟩
  rw [d.fderiv]
  exact Prod.ext h.fd k.fd

lemma add (h : Fwd f x dx y dy) {g : E → F} {z dz : F} (k : Fwd g x dx z dz) :
    Fwd (fun t => f t + g t) x dx (y + z) (dy + dz) := by
  refine ⟨h.df.add k.df, by rw [h.eq, k.eq], ?_⟩
  rw [fderiv_fun_add h.df k.df, add_apply, h.fd, k.fd]

lemma sub (h : Fwd f x dx y dy) {g : E → F} {z dz : F} (k : Fwd g x dx z dz) :
    Fwd (fun t => f t - g t) x dx (y - z) (dy - dz) := by
  refine ⟨h.df.sub k.df, by rw [h.eq, k.eq], ?_⟩
  rw [fderiv_fun_sub h.df k.df, sub_apply, h.fd, k.fd]

lemma neg (h : Fwd f x dx y dy) :
    Fwd (fun t => -f t) x dx (-y) (-dy) := by
  refine ⟨h.df.neg, by rw [h.eq], ?_⟩
  rw [fderiv_fun_neg, neg_apply, h.fd]

lemma deriv {g : ℝ → F} {t : ℝ} (h : Fwd g t 1 y dy) :
    HasDerivAt g dy t := by
  rw [← h.fd]
  exact h.df.hasFDerivAt.hasDerivAt

lemma of_deriv {g : ℝ → F} {t : ℝ} (h : HasDerivAt g dy t) :
    Fwd g t 1 (g t) dy :=
  of_df h.differentiableAt (by rw [fderiv_apply_one_eq_deriv, h.deriv])

variable {p q : E → ℝ} {a da b db : ℝ}

lemma chain (h : Fwd p x dx a da) {g : ℝ → ℝ} (k : HasDerivAt g db a) :
    Fwd (fun t => g (p t)) x dx (g a) (db * da) :=
  h.thenDo (g := g) (by
    simpa only [smul_eq_mul, mul_one, mul_comm da db] using (of_deriv k).scale da)

lemma mul (h : Fwd p x dx a da) (k : Fwd q x dx b db) :
    Fwd (fun t => p t * q t) x dx (a * b) (da * b + a * db) := by
  refine ⟨h.df.mul k.df, by rw [h.eq, k.eq], ?_⟩
  rw [fderiv_fun_mul h.df k.df, add_apply, smul_apply, smul_apply, h.fd, k.fd, h.eq, k.eq,
    smul_eq_mul, smul_eq_mul, mul_comm b, add_comm]

lemma sq (h : Fwd p x dx a da) :
    Fwd (fun t => p t ^ 2) x dx (a ^ 2) (2 * a * da) := by
  simp only [pow_two]
  exact (h.mul h).gives (by rarith)

lemma exp (h : Fwd p x dx a da) :
    Fwd (fun t => Real.exp (p t)) x dx (Real.exp a) (Real.exp a * da) :=
  h.chain (Real.hasDerivAt_exp a)

lemma log (h : Fwd p x dx a da) (ha : a ≠ 0) :
    Fwd (fun t => Real.log (p t)) x dx (Real.log a) (a⁻¹ * da) :=
  h.chain (Real.hasDerivAt_log ha)

lemma inv (h : Fwd p x dx a da) (ha : a ≠ 0) :
    Fwd (fun t => (p t)⁻¹) x dx (a⁻¹) (-da / a ^ 2) :=
  (h.chain (hasDerivAt_inv ha)).gives (by rarith)

/-- Quotient rule, written with two first powers of the denominator. -/
lemma div (h : Fwd p x dx a da) (k : Fwd q x dx b db) (hb : b ≠ 0) :
    Fwd (fun t => p t / q t) x dx (a / b) ((da - a / b * db) / b) := by
  simp only [div_eq_mul_inv]
  exact (h.mul (k.inv hb)).gives (by rw [div_eq_mul_inv, ← inv_pow]; rarith)

lemma smul {x dx : E} {f : E → F} {p : E → ℝ} {y dy : F} {a da : ℝ}
    (h : Fwd p x dx a da) (k : Fwd f x dx y dy) :
    Fwd (fun t => p t • f t) x dx (a • y) (a • dy + da • y) := by
  refine ⟨h.df.smul k.df, by rw [h.eq, k.eq], ?_⟩
  rw [fderiv_fun_smul h.df k.df, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    h.fd, k.fd, h.eq, k.eq]

end Fwd

end Tangents

/-! ## Gauge formulas -/

open Sphere

/-- Data in the raw time variable. `d` is the factor converting R,
`a` the time derivative of `σ`, `b` the radial offset. -/
structure Dial where
  d : ℝ → ℝ
  a : ℝ → ℝ
  a' : ℝ → ℝ
  b : ℝ → ℝ
  b' : ℝ → ℝ

namespace Dial

variable (w : Dial)

def σ (t : ℝ) : ℝ := t - Real.log (w.d t)

def tag (x : ℝ × ℝ) : ℝ × ℝ :=
  (w.σ x.1, (x.2 - w.b x.1) / w.a x.1)

def time (s : ℝ) : ℝ := Function.invFun w.σ s

def old (x : ℝ × ℝ) : ℝ × ℝ :=
  (w.time x.1, x.2 * w.a (w.time x.1) + w.b (w.time x.1))

/-- New coefficients evaluated at the new tag, as functions of the old tag. -/
def repaint (p : Pulse) : Pulse where
  q x := (p.q x - w.b' x.1 - (w.tag x).2 * w.a' x.1) / w.a x.1 / w.a x.1
  k x := (p.k x + w.a' x.1 / w.a x.1) / w.a x.1
  R x := w.d x.1 * p.R x
  l x := w.a x.1 * p.l x
  P x := p.P x / w.a x.1
  gas v := (w.a v.1.1 ^ 2 * p.gas (v.1, w.a v.1.1 ^ 2 * v.2)) / w.d v.1.1

/-- New coefficients as functions of new tag. -/
def adjust (p : Pulse) : Pulse where
  q x := (w.repaint p).q (w.old x)
  k x := (w.repaint p).k (w.old x)
  R x := (w.repaint p).R (w.old x)
  l x := (w.repaint p).l (w.old x)
  P x := (w.repaint p).P (w.old x)
  gas v := (w.repaint p).gas (w.old v.1, v.2)

structure Good (n : ℕ) : Prop where
  d_pos : ∀ t, 0 < w.d t
  a_pos : ∀ t, 0 < w.a t
  bounded : ∃ L U : ℝ, 0 < L ∧ ∀ t, w.d t ∈ Icc L U
  cd_d : ContDiff ℝ n w.d
  cd_a : ContDiff ℝ n w.a
  cd_b : ContDiff ℝ n w.b
  cd_a' : ContDiff ℝ n w.a'
  cd_b' : ContDiff ℝ n w.b'
  dd : ∀ t, HasDerivAt w.d ((1 - w.a t) * w.d t) t
  da : ∀ t, HasDerivAt w.a (w.a' t) t
  db : ∀ t, HasDerivAt w.b (w.b' t) t

variable {w} {n : ℕ} {x : ℝ × ℝ} {p : Pulse}

namespace Good

variable (hw : w.Good n)
include hw

lemma d_ne (t) : w.d t ≠ 0 := (hw.d_pos t).ne'

lemma a_ne (t) : w.a t ≠ 0 := (hw.a_pos t).ne'

lemma exp (t) : Real.exp (w.σ t) * w.d t = Real.exp t := by
  rw [σ, Real.exp_sub, Real.exp_log (hw.d_pos t), div_mul_cancel₀ _ (hw.d_ne t)]

lemma dσ (t) : HasDerivAt w.σ (w.a t) t := by
  have h := (hasDerivAt_id' t).sub ((hw.dd t).log (hw.d_ne t))
  rw [mul_div_cancel_right₀ _ (hw.d_ne t), sub_sub_cancel] at h
  exact h

lemma cd_σ : ContDiff ℝ n w.σ :=
  contDiff_id.sub (hw.cd_d.log hw.d_ne)

lemma strictMono : StrictMono w.σ :=
  strictMono_of_deriv_pos fun t => by rw [(hw.dσ t).deriv]; exact hw.a_pos t

lemma late : Tendsto w.σ atTop atTop := by
  obtain ⟨_, U, -, h⟩ := hw.bounded
  refine tendsto_atTop_mono ?_ (tendsto_atTop_add_const_right _ (-Real.log U) tendsto_id)
  intro t
  exact sub_le_sub_left (Real.log_le_log (hw.d_pos t) (h t).2) _

lemma early : Tendsto w.σ atBot atBot := by
  obtain ⟨L, _, hL, h⟩ := hw.bounded
  refine tendsto_atBot_mono ?_ (tendsto_atBot_add_const_right _ (-Real.log L) tendsto_id)
  intro t
  exact sub_le_sub_left (Real.log_le_log hL (h t).1) _

lemma onto : Function.Surjective w.σ :=
  hw.cd_σ.continuous.surjective hw.late hw.early

lemma σ_time (s) : w.σ (w.time s) = s := Function.rightInverse_invFun hw.onto s

lemma time_σ (t) : w.time (w.σ t) = t :=
  hw.strictMono.injective (hw.σ_time _)

lemma cd_time : ContDiff ℝ n w.time := by
  let e := (hw.strictMono.orderIsoOfSurjective _ hw.onto).toHomeomorph
  have cd := e.contDiff_symm_deriv hw.a_ne hw.dσ hw.cd_σ
  have eq : w.time = ⇑e.symm := funext fun s =>
    hw.strictMono.injective ((hw.σ_time s).trans (e.apply_symm_apply s).symm)
  exact eq.symm ▸ cd

lemma old_tag (x) : w.old (w.tag x) = x := by
  simp only [old, tag, hw.time_σ, div_mul_cancel₀ _ (hw.a_ne _), sub_add_cancel, Prod.mk.eta]

lemma tag_old (x) : w.tag (w.old x) = x := by
  simp only [old, tag, hw.σ_time, add_sub_cancel_right, mul_div_cancel_right₀ _ (hw.a_ne _),
    Prod.mk.eta]

lemma cd_tag : ContDiff ℝ n w.tag :=
  (hw.cd_σ.comp contDiff_fst).prodMk
    ((contDiff_snd.sub (hw.cd_b.comp contDiff_fst)).div (hw.cd_a.comp contDiff_fst)
      (fun _ => hw.a_ne _))

lemma cd_old : ContDiff ℝ n w.old := by
  have t : ContDiff ℝ n (fun x : ℝ × ℝ => w.time x.1) := hw.cd_time.comp contDiff_fst
  exact t.prodMk ((contDiff_snd.mul (hw.cd_a.comp t)).add (hw.cd_b.comp t))

lemma same : (w.adjust p).Same (w.repaint p) (w.tag x) x := by
  constructor <;> simp only [adjust, hw.old_tag, implies_true]

/-! ## Algebraic properties -/

lemma positive (h : p.Positive x) : (w.adjust p).Positive (w.tag x) := by
  apply Pulse.Positive.congr _ hw.same
  exact ⟨mul_pos (hw.d_pos _) h.R_pos, mul_pos (hw.a_pos _) h.l_pos,
    div_pos h.P_pos (hw.a_pos _), fun _ =>
      div_nonneg (mul_nonneg (sq_nonneg _) (h.nonneg _)) (hw.d_pos _).le⟩

lemma support {Z} (h : p.Support Z x) :
    (w.adjust p).Support (Z / w.a x.1 ^ 2) (w.tag x) := by
  apply Pulse.Support.congr _ hw.same
  intro u hu
  have hp : p.gas (x, w.a x.1 ^ 2 * u) ≠ 0 := by
    intro e
    apply hu
    simp only [repaint, e, mul_zero, zero_div]
  have s := h _ hp
  exact ⟨pos_of_mul_pos_right s.1 (sq_nonneg _),
    (lt_div_iff₀' (pow_pos (hw.a_pos _) _)).2 s.2⟩

lemma f (z : ℝ) :
    (w.adjust p).f (w.tag x) z = p.f x (w.a x.1 * z) / w.d x.1 := by
  rw [hw.same.f_eq, Pulse.f, Pulse.f]
  simp only [mul_pos_iff_of_pos_left (hw.a_pos _)]
  split
  · simp only [repaint, mul_pow]
    rarith
  · exact (zero_div _).symm

open MeasureTheory in
omit hw in
private lemma moment_scale (g : ℝ → ℝ) (i : ℕ) {A d : ℝ} (hA : 0 < A) (hd : d ≠ 0) :
    d ^ 2 * A ^ i * Pulse.moment i (fun u => A * g (A * u) / d) = A * Pulse.moment i g := by
  have e : d ^ 2 * A ^ i * (∫ u, u ^ i * (A * g (A * u) / d) ^ 2) =
      A ^ 2 * (∫ u, (A * u) ^ i * g (A * u) ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    change d ^ 2 * A ^ i * (u ^ i * (A * g (A * u) / d) ^ 2) = A ^ 2 * ((A * u) ^ i * g (A * u) ^ 2)
    rw [mul_pow A u, div_pow]
    rarith [mul_inv_cancel₀ (pow_ne_zero 2 hd) * (A ^ i * u ^ i * (A * g (A * u)) ^ 2)]
  rw [Measure.integral_comp_mul_left (fun u => u ^ i * g u ^ 2), abs_of_pos (inv_pos.mpr hA),
    smul_eq_mul, ← mul_assoc, sq A, mul_assoc A A, mul_inv_cancel₀ hA.ne', mul_one] at e
  unfold Pulse.moment
  rw [← mul_div_assoc, e, mul_div_assoc]

private lemma moment_law (p : Pulse) (x : ℝ × ℝ) (i : ℕ) :
    (w.a x.1 ^ 2) ^ i * ((w.adjust p).R (w.tag x) ^ 2 * (w.adjust p).μ i (w.tag x)) =
      w.a x.1 ^ 2 * (p.R x ^ 2 * p.μ i x) := by
  have H : w.d x.1 ^ 2 * (w.a x.1 ^ 2) ^ i * (w.repaint p).μ i x =
      w.a x.1 ^ 2 * p.μ i x :=
    moment_scale (fun u => p.gas (x, u)) i (pow_pos (hw.a_pos _) _) (hw.d_ne _)
  rw [hw.same.R_eq, hw.same.μ_eq]
  change _ * ((w.d x.1 * p.R x) ^ 2 * _) = _
  rarith [H * (p.R x ^ 2)]

lemma D : (w.adjust p).D (w.tag x) = w.a x.1 ^ 2 * p.D x := by
  simpa only [Pulse.D, pow_zero, one_mul] using hw.moment_law p x 0

lemma C : (w.adjust p).C (w.tag x) = p.C x := by
  have e := hw.moment_law p x 1
  rw [pow_one] at e
  exact mul_left_cancel₀ (pow_ne_zero 2 (hw.a_ne _)) e

lemma U : (w.adjust p).U (w.tag x) = p.U x / w.a x.1 ^ 2 := by
  have e := hw.moment_law p x 2
  rw [pow_two (w.a x.1 ^ 2), mul_assoc] at e
  have ha := pow_ne_zero 2 (hw.a_ne x.1)
  rw [eq_div_iff ha, mul_comm]
  exact mul_left_cancel₀ ha e

lemma A : (w.adjust p).A (w.tag x) = p.A x := by
  rw [Pulse.A, hw.same.l_eq, hw.same.P_eq]
  simp only [repaint, Pulse.A]
  rarith [mul_inv_cancel₀ (hw.a_ne x.1) * (2 * p.l x * p.P x)]

/-! ## Regularity -/

lemma regular (h : p.Regular n x) : (w.adjust p).Regular n (w.tag x) := by
  let x' := w.tag x
  have e : w.old x' = x := hw.old_tag x
  have r : p.Regular n (w.old x') := e.symm ▸ h
  have o := hw.cd_old.contDiffAt (x := x')
  have a := hw.cd_a.contDiffAt.comp x' o.fst
  have a' := hw.cd_a'.contDiffAt.comp x' o.fst
  have d := hw.cd_d.contDiffAt.comp x' o.fst
  have ha : (w.a ∘ (fun y => (w.old y).1)) x' ≠ 0 := hw.a_ne _
  refine ⟨⟨?_, ?_, d.mul (r.cd_R.comp x' o), ?_, ?_⟩,
    a.mul (r.cd_l.comp x' o), (r.cd_P.comp x' o).div a ha⟩
  · have b' := hw.cd_b'.contDiffAt.comp x' o.fst
    have Y := (hw.cd_tag.contDiffAt.comp x' o).snd
    have num := ((r.cd_q.comp x' o).sub b').sub (Y.mul a')
    exact (num.div a ha).div a ha
  · exact ((r.cd_k.comp x' o).add (a'.div a ha)).div a ha
  · intro u
    have A := (a.comp (x', u) contDiffAt_fst).pow 2
    have s := (o.comp (x', u) contDiffAt_fst).prodMk (A.mul contDiffAt_snd)
    have g := (r.cd_gas _).comp (x', u) s
    exact (A.mul g).div (d.comp (f := Prod.fst) (x', u) contDiffAt_fst) (hw.d_ne _)
  · obtain ⟨Z, hZ⟩ := r.support
    have lim : ContinuousAt (fun y => Z / w.a (w.old y).1 ^ 2) x' :=
      continuousAt_const.div (a.continuousAt.pow _) (pow_ne_zero _ ha)
    obtain ⟨C, hC⟩ := exists_gt (Z / w.a (w.old x').1 ^ 2)
    refine ⟨C, ?_⟩
    filter_upwards [o.continuousAt.eventually hZ, lim.eventually (gt_mem_nhds hC)] with y hy hy'
    have s := hw.support hy
    rw [hw.tag_old] at s
    exact s.mono (le_of_lt hy')

/-! ## Covariance of the differential equations -/

lemma fwd_tag (x : ℝ × ℝ) (v z : ℝ) :
    Fwd w.tag x (v, z) (w.tag x)
      (w.a x.1 * v, (z - w.b' x.1 * v - (w.tag x).2 * (w.a' x.1 * v)) / w.a x.1) := by
  have t := (Fwd.self x (v, z)).fst
  exact (t.chain (hw.dσ _)).prod
    (((Fwd.self x (v, z)).snd.sub (t.chain (hw.db _))).div (t.chain (hw.da _)) (hw.a_ne _))

lemma fwd_old (hn : (n : ℕ∞ω) ≠ 0) {v v' : ℝ × ℝ}
    (h : Fwd w.tag x v (w.tag x) v') : Fwd w.old (w.tag x) v' x v := by
  have d := hw.cd_old.contDiffAt.differentiableAt (x := w.tag x) hn
  refine ⟨d, hw.old_tag x, ?_⟩
  have g := h.thenDo (Fwd.of_df d rfl)
  have g' := g.congr (g := fun t => t) (.of_forall fun y => (hw.old_tag y).symm)
  exact g'.fd.symm.trans (Fwd.self x v).fd

private lemma fwd_y (x : ℝ × ℝ) : Fwd w.tag x (0, 1) (w.tag x) (0, (w.a x.1)⁻¹) := by
  simpa only [mul_zero, sub_zero, one_div] using hw.fwd_tag x 0 1

variable (hn : (n : ℕ∞ω) ≠ 0)
include hn

private lemma dy_of {f : ℝ × ℝ → ℝ} {r dr c : ℝ}
    (h : Fwd f x (0, 1) r dr)
    (e : dr = (w.a x.1)⁻¹ * c) :
    Pulse.dy (fun y => f (w.old y)) (w.tag x) = c := by
  have g := (hw.fwd_old hn (hw.fwd_y x)).thenDo (h.gives e)
  have a := g.scale (w.a x.1)
  rw [Prod.smul_mk, smul_zero, smul_eq_mul, smul_eq_mul, mul_inv_cancel₀ (hw.a_ne _),
    mul_inv_cancel_left₀ (hw.a_ne _)] at a
  exact a.fd

private lemma along_of (r : p.Regular n x) (s : p.Along 1 x)
    (tr : let p' := w.adjust p
          let x' := w.tag x
          ∀ u, fderiv ℝ p'.gas (x', u) ((1, p'.q x' + u / 2), -2 * p'.k x' * u) =
            (1 + 2 * p'.k x') * p'.gas (x', u)) :
    (w.adjust p).Along 1 (w.tag x) := by
  have W (f : ℝ → ℝ) (hf : ContDiff ℝ n f) :=
    (Fwd.self x (0, 1)).fst.thenDo (Fwd.zero (hf.contDiffAt.differentiableAt hn))
  have A := W _ hw.cd_a
  have A' := W _ hw.cd_a'
  have ha := hw.a_ne x.1
  refine ⟨⟨?_, tr⟩, ?_, ?_, ?_, ?_⟩
  · have q := Fwd.of_df (r.cd_q.differentiableAt hn) s.dy_q
    have num := (q.sub (W _ hw.cd_b')).sub ((hw.fwd_y x).snd.mul A')
    rw [hw.same.k_eq]
    refine hw.dy_of hn ((num.div A ha).div A ha) ?_
    simp only [repaint, mul_zero, add_zero, sub_zero]
    rarith
  · have k := Fwd.of_df (r.cd_k.differentiableAt hn) s.dy_k
    rw [hw.A, hw.C]
    refine hw.dy_of hn ((k.add (A'.div A ha)).div A ha) ?_
    rarith
  · have R := Fwd.of_df (r.cd_R.differentiableAt hn) s.dy_R
    rw [hw.same.l_eq, hw.same.R_eq]
    refine hw.dy_of hn ((W _ hw.cd_d).mul R) ?_
    simp only [repaint]
    rarith [inv_mul_cancel₀ ha * (p.l x * w.d x.1 * p.R x)]
  · have l := Fwd.of_df (r.cd_l.differentiableAt hn) s.dy_l
    rw [hw.same.l_eq, hw.D]
    refine hw.dy_of hn (A.mul l) ?_
    simp only [repaint]
    rarith [inv_mul_cancel₀ ha * (w.a x.1 * (p.l x ^ 2 - p.D x))]
  · have P := Fwd.of_df (r.cd_P.differentiableAt hn) s.dy_P
    rw [hw.A, hw.C]
    refine hw.dy_of hn (P.div A ha) ?_
    rarith

omit hn in
/-- Tag sends `K` to a positive multiple of the new `K`; also with
the radial correction used by the transport equation. -/
lemma fwd_K_add (x : ℝ × ℝ) (p : Pulse) (z : ℝ) :
    Fwd w.tag x (1, p.q x + w.a x.1 ^ 2 * z) (w.tag x)
      (w.a x.1 • (1, (w.adjust p).q (w.tag x) + z)) := by
  refine (hw.fwd_tag x 1 _).gives ?_
  rw [hw.same.q_eq, Prod.smul_mk, smul_eq_mul, smul_eq_mul]
  simp only [repaint, mul_one]
  rw [mul_add, mul_div_cancel₀ _ (hw.a_ne _)]
  congr 1
  rarith [mul_inv_cancel₀ (hw.a_ne x.1) * (w.a x.1 * z)]

omit hn in
lemma fwd_K (x : ℝ × ℝ) (p : Pulse) :
    Fwd w.tag x (1, p.q x) (w.tag x) (w.a x.1 • (1, (w.adjust p).q (w.tag x))) := by
  simpa only [mul_zero, add_zero] using hw.fwd_K_add x p 0

private lemma K_of {f : ℝ × ℝ → ℝ} {r dr c : ℝ}
    (h : Fwd f x (1, p.q x) r dr) (e : dr = w.a x.1 * c) :
    (w.adjust p).K (fun y => f (w.old y)) (w.tag x) = c := by
  have v := ((hw.fwd_old hn (hw.fwd_K x p)).thenDo (h.gives e)).fd
  rw [map_smul, smul_eq_mul] at v
  exact mul_left_cancel₀ (hw.a_ne _) v

private lemma balances (r : p.Regular n x) (s : p.Balances 1 x) :
    (w.adjust p).Balances 1 (w.tag x) := by
  have t := (Fwd.self x (1, p.q x)).fst
  have A := t.thenDo (Fwd.of_deriv (hw.da _))
  have ha := hw.a_ne x.1
  constructor
  · have R := Fwd.of_df (r.cd_R.differentiableAt hn) s.K_R
    rw [hw.same.P_eq, hw.same.R_eq]
    refine hw.K_of hn ((t.thenDo (Fwd.of_deriv (hw.dd _))).mul R) ?_
    simp only [repaint]
    rarith [mul_inv_cancel₀ ha * (p.P x * w.d x.1 * p.R x)]
  · have l := Fwd.of_df (r.cd_l.differentiableAt hn) s.K_l
    rw [hw.same.k_eq, hw.same.l_eq, hw.A, hw.C]
    refine hw.K_of hn (A.mul l) ?_
    simp only [repaint]
    rw [← mul_assoc _ (w.a x.1) (p.l x), div_mul_cancel₀ _ ha]
    rarith [mul_inv_cancel₀ ha * (w.a' x.1 * p.l x)]
  · have P := Fwd.of_df (r.cd_P.differentiableAt hn) s.K_P
    rw [hw.same.k_eq, hw.same.P_eq, hw.U]
    refine hw.K_of hn (P.div A ha) ?_
    simp only [repaint]
    field_simp
    rarith

private lemma transport (r : p.Regular n x) (s : p.Law 1 x) (u : ℝ) :
    let p' := w.adjust p
    let y := w.tag x
    fderiv ℝ p'.gas (y, u) ((1, p'.q y + u / 2), -2 * p'.k y * u) =
      (1 + 2 * p'.k y) * p'.gas (y, u) := by
  let a := w.a x.1
  let y := w.tag x
  let q := (w.adjust p).q y
  -- a-scaled transport tangent has a simple vertical component
  let du := -2 * (p.k x + w.a' x.1 / a) * u
  let v := (a • ((1 : ℝ), q + u / 2), du)
  have ha : a ≠ 0 := hw.a_ne _
  have hd := hw.d_ne x.1
  have e : v = a • ((1, q + u / 2), -2 * (w.adjust p).k y * u) := by
    rw [Prod.smul_mk, smul_eq_mul, hw.same.k_eq]
    unfold v du a
    simp only [repaint]
    congr 1
    rarith [mul_inv_cancel₀ (hw.a_ne x.1) * ((p.k x + w.a' x.1 / w.a x.1) * u)]
  have yy := Fwd.self (y, u) v
  have xx := yy.fst.thenDo (hw.fwd_old hn (hw.fwd_K_add x p (u / 2)))
  have d := xx.fst.thenDo (Fwd.of_deriv (hw.dd _))
  have A := (xx.fst.thenDo (Fwd.of_deriv (hw.da _))).sq
  have b := xx.prod (A.mul yy.snd)
  have g := Fwd.of_df ((r.cd_gas _).differentiableAt hn) (s.transport (a ^ 2 * u))
  have b' := b.gives (dy' := ((1, p.q x + a ^ 2 * u / 2), -2 * p.k x * (a ^ 2 * u))) (by
    dsimp only [v, du, a]
    rw [mul_div_assoc]
    congr 1
    rarith [mul_inv_cancel₀ (hw.a_ne x.1) * (w.a x.1 * w.a' x.1 * u)])
  have f := (A.mul (b'.thenDo g)).div d hd
  have h : fderiv ℝ (w.adjust p).gas (y, u) v =
      a * ((1 + 2 * (w.adjust p).k y) * (w.adjust p).gas (y, u)) := by
    refine f.fd.trans ?_
    rw [hw.same.k_eq, hw.same.gas_eq]
    simp only [repaint, a]
    have ha' := hw.a_ne x.1
    field_simp
    rarith
  rw [e, map_smul, smul_eq_mul] at h
  exact mul_left_cancel₀ ha h

omit hn in
/-- Covariance of the radial system with time-dependent gauge parameters. -/
lemma solves (hn : n ≠ 0) (r : p.Regular n x) (s : p.Solves 1 x) :
    (w.adjust p).Solves 1 (w.tag x) := by
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  exact ⟨hw.along_of hn' r s.toAlong (fun u => hw.transport hn' r s.toLaw u),
    hw.balances hn' r s.toBalances⟩

end Good
end Dial

/-! ## Scalar filter

Exponential averaging of a trace with a constant final plateau.
-/

structure Echo (c d : ℝ → ℝ) : Prop where
  deriv (t : ℝ) : HasDerivAt d (d t - c t) t
  late : ∀ᶠ t in atTop, d t = c t

def echo (c : ℝ → ℝ) : ℝ → ℝ := Classical.epsilon (Echo c)

namespace Echo

variable {c d : ℝ → ℝ}

lemma make (hc : Continuous c) {B : ℝ} (hB : ∀ᶠ t in atTop, c t = B) :
    Echo c (echo c) := by
  obtain ⟨T, h⟩ := eventually_atTop.mp hB
  let f (u : ℝ) := (c u - B) / Real.exp u
  let I (t : ℝ) := ∫ u in T..t, f u
  have hf : Continuous f :=
    (hc.sub continuous_const).div Real.continuous_exp Real.exp_ne_zero
  apply Classical.epsilon_spec
  refine ⟨fun t => B - Real.exp t * I t, ?_, ?_⟩
  · intro t
    have di : HasDerivAt I (f t) t :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable ..)
        (hf.stronglyMeasurableAtFilter ..) hf.continuousAt
    refine ((hasDerivAt_const t B).sub ((Real.hasDerivAt_exp t).mul di)).congr_deriv ?_
    unfold f
    rw [mul_div_cancel₀ _ (Real.exp_ne_zero t)]
    rarith
  · filter_upwards [eventually_ge_atTop T] with t ht
    have he : I t = 0 := by
      have : I t = ∫ _ in T..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ht]
        intro u hu
        unfold f
        rw [h u hu.1, sub_self, zero_div]
      rw [this]
      simp
    rw [he, h t ht, mul_zero, sub_zero]

lemma neg (h : Echo c d) : Echo (fun t => -c t) (fun t => -d t) where
  deriv t := (h.deriv t).neg.congr_deriv (by rarith)
  late := h.late.mono fun _ e => congrArg Neg.neg e

lemma cd (h : Echo c d) {n : ℕ} (hc : ContDiff ℝ n c) : ContDiff ℝ n d := by
  have hd : Differentiable ℝ d := fun t => (h.deriv t).differentiableAt
  induction n with
  | zero => simpa only [Nat.cast_zero, contDiff_zero] using hd.continuous
  | succ n ih =>
    have l : (n : ℕ∞ω) ≤ (n.succ : ℕ∞ω) := by exact_mod_cast Nat.le_succ n
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨hd, fun e => ?_, ?_⟩
    · simp at e
    · rw [show _root_.deriv d = fun t => d t - c t from funext fun t => (h.deriv t).deriv]
      exact (ih (hc.of_le l)).sub (hc.of_le l)

lemma le (h : Echo c d) {f f' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (h0 : ∀ t, c t ≤ f t)
    (h1 : ∀ t, f' t ≤ f t - c t) (t) : d t ≤ f t := by
  have der (s) : HasDerivAt (fun x => Real.exp (-x) * (f x - d x))
      (Real.exp (-s) * (f' s - (f s - c s))) s := by
    refine (((hasDerivAt_id' s).neg.exp).mul ((hd s).sub (h.deriv s))).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.sub_apply]
    rarith
  have m := antitone_of_hasDerivAt_nonpos der (fun s =>
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (h1 s)))
  obtain ⟨u, e, hu⟩ := (h.late.and (eventually_ge_atTop t)).exists
  have z : 0 ≤ Real.exp (-u) * (f u - d u) := by
    rw [e]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (h0 u))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (z.trans (m hu)) (Real.exp_pos _))

lemma ge (h : Echo c d) {f f' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (h0 : ∀ t, f t ≤ c t)
    (h1 : ∀ t, f t - c t ≤ f' t) (t) : f t ≤ d t := by
  refine neg_le_neg_iff.mp (h.neg.le (f := fun x => -f x) (f' := fun x => -f' x)
    (fun s => (hd s).neg) (fun s => neg_le_neg (h0 s)) (fun s => ?_) t)
  rarith [h1 s]

lemma bounds (h : Echo c d) {l u : ℝ} (b : ∀ t, c t ∈ Icc l u) (t) : d t ∈ Icc l u :=
  ⟨h.ge (fun t => hasDerivAt_const t l) (fun t => (b t).1) (fun t => sub_nonpos.mpr (b t).1) t,
   h.le (fun t => hasDerivAt_const t u) (fun t => (b t).2) (fun t => sub_nonneg.mpr (b t).2) t⟩

lemma slow (h : Echo c d) {c' : ℝ → ℝ} (hd : ∀ t, HasDerivAt c (c' t) t)
    {ε : ℝ} (b : ∀ t, |c' t| ≤ ε) (t) : |d t - c t| ≤ ε := by
  have z := (abs_nonneg _).trans (b t)
  have lo := h.ge (fun s => (hd s).sub_const ε)
    (fun s => by rarith [z]) (fun s => by rarith [abs_le.mp (b s)]) t
  have hi := h.le (fun s => (hd s).add_const ε)
    (fun s => by rarith [z]) (fun s => by rarith [abs_le.mp (b s)]) t
  rw [abs_le]
  constructor <;> rarith [lo, hi]

end Echo

/-! ## The central normalization

We put a reference line at fixed radial coordinate `y₀` in a permanent
vacuum collar. Starting from zero Hawking mass on a final slice (in
applications there is a stationary final plateau), we propagate this condition
along the line and then throughout the collar. There `A = 1`, and
`R = β (b - y)` with `β = l R`, `b = y + 2 P` constant on each radial segment.
We choose `d` to be the exponential average of `β⁻¹`; the new `R` is then
the negative of the new radial coordinate, and the transformed collar is
exactly Minkowskian. We record explicit formulas for all gauge parameters
(including derivatives needed in the change of variables), involving only
low fields and one exponential average; in particular these formulas **do not**
require estimates on time derivatives in the raw gauge.
-/

namespace Loom

variable (p : Pulse)

/-- Vacuum solution at a collar point. -/
structure Dry (n : ℕ) (x : ℝ × ℝ) : Prop where
  order : n ≠ 0
  reg : p.Regular n x
  solves : p.Solves 1 x
  pos : p.Positive x
  gas : ∀ u, p.gas (x, u) = 0

def β (x : ℝ × ℝ) : ℝ := p.l x * p.R x

def b (x : ℝ × ℝ) : ℝ := x.2 + 2 * p.P x

def e (x : ℝ × ℝ) : ℝ := p.k x + 2 * p.P x

def j (x : ℝ × ℝ) : ℝ := p.q x - 2 * p.P x * (p.k x + p.P x)

private def mass (x : ℝ × ℝ) : ℝ := (1 - p.A x) / (Real.exp x.1 * p.R x)

variable (y₀ : ℝ)

def c (t : ℝ) : ℝ := (β p (t, y₀))⁻¹

def dial : Dial :=
  let d := echo (c p y₀)
  let a t := c p y₀ t / d t
  { d, a, a' := fun t => (a t - e p (t, y₀)) * a t,
    b := fun t => b p (t, y₀), b' := fun t => j p (t, y₀) }

/-- Hypotheses on the reference line only. -/
structure Post (n : ℕ) : Prop where
  dry : ∀ t, Dry p n (t, y₀)
  late : ∃ C, ∀ᶠ t in atTop, c p y₀ t = C
  bounded : ∃ L U, 0 < L ∧ ∀ t, c p y₀ t ∈ Icc L U
  slice : ∃ t, p.A (t, y₀) = 1

variable {p y₀} {n : ℕ} {x : ℝ × ℝ}

namespace Dry

variable (h : Dry p n x)
include h

lemma β_pos : 0 < β p x := mul_pos h.pos.l_pos h.pos.R_pos

private lemma one : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast h.order

private lemma mu (i) : p.μ i x = 0 := by simp [Pulse.μ, Pulse.moment, h.gas]

private lemma C : p.C x = 0 := by rw [Pulse.C, h.mu, mul_zero]
private lemma D : p.D x = 0 := by rw [Pulse.D, h.mu, mul_zero]
private lemma U : p.U x = 0 := by rw [Pulse.U, h.mu, mul_zero]

private lemma yq : Fwd p.q x (0, 1) (p.q x) (-p.k x) :=
  Fwd.of_df (h.reg.cd_q.differentiableAt h.one) h.solves.dy_q

private lemma yk : Fwd p.k x (0, 1) (p.k x) (-2 + 3 * p.A x) :=
  Fwd.of_df (h.reg.cd_k.differentiableAt h.one) (by
    have f := h.solves.dy_k
    rw [h.C, mul_zero, add_zero] at f
    exact f)

private lemma yl : Fwd p.l x (0, 1) (p.l x) (p.l x ^ 2) :=
  Fwd.of_df (h.reg.cd_l.differentiableAt h.one) (by
    have f := h.solves.dy_l
    rw [h.D, sub_zero] at f
    exact f)

private lemma yR : Fwd p.R x (0, 1) (p.R x) (-p.l x * p.R x) :=
  Fwd.of_df (h.reg.cd_R.differentiableAt h.one) h.solves.dy_R

private lemma yP : Fwd p.P x (0, 1) (p.P x) ((1 - 2 * p.A x) / 2) :=
  Fwd.of_df (h.reg.cd_P.differentiableAt h.one) (by
    have f := h.solves.dy_P
    rw [h.C, sub_zero] at f
    exact f)

private lemma Kl : Fwd p.l x (1, p.q x) (p.l x) (p.k x * p.l x - (1 - 2 * p.A x) / 2) :=
  Fwd.of_df (h.reg.cd_l.differentiableAt h.one) (by
    have f := h.solves.K_l
    rw [h.C, sub_zero] at f
    exact f)

private lemma KR : Fwd p.R x (1, p.q x) (p.R x) ((p.P x - 1) * p.R x) :=
  Fwd.of_df (h.reg.cd_R.differentiableAt h.one) h.solves.K_R

private lemma KP : Fwd p.P x (1, p.q x) (p.P x) (-p.k x * p.P x - p.P x ^ 2) :=
  Fwd.of_df (h.reg.cd_P.differentiableAt h.one) (by
    have f := h.solves.K_P
    rw [h.U, zero_div, add_zero] at f
    exact f)

private lemma den : Real.exp x.1 * p.R x ≠ 0 :=
  (mul_pos (Real.exp_pos _) h.pos.R_pos).ne'

private lemma mzero : mass p x = 0 ↔ p.A x = 1 := by
  rw [mass, div_eq_zero_iff, or_iff_left h.den, sub_eq_zero, eq_comm]

private lemma dm {v : ℝ × ℝ} {k : ℝ}
    (N : Fwd (fun x => 1 - p.A x) x v (1 - p.A x) (k * (1 - p.A x)))
    (D : Fwd (fun x => Real.exp x.1 * p.R x) x v
      (Real.exp x.1 * p.R x) (k * (Real.exp x.1 * p.R x))) :
    Fwd (mass p) x v (mass p x) 0 := by
  refine (N.div D h.den).gives ?_
  rw [mul_left_comm _ k, div_mul_cancel₀ _ h.den, sub_self, zero_div]

private lemma ym : Fwd (mass p) x (0, 1) (mass p x) 0 := by
  apply h.dm (k := -p.l x)
  · refine ((Fwd.const 1).sub (((Fwd.const 2).mul h.yl).mul h.yP)).gives ?_
    unfold Pulse.A
    rarith
  · exact ((Fwd.self x (0, 1)).fst.exp.mul h.yR).gives (by dsimp; rarith)

private lemma Km : Fwd (mass p) x (1, p.q x) (mass p x) 0 := by
  apply h.dm (k := p.P x)
  · refine ((Fwd.const 1).sub (((Fwd.const 2).mul h.Kl).mul h.KP)).gives ?_
    unfold Pulse.A
    rarith
  · exact ((Fwd.self x (1, p.q x)).fst.exp.mul h.KR).gives (by dsimp; rarith)

private lemma yβ : Fwd (β p) x (0, 1) (β p x) 0 :=
  (h.yl.mul h.yR).gives (by rarith)

private lemma Kβ (ha : p.A x = 1) :
    Fwd (β p) x (1, p.q x) (β p x) ((e p x - 1) * β p x) := by
  refine (h.Kl.mul h.KR).gives ?_
  rw [ha]
  unfold Pulse.A at ha
  unfold e β
  rarith [ha * p.R x]

private lemma yb (ha : p.A x = 1) : Fwd (b p) x (0, 1) (b p x) 0 :=
  ((Fwd.self x (0, 1)).snd.add ((Fwd.const 2).mul h.yP)).gives (by dsimp; rarith [ha])

private lemma Kb : Fwd (b p) x (1, p.q x) (b p x) (j p x) :=
  ((Fwd.self x (1, p.q x)).snd.add ((Fwd.const 2).mul h.KP)).gives (by dsimp [j]; rarith)

private lemma ye (ha : p.A x = 1) : Fwd (e p) x (0, 1) (e p x) 0 :=
  (h.yk.add ((Fwd.const 2).mul h.yP)).gives (by rarith [ha])

private lemma yj (ha : p.A x = 1) : Fwd (j p) x (0, 1) (j p x) 0 :=
  (h.yq.sub (((Fwd.const 2).mul h.yP).mul (h.yk.add h.yP))).gives (by rw [ha]; rarith)

end Dry

variable {t y : ℝ}

private lemma time {f : ℝ × ℝ → ℝ} {q u du : ℝ} (hy : Fwd f (t, y) (0, 1) u 0)
    (hk : Fwd f (t, y) (1, q) u du) :
    HasDerivAt (fun s => f (s, y)) du t := by
  refine (((Fwd.self t 1).prod (Fwd.const y)).thenDo (g := f) (z := u)
    ⟨hy.df, hy.eq, ?_⟩).deriv
  have e : ((1, 0) : ℝ × ℝ) = (1, q) - q • (0, 1) := by
    ext <;> simp
  rw [e, map_sub, map_smul, hy.fd, smul_zero, sub_zero, hk.fd]

private lemma const {f : ℝ → ℝ} {a b : ℝ} (h : ∀ z ∈ uIcc a b, HasDerivAt f 0 z) :
    f b = f a := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => 0) h
    (continuous_const.intervalIntegrable ..)
  simpa only [intervalIntegral.integral_zero, sub_eq_zero] using e.symm

private lemma across {f : ℝ × ℝ → ℝ}
    (h : ∀ z ∈ uIcc y₀ y, Fwd f (t, z) (0, 1) (f (t, z)) 0) :
    f (t, y) = f (t, y₀) :=
  const (f := fun z => f (t, z)) (fun z hz =>
    (((Fwd.const t).prod (Fwd.self z 1)).thenDo (h z hz)).deriv)

namespace Post

variable (h : Post p y₀ n)
include h

lemma A (t) : p.A (t, y₀) = 1 := by
  obtain ⟨s, hs⟩ := h.slice
  have e : mass p (t, y₀) = mass p (s, y₀) :=
    const (f := fun t => mass p (t, y₀)) (fun u _ => time (h.dry u).ym (h.dry u).Km)
  exact (h.dry t).mzero.mp (e.trans ((h.dry s).mzero.mpr hs))

lemma dc (t) : HasDerivAt (c p y₀) ((1 - e p (t, y₀)) * c p y₀ t) t := by
  have der := time (h.dry t).yβ ((h.dry t).Kβ (h.A t))
  have hn := (h.dry t).β_pos.ne'
  refine (der.inv hn).congr_deriv ?_
  unfold c
  field_simp
  rarith

lemma c_pos (t) : 0 < c p y₀ t := inv_pos.mpr (h.dry t).β_pos

lemma echo : Echo (c p y₀) (dial p y₀).d :=
  h.late.elim (fun _ => Echo.make (continuous_iff_continuousAt.mpr fun t =>
    (h.dc t).continuousAt))

lemma good : (dial p y₀).Good n := by
  let w := dial p y₀
  obtain ⟨L, U, pos, bd⟩ := h.bounded
  have bdd := h.echo.bounds bd
  have dpos (t) : 0 < w.d t := pos.trans_le (bdd t).1
  have ne (t) := (dpos t).ne'
  have cd {f : ℝ × ℝ → ℝ} (hf : ∀ t, ContDiffAt ℝ n f (t, y₀)) :
      ContDiff ℝ n (fun t => f (t, y₀)) :=
    contDiff_iff_contDiffAt.mpr fun t =>
      (hf t).comp (f := fun t => (t, y₀)) t (contDiffAt_id.prodMk contDiffAt_const)
  have l := cd (fun t => (h.dry t).reg.cd_l)
  have R := cd (fun t => (h.dry t).reg.cd_R)
  have P := cd (fun t => (h.dry t).reg.cd_P)
  have q := cd (fun t => (h.dry t).reg.cd_q)
  have k := cd (fun t => (h.dry t).reg.cd_k)
  have cc : ContDiff ℝ n (c p y₀) := (l.mul R).inv (fun t => (h.dry t).β_pos.ne')
  have cdd := h.echo.cd cc
  have ca : ContDiff ℝ n w.a := cc.div cdd ne
  have P2 := (contDiff_const (c := (2 : ℝ))).mul P
  refine ⟨dpos, fun t => div_pos (h.c_pos t) (dpos t), ⟨L, U, pos, bdd⟩, cdd, ca,
    contDiff_const.add P2, (ca.sub (k.add P2)).mul ca, q.sub (P2.mul (k.add P)),
    ?_, ?_, fun t => time ((h.dry t).yb (h.A t)) (h.dry t).Kb⟩
  · intro t
    refine (h.echo.deriv t).congr_deriv ?_
    change w.d t - c p y₀ t = (1 - c p y₀ t / w.d t) * w.d t
    rw [sub_mul, div_mul_cancel₀ _ (ne t), one_mul]
  · intro t
    have d : HasDerivAt w.d (w.d t - c p y₀ t) t := h.echo.deriv t
    refine ((h.dc t).div d (ne t)).congr_deriv ?_
    change _ = (c p y₀ t / w.d t - e p (t, y₀)) * (c p y₀ t / w.d t)
    have dn := ne t
    field_simp
    rarith

omit h in
private lemma paint {w : Dial} (hx : Dry p n x)
    (an : w.a x.1 ≠ 0)
    (ha : p.A x = 1)
    (hb : w.b x.1 = b p x) (hj : w.b' x.1 = j p x)
    (he : w.a' x.1 = (w.a x.1 - e p x) * w.a x.1)
    (hd : w.d x.1 * w.a x.1 * β p x = 1) :
    (w.repaint p).Same Pulse.flat x (w.tag x) := by
  have Y : (w.tag x).2 = -(2 * p.P x) / w.a x.1 := by simp [Dial.tag, hb, b]
  have Pn := hx.pos.P_pos.ne'
  unfold Pulse.A at ha
  constructor
  · simp only [Dial.repaint, hj, he, Pulse.flat, Y, e, j]
    field_simp
    rarith
  · simp only [Dial.repaint, he, Pulse.flat, Y, e]
    field_simp
    rarith
  · simp only [Dial.repaint, Pulse.flat, Y]
    field_simp
    unfold β at hd
    rarith [ha * (w.d x.1 * w.a x.1 * p.R x), hd * (2 * p.P x)]
  · simp only [Dial.repaint, Pulse.flat, Y]
    field_simp
    rarith [ha]
  · simp only [Dial.repaint, Pulse.flat, Y]
    rarith
  · simp [Dial.repaint, Pulse.flat, hx.gas]

lemma flat (hy : ∀ z ∈ uIcc y₀ y, Dry p n (t, z)) :
    let w := dial p y₀
    let x := w.tag (t, y)
    (w.adjust p).Same Pulse.flat x x := by
  have a : ∀ z ∈ uIcc y₀ y, p.A (t, z) = 1 := by
    intro z hz
    refine (hy z hz).mzero.mp ?_
    have m : mass p (t, z) = mass p (t, y₀) :=
      across fun v hv => (hy v (uIcc_subset_uIcc_left hz hv)).ym
    exact m.trans ((h.dry t).mzero.mpr (h.A t))
  intro w x
  refine h.good.same.trans (paint (hy y right_mem_uIcc) (h.good.a_ne _)
    (a y right_mem_uIcc) ?_ ?_ ?_ ?_)
  · exact (across (fun z hz => (hy z hz).yb (a z hz))).symm
  · exact (across (fun z hz => (hy z hz).yj (a z hz))).symm
  · rw [across (fun z hz => (hy z hz).ye (a z hz))]
    rfl
  · change w.d t * (c p y₀ t / w.d t) * β p (t, y) = 1
    have dne : w.d t ≠ 0 := h.good.d_ne t
    rw [across (fun z hz => (hy z hz).yβ), mul_div_cancel₀ _ dne]
    exact inv_mul_cancel₀ (h.dry t).β_pos.ne'

end Post
end Loom

/-! ## The scalar filter at an exponential face

We are interested in traces expressible as regular functions of
`exp (t/α)` with constant continuation to negative arguments. For the
central gauge we also need such control of the filtered trace. We
reduce this to regularity transfer for an elementary regular-singular
ODE, by differentiating.
-/

namespace Echo

private def Euler (α : ℝ) (g f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → HasDerivAt f ((α * f x + g x) / x) x

variable {α : ℝ} {g f : ℝ → ℝ}

private lemma fence {a b : ℝ} (hab : a ≤ b) {v v' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt v (v' x) x)
    (h : ∀ x ∈ Icc a b, 0 < v x → 0 < v' x) (hb : v b ≤ 0) : v a ≤ 0 := by
  obtain ⟨x, hx, mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (show ContinuousOn v _ from fun y hy => (hd y hy).continuousAt.continuousWithinAt)
  refine (mx (left_mem_Icc.mpr hab)).trans ?_
  obtain he | he := hx.2.eq_or_lt
  · exact he.symm ▸ hb
  by_contra! hx'
  have hs := (hd x hx).tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)
  have hm : ∀ᶠ y in 𝓝[>] x, y ∈ Ioc x b := Ioc_mem_nhdsGT he
  obtain ⟨y, hy, hxy⟩ := (hm.and (hs.eventually (lt_mem_nhds (h x hx hx')))).exists
  have lo : v x < v y := by
    change 0 < slope v x y at hxy
    rwa [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hy.1), sub_pos] at hxy
  exact lo.not_ge (mx (show y ∈ Icc a b from ⟨hx.1.trans hy.1.le, hy.2⟩))

private lemma Euler.upper (h : Euler α g f) (ha : 1 ≤ α)
    (hg : Tendsto g (𝓝 0) (𝓝 0)) (hf : ∀ x ≤ 0, f x = 0)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ x in 𝓝 0, f x < ε := by
  have lo : ∀ᶠ x in 𝓝 0, -(ε / 2) < g x := hg.eventually (lt_mem_nhds (by rarith [he]))
  obtain ⟨r, hr, lower⟩ := Metric.eventually_nhds_iff.mp lo
  let M := max (f (r / 2)) 0 / (r / 2)
  have hb := half_pos hr
  have hM : 0 ≤ M := div_nonneg (le_max_right _ _) hb.le
  have lim : ContinuousAt (fun x => M * x) 0 :=
    continuousAt_const.mul continuousAt_id
  filter_upwards [gt_mem_nhds hb, lim.eventually
    (gt_mem_nhds (show M * 0 < ε / 2 by rarith [he]))] with x hx hx'
  change x < r / 2 at hx
  change M * x < ε / 2 at hx'
  obtain hx0 | hx0 := le_or_gt x 0
  · rw [hf x hx0]; exact he
  suffices f x - M * x - ε / 2 ≤ 0 by rarith [this, hx']
  have hd (y) (hy : y ∈ Icc x (r / 2)) :
      HasDerivAt (fun y => f y - M * y - ε / 2) ((α * f y + g y) / y - M) y :=
    (((h y (hx0.trans_le hy.1)).sub ((hasDerivAt_id' y).const_mul M)).sub_const _).congr_deriv
      (by rarith)
  refine fence hx.le hd ?_ ?_
  · intro y hy hp
    have p := hx0.trans_le hy.1
    have l : -(ε / 2) < g y :=
      lower (by rw [Real.dist_eq, sub_zero, abs_of_pos p]; rarith [hy.2, hr])
    have z : 0 < f y := by rarith [hp, hM * p, he]
    rw [sub_pos, lt_div_iff₀ p]
    rarith [ha * z, hp, l]
  · unfold M
    rw [div_mul_cancel₀ _ hb.ne']
    rarith [le_max_left (f (r / 2)) 0, he]

private lemma neg_deriv (hf : ∀ x ≤ 0, f x = 0)
    {x : ℝ} (hx : x < 0) : HasDerivAt f 0 x := by
  refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hx] with y hy using hf y (le_of_lt hy)

private lemma Euler.cont (h : Euler α g f) (ha : 1 ≤ α)
    (hg : Tendsto g (𝓝 0) (𝓝 0)) (hf : ∀ x ≤ 0, f x = 0) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain hx | rfl | hx := lt_trichotomy x 0
  · exact (neg_deriv hf hx).continuousAt
  · have h' : Euler α (fun x => -g x) (fun x => -f x) := fun x hx =>
      (h x hx).neg.congr_deriv (by rarith)
    have hg' := hg.neg
    rw [neg_zero] at hg'
    rw [ContinuousAt, hf _ le_rfl, tendsto_order]
    refine ⟨?_, fun _ => h.upper ha hg hf⟩
    intro ε he
    exact (h'.upper ha hg' (fun x hx => by rw [hf x hx, neg_zero]) (neg_pos.mpr he)).mono
      (fun _ => neg_lt_neg_iff.mp)
  · exact (h x hx).continuousAt

private lemma Euler.cd {n : ℕ} (h : Euler α g f)
    (ha : n + (1 : ℝ) ≤ α) (cg : ContDiff ℝ n g)
    (hg : ∀ x ≤ 0, g x = 0) (hf : ∀ x ≤ 0, f x = 0) : ContDiff ℝ n f := by
  induction n generalizing α g f with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    have t := cg.continuous.tendsto 0
    rw [hg _ le_rfl] at t
    exact h.cont (by simpa using ha) t hf
  | succ n ih =>
    rw [Nat.cast_succ] at ha
    have an : α ≠ 0 := ne_of_gt (by rarith [ha, Nat.cast_nonneg (α := ℝ) n])
    rw [Nat.cast_succ, contDiff_succ_iff_deriv] at cg ⊢
    let g' := _root_.deriv g
    have dg (x) : HasDerivAt g (g' x) x := (cg.1 x).hasDerivAt
    have cg' : ContDiff ℝ n g' := cg.2.2
    have hg' (x) (hx : x ≤ 0) : g' x = 0 := by
      have t := (cg'.continuous.tendsto x).mono_left (nhdsWithin_le_nhds (s := Iio x))
      refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (neg_deriv hg (lt_of_lt_of_le hy hx)).unique (dg y)
    let d (x) := (α * f x + g x) / x
    have hd (x) (hx : x ≤ 0) : d x = 0 := by
      unfold d
      rw [hf x hx, hg x hx, mul_zero, add_zero, zero_div]
    have h' : Euler (α - 1) g' d := by
      intro x hx
      refine ((((h x hx).const_mul α).add (dg x)).div (hasDerivAt_id' x) hx.ne').congr_deriv ?_
      dsimp [d]
      field_simp
      rarith
    have cd' := ih h' (by rarith [ha]) cg' hg' hd
    have df (x) : HasDerivAt f (d x) x := by
      obtain hx | rfl | hx := lt_trichotomy x 0
      · rw [hd x hx.le]; exact neg_deriv hf hx
      · have td := (cd'.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
        have t := (td.sub (dg 0).tendsto_slope).div_const α
        rw [hd _ le_rfl, hg' _ le_rfl, sub_zero, zero_div] at t
        rw [hd _ le_rfl, hasDerivAt_iff_tendsto_slope]
        refine t.congr (fun x => ?_)
        rw [slope_def_field, slope_def_field, hg _ le_rfl, hf _ le_rfl, div_eq_iff an]
        unfold d
        rarith
      · exact h x hx
    rw [show _root_.deriv f = d from funext fun x => (df x).deriv]
    exact ⟨fun x => (df x).differentiableAt, fun e => by simp at e, cd'⟩

/-- Adjoining a constant face as a function of the exponential scale. -/
def face (α C : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then f (α * Real.log x) else C

private lemma face_pos (α C : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    face α C f =ᶠ[𝓝 x] fun y => f (α * Real.log y) := by
  filter_upwards [lt_mem_nhds hx] with y hy
  exact ite_eq_left hy

lemma cd_face {c d : ℝ → ℝ} {C : ℝ} {n : ℕ} (h : Echo c d)
    (ha : n + (1 : ℝ) ≤ α) (hc : ContDiff ℝ n (face α C c)) :
    ContDiff ℝ n (face α C d) := by
  let g (x : ℝ) := α * (C - face α C c x)
  let f (x : ℝ) := face α C d x - C
  have e : Euler α g f := by
    intro x hx
    have hd := ((h.deriv _).comp x ((Real.hasDerivAt_log hx.ne').const_mul α)).congr_of_eventuallyEq
      (face_pos α C d hx)
    refine (hd.sub_const C).congr_deriv ?_
    simp only [f, g, face, ite_eq_left hx]
    rarith
  have cf := e.cd ha (contDiff_const.mul (contDiff_const.sub hc))
    (fun x hx => by simp [g, face, hx.not_gt])
    (fun x hx => by simp [f, face, hx.not_gt])
  rw [show face α C d = (fun x => f x + C) from funext fun _ => (sub_add_cancel _ _).symm]
  exact cf.add contDiff_const

end Echo

/-! ## A companion compactification lemma for the input traces

To produce the needed traces we have exponential estimates on jets
on translates in an early-time direction. Choosing the exponential
scale sufficiently slow gives joint smoothness in the scale and
the translated variables. We include the criterion (`Face.extend`)
in an abstract form.
-/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Face

private def loc (e : E) (x : ℝ × E) : E := x.2 + Real.log x.1 • e

private def aux (e : E) (f : E → F) (k : ℕ) (x : ℝ × E) : F :=
  if 0 < x.1 then (x.1 ^ k)⁻¹ • f (loc e x) else 0

variable {e : E} {f : E → F} {k : ℕ} {x : ℝ × E}

private def jet (e : E) (f : E → F) (k : ℕ) (x : ℝ × E) : ℝ × E →L[ℝ] F :=
  (aux e (fderiv ℝ f) (k + 1) x).comp (x.1 • ContinuousLinearMap.snd ℝ ℝ E
      + (ContinuousLinearMap.fst ℝ ℝ E).smulRight e)
    + (ContinuousLinearMap.fst ℝ ℝ E).smulRight ((-(k : ℝ)) • aux e f (k + 1) x)

private lemma dw (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s => (s ^ k)⁻¹) ((-(k : ℝ)) * (t ^ (k + 1))⁻¹) t := by
  have d := hasDerivAt_zpow (-(k : ℤ)) t (.inl ht)
  rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by omega] at d
  simp only [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast] at d
  exact d

private lemma dpos (hx : 0 < x.1) (hf : DifferentiableAt ℝ f (loc e x)) (v : ℝ × E) :
    Fwd (aux e f k) x v (aux e f k x) (jet e f k x v) := by
  let v' := x.1 • v.2 + v.1 • e
  have y : Fwd (loc e) x v (loc e x) (x.1⁻¹ • v') := by
    have s := Fwd.self x v
    refine (s.snd.add ((s.fst.log hx.ne').smul (Fwd.const e))).gives ?_
    unfold v'
    rw [smul_add, inv_smul_smul₀ hx.ne', smul_smul, smul_zero, zero_add]
  have he : aux e f k =ᶠ[𝓝 x] fun z => (z.1 ^ k)⁻¹ • f (loc e z) := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hx)] with z hz using ite_eq_left hz
  rw [he.self_of_nhds]
  refine (((Fwd.self x v).fst.chain (dw k hx.ne')).smul
    (y.thenDo (Fwd.of_df hf rfl))).congr he |>.gives ?_
  simp only [jet, aux, ite_eq_left hx, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [map_smul, smul_smul, smul_smul, smul_smul, ← mul_inv, ← pow_succ]
  rw [mul_comm _ v.1, ← mul_assoc v.1]
  rfl

private lemma dnonpos (hx : x.1 ≤ 0)
    (hb : ∀ᶠ z in 𝓝 x, 0 < z.1 → ‖f (loc e z)‖ ≤ z.1 ^ (k + 2)) :
    HasFDerivAt (aux e f k) (jet e f k x) x := by
  have j : jet e f k x = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    simp [jet, aux, hx.not_gt]
  rw [j, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  filter_upwards [hb, continuousAt_fst.eventually (gt_mem_nhds (hx.trans_lt he))] with z b h
  simp only [aux, ite_eq_right hx.not_gt, sub_zero, zero_apply]
  split
  next hz =>
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (pow_pos hz _)).le]
    have v : z.1 ≤ ‖z - x‖ := by
      have l : ‖(z - x).1‖ ≤ ‖z - x‖ := le_max_left _ _
      rw [Prod.fst_sub, Real.norm_eq_abs] at l
      rarith [abs_le.mp l, hx]
    rw [inv_mul_le_iff₀ (pow_pos hz _)]
    refine (b hz).trans ?_
    rw [pow_add, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (le_of_lt h) v hz.le he.le) (pow_nonneg hz.le _)
  next => rw [norm_zero]; exact mul_nonneg he.le (norm_nonneg _)

private lemma ev_d {n : ℕ}
    (h : ∀ᶠ z in 𝓝 x, 0 < z.1 → z.1 ≤ 1 ∧ ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) f (loc e z) ∧
      ∀ i ≤ n, ‖iteratedFDeriv ℝ i f (loc e z)‖ ≤ z.1 ^ (n + k + 2)) :
    ∀ᶠ z in 𝓝 x, HasFDerivAt (aux e f k) (jet e f k z) z := by
  filter_upwards [h, h.eventually_nhds] with z hz l
  obtain p | p := lt_or_ge 0 z.1
  · have d := dpos (k := k) p ((hz p).2.1.differentiableAt (by simp))
    rw [← ContinuousLinearMap.ext (fun v => (d v).fd)]
    exact (d 0).df.hasFDerivAt
  · refine dnonpos p ?_
    filter_upwards [l] with w hw q
    obtain ⟨b, -, g⟩ := hw q
    have v := g 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at v
    exact v.trans (pow_le_pow_of_le_one q.le b (by omega))

private lemma smooth {n : ℕ}
    (h : ∀ᶠ z in 𝓝 x, 0 < z.1 → z.1 ≤ 1 ∧ ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) f (loc e z) ∧
      ∀ i ≤ n, ‖iteratedFDeriv ℝ i f (loc e z)‖ ≤ z.1 ^ (n + k + 2)) :
    ContDiffAt ℝ n (aux e f k) x := by
  induction n generalizing F k with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨_, ev_d h, fun z hz => hz.continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨_, ⟨_, ev_d h, fun _ d => d⟩, ?_⟩
    rw [show n.succ + k = n + (k + 1) by omega] at h
    have sy : ContDiffAt ℝ n (aux e f (k + 1)) x :=
      ih (h.mono fun z hz p =>
        let ⟨b, c, g⟩ := hz p
        ⟨b, c.of_le (Nat.cast_le.mpr (by omega)), fun i hi => g i (by omega)⟩)
    have sd : ContDiffAt ℝ n (aux e (fderiv ℝ f) (k + 1)) x := by
      apply ih
      filter_upwards [h] with z hz p
      obtain ⟨b, c, g⟩ := hz p
      refine ⟨b, c.fderiv_right (by simp), fun i hi => ?_⟩
      rw [norm_iteratedFDeriv_fderiv]
      exact g _ (by omega)
    exact (sd.clm_comp ((contDiffAt_fst.smul contDiffAt_const).add contDiffAt_const)).add
      (contDiffAt_const.smulRight (contDiffAt_const.smul sy))

/-- Smooth extension at an exponential face of translations. Estimate
the input jet error against the indicated power of the scale on one
neighborhood. The stationary limit `g` should be invariant in the
translation direction `e`. -/
lemma extend {x : E} {g : E → F} {n : ℕ} (stat : ∀ z t, g (z + (t : ℝ) • e) = g z)
    (cg : ContDiffAt ℝ n g x)
    (h : ∀ᶠ u : ℝ × E in 𝓝 (0, x), 0 < u.1 →
      let z := u.2 + Real.log u.1 • e
      ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) f z ∧ ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) g z ∧
      ∀ i ≤ n, ‖iteratedFDeriv ℝ i f z - iteratedFDeriv ℝ i g z‖ ≤ u.1 ^ (n + 2)) :
    ContDiffAt ℝ n
      (fun u : ℝ × E => if 0 < u.1 then f (u.2 + Real.log u.1 • e) else g u.2) (0, x) := by
  have d : ContDiffAt ℝ n (aux e (f - g) 0) (0, x) := by
    apply smooth
    filter_upwards [h, continuousAt_fst.eventually (gt_mem_nhds zero_lt_one)] with u hu h1 hp
    obtain ⟨cf, cg, b⟩ := hu hp
    refine ⟨le_of_lt h1, cf.sub cg, fun i hi => ?_⟩
    have l : (i : ℕ∞ω) ≤ ((n + 1 : ℕ) : ℕ∞ω) := Nat.cast_le.mpr (by omega)
    unfold loc
    rw [iteratedFDeriv_sub_apply (cf.of_le l) (cg.of_le l)]
    exact b i hi
  refine (d.add (cg.comp (0, x) contDiffAt_snd)).congr_of_eventuallyEq (.of_forall fun u => ?_)
  by_cases p : 0 < u.1 <;> simp [aux, p, loc, stat]

end Face

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage
