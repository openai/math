module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameStatement
public import OAI.Analysis.IncompressibleFlow.Cubature.DiffusionStretching
import OAI.Analysis.Calculus.RightDerivative.Calculus
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.VectorCalculus.Identities
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.Calculus.JetBounds.Pointwise
import OAI.Analysis.Calculus.JetBounds.CompositionDifference

/-!
# Vorticity equation in a gliding frame

Used for the local step estimate of IV and its difference version
in V. On a single step, advance the frame at constant boost. The
actual vorticity equation then gives an Euler update, to sufficient
accuracy for residual renewal.

We work with time derivatives from the left, as supplied by the GH
interface.
-/

open OAI.Analysis.Calculus
open JetBounds RightDerivative OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.StableCascade.SlotFrame

open Analysis.IncompressibleFlow.Cubature Set
open scoped Analysis.VectorCalculus.FastVector

/-! ## Equation and translation -/

/-- Reverse-time version of `Calculus.RightDerivative.HasDerivR.increment`. -/
public theorem increment_left {M : ℝ} {f : ℝ → R3} {v : R3}
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioc 0 1, ∃ d, HasDerivWithinAt f d (Iic t) t ∧ ‖d - v‖ ≤ M) :
    ‖f 1 - f 0 - v‖ ≤ M := by
  choose! d hd hb using hd
  have hin : MapsTo (Neg.neg : ℝ → ℝ) (Ico (-1) 0) (Ioc 0 1) :=
    fun _ ht => ⟨neg_pos.mpr ht.2, neg_le.mpr ht.1⟩
  have g : HasDerivR (fun t => -f (-t)) (fun t => d (-t)) (Icc (-1) 0) := by
    refine .of_right ((hc.comp' continuous_neg.continuousOn
      (fun _ ht => ⟨neg_nonneg.mpr ht.2, neg_le.mpr ht.1⟩)).neg) ?_
    intro t ht
    simpa using! ((hd (-t) (hin ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt
      (s := Ici t) (fun _ hs => neg_le_neg (mem_Ici.mp hs))).neg
  simpa only [neg_zero, neg_neg, neg_sub_neg, zero_sub, one_smul, mul_one] using
    g.increment (by norm_num) (fun _ ht => hb _ (hin ht))

/-- Approximate vorticity equation at one point. -/
@[expose] public def Equation (ν h ε : ℝ) (w : ℝ → R3 → R3) (x : R3) : Prop :=
  ContinuousOn (fun t => curl (w t) x) (Icc 0 1) ∧
    ∀ t ∈ Ioc 0 1, ∃ r, HasDerivWithinAt (fun s => curl (w s) x) r (Iic t) t ∧
      ‖r - h • rate ν (w t) (curl (w t)) x‖ ≤ ε * h

/-- Observe a step's static velocity `w` in a frame moving with
velocity `a`, at fractional time `t` on a step of duration `h`. Units are those of the
slot; the boost is held constant
throughout this step. -/
@[expose] public def glide (h : ℝ) (w : ℝ → R3 → R3) (a : R3) (t : ℝ) : R3 → R3 :=
  fun x => w t (t • h • a + x) - a

variable {M ν h ε τ : ℝ} {w : ℝ → R3 → R3} {a x : R3}

public lemma curl_glide (h : ℝ) (w : ℝ → R3 → R3) (a : R3) (t : ℝ) :
    curl (glide h w a t) = fun x => curl (w t) (t • h • a + x) := by
  unfold glide
  rw [Frame.curl_sub_const]
  exact funext fun x => curl_op.comp_add_left (w t) (t • h • a) x

lemma rate_glide (t : ℝ) :
    rate ν (glide h w a t) (curl (glide h w a t)) x =
      rate ν (w t) (curl (w t)) (t • h • a + x) +
        fderiv ℝ (curl (w t)) (t • h • a + x) a := by
  rw [curl_glide]
  unfold glide
  rw [rate, rate, coordLaplacian_comp_add_left,
    fderiv_sub_const, fderiv_comp_add_left, fderiv_comp_add_left, map_sub]
  abel

/-- Static measurements across one slice. `ε` prices the defect
in the vorticity equation itself, `τ` controls changes over a
step (e.g., a bound on step duration). -/
public structure Slice (M ν h ε τ : ℝ) (w : ℝ → R3 → R3) (a x : R3) : Prop where
  large : 100 ≤ M
  visc : ν ∈ Icc 0 M
  nonneg : 0 ≤ h
  small : h * M ^ 3 ≤ 1
  short : h ≤ τ
  boost : ‖a‖ ≤ M / 32
  smooth : ∀ t ∈ Icc 0 1, Differentiable ℝ (w t)
  jet : ∀ t ∈ Icc 0 1, JetBoundOn 4 1 1 (w t) (Metric.closedBall x (1 / M)) (M / 32)
  diff : ∀ t ∈ Icc 0 1, JetBoundAt 3 1 1 (w t - w 0) x (M / 32 * τ)
  pde : ∀ y, Equation ν h ε w y

/-- Local translation difference, from one extra derivative. -/
public theorem translate_diff {A r : ℝ} {f : R3 → R3}
    (hj : JetBoundOn 4 1 1 f (Metric.closedBall x r) A) {y z : R3}
    (hy : y + x ∈ Metric.closedBall x r) (hz : z + x ∈ Metric.closedBall x r) :
    JetBoundAt 3 1 1 (fun s => f (y + s) - f (z + s)) x (4 * A * ‖y - z‖) := by
  have sy := ((hj _ hy).shift.order (by decide : 3 ≤ 4)).smooth
  have sz := ((hj _ hz).shift.order (by decide : 3 ≤ 4)).smooth
  refine ⟨sy.sub sz, ?_⟩
  rw [← djet_eq_sub sy sz, djet_shift]
  have h := (hj.subset ((convex_closedBall ..).segment_subset hz hy)).djet_mean zero_lt_one
  rw [dist_add_right, dist_eq_norm] at h
  norm_num at h
  exact h

/-- Curl jet charge, an often-used order. -/
public theorem curl_jet {A : ℝ} {f : R3 → R3} (hj : JetBoundAt 3 1 1 f x A) :
    JetBoundAt 2 1 1 (curl f) x (9 * A) := by
  have h := hj.curl zero_lt_one
  norm_num at h
  exact h

public theorem curl_sub {f g : R3 → R3} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) : curl (f - g) = curl f - curl g :=
  funext fun x => curl_op.sub_pi (hf x) (hg x)

/-! ## Glide estimates -/

namespace Slice

variable (H : Slice M ν h ε τ w a x)
include H

lemma shift_open {t : ℝ} (ht : t ∈ Icc 0 1) : t • h • a + x ∈ Metric.ball x (1 / M) := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
  pay [ht.1, ht.2, H.nonneg, H.boost, H.large, H.small]

public lemma shift {t : ℝ} (ht : t ∈ Icc 0 1) :
    t • h • a + x ∈ Metric.closedBall x (1 / M) :=
  Metric.ball_subset_closedBall (H.shift_open ht)

public lemma center : x ∈ Metric.closedBall x (1 / M) :=
  Metric.mem_closedBall_self (by pay [H.large])

lemma cx :
    JointSpatial.SpatialContDiffOn 1 (fun t => curl (w t)) (Icc 0 1 ×ˢ Metric.ball x (1 / M)) := by
  suffices JointSpatial.SpatialContDiffOn (1 : ℕ) (fun t => curl (w t)) (Icc 0 1 ×ˢ Metric.ball x (1 / M)) by
    simpa
  exact SpatialContDiffOn.of_pointwise Metric.isOpen_ball zero_lt_one
    (fun t ht _ hy => curl_jet
      ((H.jet t ht _ (Metric.ball_subset_closedBall hy)).order (by decide)))
    (fun y _ => (H.pde y).1)

/-- Vorticity equation follows us into the gliding frame. -/
public lemma equation : Equation ν h ε (glide h w a) x := by
  let g := fun t : ℝ => t • h • a + x
  have hd t : HasDerivAt g (h • a) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (h • a)).add_const x
  constructor
  · simp only [curl_glide]
    have hc := H.cx.continuousOn.comp'
      (continuousOn_id.prodMk (show ContinuousOn g (Icc 0 1) from
        fun t _ => (hd t).continuousAt.continuousWithinAt))
      (fun _ ht => ⟨ht, H.shift_open ht⟩)
    exact hc
  intro t ht
  obtain ⟨r, hr, herr⟩ := (H.pde (g t)).2 t ht
  have ht' : t ∈ Icc 0 1 := ⟨ht.1.le, ht.2⟩
  have hx : Icc 0 1 ∈ nhdsWithin t (Iic t) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.1)]
      with s hs hs0 using ⟨hs0.le, le_trans hs ht.2⟩
  have dc := H.cx.chain (g := g) ht' (Metric.isOpen_ball.mem_nhds (H.shift_open ht'))
    hx (hd t).hasDerivWithinAt hr
  simp only [↓rate_glide, curl_glide]
  exact ⟨_, dc, by rw [map_smul, smul_add, add_sub_add_right_eq_sub]; exact herr⟩

public lemma regular {t : ℝ} (ht : t ∈ Icc 0 1) : Differentiable ℝ (glide h w a t) :=
  ((H.smooth _ ht).comp (differentiable_const _ |>.add differentiable_id)).sub_const _

public lemma moving {t : ℝ} (ht : t ∈ Icc 0 1) :
    JetBoundAt 3 1 1 (glide h w a t) x M :=
  (((H.jet _ ht _ (H.shift ht)).shift.order (by decide)).sub (.const _)).weaken
    (by pay [H.large, H.boost])

/-- Price temporal change in the gliding frame: to static
temporal change we add a translation difference. -/
public lemma increment {t : ℝ} (ht : t ∈ Icc 0 1) :
    JetBoundAt 3 1 1 (glide h w a t - glide h w a 0) x (M ^ 2 * τ) := by
  have hj := translate_diff (H.jet t ht) (H.shift ht) (H.shift unitInterval.zero_mem)
  simp only [zero_smul, zero_add, sub_zero] at hj
  have eq : glide h w a t - glide h w a 0 =
      fun s => (w t (t • h • a + s) - w t s) + (w t - w 0) s := by
    ext1
    simp [glide]
  rw [eq]
  exact (hj.add (H.diff t ht)).weaken (by pay [ht.1, ht.2, H.nonneg, H.short, H.large, H.boost])

/-- Small variation of the instantaneous rate over the step. -/
public lemma rate_change {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖rate ν (glide h w a t) (curl (glide h w a t)) x -
      rate ν (glide h w a 0) (curl (glide h w a 0)) x‖ ≤ M ^ 5 * τ := by
  have de := curl_jet (H.increment ht)
  rw [curl_sub (H.regular ht) (H.regular unitInterval.zero_mem)] at de
  refine (rate_lip ν ((H.moving ht).order (by decide))
    (curl_jet (H.moving unitInterval.zero_mem)) ((H.increment ht).order (by decide)) de).trans ?_
  pay [H.large, H.visc.1, H.visc.2, H.nonneg, H.short]

public lemma time :
    ‖defect ν h (glide h w a 0) (curl (glide h w a 0)) (curl (glide h w a 1)) x‖ ≤
      (ε + M ^ 5 * τ) * h := by
  apply increment_left H.equation.1
  intro t ht
  obtain ⟨r, hr, herr⟩ := H.equation.2 t ht
  refine ⟨r, hr, (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add herr le_rfl).trans ?_)⟩
  rw [add_mul, Pi.smul_apply, ← smul_sub, norm_smul_of_nonneg H.nonneg, mul_comm h]
  gcongr
  · exact H.nonneg
  · exact H.rate_change ⟨ht.1.le, ht.2⟩

end Slice

end OAI.MathematicalPhysics.NavierStokes.StableCascade.SlotFrame
