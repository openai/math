module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox.ThirdRibbonTubeAim

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensSwing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrames
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCholesky
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Aligning the frame; frozen bend

Entrance geometry for the planner.
We have constructed the aiming chart; now establish exact identities
and show we can lock onto the design frame at the entrance.

First the identities, without scale estimates (notation inside `DraftPlan.Context`):
* Some screen algebra, including projection in a null frame.
* At a `Lit` point of the aiming chart (`Aim` estimates will give a
  whole halo of such points): front differential dual to minus affine
  generator. With velocity of nonzero pitch, lifted screen
  perpendicular to both. The screen we actually use also applies
  a fixed basis change `O`.
* Entry frame `beam`. `O` aligns its screen by projection and
  Gram–Schmidt. `Spark` setup for successful alignment.
* Frozen bend: `shape`, `nose`. Frame obtained by turning `beam`.
  Its velocity responds just to the veer on its screen (`motion`).

Then estimates including comparison (recall `Twin`: shutter precision):
* `Couple`: position/velocity plots, for composing screen quantities.
* `Accept`: with the full bid hypotheses of the planner.
  Comparison via a snapped leg (`Snap`), first the null pair, thus
  also projection and Gram data; hence alignment succeeds. Full frame
  comparison `beam_snap` and `shadow`. Thus frozen bend matches
  design too (`fan_snap`, `icon_fan`).
* `Couple.send` and other estimates, toward the ODE in the next file.

* `J` Jacobian of `endpoint` (aiming into master); `G` metric in master
  evaluated along `endpoint`. `null` generator there.
* `start` entrance in aiming chart; `k0` master incident null velocity;
  `a0` pitch there.
* `screen` lifted; `orient` including `O`. `chairs` and (here)
  `seat` these screens at entrance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate FastAdditive SpaceMemo
open scoped Dominance

open Ribbon DraftPlan Deck Set Filter Function Topology
open DraftPlan.Context (color)

attribute [local fun_prop] contDiff_ixt

/-! ## Screen algebra -/

@[expose] def orthogonal (O : Mat 2) := O.tp.mm O = Mat.one 2

section
variable {g : Mat 4} {e : Mat 4 2} {v k j : X 4} {O : Mat 2}

lemma panel_zero : (panel k e j).tp 0 = k := rfl
lemma panel_last : (panel k e j).tp 3 = j := rfl
lemma panel_tx (i) : (panel k e j).tp (tx i) = e.tp i := ixt_tx k e.tp j i

lemma bil_mv (e : Mat 4 2) (g : Mat 4) (v) (b : X 2) :
    g.bil v (e.mv b) = b ⬝ᵥ (fun i => g.bil v (e.tp i)) := by
  rw [Mat.bil_eq_dot, ← Mat.mm_mv, ← Mat.dot_tp_mv]
  refine congrArg _ (funext fun i => ?_)
  rw [Mat.bil_eq_dot, dotProduct_comm]
  rfl

lemma bil_mv_zero (hb : ∀ i, g.bil v (e.tp i) = 0) (b : X 2) : g.bil v (e.mv b) = 0 := by
  simp [bil_mv, dotProduct, hb]

lemma orthogonal_iff : orthogonal O ↔ (Mat.one 2).pull O = Mat.one 2 := by
  simp only [orthogonal, Mat.pull, Mat.one_mm]

lemma turn_square (he : Square g e) (ho : orthogonal O) :
    Square g (e.mm O) := by
  rw [square_iff, Mat.pull_mm, square_iff.mp he, orthogonal_iff.mp ho]

lemma panel_frame (hg : g.Symm) (he : Square g e)
    (hk : ∀ i, g.bil k (e.tp i) = 0) (hj : ∀ i, g.bil j (e.tp i) = 0)
    (hp : g.bil k j = 1) (hk0 : g.bil k k = 0) (hj0 : g.bil j j = 0) :
    NullFrame g (panel k e j) := by
  funext a b
  rw [pull_via_tp]
  have hk' i := (hg.bil _ _).trans (hk i)
  have hj' i := (hg.bil _ _).trans (hj i)
  have hp' := (hg.bil _ _).trans hp
  unfold Square at he
  cases a using tx_cases <;> cases b using tx_cases <;>
    simp [panel_zero, panel_last, panel_tx, nullMink, tx_ne_zero, tx_ne_last, tx_inj,
      hk, hk', hj, hj', hp, hp', hk0, hj0, he]

lemma panel_mv (u) :
    (panel k e j).mv u = u 0 • k + e.mv (xx u) + u 3 • j := by
  funext i
  simp [panel, Mat.mv, Mat.tp, sum_tx, ixt_zero, ixt_tx, ixt_last, xx, mul_comm]

lemma panel_of {A : Mat 4} (hk : k = A.tp 0) (he : ∀ i, e.tp i = A.tp (tx i)) (hj : j = A.tp 3) :
    panel k e j = A := by
  funext i l
  change (panel k e j).tp l i = A.tp l i
  cases l using tx_cases <;> simp only [panel_zero, panel_tx, panel_last, hk, he, hj]

lemma panel_transverse (b : X 2) : (panel k e j).mv (ixt 0 b 0) = e.mv b := by
  rw [panel_mv, ixt_zero, xx_ixt, ixt_last, zero_smul, zero_smul, zero_add, add_zero]

/-- Read off coordinates against the panel columns. -/
lemma panel_read (hf : NullFrame g (panel k e j)) (u) :
    let v := (panel k e j).mv u
    g.bil j v = u 0 ∧ color g e v = xx u ∧ g.bil k v = u 3 := by
  have h i : g.bil ((panel k e j).tp i) ((panel k e j).mv u) = nullMink.mv u i := by
    rw [← mv_axis, hf.bil_mv, Mat.bil_axis_left]
  refine ⟨(h 3).trans ?_, funext fun i => ?_, (h 0).trans ?_⟩
  · simp [nullMink, Mat.mv]
  · have hi := h (tx i)
    rw [panel_tx] at hi
    exact hi.trans (by simp [nullMink, Mat.mv, tx_ne_zero, tx_ne_last, xx])
  · simp [nullMink, Mat.mv]

/-- Projection onto the screen. -/
lemma mv_color (hf : NullFrame g (panel k e j)) (v : X 4) :
    e.mv (color g e v) = v - g.bil j v • k - g.bil k v • j := by
  obtain ⟨u, rfl⟩ := Mat.mv_surjective hf.det v
  obtain ⟨hj, he, hk⟩ := panel_read hf u
  rw [he, hj, hk, panel_mv]; abel

variable {F : Mat 4}

/-- The two screen columns of a frame. -/
def queue (F : Mat 4) := Mat.tp fun i => F.tp (tx i)

lemma queue_zero (hf : NullFrame g F) (i) :
    g.bil (F.tp 0) (F.tp (tx i)) = 0 :=
  (hf.bil_col _ _).trans (by simp [nullMink, tx_ne_last])

lemma queue_last (hf : NullFrame g F) (i) :
    g.bil (F.tp 3) (F.tp (tx i)) = 0 :=
  (hf.bil_col _ _).trans (by simp [nullMink, tx_ne_zero])

lemma queue_square (hf : NullFrame g F) : Square g (queue F) :=
  fun _ _ => (hf.bil_col _ _).trans (by simp [nullMink, tx_ne_zero, tx_ne_last, tx_inj])

end

section
variable {d s : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : E → Mat d s} {u : E → X d} {v : E → X s} {j : WithTop ℕ∞}

lemma mv_c (h : ContDiff ℝ j A) (g : ContDiff ℝ j v) :
    ContDiff ℝ j (fun z => (A z).mv (v z)) := by unfold Mat.mv; fun_prop

lemma bil_c (h : ContDiff ℝ j A) (g : ContDiff ℝ j u) (k : ContDiff ℝ j v) :
    ContDiff ℝ j (fun z => (A z).bil (u z) (v z)) := by unfold Mat.bil; fun_prop

lemma tp_c (h : ContDiff ℝ j A) :
    ContDiff ℝ j (fun z => (A z).tp) := by unfold Mat.tp; fun_prop

lemma panel_c {e : E → Mat 4 2} {a b : E → X 4}
    (h : ContDiff ℝ j a) (g : ContDiff ℝ j e) (k : ContDiff ℝ j b) :
    ContDiff ℝ j (fun z => panel (a z) (e z) (b z)) :=
  tp_c (contDiff_ixt h (tp_c g) k)

end

attribute [local fun_prop] mv_c bil_c tp_c panel_c

variable [Epoch]

/-! ## Geometric identities on the aiming chart -/

section
variable [Cur]

@[expose] section

/-- Aiming chart good, ruling good here; clock differential
agrees with master time differential. -/
structure Lit (c : Context) (x : X 4) : Prop
    extends High c.launch (x 3) (c.label x) where
  late : c.mast + 1 < x 3
  clock : c.launch.T (c.endpoint x) = dtCov
  det : (c.J x).det ≠ 0

def fee (c : Context) (x : X 4) := factor c.launch (x 3) (c.label x)

end

variable {c : Context} {x k : X 4}

lemma scale_tangent (ha : c.pitch x k ≠ 0) :
    c.pitch x k • c.tangent x k = k := smul_inv_smul₀ ha _

namespace Lit
open StableAttractors.Extensions
variable (h : Lit c x)
include h

lemma metric : (c.G x).IsMetric := Deck.metric h.runs

lemma rate : 0 < fee c x := factor_pos h.runs

lemma velocity : fee c x * c.null x 0 = 1 := by
  have hh : c.launch.T (c.endpoint x) ⬝ᵥ tangent _ _ _ = 1 := h.runs.clock
  rw [speed h.runs, h.clock, dtCov_dot] at hh
  exact hh

lemma time : 0 < c.null x 0 := by
  exact (mul_pos_iff_of_pos_left h.rate).mp (by rw [h.velocity]; exact zero_lt_one)

lemma temporal : Temporal (c.G x) := by
  have ht : Oriented (c.G x) (c.launch.T (c.endpoint x)) :=
    h.runs.endReady.oriented.smul (Real.exp_pos _)
  rwa [h.clock] at ht

lemma dual (v) : (c.G x).bil (c.null x) v = c.launch.N (x 3) (c.label x) ⬝ᵥ v :=
  Deck.dual h.runs _

lemma null : (c.G x).bil (c.null x) (c.null x) = 0 :=
  (h.dual _).trans (Deck.null_zero h.runs)

lemma fw (k) : (c.J x).mv (c.track x k) = c.tangent x k :=
  Mat.mv_inv_mv h.det _

/-- Contact in the aiming chart. The tautological form at query
is recovered on launch labels. Our label choice varies only one
launch position coordinate; transverse label fixed, and momentum
normalized to −1 against this variation. -/
lemma contact : DifferentiableAt ℝ c.endpoint x ∧
    ∀ v, (c.G x).bil (c.null x) ((c.J x).mv v) = -(v 0) := by
  let f := dial c.b.2.1
  have hf : DifferentiableAt ℝ f x :=
    ((dial_c (k := 1)).differentiable (by simp) _).comp x
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have he : DifferentiableAt ℝ (uncurry c.launch.E) (f x) :=
    (h.runs.reg.differentiableAt (by simp)).fst
  refine ⟨he.comp x hf, fun v => ?_⟩
  let z := fderiv ℝ f x v
  have hm : (c.J x).mv v = fderiv ℝ (uncurry c.launch.E) (x 3, c.label x) z := by
    rw [Context.J, jac_mv]
    exact DFunLike.congr_fun (fderiv_comp x he hf) v
  have hz : z.2.1 = X.cons (v 0) 0 :=
    (hf.along_line v).snd_val.fst_val.unique
      ((hasDerivAt_affine (x 0) (v 0) 0).xcons (hasDerivAt_const _ c.b.2.1))
  rw [h.dual, hm, h.runs.taut, hz, X.dot_tail, X.tail_cons, dotProduct_zero, add_zero]
  exact neg_one_mul _

lemma align (ha : c.pitch x k ≠ 0) :
    (c.G x).bil (c.tangent x k) (c.null x) = -1 := by
  rw [h.metric.symm.bil, Context.tangent, Mat.bil_smul_right, ← neg_inj,
    smul_eq_mul, ← mul_neg, neg_neg]
  exact inv_mul_cancel₀ ha

lemma track_one (ha : c.pitch x k ≠ 0) : c.track x k 0 = 1 := by
  rw [← neg_inj, ← h.contact.2, h.fw, h.metric.symm.bil, h.align ha]

omit h in
lemma lift_eq (k i) :
    (c.screen x k).tp i = (c.raw x).tp i +
      (c.G x).bil (c.tangent x k) ((c.raw x).tp i) • c.null x := rfl

lemma normal (k i) : (c.G x).bil (c.null x) ((c.screen x k).tp i) = 0 :=
  (h.dual _).trans (h.toHigh.normal _ i)

lemma square (k) : Square (c.G x) (c.screen x k) :=
  (h.toHigh.screen _).square

lemma perp (ha : c.pitch x k ≠ 0) (i) :
    (c.G x).bil (c.tangent x k) ((c.screen x k).tp i) = 0 := by
  rw [lift_eq, Mat.bil_add_right, Mat.bil_smul_right, h.align ha]
  simp

lemma normalO (k i) : (c.G x).bil (c.null x) ((c.orient x k).tp i) = 0 :=
  bil_mv_zero (h.normal k) (c.O.tp i)

lemma perpO (ha : c.pitch x k ≠ 0) (i) :
    (c.G x).bil (c.tangent x k) ((c.orient x k).tp i) = 0 :=
  bil_mv_zero (h.perp ha) (c.O.tp i)

lemma squareO (ho : orthogonal c.O) (k) : Square (c.G x) (c.orient x k) :=
  turn_square (h.square k) ho

end Lit
end

/-! ## Entry frame -/

@[expose] section
variable [Cur]

def pole (c : Context) := -c.a0⁻¹ • c.null c.start
def seat (c : Context) := c.orient c.start c.k0

/-- Projected columns. They and `seat` (their Gram–Schmidt orthonormalization)
will match known columns. -/
def targets (c : Context) := c.chairs.mm c.palette

/-- Entry frame: incident nose, aligned screen, normalized ruling pole. -/
def beam (c : Context) := panel c.k0 (seat c) (pole c)

/-- Entrance geometry with positive frequency. -/
structure Open (c : Context) : Prop extends Lit c c.start where
  positive : 0 < c.a0

structure Spark (c : Context) : Prop extends Open c where
  orth : orthogonal c.O

end

section
variable [Cur] {c : Context}

lemma Lit.light (h : Lit c c.start) : (c.G c.start).bil c.k0 c.k0 = 0 := by
  rw [Context.k0, Ray.bil_vel h.temporal (Ray.radicand_nonneg h.temporal le_rfl _), neg_zero]

namespace Open
variable (h : Open c)
include h

lemma pitch_ne : c.pitch c.start c.k0 ≠ 0 := h.positive.ne'

lemma frame_aux {e : Mat 4 2}
    (he : Square (c.G c.start) e)
    (hk : ∀ i, (c.G c.start).bil (c.tangent c.start c.k0) (e.tp i) = 0)
    (hn : ∀ i, (c.G c.start).bil (c.null c.start) (e.tp i) = 0) :
    NullFrame (c.G c.start) (panel c.k0 e (pole c)) := by
  unfold pole
  refine panel_frame h.metric.symm he
    (fun i => by rw [← scale_tangent h.pitch_ne, Mat.bil_smul_left, hk, smul_zero])
    (fun i => by rw [Mat.bil_smul_left, hn, smul_zero]) ?_ h.light ?_
  · rw [Mat.bil_smul_right, h.metric.symm.bil, smul_eq_mul, neg_mul, ← mul_neg]
    exact inv_mul_cancel₀ h.positive.ne'
  · rw [Mat.bil_smul_right, Mat.bil_smul_left, h.null, smul_zero, smul_zero]

lemma plain_frame : NullFrame (c.G c.start) (panel c.k0 c.chairs (pole c)) :=
  h.frame_aux (h.square _) (h.perp h.pitch_ne) (h.normal _)

lemma gram :
    (c.G c.start).pull (targets c) = c.gram := by
  rw [targets, Mat.pull_mm, Context.chairs, square_iff.mp (h.square c.k0)]
  rfl

lemma spark (hs : c.gram.PosDef) : Spark c := by
  refine ⟨h, orthogonal_iff.mpr ?_⟩
  rw [Context.O, Mat.pull_mm]
  exact hs.pull_chol_inv

end Open

lemma Spark.frame (h : Spark c) : NullFrame (c.G c.start) (beam c) :=
  h.frame_aux (h.squareO h.orth _) (h.perpO h.pitch_ne) (h.normalO _)

end

/-! ## Frozen bend

We solve the turning part of the velocity equation with the
chart and shell fixed at the entrance.
-/

@[expose] section
variable [Cur]

def shape (c : Context) (θ : ℝ) : Mat 4 :=
  (beam c).mm (Leg.rotation (θ • c.roll))

def nose (c : Context) (θ : ℝ) := (shape c θ).tp 0

/-- Frame columns from guide state. Thus at entrance the entry frame;
at frozen state will give the turning frame. -/
def display (c : Context) (x k : X 4) :=
  panel k (c.orient x k) (- (c.pitch x k)⁻¹ • c.null x)

end

section
variable [Cur] {c : Context} {x k : X 4}

/-- The null lift is linear in the tangent. -/
lemma orient_eq (k i) :
    (c.orient x k).tp i = (c.raw x).mv (c.O.tp i) +
      (c.G x).bil (c.tangent x k) ((c.raw x).mv (c.O.tp i)) • c.null x := by
  rw [bil_mv, ← mv_slide]
  rfl

lemma Lit.reaim (h : Lit c x) (ha : c.pitch x k ≠ 0) (k' i) :
    (c.orient x k).tp i = (c.orient x k').tp i +
      (c.G x).bil (c.tangent x k) ((c.orient x k').tp i) • c.null x := by
  rw [orient_eq, orient_eq, Mat.bil_add_right, Mat.bil_smul_right, h.align ha,
    smul_eq_mul, mul_neg_one, add_smul, neg_smul]
  abel

lemma shape_col (c : Context) (θ i) :
    (shape c θ).tp i = (beam c).mv ((Leg.rotation (θ • c.roll)).tp i) := rfl

lemma shape_last (c : Context) (θ) :
    (shape c θ).tp 3 = pole c := by rw [shape_col, Lens.rotation_last, mv_axis]; rfl

lemma shape_tx (c : Context) (θ i) :
    (shape c θ).tp (tx i) = (seat c).tp i + (-(θ • c.roll) i) • pole c := by
  rw [shape_col, Lens.rotation_tx, beam, panel_mv, ixt_zero, ixt_last, xx_ixt, mv_axis,
    zero_smul, zero_add]

lemma nose_zero (c : Context) : nose c 0 = c.k0 := by
  rw [nose, shape_col, zero_smul, Lens.rotation_nose, beam, panel_mv, ixt_zero, xx_ixt, ixt_last]
  simp

lemma nose_smooth (c : Context) {k : WithTop ℕ∞} : ContDiff ℝ k (nose c) := by
  unfold nose
  simp only [shape_col, Lens.rotation_nose]
  fun_prop

namespace Spark
variable (h : Spark c)
include h

lemma tuned (θ) : c.pitch c.start (nose c θ) = c.a0 := by
  have he : (c.G c.start).bil (pole c) (nose c θ) = 1 := by
    rw [nose, shape_col, Lens.rotation_nose]
    exact (panel_read h.frame _).1
  rw [pole, Mat.bil_smul_left, smul_eq_mul, neg_mul, ← mul_neg,
    inv_mul_eq_one₀ h.positive.ne'] at he
  exact he.symm

/-- The turned screen is the screen for this velocity.
Indeed it's the required null lift of the original one. -/
lemma facing (θ i) : (c.orient c.start (nose c θ)).tp i = (shape c θ).tp (tx i) := by
  have he : (c.G c.start).bil (nose c θ) ((seat c).tp i) = (θ • c.roll) i := by
    rw [nose, shape_col, Lens.rotation_nose, h.metric.symm.bil]
    exact congrFun ((panel_read h.frame _).2.1.trans (xx_ixt ..)) i
  have ha : c.pitch c.start (nose c θ) ≠ 0 := (h.tuned θ).symm ▸ h.positive.ne'
  rw [shape_tx, h.reaim ha c.k0, Context.tangent, h.tuned, Mat.bil_smul_left]
  change (seat c).tp i + (c.a0⁻¹ • (c.G c.start).bil _ ((seat c).tp i)) • _ = _
  rw [he, pole, smul_smul, neg_mul_neg, mul_comm _ c.a0⁻¹, smul_eq_mul]

lemma shaped (θ) : display c c.start (nose c θ) = shape c θ := by
  rw [display, h.tuned]
  exact panel_of rfl (h.facing θ) (shape_last c θ).symm

lemma thrust (θ) :
    HasDerivAt (nose c)
      ((c.orient c.start (nose c θ)).mv c.roll) θ := by
  have he : (shape c θ).mv (ixt 0 c.roll 0) =
      (c.orient c.start (nose c θ)).mv c.roll := by
    rw [← h.shaped, display, panel_transverse]
  rw [← he, shape, Mat.mm_mv]
  exact (beam c).clm.hasFDerivAt.comp_hasDerivAt θ (Lens.rotation_deriv c.roll θ)

end Spark

lemma flash_eq (r) :
    c.flash r = r • c.a0⁻¹ • ixt 0 c.roll 0 := by
  ext i
  cases i using tx_cases
  · simp [Context.flash, ixt_zero]
  · simp only [Context.flash, Context.w, Pi.smul_apply, ixt_tx, smul_eq_mul]
    ring
  · simp [Context.flash, ixt_last]

/-- Frozen velocity evolves by the turning part of the
guide equation. `r` here the rate of turn parameter;
`veer` is `flash` at shutter rate. -/
lemma Spark.motion (h : Spark c) {θ : ℝ → ℝ} {t r : ℝ} (hd : HasDerivAt θ r t) :
    HasDerivAt (fun s => nose c (θ s))
      ((c.send c.start (nose c (θ t))).mv (c.pitch c.start (nose c (θ t)) • c.flash r)) t := by
  rw [h.tuned, flash_eq, smul_comm _ r, smul_inv_smul₀ h.positive.ne',
    Mat.mv_smul, Context.send, panel_transverse]
  exact (h.thrust (θ t)).scomp t hd

end

variable {n : ℕ} {P : Saltbox n} {x : ℋ (X 4)}

/-! ## Composing screen quantities -/

section
variable {E I F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X₀ κ : ℋ (X n → E → X 4)} {z : ℋ E} {c : ℋ ℝ}

/-- Arbitrary position and velocity family, with position enjoying full
gain `P.R` at high orders, velocity possibly faster. `c` the high-order
spatial cost. Gives common estimates to be used for the guide ODE field,
the solution, and entrance quantities. -/
structure Bracket (P : Saltbox n) (z : ℋ E) (c : ℋ ℝ) (X₀ κ : ℋ (X n → E → X 4)) : Prop
    extends P.Accept where
  pos : P.Clear z c P.R X₀
  vel : P.Clear z c c κ
  onZone : P.Zone (X₀ P.p z)
  lower : K.g.Dom (1 : ℋ ℝ) c
  upper : K.g.Dom c P.R

/-- Thus far only zoning the position. Now require pitch lower bound. -/
structure Couple (P : Saltbox n) (z : ℋ E) (c : ℋ ℝ) (X₀ κ : ℋ (X n → E → X 4)) : Prop
    extends P.Bracket z c X₀ κ where
  safe : ordinary.Dom (1 : ℋ ℝ) ((P.C P.p).pitch (X₀ P.p z) (κ P.p z))

namespace Bracket
variable (h : P.Bracket z c X₀ κ)
include h

lemma carries {f : ℋ (X n → X 4 → F)} (hf : P.Fine (X₀ P.p z) f) :
    P.Clear z c c (fun q y => f q (X₀ q y)) :=
  (h.pos.next hf).spend h.lower h.upper

lemma brings {a : ℋ (X n → F)} (ha : P.Still a) : P.Clear z c c (fun q _ => a q) :=
  ha.again.spend h.lower h.upper

variable [Resources]

lemma ruling : P.Clear z c c (fun q y => (P.C q).null (X₀ q y)) :=
  h.carries (h.null h.onZone)

lemma pitch : P.Clear z c c (fun q y => (P.C q).pitch (X₀ q y) (κ q y)) :=
  ((h.carries (h.G h.onZone)).pair (h.ruling.pair h.vel)).post
    (fun z => -z.1.bil z.2.1 z.2.2) (by fun_prop)

end Bracket

namespace Couple
variable [Resources] (h : P.Couple z c X₀ κ)
include h

lemma reciprocal : P.Clear z c c (fun q y => ((P.C q).pitch (X₀ q y) (κ q y))⁻¹) :=
  h.pitch.smooth_at _ fun _ ha => contDiffAt_id.inv (cv_ne ha h.safe)

lemma tangent : P.Clear z c c (fun q y => (P.C q).tangent (X₀ q y) (κ q y)) :=
  (h.reciprocal.pair h.vel).post (fun z => z.1 • z.2) (by fun_prop)

lemma track : P.Clear z c c (fun q y => (P.C q).track (X₀ q y) (κ q y)) :=
  ((h.carries (h.jinv h.onZone)).pair h.tangent).post _ Mat.smooth_mv

lemma lift :
    P.Clear z c c (fun q y => (P.C q).lift (X₀ q y) (κ q y)) :=
  ((h.carries (h.G h.onZone)).pair (h.tangent.pair (h.carries (h.raw h.onZone)))).post
    (fun z i => z.1.bil z.2.1 (z.2.2.tp i)) (by fun_prop)

lemma screen :
    P.Clear z c c (fun q y => (P.C q).screen (X₀ q y) (κ q y)) :=
  ((h.carries (h.raw h.onZone)).pair (h.lift.pair h.ruling)).post
    (fun z => Mat.tp fun i => z.1.tp i + z.2.1 i • z.2.2) (by fun_prop)

end Couple
end

variable [Resources]

/-! ## Orientation estimates -/

namespace Accept
variable (h : P.Accept)
include h

lemma lit (hx : P.Zone x) :
    Ev (∀ᶠ z : X n × X 4 in 𝓝 (P.p, x), Lit (P.C z.1) z.2) := by
  have hn : Ev (((P.C P.p).J x).det ≠ 0) := (h.det hx).ne_of_ne (Ev.all one_ne_zero)
  have ht := (h.ready.bright_time hx.time).mono fun h => h.2
  evt [(h.sun hx).flag, (h.dial_fine hx).high.uc.continuous,
    (h.endpoint hx).high.uc.continuous, h.clock hx,
    (h.jacobian hx).high.uc.continuous, hn, ht] with hs hp he hc hj hn ht
  filter_upwards [(continuousAt_fst.prodMk hp).eventually hs,
    he.eventually hc,
    hj.eventually (Mat.isOpen_det.mem_nhds hn),
    ((continuous_apply 3).comp continuous_snd).continuousAt.eventually (lt_mem_nhds ht)]
    using fun _ hs hc hn ht => ⟨hs, ht, hc, hn⟩

lemma doorway : Ev (∀ᶠ q in 𝓝 P.p, Lit (P.C q) (P.C q).start) := by
  evt [h.lit h.stationed, h.start.touch] with hl hs
  exact (continuousAt_id.prodMk hs).eventually hl

lemma speed (hx : P.Zone x) :
    Ev (0 < (P.C P.p).null x 0) ∧ ordinary.Dom (1 : ℋ ℝ) ((P.C P.p).null x 0) := by
  have hs := h.sun hx
  let X₀ : ℋ ℝ := (P.C P.p).endpoint x 0
  have he : ordinary.Dom (Real.exp (-2 * X₀)) 1 :=
    ((h.endpoint hx).post (fun z => Real.exp (-2 * z 0)) (by fun_prop)).val
  have hr : ordinary.Dom (fee (P.C P.p) x) 1 := by
    change ordinary.Dom (Real.exp (-2 * X₀) /
      (boat P.D P.A).rate ((boat P.D P.A).state (x 3) ((P.C P.p).label x))) 1
    dominance only [he, hs.calm.rate]
  have hm : Ev (fee (P.C P.p) x * (P.C P.p).null x 0 = 1) :=
    (h.lit hx).mono (fun h => h.self_of_nhds.velocity)
  exact ⟨(h.lit hx).mono (fun h => h.self_of_nhds.time), by dominance only [hr, hm]⟩

lemma backdrop : P.Still (fun q => (P.C q).G (P.C q).start) :=
  h.start.next (h.G h.stationed)

lemma momentum : ordinary.Dom (1 : ℋ ℝ) ‖(P.C P.p).inc.2‖ := by
  obtain ⟨s⟩ := h.has
  have ht : Fleck ‖(P.C P.p).inc.2‖ ‖(Plate.pose P.i s.k).2‖ :=
    s.icon.fst.snd.fleck.norm
  dominance only [ht.not_lo, s.photo.enter]

lemma k_smooth (z : Mat 4 × X 3)
    (hz : Cv ((P.C P.p).G (P.C P.p).start, (P.C P.p).inc.2) z) :
    CAt ⊤ (fun x => Ray.vel x.1 0 x.2) z := by
  have hn := norm_ne_zero_iff.mp
    (cv_ne (hz.post (f := fun z => ‖z.2‖) continuousAt_snd.norm) h.momentum)
  have ht := h.temporal h.stationed (hz.post (f := Prod.fst) continuousAt_fst)
  exact (Ray.vel_reg ht ((Ray.radicand_zero_pos ht).mpr hn)).comp z
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))

lemma k : P.Still (fun q => (P.C q).k0) :=
  (h.backdrop.pair h.icon.first.second).smooth_at _ h.k_smooth

lemma k_snap (s : Snap P) : Twin (P.C P.p).k0 (s.leg.F.tp 0) :=
  (((h.g_snap s).pair s.icon.fst.snd).smooth
    _ (fun z hz => (h.k_smooth z hz).of_le (by simp))).eq
      (s.photo.fits.mono fun hf => hf.velocity.symm)

lemma null_snap (s : Snap P) : Twin ((P.C P.p).null (P.C P.p).start) s.null := by
  refine (((h.g_snap s).smooth Mat.inv (fun _ ha =>
    (Mat.smoothAt_inv (h.temporal h.stationed ha).lorentz.det).of_le (by simp))).mv (h.N s)).eq ?_
  evt [s.photo.fits] with hf
  have hg : NullFrame s.g s.leg.F := hf.nullFrame
  rw [Mat.mv_smul, Mat.inv_mv_mv hg.lorentz.det]
  rfl

/-- Comparing to the snapped leg identifies entrance frequency to shutter precision. -/
lemma a0_snap (s : Snap P) : Twin (P.C P.p).a0 s.ρ := by
  refine ((h.g_snap s).bil (h.null_snap s) (h.k_snap s)).neg.eq ?_
  evt [s.photo.fits] with hf
  have hg : NullFrame s.g s.leg.F := hf.nullFrame
  have hh : s.g.bil s.leg.pole (s.leg.F.tp 0) = 1 := hg.bil_col 3 0
  rw [Snap.null, Mat.bil_smul_left, smul_eq_mul, hh, mul_one, neg_neg]

lemma boost : Ev (0 < (P.C P.p).a0) ∧ ordinary.Dom (1 : ℋ ℝ) (P.C P.p).a0 := by
  obtain ⟨s⟩ := h.has
  exact (h.a0_snap s).fast s.photo.scale.1 s.photo.scale.2.2

lemma begin_couple : P.Couple (0 : ℋ ℝ) P.R
    (fun q _ => (P.C q).start) (fun q _ => (P.C q).k0) :=
  ⟨⟨h, h.start, h.k, h.stationed, h.budget, .refl⟩, h.boost.2⟩

lemma a0 : P.Still (fun q => (P.C q).a0) := h.begin_couple.pitch

lemma opened : Ev (∀ᶠ q in 𝓝 P.p, Open (P.C q)) := by
  evt [h.doorway, h.a0.touch, h.boost.1] with hd hc hp
  filter_upwards [hd, hc.eventually (lt_mem_nhds hp)] using fun _ hd hp => ⟨hd, hp⟩

lemma pole_snap (s : Snap P) : Twin (pole (P.C P.p)) s.leg.pole :=
  (((h.a0_snap s).inv h.boost.2).neg.smul (h.null_snap s)).eq (by
    evt [s.photo.scale.1] with hs
    rw [Snap.null, smul_smul, neg_mul_neg, inv_mul_cancel₀ hs.ne', one_smul])

lemma chairs : P.Still (fun q => (P.C q).chairs) := h.begin_couple.screen

lemma palette : P.Still (fun q => (P.C q).palette) :=
  (h.backdrop.pair (h.chairs.pair h.icon.second.first)).post
    (fun z => Mat.tp fun i => color z.1 z.2.1 (z.2.2.tp (tx i)))
    (by unfold color; fun_prop)

lemma gram : P.Still (fun q => (P.C q).gram) :=
  h.palette.post (Mat.one 2).pull (Mat.smooth_pull.comp (contDiff_const.prodMk contDiff_id))

/-- Pre-Gram data: the projected columns from the bid match even the
**actual** frame columns of the snap. We already control the null
pair, so can use the panel projection formula. -/
lemma colored (s : Snap P) :
    Twin (targets (P.C P.p)) (queue s.leg.F) := by
  have hg := h.g_snap s
  suffices ht : Twin (targets (P.C P.p)).tp (queue s.leg.F).tp from
    ht.post Mat.tp (by fun_prop)
  refine .pi fun i => ?_
  have hv : Twin ((P.C P.p).frame.tp (tx i)) (s.leg.F.tp (tx i)) :=
    s.icon.snd.fst.col _
  have hk := h.k_snap s
  have hj := h.pole_snap s
  have hh := (hv.subtract ((hg.bil hj hv).smul hk)).subtract ((hg.bil hk hv).smul hj)
  refine (hh.eq ?_).left_eq ?_
  · evt [s.photo.fits] with hf
    have hn : NullFrame s.g s.leg.F := hf.nullFrame
    have he : s.g.bil s.leg.pole (s.leg.F.tp (tx i)) = 0 := queue_last hn _
    rw [queue_zero hn, he, zero_smul, zero_smul, sub_zero, sub_zero]
    rfl
  · evt [h.opened] with ho
    have hf := ho.self_of_nhds.plain_frame
    exact (mv_color hf _).symm

/-- Thus the Gram matrix will match identity. -/
lemma gram_snap : Twin (P.C P.p).gram (Mat.one 2) := by
  obtain ⟨s⟩ := h.has
  have ht := ((h.g_snap s).pair (h.colored s)).post _ (Mat.smooth_pull.of_le (by simp))
  exact (ht.eq (s.photo.fits.mono fun hf => square_iff.mp (queue_square hf.nullFrame))).left_eq
    (h.opened.mono fun ho => ho.self_of_nhds.gram)

lemma gram_limit : Cv (P.C P.p).gram (Mat.one 2) :=
  h.gram_snap.fleck.cv_of cv_const

lemma gram_inv (a) (ha : Cv (P.C P.p).gram a) : CAt ⊤ (fun x => x.chol.inv) a :=
  tendsto_nhds_unique h.gram_limit ha ▸ Orth.inv_reg Mat.PosDef.one

lemma O : P.Still (fun q => (P.C q).O) :=
  (h.palette.pair (h.gram.smooth_at _ h.gram_inv)).post _ Mat.smooth_mm

/-- Entrance setup and successful alignment even in plot germ. -/
lemma sparkly : Ev (∀ᶠ q in 𝓝 P.p, Spark (P.C q)) := by
  evt [h.gram_limit.ev Mat.PosDef.one.eventually.eventually_nhds,
    h.gram.touch, h.opened] with ho hc he
  filter_upwards [hc.eventually ho, he] with q ho he
  exact he.spark (ho (Mat.PosDef.one.symm.pull _))

lemma spark : Ev (Spark (P.C P.p)) := h.sparkly.mono (fun h => h.self_of_nhds)

lemma seat_snap (s : Snap P) :
    Twin (seat (P.C P.p)) (queue s.leg.F) := by
  have ht := h.gram_snap.smooth _ (fun a ha => (h.gram_inv a ha).of_le (by simp))
  have hh := ((h.colored s).pair ht).post _ (Mat.smooth_mm.of_le (by simp))
  simpa only [seat, Context.orient, Context.O, targets, Mat.mm_assoc,
    Mat.chol_one, Mat.inv_one, Mat.mm_one] using! hh

/-- Comparison to snapped leg, full frame. -/
lemma beam_snap (s : Snap P) : Twin (beam (P.C P.p)) s.leg.F :=
  (((h.k_snap s).pair ((h.seat_snap s).pair (h.pole_snap s))).post
    (fun z => panel z.1 z.2.1 z.2.2) (by fun_prop)).eq
      (Ev.all (panel_of rfl (fun _ => rfl) rfl))

lemma shadow : Twin (beam (P.C P.p)) (P.C P.p).frame := by
  obtain ⟨s⟩ := h.has
  exact (h.beam_snap s).trans s.icon.snd.fst.symm

lemma roll_plot : P.Still (fun q => (P.C q).roll) :=
  h.icon.second.second.first

lemma roll_unit : ordinary.Dom (1 : ℋ ℝ) ‖(P.C P.p).roll‖ := by
  obtain ⟨s⟩ := h.has
  have ht : Twin (P.C P.p).roll (P.i.txLeg s.k).turn := s.icon.snd.snd.fst
  dominance only [ht.fleck.norm.not_lo, s.photo.turn]

lemma turn_factor : P.Still (fun q => 2 / (P.C q).a0) :=
  h.a0.smooth_at _ fun _ ha => contDiffAt_const.div contDiffAt_id (cv_ne ha h.boost.2)

lemma w : P.Still (fun q => (P.C q).w) :=
  (h.turn_factor.pair h.roll_plot).post (fun z => z.1 • z.2) (by fun_prop)

variable {θ : ℋ ℝ}

omit [Resources] h in
lemma shape_near (l : ℋ Leg)
    (ha : Twin (beam (P.C P.p)) l.F) (hb : Twin (P.C P.p).roll l.turn)
    (ht : ordinary.Dom θ 1) :
    Twin (shape (P.C P.p) θ) (l.frame θ) :=
  (ha.pair (((Twin.refl ht).smul hb).post _ Lens.smooth_rotation)).post _
    (Mat.smooth_mm.of_le (by simp))

lemma fan_snap (s : Snap P) (ht : ordinary.Dom θ 1) :
    Twin (shape (P.C P.p) θ) (s.leg.frame θ) :=
  shape_near _ (h.beam_snap s) s.icon.snd.snd.fst ht

/-- Match turned frame for any leg with the given icon. -/
lemma icon_fan {l : ℋ Leg} {inc : ℋ Wind}
    (hl : Ev ((P.b P.p).1 = Ep.icon l inc))
    (ht : ordinary.Dom θ 1) :
    Twin (shape (P.C P.p) θ) (l.frame θ) :=
  shape_near _ (h.shadow.eq (hl.mono fun h => congrArg (·.2.1) h))
    ((Twin.refl h.roll_plot.here).eq (hl.mono fun h => congrArg (·.2.2.1) h)) ht

lemma nose_bd (ht : ordinary.Dom θ 1) : ordinary.Dom (nose (P.C P.p) θ) 1 := by
  obtain ⟨s⟩ := h.has
  exact ((h.fan_snap s ht).col 0).left

end Accept

/-! ## The send matrix and connection -/

private def connMat (Γ : Arr3 4) (v : X 4) : Mat 4 :=
  fun i j => ∑ a, Γ i a j * v a

namespace Couple
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
  {X₀ κ : ℋ (X n → E → X 4)} {z : ℋ E} {c : ℋ ℝ}
  (h : P.Couple z c X₀ κ)
include h

lemma orient :
    P.Clear z c c (fun q y => (P.C q).orient (X₀ q y) (κ q y)) :=
  (h.screen.pair (h.brings h.O)).post _ Mat.smooth_mm

lemma send :
    P.Clear z c c (fun q y => (P.C q).send (X₀ q y) (κ q y)) :=
  (h.tangent.pair (h.orient.pair h.ruling)).post (fun z => panel z.1 z.2.1 z.2.2) (by fun_prop)

lemma display :
    P.Clear z c c (fun q y => display (P.C q) (X₀ q y) (κ q y)) :=
  (h.vel.pair (h.orient.pair (h.reciprocal.pair h.ruling))).post
    (fun z => panel z.1 z.2.1 (-z.2.2.1 • z.2.2.2)) (by fun_prop)

lemma conn : P.Clear z c c
    (fun q y => conn (P.C q).g ((P.C q).endpoint (X₀ q y)) ((P.C q).tangent (X₀ q y) (κ q y))) :=
  ((h.carries (h.ambient h.onZone)).pair h.tangent).post
    (fun z => connMat z.1 z.2) (by unfold connMat; fun_prop)

lemma bend : P.Clear z c c (fun q y => (P.C q).bend (X₀ q y) (κ q y)) :=
  (h.conn.pair h.vel).post _ Mat.smooth_mv

end Couple

lemma Accept.correction (h : P.Accept) (hx : P.Zone x) :
    P.Fine x (fun q => (P.C q).corrected) :=
  ((h.ambient hx).pair (h.null hx)).post (fun z => -(connMat z.1 z.2).mv z.2 0)
    (by unfold connMat; fun_prop)

/-! ## Near the frozen state

All the estimates from `Couple` will be available, as pitch stays
away from zero by comparison with its value at frozen state. -/

@[expose] def model (P : Saltbox n) : ℋ (ℝ → X 4 × X 4) :=
  fun θ => ((P.C P.p).start, nose (P.C P.p) θ)

/-- Use `Couple` with the full family (vary position and velocity
directly, at price and saving `R`). -/
abbrev Stance (P : Saltbox n) (z : ℋ (X 4 × X 4)) :=
  P.Couple z P.R (fun _ => Prod.fst) (fun _ => Prod.snd)

namespace Accept
variable (h : P.Accept) {z : ℋ (X 4 × X 4)} {θ : ℋ ℝ}
include h

lemma bracket (ht : ordinary.Dom θ 1) (hz : Fleck z (P.model θ)) :
    P.Bracket z P.R (fun _ => Prod.fst) (fun _ => Prod.snd) :=
  ⟨h, (Scope.path_fst _).to_glide h.budget (hz.fst.bounded h.start.here),
    (Scope.path_snd _).to_glide h.budget (hz.snd.bounded (h.nose_bd ht)),
    h.stationed.move hz.fst, h.budget, .refl⟩

lemma stance (ht : ordinary.Dom θ 1) (hz : Fleck z (P.model θ)) : P.Stance z := by
  have hd := Twin.slope hz (f := uncurry (P.C P.p).pitch)
    (fun _ hw => (h.bracket ht hw).pitch.compact)
  have hf : Fleck ((P.C P.p).pitch z.1 z.2) (P.C P.p).a0 :=
    (hz.dom hd.of_ordinary).trans (.of_eq (h.spark.mono fun hs => hs.tuned θ))
  exact ⟨h.bracket ht hz, by dominance only [hf.not_lo, h.boost.2]⟩

/-- Thus compare derived quantities at shutter precision to
their value with frozen state. -/
lemma duo (ht : ordinary.Dom θ 1) (hz : Twin z (P.model θ))
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℋ (X n → X 4 → X 4 → F))
    (hf : ∀ y : ℋ (X 4 × X 4), P.Stance y → P.Fine y (fun q => uncurry (f q))) :
    Twin (f P.p z.1 z.2) (f P.p (P.model θ).1 (P.model θ).2) :=
  hz.move (f := uncurry (f P.p)) fun _ hw => (hf _ (h.stance ht hw)).compact

end Accept

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox
