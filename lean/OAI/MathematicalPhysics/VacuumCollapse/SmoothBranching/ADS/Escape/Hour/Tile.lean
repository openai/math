module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Hour.Engine
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Hour.Engine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APIPacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APIEquation
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
# Tools for local problems in the escape argument

The two parts are:

* Analysis used for the local fees (including a Bellman-type
  argument for the core case).
* Geometric setup and interface for these problems. See
  "Setting up the local problems"; can be read independently.
-/

/-!
# From ray integrals to pointwise control

On core tiles (ADS `yescape`), using the momentum correction, we
will arrive at a drift estimate with an error term small only when
integrated along a path. Here we construct a scalar gauge to pay
this drift error *pointwise*. We work in tile coordinates. Use a
Bellman value function for cone paths, charging the accumulated
error. Cost is allowed to sample spatially nearby along the path.
This will let us obtain a smooth approximate supersolution, also
allowing for a discrepancy in cone speeds.

We begin with some general tools for mollifying (also used for
time-only costs on exterior tiles).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Hour

open scoped Extensions.Matrix Ultra.Auction Ultra.JPrice

set_option autoImplicit false
noncomputable section

open Action WGeo.Ray Micro RM Ultra Years Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
open MeasureTheory

public lemma full_jet {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {b : Budget}
    {f : Hy (E → F)} {x : Hy E} {A : Hy ℝ}
    (hf : Ev (ContDiffAt ℝ ∞ f x)) (h : ∀ i : ℕ, ‖iteratedFDeriv ℝ i f x‖ ≲[b] A) :
    AllJetAt b A f x := by
  refine fun k => JetAt.of_iter (hf.mono fun h => h.of_le (WithTop.coe_le_coe.mpr le_top))
    fun i hi => ?_
  obtain ⟨m,he⟩ : ∃ m : ℕ, Ev (i = m) := by
    by_contra! e
    have t : Ev (∀ m ≤ k, i ≠ m) :=
      (Set.finite_Iic k).eventually_all.mpr fun m _ => ev_not.mpr (e m)
    obtain ⟨_,hi,t⟩ := (hi.and t).exists_point
    exact t _ hi rfl
  exact .trans (.of_abs_le (he.mono fun e => by rw [e])) (h m)

namespace Smoother

open ContinuousLinearMap
open scoped Convolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Input bounded and measurable. -/
public structure Tiny (f : E → ℝ) : Prop where
  meas : Measurable f
  abs (x : E) : |f x| ≤ 1

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def average (f : E → ℝ) (g : E → F) :=
  f ⋆[lsmul ℝ ℝ, volume] g

lemma average_eq (f : E → ℝ) (g : E → F) (x : E) :
    average f g x = ∫ y, f (x-y) • g y := by
  rw [average, ← convolution_flip]; rfl

omit [BorelSpace E] in
lemma Tiny.localInt {f : E → ℝ} (hf : Tiny f) : LocallyIntegrable f volume :=
  (locallyIntegrable_const (1:ℝ)).mono hf.meas.aestronglyMeasurable
    (.of_forall fun x => (hf.abs x).trans_eq (norm_one (α := ℝ)).symm)

lemma average_deriv {f : E → ℝ} (hf : Tiny f) {g : E → F} (cg : HasCompactSupport g)
    (hg : ContDiff ℝ ∞ g) :
    fderiv ℝ (average f g) = average f (fderiv ℝ g) :=
  funext fun x => (cg.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    hf.localInt (hg.of_le (by simp)) x).fderiv

lemma derivative_bound (n : ℕ) {g : E → F} (cg : HasCompactSupport g)
    (hg : ContDiff ℝ ∞ g) :
    ∃ C : ℝ, ∀ f : E → ℝ, Tiny f → ∀ x, ‖iteratedFDeriv ℝ n (average f g) x‖ ≤ C := by
  induction n generalizing F with
  | zero =>
    refine ⟨∫ y, ‖g y‖, fun f hf x => ?_⟩
    rw [norm_iteratedFDeriv_zero, average_eq]
    refine norm_integral_le_of_norm_le (hg.continuous.integrable_of_hasCompactSupport cg).norm
      (.of_forall fun y => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf.abs _)
  | succ n ih =>
    obtain ⟨C,hC⟩ := ih (cg.fderiv (𝕜 := ℝ)) (hg.fderiv_right (by simp))
    refine ⟨C,fun f hf x => ?_⟩
    rw [iteratedFDeriv_succ_eq_comp_right, average_deriv hf cg hg, Function.comp_apply,
      LinearIsometryEquiv.norm_map]
    exact hC f hf x

lemma average_smooth {f : E → ℝ} (hf : Tiny f) {g : E → F} (cg : HasCompactSupport g)
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (average f g) :=
  cg.contDiff_convolution_right _ hf.localInt hg

lemma average_jet {f : Hy (E → ℝ)} (hf : Ev (Tiny f)) {g : E → F}
    (cg : HasCompactSupport g) (hg : ContDiff ℝ ∞ g) (x : Hy E) (b : Budget) :
    AllJetAt b 1 (average f g) x :=
  full_jet (hf.mono fun h => (average_smooth h cg hg).contDiffAt) fun i => by
    obtain ⟨C,c⟩ := derivative_bound i cg hg
    aprice [hf.mono fun h => c _ h x]

end

def bump : ContDiffBump (0:E) := ⟨1/2,1,by norm_num,by norm_num⟩
def K : E → ℝ := bump.normed volume

lemma compact : HasCompactSupport (K (E := E)) := bump.hasCompactSupport_normed
omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
lemma smooth : ContDiff ℝ ∞ (K (E := E)) := bump.contDiff_normed
lemma integrable : Integrable (K (E := E)) volume :=
  smooth.continuous.integrable_of_hasCompactSupport compact

lemma mass : (∫ y : E, K y) = 1 := bump.integral_normed
omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
lemma pos (y : E) : 0 ≤ K y := bump.nonneg_normed y
lemma support {y : E} (h : K y ≠ 0) : ‖y‖ ≤ 1 := by
  change y ∈ Function.support (bump.normed volume) at h
  rw [ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right] at h
  exact h.le

/-- Mollification at scale `δ`. -/
public def blur (δ : ℝ) (f : E → ℝ) (x : E) :=
  average (fun y => f (δ • y)) K (δ⁻¹ • x)

omit [Measure.IsAddHaarMeasure (volume : Measure E)] in
lemma Tiny.scale {f : E → ℝ} (hf : Tiny f) (δ : ℝ) : Tiny (fun y => f (δ • y)) :=
  ⟨hf.meas.comp (measurable_const.smul measurable_id),fun _ => hf.abs _⟩

public lemma jet {b : Budget} {δ : Hy ℝ} {f : Hy (E → ℝ)}
    (hf : Ev (Tiny f)) (hδ : δ⁻¹ ≲[b] 1) (x : Hy E) :
    AllJetAt b 1 (blur δ f) x := by
  refine AllJetAt.comp_centered (f := fun y => δ⁻¹ • y)
    (average_jet (hf.mono fun h => h.scale δ) compact smooth _ b) ?_
  have j : AllJetAt b 1 (fun y => δ⁻¹ • y) (-x+x) := by
    simp only [neg_add_cancel]; ajprice [hδ]
  simpa only [smul_add,smul_neg,sub_eq_add_neg, add_comm] using
    AllJetAt.comp_add_left (-x) j

variable {δ : ℝ} {f : E → ℝ}

public lemma cd (hf : Tiny f) : ContDiff ℝ ∞ (blur δ f) :=
  (average_smooth (hf.scale δ) compact smooth).comp (contDiff_const.smul contDiff_id)

lemma eqn (hδ : 0 < δ) (x : E) :
    blur δ f x = ∫ y, f (x-δ • y) * K y := by
  simp only [blur, average_eq, smul_sub, smul_inv_smul₀ hδ.ne', smul_eq_mul]

omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
lemma dom {r a : ℝ} (hr : |r| ≤ a) (y : E) : ‖r * K y‖ ≤ a * K y := by
  rw [norm_mul,Real.norm_eq_abs (K y), abs_of_nonneg (pos _)]
  exact mul_le_mul_of_nonneg_right hr (pos _)

lemma int (hf : Tiny f) (x : E) :
    Integrable (fun y => f (x-δ • y) * K y) volume :=
  (integrable.const_mul 1).mono'
    ((hf.meas.comp (measurable_const.sub (measurable_const.smul measurable_id))).mul
      smooth.continuous.measurable).aestronglyMeasurable
    (.of_forall fun y => dom (hf.abs _) y)

public lemma bound {a : ℝ} (hf : ∀ x, |f x| ≤ a) (hδ : 0 < δ) (x : E) :
    |blur δ f x| ≤ a := by
  rw [eqn hδ]
  refine (norm_integral_le_of_norm_le (integrable.const_mul a)
    (.of_forall fun y => dom (hf _) y)).trans_eq ?_
  rw [integral_const_mul,mass,mul_one]

/-- A lower bound on small increments becomes one on the derivative. -/
public lemma rise (hf : Tiny f) (hδ : 0 < δ) {x v : E} {a : ℝ}
    (h : ∀ y, ‖y-x‖ ≤ δ → ∀ t : ℝ, 0 < t → t ≤ δ →
      t*a ≤ f (y + t • v) - f y) :
    a ≤ fderiv ℝ (blur δ f) x v := by
  have dg := (cd (δ := δ) hf).differentiable (by simp)
  have dp : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have d : HasDerivAt (fun t : ℝ => blur δ f (x+t • v)) (fderiv ℝ (blur δ f) x v) 0 := by
    simpa using! ((dg _).hasFDerivAt.comp_hasDerivAt (0:ℝ) dp)
  have l := d.tendsto_slope_zero_right
  simp only [zero_add,zero_smul,add_zero,smul_eq_mul] at l
  refine ge_of_tendsto l ?_
  filter_upwards [Ioc_mem_nhdsGT hδ] with t ht
  rw [le_inv_mul_iff₀ ht.1, eqn hδ, eqn hδ, ← integral_sub (int hf _) (int hf _)]
  have e : (∫ y : E, (t*a)*K y) = t*a := by rw [integral_const_mul,mass,mul_one]
  refine e.ge.trans (integral_mono (integrable.const_mul _)
    ((int hf _).sub (int hf _)) fun y => ?_)
  simp only [← sub_mul]
  by_cases hz : K y = 0
  · simp [hz]
  rw [add_sub_right_comm]
  apply mul_le_mul_of_nonneg_right _ (pos y)
  refine h _ ?_ t ht.1 ht.2
  rw [sub_sub_cancel_left, norm_neg,norm_smul,Real.norm_of_nonneg hδ.le]
  exact mul_le_of_le_one_right hδ.le (support hz)

end Smoother

/-- Choose a scale, as large as possible up to a factor two,
passing an internal test. -/
public def tune (p : ℝ → Prop) : ℝ := by
  classical
  exact Classical.epsilon fun t => ((0 < t ∧ t ≤ 1) ∧ p t) ∧
    ∀ s, ((0 < s ∧ s ≤ 1) ∧ p s) → s ≤ 2*t

lemma tune_aux (p : ℝ → Prop) (δ : ℝ) (h : (0 < δ ∧ δ ≤ 1) ∧ p δ) :
    ((0 < tune p ∧ tune p ≤ 1) ∧ p (tune p)) ∧ δ ≤ 2*tune p := by
  let S : Set ℝ := {t | (0 < t ∧ t ≤ 1) ∧ p t}
  have b : BddAbove S := ⟨1,fun _ ht => ht.1.2⟩
  have hp : 0 < sSup S := h.1.1.trans_le (le_csSup b h)
  obtain ⟨t,ht,w⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨δ,h⟩) (half_lt_self hp)
  have e : tune p ∈ S ∧ ∀ s ∈ S, s ≤ 2*tune p :=
    Classical.epsilon_spec (p := fun u => u ∈ S ∧ ∀ s ∈ S, s ≤ 2*u)
      ⟨t,ht,fun _ hs => (le_csSup b hs).trans (by aprice [w])⟩
  exact ⟨e.1,e.2 _ h⟩

public lemma tuned {b : Budget} (p : Hy (ℝ → Prop))
    (h : ∀ δ : Hy ℝ, Ev (0 < δ) → δ ≺[b] 1 → Ev (p δ)) :
    Ev (0 < tune p ∧ tune p ≤ 1) ∧ (tune p ≐[b] 1) ∧ Ev (p (tune p)) := by
  obtain ⟨δ,hp,hd,t⟩ := underspill p h
  have e := (hp.and t).mono fun h => tune_aux p δ h
  exact ⟨e.left.left, by aprice [hp,hd,e.right,e.left.left], e.left.right⟩

/-- First derivative suffices for mean value estimate. -/
public lemma mvt_one {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {b : Budget} {x y : Hy E} {A : Hy ℝ}
    {f : Hy (E → F)} (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → JetAt b 1 A f z) :
    ‖f x - f y‖ ≲[b] A * ‖x-y‖ :=
  mvt_scale fun z hz =>
    ⟨(h z hz).cd.mono fun d => d.differentiableAt (by simp),
     (JetAt.fderiv (k := 0) (h z hz)).val⟩

namespace Gauge
open scoped RealArith

open FL

@[expose] public section

variable [Request] [Design]

abbrev MetricFn := V 4 → Mat 4 4
abbrev Momentum := V 4 × V 3 → V 3

/-- Core tile input, including the very mild additional second derivative
bound (we have such bounds through much higher order). -/
structure Stock [Scene] (Λ : Hy ℝ) (g : Hy MetricFn) (B : Hy Momentum) : Prop where
  licensed : Licensed Λ g
  corrected : Corrected g .pos B
  second (y : Hy (V 4)) (hy : Ev (y ∈ FL.inner)) : JetAt coarse 2 1 g y

def usable (ξ : V 3) : Prop := 1/100 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 100

/-- Pointwise drift gain of a scalar gauge on a slightly smaller box. -/
def Gain [Moment] (g : MetricFn) (B : Momentum) (u : V 4 → ℝ) : Prop :=
  ∀ y, ‖y‖ ≤ 0.000009 → ∀ ξ, usable ξ →
    N ^ (4*kap) * ‖FL.drift g .pos B y ξ‖ - N ^ (-100*kap) ≤
      fderiv ℝ u y (rootRay (g y) .pos ξ)

structure Good [Scene] (g : Hy MetricFn) (B : Hy Momentum) (u : Hy (V 4 → ℝ)) : Prop where
  gain : Ev (Gain g B u)
  small : Ev (∀ y, |u y| ≤ N ^ (-30*kap))
  jet (y : Hy (V 4)) : AllJetAt coarse 1 u y

end

/-! ### The value function

Admissible paths have (Euclidean) speed at most one. A path
can claim any cost in the tunnel at each time (payment allowed
up to `toll` there). We work with arbitrary integrable claims.
A ticket cuts off claims at some time `t`. We penalize discrepancy
of such a path with the spacetime point `x` being tested:

* A large time weight, inverse mollification scale. This harmless
  trick simplifies measurability.
* Spatial weight larger than inverse tunnel width, but small
  enough that the effect of speed discrepancies can be absorbed
  by the metric portion of the toll.

Take supremum of net returns over admissible tickets.
-/

structure Ticket where
  t : ℝ
  P : ℝ → V 3
  bill : ℝ → ℝ

section
variable [Request] [Design] [Moment] (g : MetricFn) (B : Momentum)

def toll (y : V 4) (ξ : V 3) :=
  N ^ (4*kap) * ‖FL.drift g .pos B y ξ‖ +
    N ^ (0.2:ℝ) * ‖g y - ESU.eta‖

def radius := N ^ (-0.02 : ℝ)

/-- A claim is local in the path value. -/
def Claim (t : ℝ) (x : V 3) (b : ℝ) :=
  ∃ y ∈ FL.inner, y 0 = t ∧ ‖space y - x‖ ≤ radius ∧
    ∃ ξ, usable ξ ∧ b ≤ toll g B y ξ

structure Valid (e : Ticket) : Prop where
  walk : Walk e.P
  integrable : Integrable e.bill
  claims (t : ℝ) : e.bill t = 0 ∨ (t ≤ e.t ∧ Claim g B t (e.P t) (e.bill t))

def Ticket.pay (e : Ticket) := ∫ t, e.bill t

def tax := N ^ (0.1:ℝ)

def penalty (δ : ℝ) (e : Ticket) (x : V 4) :=
  |e.t - x 0| / δ + tax * ‖space x - e.P e.t‖

def score (δ : ℝ) (e : Ticket) (x : V 4) := e.pay - penalty δ e x

def options (δ : ℝ) (x : V 4) : Set ℝ :=
  {s | ∃ e, Valid g B e ∧ score δ e x = s}

def value (δ : ℝ) (x : V 4) := sSup (options g B δ x)

def mollify (δ : ℝ) := Smoother.blur δ (value g B δ)

/-- The gauge chosen from the data, using a suitably large smoothing scale. -/
public def clock : V 4 → ℝ :=
  mollify g B (tune fun δ => Gain g B (mollify g B δ))

lemma zero_option (δ : ℝ) (x : V 4) : 0 ∈ options g B δ x :=
  ⟨⟨x 0,fun _ => space x,fun _ => 0⟩,
    ⟨fun _ _ => by simp, integrable_zero ..,fun _ => .inl rfl⟩,
    by simp [score, Ticket.pay, penalty]⟩

def cap := N ^ (-30*kap)

/-- Uniform integrated toll bound will come from tubes. -/
structure Funded : Prop where
  paid (e : Ticket) (he : Valid g B e) : e.pay ≤ cap
  small : cap ≤ 1
  ntax : 0 ≤ tax

namespace Funded

variable {g B} (f : Funded g B) {δ : ℝ} (hd : 0 < δ)
include f hd

lemma upper (x : V 4) : cap ∈ upperBounds (options g B δ x) := by
  rintro _ ⟨e,v,rfl⟩
  exact le_trans (sub_le_self _ (add_nonneg (div_nonneg (abs_nonneg _) hd.le)
    (mul_nonneg f.ntax (norm_nonneg _)))) (f.paid _ v)

lemma bounded (x : V 4) : |value g B δ x| ≤ cap := by
  have z := zero_option g B δ x
  have h := f.upper hd x
  rw [value, abs_of_nonneg (le_csSup ⟨_,h⟩ z)]
  exact csSup_le ⟨_,z⟩ (fun _ hs => h hs)

lemma lo (x : V 4) (e : Ticket) (v : Valid g B e) :
    score δ e x ≤ value g B δ x :=
  le_csSup ⟨_,f.upper hd x⟩ ⟨e,v,rfl⟩

lemma tiny : Smoother.Tiny (value g B δ) := by
  refine ⟨measurable_of_Ioi fun r =>
    IsOpen.measurableSet (isOpen_iff_mem_nhds.mpr ?_), fun x => (f.bounded hd x).trans f.small⟩
  intro x hx
  obtain ⟨_,⟨e,v,rfl⟩,hs⟩ := exists_lt_of_lt_csSup ⟨_, zero_option g B δ x⟩ hx
  have c : Continuous (score δ e) :=
    continuous_const.sub
      (((continuous_const.sub (continuous_apply 0)).abs.div_const δ).add
        (continuous_const.mul (continuous_sp.sub continuous_const).norm))
  exact (c.continuousAt.eventually (lt_mem_nhds hs)).mono fun y h =>
    h.trans_le (f.lo hd y e v)

lemma compare (x y : V 4) (d : ℝ)
    (h : ∀ e, penalty δ e x ≤ cap → Valid g B e →
      ∃ e', Valid g B e' ∧ d + score δ e x ≤ score δ e' y) :
    d ≤ value g B δ y - value g B δ x := by
  have k : ∀ s ∈ options g B δ x, 0 ≤ s → s ≤ value g B δ y - d := by
    rintro _ ⟨e,v,rfl⟩ hs
    obtain ⟨e',v',l⟩ := h e ((sub_nonneg.mp hs).trans (f.paid e v)) v
    exact le_sub_iff_add_le'.mpr (l.trans (f.lo hd y e' v'))
  have z := zero_option g B δ x
  exact le_sub_comm.mpr (csSup_le ⟨_,z⟩ (fun s hs =>
    (le_total 0 s).elim (k s hs) (fun hs => hs.trans (k 0 z le_rfl))))

end Funded

end

namespace Ticket

def extend (e : Ticket) (w : V 3) (s : ℝ) :=
  if s ≤ e.t then e.P s else e.P e.t + (s-e.t) • w

lemma walk_extend (e : Ticket) (p : Walk e.P) {w : V 3} (hw : rad w ≤ 1) :
    Walk (e.extend w) := by
  intro s t

  wlog h : t ≤ s generalizing s t
  · rw [rad_sub_comm, abs_sub_comm]
    exact this t s (le_of_not_ge h)
  unfold extend
  by_cases hs : s ≤ e.t
  · rw [ite_eq_left hs, ite_eq_left (h.trans hs)]
    exact p s t
  rw [ite_eq_right hs]
  split
  · rename_i ht
    rw [add_sub_right_comm]
    refine (rad_add_le _ _).trans ?_
    rw [rad_smul]
    refine (add_le_add (p e.t t) (mul_le_of_le_one_right (abs_nonneg _) hw)).trans ?_
    aprice [hs,ht]
  · rw [add_sub_add_left_eq_sub, ← sub_smul, sub_sub_sub_cancel_right, rad_smul]
    exact mul_le_of_le_one_right (abs_nonneg _) hw

def add (e : Ticket) (w : V 3) (h b : ℝ) : Ticket where
  t := e.t + h
  P := e.extend w
  bill := e.bill + (Set.Ioc e.t (e.t+h)).indicator (fun _ => b)

lemma int_const (x y b : ℝ) :
    Integrable ((Set.Ioc x y).indicator (fun _ => b)) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)

lemma add_pay (e : Ticket) (w : V 3) {h : ℝ} (hh : 0 < h) (b : ℝ)
    (he : Integrable e.bill) :
    (e.add w h b).pay = e.pay + h*b := by
  simp only [pay,add,Pi.add_apply]
  rw [integral_add he (int_const ..), integral_indicator measurableSet_Ioc,
    setIntegral_const, Real.volume_real_Ioc_of_le (le_add_of_nonneg_right hh.le),
    add_sub_cancel_left, smul_eq_mul]

variable [Request] [Design] [Moment]
variable (e : Ticket) {g : MetricFn} {B : Momentum} {w : V 3} {δ h b : ℝ}

lemma add_valid (he : Valid g B e) (hw : rad w ≤ 1) (hh : 0 < h)
    (c : ∀ t ∈ Set.Ioc e.t (e.t+h), Claim g B t (e.P e.t + (t-e.t) • w) b) :
    Valid g B (e.add w h b) := by
  refine ⟨e.walk_extend he.walk hw, he.integrable.add (int_const ..), fun t => ?_⟩
  simp only [add,extend,Pi.add_apply]
  by_cases ht : t ∈ Set.Ioc e.t (e.t+h)
  · rw [Set.indicator_of_mem ht,ite_eq_right (not_le_of_gt ht.1)]
    rcases he.claims t with z|q
    · rw [z, zero_add]
      exact .inr ⟨ht.2, c t ht⟩
    · exact (not_le_of_gt ht.1 q.1).elim
  · rw [Set.indicator_of_notMem ht,add_zero]
    refine (he.claims t).imp_right fun q => ?_
    rw [ite_eq_left q.1]
    exact ⟨le_add_of_le_of_nonneg q.1 hh.le,q.2⟩

lemma add_penalty (x v : V 4) (hv : v 0 = 1) (hh : 0 < h) (ht : 0 ≤ tax) :
    penalty δ (e.add w h b) (x + h • v) ≤
      penalty δ e x + h * (tax * ‖space v - w‖) := by
  have eq : space (x+h • v) = space x + h • space v := rfl
  simp only [penalty, add, extend, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv, mul_one,
    add_sub_add_right_eq_sub, eq, ite_eq_right (not_le_of_gt (lt_add_of_pos_right e.t hh)), add_sub_cancel_left]
  rw [add_sub_add_comm (space x), ← smul_sub, add_assoc]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (norm_add_le ..) ht).trans_eq ?_)
  rw [norm_smul,Real.norm_of_nonneg hh.le,mul_add,mul_left_comm tax h]

end Ticket

section
variable [Request] [Design] [Moment] {g : MetricFn} {B : Momentum} {δ : ℝ}

/-- To force gain `d` in direction `v`, it suffices for all endpoints `(T,X)`
compatible with the bound on penalty to be able to claim the appropriate
cost (including tax for speed discrepancy) on a short extension. -/
lemma Funded.rise (f : Funded g B) (hd : 0 < δ) {x v : V 4} (hv : v 0 = 1)
    {w : V 3} (hw : rad w ≤ 1) {d : ℝ}
    (c : ∀ y : V 4, ‖y-x‖ ≤ δ → ∀ (T : ℝ) (X : V 3),
      |T-y 0|/δ + tax * ‖space y-X‖ ≤ cap → ∀ t ∈ Set.Ioc T (T+δ),
        Claim g B t (X+(t-T) • w) (d + tax * ‖space v - w‖)) :
    d ≤ fderiv ℝ (mollify g B δ) x v := by
  refine Smoother.rise (f.tiny hd) hd fun y hy h hh hl =>
    f.compare hd y (y+h • v) (h*d) fun e hp he => ?_
  refine ⟨_, e.add_valid he hw hh (fun t ht =>
    c y hy e.t (e.P e.t) hp t ⟨ht.1,ht.2.trans (add_le_add le_rfl hl)⟩), ?_⟩
  unfold score
  rw [e.add_pay _ hh _ he.integrable]
  refine le_trans ?_ (sub_le_sub le_rfl (e.add_penalty y v hv hh f.ntax))
  exact le_of_eq (by rarith)
end

/-! ### Total claims via integrals -/

public lemma localized {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    {s : Set ℝ} (hs : MeasurableSet s) (hfin : volume s ≠ ⊤) :
    Integrable (s.indicator (fun t => |f t|)) ∧
      (∫ t, s.indicator (fun u => |f u|) t) ≤ √(volume.real s) * lpNorm f 2 volume := by
  let g := s.indicator (fun _ => (1:ℝ))
  have hg := memLp_indicator_const 2 hs (1:ℝ) (.inr hfin)
  rw [show s.indicator (fun t => |f t|) = (fun t => ‖g t‖ * ‖f t‖) from funext fun t => by
    by_cases h : t ∈ s <;> simp [h,g]]
  refine ⟨hg.norm.integrable_mul hf.norm, (integral_mul_norm_le_Lp_mul_Lq
    Real.HolderConjugate.two_two (by simpa using hg) (by simpa using hf)).trans_eq ?_⟩
  have e : (∫ t, ‖g t‖ ^ (2:ℝ)) = volume.real s := by
    have h : (fun t => ‖g t‖ ^ (2:ℝ)) = g := funext fun t => by
      by_cases h : t ∈ s <;> simp [h,g]
    rw [h]
    simp [g,integral_indicator hs]
  rw [e, lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hf.aestronglyMeasurable,
    Real.sqrt_eq_rpow,ENNReal.toReal_ofNat,one_div]

lemma inner_box {y : V 4} (h : y ∈ FL.inner) : y ∈ FL.box :=
  (show ‖y‖ ≤ 0.00002 from le_trans (show ‖y‖ ≤ 0.00001 from h) (by norm_num))

section
variable [Request] [Design] [Moment] {Λ : ℝ} {g : MetricFn} {B : Momentum}

lemma pay_bound (h : Input Λ g) (o : Output g .pos B)
    (n : 0 < N) (lo : radius ≤ N ^ (-0.01 : ℝ)) (e : Ticket) (he : Valid g B e) :
    e.pay ≤
      (N ^ (4*kap)*100)*FL.error +
        N ^ (0.2:ℝ) * (√2 * (tolerance / √Λ)) := by
  obtain ⟨a,ha,ia,ea⟩ := (h.tube _ he.walk).val
  obtain ⟨b,hb,ib,eb⟩ := o.fee _ he.walk
  let A := (Set.Icc (-1:ℝ) 1).indicator (fun t => |a t|)
  obtain ⟨hA,iA⟩ := localized ha (measurableSet_Icc (a := -1) (b := 1))
    measure_Icc_lt_top.ne
  rw [Real.volume_real_Icc_of_le (by norm_num), show (1:ℝ) - -1 = 2 by norm_num] at iA
  have paid : ∀ᵐ t, e.bill t ≤ (N ^ (4*kap)*100)* |b t| + N ^ (0.2:ℝ) * A t := by
    filter_upwards [eb] with t bt
    rcases he.claims t with z|⟨_,y,hy,yt,r,ξ,hξ,q⟩
    · rw [z]
      have : 0 ≤ A t := Set.indicator_nonneg (fun _ _ => abs_nonneg _) t
      positivity
    subst t
    have t0 : y 0 ∈ Set.Icc (-1:ℝ) 1 :=
      abs_le.mp (((norm_le_pi_norm y 0).trans hy).trans (by norm_num))
    have a0 : ‖g y - ESU.eta‖ ≤ A (y 0) := by
      rw [show A (y 0) = |a (y 0)| from Set.indicator_of_mem t0 _]
      exact (ea y ⟨inner_box hy,r.trans lo⟩).trans (le_abs_self _)
    have nz : ξ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/100).trans_le hξ.1)
    have b0 : ‖FL.drift g .pos B y ξ‖ ≤ 100* |b (y 0)| := by
      refine (bt y ⟨hy,r⟩ rfl ξ nz).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg (hξ.2) (le_abs_self _) (norm_nonneg _) (abs_nonneg _)
    rw [mul_assoc]
    exact q.trans (add_le_add (mul_le_mul_of_nonneg_left b0 (by positivity))
      (mul_le_mul_of_nonneg_left a0 (by positivity)))
  refine (integral_mono_ae he.integrable
    ((hb.abs.const_mul _).add (hA.const_mul _)) paid).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hb.abs.const_mul _) (hA.const_mul _), integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ib (by positivity))
    (mul_le_mul_of_nonneg_left
      (iA.trans (mul_le_mul_of_nonneg_left ia (by positivity))) (by positivity))

end

namespace Stock

variable [Request] [Design] [Scene]
variable {Λ : Hy ℝ} {g : Hy MetricFn} {B : Hy Momentum} (h : Stock Λ g B)
variable {x : Hy (V 4)} {ξ : Hy (V 3)}
include h

public lemma jet (hx : Ev (x ∈ FL.inner)) (hz : ‖ξ‖ ≐ 1) :
    AllJetAt coarse 1 B (x,ξ) :=
  full_jet (by
    have ne : Ev (0 < ‖ξ‖) := by aprice [hz]
    filter_upwards [h.corrected.output,hx,ne] with i o x z using o.smooth _ x _ (norm_pos_iff.mp z))
    (h.corrected.jet x hx ξ hz)

variable [Sparse]

attribute [local price_def] tolerance error cap tax radius N alpha kap

lemma funded : Ev (Funded g B) := by
  have n : Ev (0 < N) := by price []
  have lo : Ev (radius ≤ N ^ (-0.01 : ℝ)) := by price []
  have s : Ev (cap ≤ 1 ∧ 0 ≤ tax ∧
      (N ^ (4*kap)*100)*FL.error + N ^ (0.2:ℝ)*(√2*(tolerance / √Λ)) ≤ cap) := by
    price [h.licensed.lower]
  filter_upwards [h.licensed.input,h.corrected.output,n,lo,s] with i inp o n lo s
  exact ⟨fun e he => (pay_bound inp o n lo e he).trans s.2.2,s.1,s.2.1⟩

omit [Sparse] in
/-- Close to flat and symmetric, hence roots regular. -/
public lemma small (hx : Ev (x ∈ FL.inner)) : Ev (‖g x - ESU.eta‖ ≤ tolerance) :=
  (h.licensed.input.and hx).mono fun p => p.1.small _ (inner_box p.2)

public lemma close (hx : Ev (x ∈ FL.inner)) : Close (g x) :=
  near_iff.mpr (by price [h.small hx])

public lemma regular (hx : Ev (x ∈ FL.inner)) : Ev (RootReg (g x)) := by
  filter_upwards [hx,h.licensed.input,(h.close hx).ev eta_reg.base.eventually]
    with i x h o using o.reg (h.symm _ (inner_box x))

lemma drift_jet (hx : Ev (x ∈ FL.inner)) (hz : ‖ξ‖ ≐ 1) :
    JetAt coarse 1 1 (fun y => FL.drift g .pos B y ξ) x := by
  have j : JetAt coarse 2 1 (fun y => (g y,ξ)) x := by
    ajprice [h.second x hx,hz]
  have root : JetAt coarse 2 1 (fun y => hroot (g y) .pos ξ) x :=
    j.comp_left (((stable_root (h.close hx) hz).jet.mono_budget (Budget.base_le _)) 2) (.const _)
  have ray : JetAt coarse 2 1 (fun y => rootRay (g y) .pos ξ) x :=
    j.comp_left (((stable_ray (h.close hx) hz).jet.mono_budget (Budget.base_le _)) 2) (.const _)
  have p : JetAt coarse 1 1
      (fun y i => -pd (Fin.succ i) (fun z => hroot (g z) .pos ξ) y) x :=
    JetAt.pi fun i => (JetAt.pd (k := 1) _ root).neg
  have hx' : Ev (‖x‖ ≤ 0.00001) := hx
  simp only [FL.drift,show Sense.pos.val = 1 from rfl,one_mul]
  ajprice [ray,p,(h.jet hx hz).fderiv,hx',hz]

lemma shift {y : Hy (V 4)} (hx : Ev (x ∈ FL.inner)) (hy : Ev (y ∈ FL.inner))
    (hz : ‖ξ‖ ≐ 1) (d : ‖x-y‖ ≺[coarse] 1) :
    ‖FL.drift g .pos B x ξ - FL.drift g .pos B y ξ‖ ≺[coarse] 1 ∧
      ‖g x - g y‖ ≺[coarse] 1 := by
  have sub (z : Hy (V 4)) (hz : Ev (z ∈ segment ℝ x y)) : Ev (z ∈ FL.inner) := by
    change Ev (‖z‖ ≤ 0.00001)
    filter_upwards [hx,hy,hz] with i a b c
    rw [← mem_closedBall_zero_iff]
    exact (convex_closedBall ..).segment_subset
      (mem_closedBall_zero_iff.mpr a) (mem_closedBall_zero_iff.mpr b) c
  have hd := mvt_one fun z r => h.drift_jet (sub z r) hz
  have hd' := mvt_one fun z r => (h.second z (sub z r)).of_le (.of_forall (by intro; decide))
  aprice [hd,hd',d]

lemma speed_shift (hx : Ev (x ∈ FL.inner)) (hz : ‖ξ‖ ≐ 1) :
    ‖space (rootRay (g x) .pos ξ) - space (rootRay ESU.eta .pos ξ)‖ ≲
      ‖g x - ESU.eta‖ := by
  have d := (stable_ray (h.close hx) hz).diff (stable_ray (.const _) hz)
  simp only [Prod.mk_sub_mk,sub_self] at d
  change ‖space (rootRay (g x) .pos ξ - rootRay ESU.eta .pos ξ)‖ ≲ _
  hprice [d]

open scoped RM.BudgetPrice in
/-- The needed cost can be claimed even at a slightly different time. -/
lemma pay {y : Hy (V 4)} (hx : Ev (x ∈ FL.inner)) (hy : Ev (y ∈ FL.inner))
    (hz : ‖ξ‖ ≐ 1) (d : ‖x-y‖ ≺[coarse] 1) :
    Ev (N ^ (4*kap) * ‖FL.drift g .pos B x ξ‖ - N ^ (-100*kap) +
      tax * ‖space (rootRay (g x) .pos ξ) - space (rootRay ESU.eta .pos ξ)‖ ≤
        toll g B y ξ) := by
  have e : Ev (tax * ‖space (rootRay (g x) .pos ξ) - space (rootRay ESU.eta .pos ξ)‖ ≤
      N ^ (0.2:ℝ) * ‖g x - ESU.eta‖) := by price [h.speed_shift hx hz]
  have c : Ev (N ^ (4*kap) * ‖FL.drift g .pos B x ξ - FL.drift g .pos B y ξ‖ +
      N ^ (0.2:ℝ) * ‖g x - g y‖ ≤ N ^ (-100*kap)) := by
    price [h.shift hx hy hz d]
  have n : Ev (0 < N) := by price []
  filter_upwards [e,c,n] with i e c n
  unfold toll
  linear_combination e + c + (N ^ (4*kap)) *
    (norm_sub_norm_le (FL.drift g .pos B x ξ) (FL.drift g .pos B y ξ)) +
    (N ^ (0.2:ℝ)) * (norm_sub_le_norm_sub_add_norm_sub (g x) (g y) ESU.eta)

open scoped RM.BudgetPrice in
omit h in
lemma near_step {δ : Hy ℝ} (hp : Ev (0 < δ)) (hd : δ ≺[coarse] 1)
    (hx : Ev (‖x‖ ≤ 0.000009))
    {y : Hy (V 4)} (hy : Ev (‖y-x‖ ≤ δ)) {T : Hy ℝ} {X w : Hy (V 3)}
    (hw : ‖w‖ ≲ 1) (hpen : Ev (|T-y 0|/δ + tax * ‖space y-X‖ ≤ cap))
    {t : Hy ℝ} (ht : Ev (t ∈ Set.Ioc T (T+δ))) :
    ∃ z : Hy (V 4), ‖x-z‖ ≺[coarse] 1 ∧ Ev (z ∈ FL.inner) ∧
      Ev (z 0 = t) ∧ Ev (‖space z - (X + (t-T) • w)‖ ≤ radius) := by
  change Ev (T < t ∧ t ≤ T+δ) at ht
  have dt : t-T ≺[coarse] 1 := by
    have hr : Ev (|t-T| ≤ δ) := by aprice [ht]
    aprice [hr,hd]
  have d : t - x 0 ≺[coarse] 1 := by
    have dy : y 0 - x 0 ≺[coarse] 1 := by
      change (y - x) 0 ≺[coarse] 1
      hprice [hy,hd]
    have dT : T-y 0 ≺[coarse] 1 := by price [hp,hd,hpen]
    have e : Ev (t-x 0 = t-T + ((T-y 0)+(y 0-x 0))) := .of_forall (by intro; rarith)
    aprice [e,dy,dt,dT]
  let z : Hy (V 4) := x + Pi.single 0 (t-x 0)
  have dz : ‖x-z‖ ≺[coarse] 1 := by
    simp only [z,sub_add_cancel_left, norm_neg, Pi.norm_single]
    hprice [d]
  refine ⟨z,dz,?_,.of_forall (by intro; simp [z]), ?_⟩
  · change Ev (‖z‖ ≤ 0.00001)
    hprice [hx,dz]
  · have dy : ‖space (y-x)‖ ≺[coarse] 1 := by hprice [hy,hd]
    have ds : ‖space (x-z)‖ ≺[coarse] 1 := by hprice [dz]
    have e : Ev (space z - (X+(t-T) • w) =
        space y - X - ((space (y-x) + space (x-z)) + (t-T) • w)) :=
      .of_forall (by intro; ext; simp only [space,Pi.sub_apply,Pi.add_apply]; abel)
    hprice [sz e,dy,ds,dt,hw,hpen,hp]

lemma gain (δ : Hy ℝ) (hp : Ev (0 < δ)) (hd : δ ≺[coarse] 1) :
    Ev (Gain g B (mollify g B δ)) := by
  unfold Gain
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun ξ => ev_imp.mpr fun hz => ?_
  let d : Hy ℝ := N ^ (4*kap) * ‖FL.drift g .pos B x ξ‖ - N ^ (-100*kap)
  let v : Hy (V 4) := rootRay (g x) .pos ξ
  let w : Hy (V 3) := space (rootRay ESU.eta .pos ξ)
  have xi : Ev (x ∈ FL.inner) :=
    hx.mono fun q => show ‖x‖ ≤ 0.00001 from q.trans (by norm_num)
  have zn : ‖ξ‖ ≐ 1 := by unfold usable at hz; aprice [hz]
  have ne : Ev (ξ ≠ 0) :=
    (show Ev (0 < ‖ξ‖) by aprice [zn]).mono fun p => norm_pos_iff.mp p
  have vt : Ev (v 0 = 1) :=
    ((h.regular xi).and ne).mono fun p => p.1.base.time_rootRay _ p.2
  have rw : Ev (rad w = 1) := ne.mono fun q => by
    simp only [w, space_rootRay_eta, show Sense.pos.val = 1 from rfl, one_smul, rad_dir q]
  have c : Ev (∀ y : V 4, ‖y-x‖ ≤ δ → ∀ (T : ℝ) (X : V 3),
      |T-y 0|/δ + tax * ‖space y-X‖ ≤ cap → ∀ t ∈ Set.Ioc T (T+δ),
        Claim g B t (X+(t-T) • w) (d + tax * ‖space v - w‖)) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy =>
      ev_forall.mpr fun T => ev_forall.mpr fun X => ev_imp.mpr fun pen =>
        ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    have hw : ‖w‖ ≲ 1 := by hprice [rw]
    obtain ⟨z,dz,zi,z0,near⟩ := near_step hp hd hx hy hw pen ht
    filter_upwards [zi,z0,near,hz,h.pay xi zi zn dz] with i zi z0 near hz pay
    exact ⟨z,zi,z0,near,ξ,hz,pay⟩
  filter_upwards [h.funded,hp,vt,rw,c] with i f hp vt rw c using f.rise hp vt rw.le c

public theorem good : Good g B (clock g B) := by
  let p : Hy (ℝ → Prop) := fun δ => Gain g B (mollify g B δ)
  obtain ⟨hp,hd,e⟩ := tuned p h.gain
  refine ⟨e, ?_, fun y => Smoother.jet ((h.funded.and hp.left).mono fun v =>
    v.1.tiny v.2) (by aprice [hd]) y⟩
  filter_upwards [h.funded,hp.left] with i f hp using Smoother.bound (f.bounded hp) hp

end Stock
end Gauge

end

/-!
# Setting up the local problems

Our base frequency from `Engine` has to be corrected on patches
at the various shell scales (ADS `yescape`). This file sets up:

* the inputs from the spacetime analysis;
* the goals of this local construction;
* some tools shared by both cases (core and exterior).

In the construction itself we work just with the two smooth
extensions of the solder, periodic in time. Thus we first formulate
simplified packet assumptions about each cabin, and check they follow
from being `Packed` with the spacetime state and having `Fitted`
fields. This includes matching of derivatives up to the wall.

To see the goal here see `Ready`. We want a frequency function `T.freq`
increasing slowly along the null flow on the cabin; also a scalar
`T.fee`, the time penalty needed to pay the drift and the errors of
the partition of unity. On wall cabins the modification of the base
function is in fact by a scalar; we include estimates for the wall.
-/

noncomputable section

open Action WGeo.Ray Micro RM Ultra Years Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

@[expose] public section

/-! ### Local assumptions -/

abbrev Legs := Bool → ESU → Mat 4 4

def cloth (a : Legs) (b : Bool) (p : ESU) :=
  (a b p)ᵀ * ESU.eta * a b p

section
variable [StagePt]

def gap (a : Legs) (b : Bool) := a b - splitSolder b

def hole (a : Legs) (b : Bool) := cloth a b - splitMetric b

def Still (a : Legs) (C : Cabin) :=
  ∀ p ∈ C.spot, gap a (face C.c) p = 0

end

variable [Request] [Design]

namespace Edge
open Leak.Rays MeasureTheory

section
variable [Moment] [Horizon] [Tempo]

def stripe (C : Cabin) (p : ESU) (u : Sense) (w : ℝ) :=
  Polar C.c C.R ∧ |su u p| ≤ C.R * C.Λ ^ w

variable [StagePt]

def ray (b : Bool) (p : ESU) (u : Sense) :=
  rootRay (splitMetric b p) .pos (nun u p)

/-- Either a full gradient bound, or a stripe with a bound in its direction. -/
def Due (C : Cabin) (a : Legs) (b : Bool) (p : ESU) (r w z : ℝ) : Prop :=
  (∀ i, C.R * ‖Ederiv i (gap a b) p‖ ≤ r) ∨ ∃ u, stripe C p u w ∧
    ∀ i, C.R * ‖Ederiv i (hole a b) p *ᵥ ray b p u‖ ≤ r + C.Λ ^ z

def Debt (C : Cabin) (a : Legs) (e : ℝ → ℝ) :=
  MemLp e 2 volume ∧ lpNorm e 2 volume ≤ √(C.R) * C.Λ ^ (-0.01:ℝ) ∧
    ∀ᵐ t : ℝ, ∀ p ∈ C.spot, p.1 = t → ∀ b, side b p →
      Due C a b p (e t) (-0.10) (-0.05)

structure Control (C : Cabin) (a : Legs) : Prop where
  small : ∀ p ∈ C.spot, ∀ b, side b p → ‖gap a b p‖ ≤ C.Λ ^ (-0.10:ℝ)
  grad : ∀ p ∈ C.spot, ∀ b, side b p → ∀ i,
    C.R * ‖Ederiv i (gap a b) p‖ ≤ C.Λ ^ (0.012:ℝ)
  debt : ∃ e, Debt C a e

end
end Edge

def model (C : Cabin) (a : Legs) (y : V 4) :=
  (ESU.z (C.plot y) ^ 2)⁻¹ •
    ((C.J y)ᵀ * cloth a (face C.c) (C.plot y) * C.J y)

section
variable [Scene] [Pace] [Stage] [Span]

/-- Basic solder estimates on the cylinder. -/
structure Deck (a : Hy Legs) : Prop where
  low (b : Bool) : LowCoeff (a b)
  small (b : Bool) (p : Hy ESU) (hs : Ev (side b p)) : Ultra.Near (𝓝 1) (a b p)

/-- Packet assumptions for a single cabin, using a model metric field `g`
needed only in the core. -/
structure Load (a : Hy Legs) (C : Hy Cabin) (g : Hy Gauge.MetricFn) : Prop where
  valid : Valid C
  edge : Ev (¬ C.Core) → Ev (Edge.Control C a)
  core : Ev C.Core → Ev (¬ Still a C) →
    FL.Licensed C.Λ g ∧ Ev (Set.EqOn g (model C a) FL.box)

end

/-! ### The goal -/

/-- The estimates are requested on a slightly smaller spot. -/
def aboard (C : Cabin) (p : ESU) :=
  dist p C.c ≤ 0.0000012 * C.R

/-- Normalized characteristic. -/
structure Key (G : Mat 4 4) (ζ : V 4) : Prop where
  time : ζ 0 = -1
  root : ζ 0 + hroot G .pos (space ζ) = 0

structure Ticket where
  freq : Weight
  fee : ℝ → ℝ
  factor : ESU → ℝ

/-- Wall estimates (if we are at a wall point, the modification is
in fact given by a scalar factor). -/
structure Rail [Moment] [StagePt] (a : Legs) (F : Weight) (T : Ticket)
    (p : ESU) : Prop where
  eq : ∀ q ζ, T.freq q ζ = T.factor q * F q ζ
  cm : CmAt ESU 1 T.factor p
  small : |T.factor p - 1| ≤ N ^ (-10*kap)
  slope (i : Fin 4) : |Ederiv i T.factor p| ≤ deriv T.fee p.1
  gap (b : Bool) : ‖gap a b p‖ ≤ N ^ (-2*kap)
  grad (b : Bool) (i : Fin 4) :
    ‖Ederiv i (Hour.gap a b) p‖ ≤ N ^ (-2*kap) * deriv T.fee p.1

section
variable [Scene] [Span]

/-- Requirements on the fee. -/
structure Charge (C : Hy Cabin) (f : Hy (ℝ → ℝ)) : Prop where
  small (t : Hy ℝ) (ht : t ≲[faint] 1) : Ev (|f t| ≤ N ^ (-kap))
  jet (t : Hy ℝ) (ht : t ≲[faint] 1) : AllJetAt coarse 1 f t
  nonneg : Ev (∀ t, 0 ≤ deriv f t)
  floor : Ev (∀ p, aboard C p → N ^ (-3*kap) ≤ C.R * deriv f p.1)

variable [Pace] [Stage]

structure Ready (a : Hy Legs) (C : Hy Cabin) (F : Hy Weight) (T : Hy Ticket) : Prop where
  charge : Charge C T.fee
  wall : Ev (∀ p, aboard C p → ESU.z p = 0 → Rail a F T p)
  hom : Ev (∀ p, aboard C p → scales (T.freq p))
  jet (s : Hy Patch) (x ζ : Hy (V 4)) (hx : Roomy x) (hz : Nice ζ)
      (hp : Ev (aboard C (s.pt x))) :
    AllJetAt coarse 1 (over s T.freq) (x,ζ)
  trip (b : Bool) (p : Hy ESU) (ζ : Hy (V 4))
      (hp : Ev (aboard C p)) (hs : Ev (onSide b p)) (hz : Ev (Key (cloth a b p) ζ)) :
    1 ≲[faint] F p ζ ∧
    Ev (0 < F p ζ ∧ |T.freq p ζ - F p ζ| ≤ N ^ (-10*kap) ∧
      ride (cloth a b) T.freq p ζ ≤
        iota / 2 * sigma * F p ζ + N ^ (-kap) * deriv T.fee p.1)

end

/-! ### Common estimates -/

section
omit [Request] [Design]

lemma Key.sheet {G : Mat 4 4} {ζ : V 4} (hz : Key G ζ) : Sheet G ζ :=
  ⟨hz.root, by rw [hz.time]; norm_num⟩

lemma time_dist (p q : ESU) : |p.1-q.1| ≤ dist p q := by
  rw [← Real.dist_eq, Prod.dist_eq]
  exact le_max_left ..

lemma spot_near {C : Cabin} {p : ESU} (hp : p ∈ C.spot) :
    dist p C.c ≤ C.R := by
  change dist p C.c ≤ 0.0000015*C.R at hp
  aprice [hp,dist_nonneg (x := p) (y := C.c)]

lemma aboard.spot {C : Cabin} {p : ESU} (hp : aboard C p) : p ∈ C.spot := by
  change dist p C.c ≤ 0.0000015*C.R
  unfold aboard at hp
  aprice [hp,dist_nonneg (x := p) (y := C.c)]

lemma aboard.near {C : Cabin} {p : ESU} (hp : aboard C p) : dist p C.c ≤ C.R :=
  spot_near hp.spot

lemma aboard.eventually {C : Cabin} {p : ESU} (hp : aboard C p) (hr : 0 < C.R) :
    ∀ᶠ q in 𝓝 p, q ∈ C.spot :=
  Metric.closedBall_mem_nhds_of_mem
    (show dist p C.c < _ by unfold aboard at hp; aprice [hp,hr])

lemma on_side {b : Bool} {p : ESU} (hp : onSide b p) : side b p := by
  cases b
  · exact le_of_lt hp
  · exact hp

end

section
variable [Moment] [Horizon]

/-- Time interval interior to warm. -/
def comfy := Set.Ioo (-0.90*L) (tT - 0.03*L)

lemma comfy_warm : comfy ⊆ warm := by
  rintro t ⟨h,k⟩
  exact ⟨by aprice [h,L_pos],by aprice [k,L_pos]⟩

lemma warm_hearth : warm ⊆ hearth := by
  rintro t ⟨h,k⟩
  exact ⟨by aprice [h,L_pos],by aprice [k,L_pos]⟩

lemma cabin_time (l : 1000 < L) {C : Cabin} (h : C.Shape) {p : ESU}
    (hp : dist p C.c ≤ C.R) : p.1 ∈ comfy := by
  have d := (time_dist p C.c).trans (hp.trans h.le)
  change -0.90*L < p.1 ∧ p.1 < tT - 0.03*L
  obtain ⟨hw,hk⟩ := h.time
  constructor <;> linarith only [hw,hk,l,(abs_le.mp d).1,(abs_le.mp d).2]

end

section
variable [Scene] [Pace] [Span]
variable {C : Hy Cabin}

lemma radius (h : Valid C) : Ev (0 < C.R ∧ C.R ≤ 1) :=
  h.shape.mono fun q => ⟨q.pos,q.le⟩

open scoped Years.TimePrice

lemma cabin_comfy (h : Valid C) :
    Ev (∀ p : ESU, dist p C.c ≤ C.R → p.1 ∈ comfy) := by
  have l : Ev (1000 < L) := by price []
  filter_upwards [h.shape,l] with i s l using fun _ => cabin_time l s

variable [Timing] [GoodSpan]

lemma cabin_hearth (h : Valid C) {p : Hy ESU} (hp : Ev (aboard C p)) :
    Ev (foldTime p.1 ∈ hearth) := by
  filter_upwards [hp,cabin_comfy h,Timing.room] with i hp h r
  have t := warm_hearth (comfy_warm (h _ hp.near))
  rwa [r.fold_eq t]

open scoped RM.BudgetPrice

lemma radius_coarse (h : Valid C) : C.R ≐[coarse] 1 := by
  have e := h.floor
  unfold Cabin.Λ at e
  price [e,radius h, Timing.P_upper C.c.1]

lemma bandwidth (h : Valid C) :
    Ev (0 < C.Λ) ∧ C.Λ ≐[coarse] 1 ∧ 1 ≺[faint] C.Λ := by
  have e := h.floor
  unfold Cabin.Λ at e ⊢
  price [e,radius h,Timing.P_upper C.c.1]

end

/-- Time scale is faint. -/
lemma faint_time [Scene] [Pace] [Span] [Sparse] [Timing] [GoodSpan] {t : Hy ℝ}
    (ht : Ev (t ∈ hearth)) : t ≲[faint] 1 := by
  change Ev (-4*L ≤ t ∧ t ≤ tT + 3*L) at ht
  unfold L at ht
  price [ht,faint_M,Timing.tT_bounds.right]

lemma time_price [Scene] [Pace] [Span] [Sparse] [Timing] [GoodSpan]
    {C : Hy Cabin} (h : Valid C) :
    C.c.1 ≲[faint] 1 := by
  refine faint_time ?_
  filter_upwards [cabin_comfy h,(radius h).left] with i hi pos
  exact warm_hearth (comfy_warm (hi _ (by rw [dist_self]; exact pos.le)))

/-! ### A basic fee -/

section
variable [Moment]

/-- Pay a tiny fixed cost at the cabin scale. -/
def dues (C : Cabin) (t : ℝ) :=
  N ^ (-2*kap) * step ((t-C.c.1)/C.R)

lemma dues_size (C : Cabin) (t : ℝ) : |dues C t| ≤ N ^ (-2*kap) := by
  unfold dues
  aprice [N_pos,step_range ((t-C.c.1)/C.R)]

lemma dues_deriv (C : Cabin) (t : ℝ) :
    HasDerivAt (dues C)
      (N ^ (-2*kap) * (deriv step ((t-C.c.1)/C.R)*(1/C.R))) t :=
  ((smooth_step.differentiable (by simp) _).hasDerivAt.comp t
    (((hasDerivAt_id' t).sub_const C.c.1).div_const C.R)).const_mul _

lemma dues_nonneg {C : Cabin} (h : 0 < C.R) (t : ℝ) :
    0 ≤ deriv (dues C) t := by
  rw [(dues_deriv ..).deriv]
  aprice [h,N_pos,step_slope ((t-C.c.1)/C.R)]

end

open scoped Years.TimePrice RM.BudgetPrice in
lemma dues_charge [Scene] [Pace] [Span] [Sparse] [Timing] [GoodSpan]
    {C : Hy Cabin} (h : Valid C) : Charge C (dues C) where
  small t _ := by
    have w : Ev (|dues C t| ≤ N ^ (-2*kap)) := .of_forall (dues_size ..)
    price [w]
  jet t ht := by
    unfold dues
    let t0 : Hy ℝ := C.c.1
    have h0 : t0 ≲[faint] 1 := time_price h
    change AllJetAt coarse 1 (fun y => N ^ (-2*kap)* step ((y-t0)/C.R)) t
    jprice [h0,radius_coarse h,ht,step_jet ((t-t0)/C.R)]
  nonneg := (radius h).left.mono fun p => dues_nonneg p
  floor := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    have t : Ev (|(p.1-C.c.1)/C.R| ≤ 1/2) := by
      filter_upwards [hp,(radius h).left] with i hp hr
      rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
      exact (time_dist ..).trans ((show dist p C.c ≤ _ from hp).trans (by aprice [hr]))
    have e : Ev (deriv (dues C) p.1 = N ^ (-2*kap) *
        (deriv step ((p.1-C.c.1)/C.R) * (1/C.R))) :=
      .of_forall (dues_deriv ..).deriv
    have s : Ev (0 ≤ deriv step ((p.1-C.c.1)/C.R)) := .of_forall (step_slope _)
    price [e,s,radius h,step_fast t]

/-! ### Metric regularity -/

namespace Deck
open SmoothBranching.Extensions
variable [Scene] {a : Hy Legs} (h : Deck a) (b : Bool)

omit [Request] [Design] [Scene] in
lemma stable_metric {e : Hy (Mat 4 4)} (he : ‖e‖ ≲ 1) :
    Stable (fun x => xᵀ * ESU.eta * x) e :=
  .smooth ((contDiff_id.matrix_transpose.matrix_mul contDiff_const).matrix_mul contDiff_id) he

omit [Request] [Design] [Scene] in
lemma symm (a : Legs) (b : Bool) (p : ESU) : (cloth a b p)ᵀ = cloth a b p := by
  unfold cloth
  rw [transpose_mul,transpose_mul,transpose_transpose,eta_reg.symm,Matrix.mul_assoc]

include h

lemma close (p : Hy ESU) (hp : Ev (side b p)) : Close (cloth a b p) := by
  have r := h.small b p hp
  apply near_iff.mpr
  have e := (stable_metric (bounded_near r)).diff
    (stable_metric (e := 1) (by aprice []))
  simp only [transpose_one, Matrix.one_mul,Matrix.mul_one] at e
  unfold cloth
  aprice [e,near_iff.mp r]

lemma cm : Ev (Cm ESU ∞ (cloth a b)) :=
  (h.low b).smooth.mono fun c => (c.matrix_transpose.matrix_mul cm_const).matrix_mul c

lemma shore {p : Hy ESU} (hp : Ev (side b p)) {ζ : Hy (V 4)}
    (hz : Ev (Key (cloth a b p) ζ)) : Shore (cloth a b p) ζ :=
  ⟨h.close b p hp,hz.mono Key.sheet⟩

lemma clean [DispersionAPI] {p : Hy ESU} {ζ : Hy (V 4)}
    (hz : Shore (cloth a b p) ζ) : Ev (Clean (cloth a b) p ζ) :=
  clean_ev hz.1 hz.spatial ((h.cm b).mono fun c => c.cmAt.of_le (by simp))
    (.of_forall (symm a b))

variable [LocalGeoAPI] (s : Hy Patch) {x : Hy (V 4)}

lemma jet (hx : Roomy x) : JetAt coarse 2 1 (fun y => a b (s.pt y)) x :=
  patch_jet (k := 2) hx ((h.low b).smooth.mono fun c => c.cmAt.of_le
    (WithTop.coe_le_coe.mpr le_top)) fun l hl =>
      (h.low b).bound l (hl.trans (by decide)) _

lemma metric_jet (hx : Roomy x) :
    JetAt coarse 2 1 (fun y => cloth a b (s.pt y)) x := by
  unfold cloth; ajprice [h.jet b s hx]

end Deck

/-! ### Transfer to the periodic fields -/

section
omit [Request] [Design]
variable [LocalGeoAPI]

lemma unique_side (s : Patch) (b : Bool) :
    UniqueDiffOn ℝ {x | side b (s.pt x)} := by
  have m (x : V 4) : sleeve x * x 3 ≤ 0 ↔ x 3 ≤ 0 :=
    ⟨fun h => by aprice [sleeve_pos x,h], fun h => by aprice [sleeve_pos x,h]⟩
  simp only [side,z_pt,mul_nonneg_iff_of_pos_left (sleeve_pos _),m]
  have l : IsLinearMap ℝ (fun x : V 4 => x 3) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  split
  · exact uniqueDiffOn_convex (convex_halfSpace_ge l _)
      ⟨fun _ => 1, mem_interior_iff_mem_nhds.mpr
        ((continuous_apply _).continuousAt.eventually (le_mem_nhds zero_lt_one))⟩
  · exact uniqueDiffOn_convex (convex_halfSpace_le l _)
      ⟨fun _ => -1, mem_interior_iff_mem_nhds.mpr
        ((continuous_apply _).continuousAt.eventually (ge_mem_nhds (by norm_num)))⟩

lemma deriv_side {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ESU → E} {p : ESU} {b : Bool} (hp : side b p)
    (hf : CmAt ESU 1 f p) (hg : CmAt ESU 1 g p)
    (e : ∀ᶠ q in 𝓝 p, side b q → f q = g q) (i : Fin 4) :
    Ederiv i f p = Ederiv i g p := by
  obtain ⟨s,x,_,rfl⟩ := Patch.cover p
  have t := (unique_side s b x hp).eq
    (((s.cmAt_pt (by simp)).mp hf).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    ((((s.cmAt_pt (by simp)).mp hg).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_iff.mpr (s.cd_pt.continuous.continuousAt.eventually e))
      (e.self_of_nhds hp))
  rw [s.deriv_pt hf,s.deriv_pt hg,t]

end

section
variable [Moment] [Horizon] {C : Cabin}

lemma box_dist (s : C.Shape) (r : C.Precise) {y : V 4} (hy : y ∈ FL.box) :
    dist (C.plot y) C.c ≤ C.R := by
  change ‖y‖ ≤ 0.00002 at hy
  exact (r.dist y (by aprice [hy])).trans (by aprice [hy,s.pos])

lemma face_core (s : C.Shape) (r : C.Precise) (p : ESU) (hp : dist p C.c ≤ C.R) :
    onSide (face C.c) p := by
  have z := r.pole p hp
  have c := r.pole C.c (Metric.mem_closedBall_self s.pos.le)
  have d : |ESU.z p - ESU.z C.c| ≤ 1 := by
    refine le_trans ?_ (hp.trans s.le)
    rw [Prod.dist_eq]
    refine le_trans ?_ (le_max_right ..)
    change |(p.2.1 - C.c.2.1) 3| ≤ dist p.2.1 C.c.2.1
    rw [dist_eq_norm]
    exact norm_le_pi_norm (p.2.1 - C.c.2.1) 3
  simp only [onSide,face,decide_eq_true_eq]
  split <;> rename_i h <;> aprice [z,c,d,h]

end

namespace Transfer

variable [Dial] [Fleet] [Vessel]

section
variable [StagePt] [Voyage] [Aim] [UIdx] [Moment] [Horizon]

lemma contact {f : ESU → Phase} (r : Room) (h : Set.EqOn f actual (iSlab warm))
    (p : ESU) (hp : p.1 ∈ comfy) (b) (hs : side b p) :
    mast f b p = trueLeg b p := by
  have t := comfy_warm hp
  simp only [mast,r.fold_eq (warm_hearth t),Prod.mk.eta]
  cases b
  · change otherSolder f p = otherSolder actual p
    have e : Reflection.wall.map p ∈ iSlab warm :=
      ⟨t,show 0 ≤ ESU.z (ESU.mirror p) by rw [ESU.z_mirror]; exact neg_nonneg.mpr hs⟩
    simp only [otherSolder, otherConn, Reflection.pull, h e]
  · exact congrArg Phase.solder (h (show p ∈ iSlab warm from ⟨t,hs⟩))

/-- Inputs for transfer on this cabin. -/
structure Bridge (a : Legs) (C : Cabin) : Prop where
  shape : C.Shape
  time (p : ESU) : dist p C.c ≤ C.R → p.1 ∈ comfy
  here (p : ESU) : p.1 ∈ comfy → ∀ b, side b p → a b p = trueLeg b p
  cm (b : Bool) : Cm ESU 1 (a b)
  leg (b : Bool) : Cm ESU 1 (trueLeg b)
  split (b : Bool) : Cm ESU 1 (splitSolder b)
  both (b : Bool) (p : ESU) : side b p → splitMetric b p = bothMetric p

namespace Bridge

variable {a : Legs} {C : Cabin} (h : Bridge a C) {p : ESU} {b : Bool}
include h

lemma g_eq (ht : p.1 ∈ comfy) (hs : side b p) : cloth a b p = trueG b p := by
  rw [cloth,h.here p ht b hs]; rfl

lemma model_eq (r : C.Precise) : Set.EqOn C.metric (model C a) FL.box := by
  intro y hy
  have d := box_dist h.shape r hy
  rw [model, h.g_eq (h.time _ d) (on_side (face_core h.shape r _ d))]
  rfl

lemma gap_eq (ht : p.1 ∈ comfy) (hs : side b p) :
    gap a b p = legGap b p :=
  congrArg (· - _) (h.here p ht b hs)

lemma quiet (r : C.Precise) (q : C.Quiet) : Still a C :=
  fun p hp =>
    (h.gap_eq (h.time _ (spot_near hp))
      (on_side (face_core h.shape r p (spot_near hp)))).trans (q p hp)

lemma time_near (hp : p ∈ C.spot) : ∀ᶠ q : ESU in 𝓝 p, q.1 ∈ comfy :=
  continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds (h.time _ (spot_near hp)))

variable [LocalGeoAPI]

lemma d_eq (hp : p ∈ C.spot) (hs : side b p) (i) :
    Ederiv i (gap a b) p = dGap b p i :=
  deriv_side (g := legGap b) hs (((h.cm b).sub (h.split b)).cmAt)
    (((h.leg b).sub (h.split b)).cmAt)
    ((h.time_near hp).mono fun _ ht => h.gap_eq ht) i

lemma dg_eq (hp : p ∈ C.spot) (hs : side b p) (i) :
    Ederiv i (hole a b) p = dgGap b p i :=
  let cm {f : ESU → Mat 4 4} (c : Cm ESU 1 f) :=
    (c.matrix_transpose.matrix_mul (cm_const (y := ESU.eta))).matrix_mul c
  let m : CmAt ESU 1 (splitMetric b) p := (cm (h.split b)).cmAt
  deriv_side (f := hole a b) (g := trueG b - splitMetric b) hs
    ((cm (h.cm b)).cmAt.sub m) ((cm (h.leg b)).cmAt.sub m)
    ((h.time_near hp).mono fun _ ht hs => congrArg (· - _) (h.g_eq ht hs)) i

lemma edge [Tempo] (e : C.EdgeControl) : Edge.Control C a where
  small p hp b hs := by
    rw [h.gap_eq (h.time _ (spot_near hp)) hs]
    exact e.gap p hp b hs
  grad p hp b hs i := by
    rw [h.d_eq hp hs]
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (dGap b p) i) h.shape.pos.le).trans
      (e.grad p hp b hs)
  debt := by
    obtain ⟨f,m,c,v⟩ := e.error
    refine ⟨f,m,c,v.mono fun t ht p hp t' b hs => ?_⟩
    rcases ht p hp t' b hs with k | ⟨u,P,S,r⟩
    · left
      intro i
      rw [h.d_eq hp hs]
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (dGap b p) i) h.shape.pos.le).trans k
    · refine .inr ⟨u,⟨P,S⟩, fun i => ?_⟩
      rw [h.dg_eq hp hs,Edge.ray,h.both _ _ hs]
      exact r i

end Bridge
end

end Transfer

section

variable [Scene] [Stage] [StageCost]

lemma split_cm (b : Bool) : Ev (Cm ESU 1 (splitSolder b)) := by
  filter_upwards [(StageCost.solder b).cm 1] with i c
  simpa only [sub_add_cancel] using! (c.add (cm_const (y := 1)))

lemma split_both : Ev (∀ (b : Bool) (p : ESU), side b p → splitMetric b p = bothMetric p) := by
  filter_upwards [StageCost.metric_match] with i e
  intro b p hs
  cases b
  · rcases lt_or_eq_of_le (show ESU.z p ≤ 0 from hs) with h|h
    · exact splitMetric_eq h
    · exact (e [] (by decide) p h).symm.trans (splitMetric_eq (b := true) h.ge)
  · exact splitMetric_eq hs

end

namespace Transfer

variable [Dial] [Fleet] [Scene] [Stage] [Vessel] [Span] [Voyage] [Shot]
variable {f : Hy (ESU → Phase)}

lemma deck (h : Fitted f) : Deck (mast f) where
  low := h.low
  small b p hs := by
    intro s hs'
    obtain ⟨ε,hε,ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs'
    change Ev (mast f b p ∈ s)
    filter_upwards [h.small ε hε,hs] with i hi hs
    apply ball
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hi p b hs

variable [Pace] [Timing] [GoodSpan] [StageCost] [LocalGeoAPI] [CabinAPI]

/-- Transfer of all local inputs from a fitted field and the packet
conclusion, using smoothness of the original legs. -/
lemma load (h : Fitted f) (leg : Ev (∀ b, Cm ESU 1 (trueLeg b)))
    {C : Hy Cabin} (v : Valid C) (p : Packed C) : Load (mast f) C C.metric := by
  have bridge : Ev (Bridge (mast f) C) := by
    have c : Ev (∀ b, Cm ESU 1 (mast f b)) :=
      eventually_all.mpr fun b => (h.low b).smooth.mono fun c => c.of_le (by simp)
    have s : Ev (∀ b, Cm ESU 1 (splitSolder b)) := eventually_all.mpr split_cm
    filter_upwards [v.shape,cabin_comfy v,Timing.room,h.contact,c,leg,s,split_both]
      with i v t room e c l s both using ⟨v,t,contact room e,c,l,s,both⟩
  refine ⟨v,fun ext => (bridge.and (p.edge ext)).mono fun b => b.1.edge b.2, ?_⟩
  intro core nz
  have r := CabinAPI.precise v core
  refine ⟨p.core core ?_, (bridge.and r).mono fun b => b.1.model_eq b.2⟩
  filter_upwards [bridge,r,nz] with i b r n using mt (b.quiet r) n

end Transfer

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Hour
