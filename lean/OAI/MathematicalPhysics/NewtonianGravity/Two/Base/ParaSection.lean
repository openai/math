module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Base.Realize
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Action
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Osc.OscSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Peel.PeelProfile
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Peel.PeelBasic
import OAI.MathematicalPhysics.NewtonianGravity.Two.Wind
import OAI.MathematicalPhysics.NewtonianGravity.Attitude
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Ports including the parabolic threshold: section

The inputs for this construction are a canonical oscillator decoder and
the peeling of its Hamiltonian (`Patch`). Only *one* small positive cut
is needed. Between the cut and the turn or the end, we will have a whole
arc in the profile, with phase and clock.

Here we set up the domain (`Wide`), collect some algebra, and construct
the canonical sections with attitude (see `Sound`). See also:
* `ParaWind`: along the arc, realizing the port;
* `ParaEnd`: relabeling at infinity.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Base

open Set Filter Symp Triple Geographic
open scoped ContDiff FastNormed Topology Real

/-- The peeled oscillator. Reference energy `h₀` enters peeling with a minus sign. -/
structure Patch where
  s : Split
  m₀ : M
  h₀ : ℝ
  pos : m₀.Pos
  setup : Osc.Setup s m₀ (-h₀)
  osc : Osc.Decoder setup
  peel : Peel.Profile setup.problem osc.R

namespace Label

abbrev m (x : Label) := x.1
abbrev h (x : Label) := x.2.1
abbrev z (x : Label) : Osc.Z := (x.2.2.1, x.2.2.2.1)
abbrev b (x : Label) := x.2.2.2.2.1

end Label

namespace Patch

variable (A : Patch)

abbrev P := A.setup.problem

def base : Foot := (A.m₀, A.h₀, 0, 0)

def action (x : Label) := binaryAction A.s x.m x.h 0 + x.b

def par (x : Label) := Wind.par (A.s.k x.m) (A.s.kappa x.m) x.h

/-- Input to peeling; at radial momentum p. -/
def seed (x : Label) (p : ℝ) : Osc.X :=
  ((x.m, p), ((-phase x, A.action x), x.z), 0, -x.h)

/-- Pole denominator on the labeled side. -/
def D (x : Label) (p : ℝ) : ℝ := A.P.D (A.seed x p)

/-- Output in oscillator coordinates. -/
def arc (x : Label) (p : ℝ) : Osc.X := A.peel.C (A.seed x p)

/-- Peel and decode. We will keep a fixed cut p=c, while also using
variable p to follow the orbit. -/
def out (p : ℝ) (x : Label) : RPt 3 := A.osc.decode (A.arc x p)

def clock (x : Label) (p : ℝ) := A.osc.clock (A.arc x p)

/-! ### Pointwise peeling laws -/

/-- At a regular point on the arc. -/
structure Strong (e : Osc.X) : Prop where
  smooth : ContDiffAt ℝ ∞ A.peel.C e
  energy : (A.peel.C e).h = e.h
  safe : A.peel.C e ∈ A.osc.safe
  left : A.peel.invC (A.peel.C e) = e
  periodic (n : ℤ) (t : ℝ) :
    A.peel.C (e.add (2 * π * n) t) = (A.peel.C e).add (2 * π * n) t
  sym (g) : g ∈ Osc.reflections →
    A.peel.C (e.mapZ g) = (A.peel.C e).mapZ g
  mom : Osc.mom (A.peel.C e).z = Osc.mom e.z
  lat : FullOK (A.peel.C e).z.1
  preserves : Preserves A.P.Ω A.P.Ω (fderiv ℝ (fun u => (A.peel.C (e.1, u)).2) e.2)
  comparable : A.P.D (A.peel.C e) ≤ 2 * A.P.D e ∧ A.P.D e ≤ 2 * A.P.D (A.peel.C e)
  close : |A.P.D (A.peel.C e) - A.P.D e| ≤ √(A.P.D e) ^ 3
  solves : HasDerivAt (fun s => (A.peel.C (e.atP s)).2)
    (A.P.field (A.P.full A.osc.R) (A.peel.C e)) e.p
  turn : e.p = 0 → A.peel.C (A.P.rev (A.P.shear e)) = A.P.rev (A.peel.C e)

/-- At an endpoint at infinity. -/
structure Tip (e : Osc.X) : Prop where
  z : Tendsto (fun p => (A.peel.C (e.atP p)).z) (𝓝[>] e.p) (𝓝 (A.peel.toEnd e).z)
  θ : Tendsto (fun p => (A.peel.C (e.atP p)).θ) (𝓝[>] e.p) atTop
  t : Tendsto (fun p => (A.peel.C (e.atP p)).t) (𝓝[>] e.p) atTop
  zero : e.p = 0 → A.peel.toEnd e = e
  equator : A.peel.toEnd (e.mapZ Osc.equator) = (A.peel.toEnd e).mapZ Osc.equator
  clock (t : ℝ) : A.peel.toEnd (e.add 0 t) = (A.peel.toEnd e).add 0 t

lemma equator_mem : Osc.equator ∈ Osc.reflections := .inl rfl
lemma meridian_mem : Osc.meridian ∈ Osc.reflections := .inr rfl

lemma mom_of_conserved {z z' : Osc.Z} (h : ∀ J ∈ Osc.integrals, J z = J z') :
    Osc.mom z = Osc.mom z' := by
  ext i
  exact h (fun z => Osc.mom z i) ⟨i, rfl⟩

private lemma eventually_lat : ∀ᶠ z : Osc.Z in 𝓝 0, FullOK z.1 :=
  (continuous_fst.snd.fst.abs.tendsto _).eventually (gt_mem_nhds (fullOK_zero 3))

private lemma eventually_strong : ∀ᶠ e in A.P.good, A.Strong e := by
  have C := A.peel.canonical
  have t := (A.P.tendsto_z.mono_left A.P.good_le_near).comp C.tendsto
  filter_upwards [C.smooth, C.energy, C.tendsto.eventually A.osc.safe_mem, A.peel.inverse.left,
    C.periodic, C.sym, C.conserved, t.eventually eventually_lat, C.preserves,
    A.peel.comparable, A.peel.D_close, A.peel.solves, A.peel.turn]
  exact fun _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ i j k l =>
    ⟨h₁, h₂, h₃, h₄, h₅, h₆, mom_of_conserved h₇, h₈, h₉, i, j, k, l⟩

private lemma eventually_tip :
    ∀ᶠ e in A.P.near, 0 ≤ e.p → A.P.D e = 0 → A.Tip e := by
  have C := A.peel.toEnd_spec
  filter_upwards [C.zero, C.sym, C.equivariant, A.peel.escape] with e he hs hq hl hp hd
  obtain ⟨z, _, θ, t⟩ := hl hp hd
  exact ⟨z, θ, t, he, hs _ equator_mem, hq 0⟩

/-! ### Choosing a band -/

/-- A cut and a label to which the peeled arc laws will apply. Keeping the
reference pole data fixed, this permits the actual masses and energy of the
label to vary nearby. We fit whole windows into this condition. -/
structure Fit (c : ℝ) (x : Label) : Prop where
  pos : 0 < c
  neg : x.h < 0
  action_pos : 0 < A.action x
  bound : c^2/4 < A.D x c
  lat : FullOK x.z.1
  strong : ∀ p ∈ Icc 0 c, 0 < A.D x p → A.Strong (A.seed x p)
  tip : ∀ p ∈ Icc 0 c, A.D x p = 0 → A.Tip (A.seed x p)

def domain (r : ℝ) := band A.base r univ

/-- Regularity for labels with all phases. -/
structure Wide (c r : ℝ) : Prop where
  radius : 0 < r
  fit : ∀ ⦃x⦄, x ∈ A.domain r → A.Fit c x

lemma neg : A.h₀ < 0 := neg_pos.mp A.setup.h_pos

lemma P_action (m : M) (h w : ℝ) :
    A.P.action m (-h) w = binaryAction A.s m h w := by
  rw [Peel.Pole.action, mul_neg, ← sub_eq_add_neg]
  rfl

lemma P_L₀ : A.P.L₀ = binaryAction A.s A.m₀ A.h₀ 0 := A.P_action ..

lemma arc_params (x : Label) (p : ℝ) : (A.arc x p).1 = (x.m, p) :=
  A.peel.canonical.params _

lemma arc_mass (x : Label) (p : ℝ) : (A.arc x p).m = x.m :=
  congrArg Prod.fst (A.arc_params x p)

lemma bound_action {h : ℝ} (hh : h < 0) (w : ℝ) : 0 < w^2 - 2*h := by est [hh]

lemma tendsto_action {ι : Type} {l : Filter ι} {m : ι → M} {h : ι → ℝ}
    (hm : Tendsto m l (𝓝 A.m₀)) (hh : Tendsto h l (𝓝 A.h₀)) :
    Tendsto (fun i => binaryAction A.s (m i) (h i) 0) l (𝓝 A.P.L₀) := by
  rw [A.P_L₀]
  exact (ncAt_binaryAction A.s A.pos (bound_action A.neg 0)).analyticAt.continuousAt.tendsto.comp
    (f := fun i => (m i, h i, (0 : ℝ))) (hm.prodMk_nhds (hh.prodMk_nhds tendsto_const_nhds))

private lemma tendsto_seed :
    Tendsto (fun x => A.seed x 0) (comap foot (𝓝 A.base)) A.P.near := by
  have t : Tendsto foot (comap foot (𝓝 A.base)) (𝓝 A.base) := tendsto_comap
  have t' := t.snd_nhds.snd_nhds
  refine A.P.tendsto_near t.fst_nhds tendsto_const_nhds ?_ t'.fst_nhds t.snd_nhds.fst_nhds.neg
  rw [← add_zero A.P.L₀]
  exact (A.tendsto_action t.fst_nhds t.snd_nhds.fst_nhds).add t'.snd_nhds

lemma eventually_wide : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∃ r, A.Wide c r := by
  obtain ⟨δ, hδ, he⟩ := A.P.atP_near
    ((A.P.eventually_good.mp A.eventually_strong).and A.eventually_tip)
  filter_upwards [Ioo_mem_nhdsGT hδ] with c ⟨hc, hc'⟩
  have hb : ∀ᶠ e in A.P.near, c^2/4 < A.P.D (e.atP c) :=
    (tendsto_const_nhds.add A.P.tendsto_gap).eventually
      (lt_mem_nhds (show c^2/4 < c^2/2 + (0 : ℝ) by est [hc]))
  have hf : ∀ᶠ x in comap foot (𝓝 A.base), A.Fit c x := by
    have lat := A.P.tendsto_z.eventually eventually_lat
    filter_upwards [A.tendsto_seed.eventually
      (A.P.eventually_nice.and (hb.and (lat.and he)))] with x ⟨n, b, l, hx⟩
    have lt {p} (hp : p ∈ Icc 0 c) : |p| < δ :=
      (abs_of_nonneg hp.1).trans_lt (hp.2.trans_lt hc')
    exact ⟨hc, neg_pos.mp n.h_pos, n.L_pos, b, l,
      fun p hp hd => (hx p (lt hp)).1 ⟨hp.1, hd⟩,
      fun p hp => (hx p (lt hp)).2 hp.1⟩
  obtain ⟨_, hm, hf⟩ := hf
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hm
  exact ⟨r, hr, fun _ hx => hf (h hx.1)⟩

lemma window (r : ℝ) : IsWindow (A.domain r) :=
  band_isWindow _ _ _ _ isOpen_univ (mapsTo_univ _ _)

lemma base_mem {r : ℝ} (hr : 0 < r) (β : ℝ) : whole A.base β ∈ A.domain r :=
  ⟨(dist_self A.base).trans_lt hr, trivial⟩

variable {A} {c p r : ℝ} {x : Label}

lemma Wide.eventually_fit (h : A.Wide c r) (hx : x ∈ A.domain r) :
    ∀ᶠ y in 𝓝 x, A.Fit c y :=
  ((A.window r).isOpen.eventually_mem hx).mono fun _ hy => h.fit hy

lemma Strong.laws {e : Osc.X} (h : A.Strong e) :
    Osc.Laws A.setup A.osc.decode A.osc.clock (A.peel.C e) :=
  A.osc.laws h.safe

lemma Fit.D_pos (h : A.Fit c x) : 0 < A.D x c :=
  (by positivity : (0 : ℝ) ≤ c^2/4).trans_lt h.bound

lemma Fit.cut (h : A.Fit c x) : A.Strong (A.seed x c) :=
  h.strong c (right_mem_Icc.mpr h.pos.le) h.D_pos

lemma Fit.mass (h : A.Fit c x) : x.m.Pos := by
  rw [← A.arc_mass x c]
  exact h.cut.laws.mass

/-! ### Smoothness at a fixed cut -/

namespace Fit

variable (h : A.Fit c x)
include h

lemma seed_smooth (p : ℝ) : ContDiffAt ℝ ∞ (fun y => A.seed y p) x :=
  have t : ContDiffAt ℝ ∞ (fun y => y.2.2) x := contDiffAt_snd.snd
  have L := (ncAt_binaryAction A.s h.mass (bound_action h.neg 0)).analyticAt.contDiffAt.comp
    (f := fun y : Label => (y.1, y.2.1, (0 : ℝ))) x
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk contDiffAt_const))
  have pair := t.snd.snd.snd.neg.prodMk (L.add t.snd.snd.fst)
  (contDiffAt_fst.prodMk contDiffAt_const).prodMk
    ((pair.prodMk (t.fst.prodMk t.snd.fst)).prodMk
      (contDiffAt_const.prodMk contDiffAt_snd.fst.neg))

lemma smooth_arc (hp : A.Strong (A.seed x p)) :
    ContDiffAt ℝ ∞ (fun y => A.arc y p) x :=
  hp.smooth.comp (f := fun y => A.seed y p) x (h.seed_smooth p)

lemma smooth_out : ContDiffAt ℝ ∞ (A.out c) x :=
  h.cut.laws.analytic.contDiffAt.comp (f := fun y => A.arc y c) x (h.smooth_arc h.cut)

lemma continuous_clock (hp : A.Strong (A.seed x p)) :
    ContinuousAt (fun y => A.clock y p) x :=
  hp.laws.analytic_clock.continuousAt.comp (f := fun y => A.arc y p)
    (h.smooth_arc hp).continuousAt

end Fit

/-! ### Binding and speed -/

variable (A)

/-- Endpoint speed divided by the square-root of negative binding,
extended smoothly across zero. -/
def unit (m : M) (h b : ℝ) : ℝ :=
  let a := binaryAction A.s m h 0
  √((-2*h) * (2*a + b) / (a+b)^2)

/-- A nonnegative zero of D: the channel at infinity, at speed w. -/
structure End (x : Label) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  zero : A.D x w = 0

lemma continuous_D (x : Label) : Continuous (A.D x) :=
  ((continuous_id'.pow 2).div_const 2).add (continuous_const (y := A.P.gap (A.seed x 0)))

lemma strictMono_D (x : Label) : StrictMonoOn (A.D x) (Ici 0) :=
  fun _ hp _ _ hpq => A.P.D_atP_lt (A.seed x 0) hp hpq

lemma action_eq (x : Label) : A.action x = binaryAction A.s x.m x.h 0 + x.b := rfl

lemma par_fst (x : Label) : (A.par x).1 = binaryAction A.s x.m x.h 0 := by
  simp [par, Wind.par, binaryAction]

variable {A}

namespace Fit

variable (h : A.Fit c x)
include h

lemma twice (p : ℝ) :
    2 * A.D x p =
      p^2 + ((-2*x.h) * (2 * binaryAction A.s x.m x.h 0 + x.b) / A.action x^2) * x.b := by
  have hk : (A.s.k x.m / binaryAction A.s x.m x.h 0)^2 = 0^2 - 2*x.h :=
    sq_k_div_binaryAction A.s h.mass (bound_action h.neg 0).le
  change 2 * (p^2/2 + (-(A.s.k x.m)^2/(2 * A.action x^2) + -x.h)) = _
  vector [hk, binaryAction_pos A.s h.mass (bound_action h.neg 0), h.action_pos,
    A.action_eq x]

private lemma plus_pos : 0 < 2 * binaryAction A.s x.m x.h 0 + x.b := by
  est [binaryAction_pos A.s h.mass (bound_action h.neg 0), A.action_eq x, h.action_pos]

private lemma coeff_pos :
    0 < (-2*x.h) * (2 * binaryAction A.s x.m x.h 0 + x.b) / A.action x^2 :=
  div_pos (mul_pos (by est [h.neg]) h.plus_pos) (pow_pos h.action_pos _)

lemma returning (hb : 0 < x.b) (p : ℝ) : 0 < A.D x p := by
  apply pos_of_mul_pos_right _ zero_lt_two.le
  rw [h.twice]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h.coeff_pos hb)

lemma seam_D (hb : x.b = 0) (p : ℝ) : A.D x p = p^2/2 := by
  rw [eq_div_iff two_ne_zero, mul_comm, h.twice, hb, mul_zero, add_zero]

lemma seam_end (hb : x.b = 0) : A.End x 0 :=
  ⟨le_rfl, by rw [h.seam_D hb]; norm_num⟩

lemma unit_pos : 0 < A.unit x.m x.h x.b := Real.sqrt_pos.mpr h.coeff_pos

lemma unit_sq : (A.unit x.m x.h x.b)^2 =
    (-2*x.h) * (2 * binaryAction A.s x.m x.h 0 + x.b) / A.action x^2 :=
  Real.sq_sqrt h.coeff_pos.le

lemma end_of_sq {t : ℝ} (ht : 0 ≤ t) (hb : x.b = -(t^2)) :
    A.End x (t * A.unit x.m x.h x.b) := by
  refine ⟨mul_nonneg ht (Real.sqrt_nonneg _), ?_⟩
  apply (mul_eq_zero.mp ?_).resolve_left two_ne_zero
  rw [h.twice, mul_pow, h.unit_sq, hb, mul_neg, mul_comm, add_neg_cancel]

lemma end_exists (hb : x.b ≤ 0) : ∃ w, A.End x w :=
  ⟨_, h.end_of_sq (Real.sqrt_nonneg (-x.b))
    (by rw [Real.sq_sqrt (neg_nonneg.mpr hb), neg_neg])⟩

lemma end_lt {w : ℝ} (hw : A.End x w) : w < c :=
  ((A.strictMono_D x).lt_iff_lt hw.nonneg h.pos.le).mp (hw.zero.trans_lt h.D_pos)

lemma end_tip {w : ℝ} (hw : A.End x w) : A.Tip (A.seed x w) :=
  h.tip w ⟨hw.nonneg, (h.end_lt hw).le⟩ hw.zero

lemma end_action {w : ℝ} (hw : A.End x w) :
    binaryAction A.s x.m x.h w = A.action x := by
  have hsq : w^2 - 2*x.h = (A.s.k x.m / A.action x)^2 := by
    have hd : w^2/2 + (-(A.s.k x.m)^2/(2 * A.action x^2) + -x.h) = 0 := hw.zero
    vector [hd]
  have hk := A.s.k_pos h.mass
  rw [binaryAction, hsq, Real.sqrt_sq (div_pos hk h.action_pos).le, div_div_cancel₀ hk.ne']

lemma analytic_unit : AnalyticAt ℝ (A.unit x.m x.h) x.b := by
  apply ContDiffAt.analyticAt
  unfold unit
  apply ContDiffAt.sqrt
  · apply ContDiffAt.div
    · exact contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)
    · exact (contDiffAt_const.add contDiffAt_id).pow _
    · exact pow_ne_zero _ h.action_pos.ne'
  · exact h.coeff_pos.ne'

/-! ### Phase law -/

lemma par_pos : Wind.Pos (A.par x) :=
  Wind.par_pos (A.s.k_pos h.mass) (A.s.kappa_pos h.mass) h.neg

lemma continuous_phase (hb : 0 < x.b) :
    ContinuousAt (fun y => Wind.phase (A.par y) y.b) x :=
  have hp : ContDiffAt ℝ ∞ A.par x := Wind.contDiffAt_par
    ((A.s.ncAt_k h.mass).analyticAt.contDiffAt.comp (f := Label.m) x contDiffAt_fst)
    ((A.s.ncAt_kappa h.mass).analyticAt.contDiffAt.comp (f := Label.m) x contDiffAt_fst)
    contDiffAt_snd.fst h.neg
  (Wind.contDiffAt_phase hp contDiffAt_snd.snd.snd.snd.fst h.par_pos hb).continuousAt

private lemma phase_denominator :
    √(2 * (A.P.e x.m (A.action x) + -x.h)) =
      √(-2 * x.h) * √(x.b * (2 * (A.par x).1 + x.b)) / A.action x := by
  have e : 2 * (A.P.e x.m (A.action x) + -x.h) =
      (-2 * x.h) * (x.b * (2 * (A.par x).1 + x.b)) / A.action x^2 := by
    have D : A.D x 0 = A.P.e x.m (A.action x) + -x.h := by
      change (0 : ℝ)^2/2 + _ = _
      rw [sq, zero_mul, zero_div, zero_add]
      rfl
    rw [← D, h.twice, par_fst]
    vector
  rw [e, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_mul (by est [h.neg]),
    Real.sqrt_sq h.action_pos.le]

lemma angle_eq :
    A.P.angle x.m (-x.h) (A.action x) = Wind.phase (A.par x) x.b := by
  rw [Peel.Pole.angle, Peel.Pole.freq, Peel.Pole.span, h.phase_denominator,
    Wind.phase, show (A.par x).2 = A.P.κ x.m * A.P.k x.m ^ 2 / √(-2*x.h)^3 from rfl]
  vector [h.action_pos]

end Fit

/-! ### Forgetting the clock; periodicity -/

lemma Strong.shift {e : Osc.X} (he : A.Strong e) (t : ℝ) :
    A.peel.C (e.add 0 t) = (A.peel.C e).add 0 t := by
  simpa only [Int.cast_zero, mul_zero] using he.periodic 0 t

lemma Strong.decode_shift {e : Osc.X} (he : A.Strong e) (t : ℝ) :
    A.osc.decode (A.peel.C (e.add 0 t)) = A.osc.decode (A.peel.C e) := by
  rw [he.shift]
  simpa only [Int.cast_zero, mul_zero] using he.laws.periodic 0 t

/-- Decode at an arbitrary value of the clock. -/
lemma Strong.decode_eq (hs : A.Strong (A.seed x p)) (t : ℝ) :
    A.osc.decode ((x.m, p), (A.arc x p).2.1, t, -x.h) = A.out p x := by
  have h : ((x.m, p), (A.arc x p).2.1, t, -x.h) =
      (A.arc x p).add 0 (t - (A.arc x p).t) :=
    Prod.ext (A.arc_params x p).symm
      (Prod.ext (Prod.ext (Prod.ext (add_zero _).symm rfl) rfl)
        (Prod.ext (add_sub_cancel _ _).symm hs.energy.symm))
  rw [h]
  simpa only [Int.cast_zero, mul_zero] using! hs.laws.periodic 0 (t - (A.arc x p).t)

def reset (x : Label) (β : ℝ) : Label := whole (foot x) β

lemma reset_mem (hx : x ∈ A.domain r) (β : ℝ) : reset x β ∈ A.domain r := hx

lemma Fit.periodic (h : A.Fit c x) (i : ℤ) :
    A.out c (reset x (phase x + 2 * π * i)) = A.out c x := by
  have he : A.seed (reset x (phase x + 2 * π * i)) c =
      (A.seed x c).add (2 * π * (-i : ℤ)) 0 := by
    refine Peel.Point.ext rfl rfl ?_ rfl rfl (add_zero _).symm rfl
    change -(phase x + _) = -phase x + _
    rw [Int.cast_neg, mul_neg, neg_add]
  rw [out, arc, he, h.cut.periodic]
  exact h.cut.laws.periodic ..

/-! ### The candidate port -/

variable (A)

/-- Label on return. -/
def back (x : Label) : Label := reset x (phase x - Wind.phase (A.par x) x.b)

/-- The other (time-reversed) half of a return. -/
def other (x : Label) : Label := changeLabel revF (A.back x)

/-- Elapsed time from c to p. -/
def elapsed (c : ℝ) (x : Label) (p : ℝ) := A.clock x p - A.clock x c

/-- Total duration on returning labels. -/
def duration (c : ℝ) (x : Label) := A.elapsed c x 0 + A.elapsed c (A.other x) 0

def raw (c r : ℝ) : Raw := ⟨A.s, A.domain r, A.out c, A.duration c⟩

/-- Wide port with symmetry detection, and cut chosen to enjoy
quasi-analyticity on the escaping side. -/
structure Sound (c r : ℝ) : Prop extends A.Wide c r where
  valid : (A.raw c r).Valid ∞
  qa (φ : ℝ) : QA 3 (A.peel.endChart c) (A.P.endBase φ)

end Patch

end OAI.MathematicalPhysics.NewtonianGravity.Two.Base

end
end

/-!
## The full section near the parabolic threshold

At fixed cut p=c, we have a canonical section by composing the peeled
coordinates and the decoder; in particular we can drop the extended
pair (the second component stays constant at fixed energy). Angular
momentum conservation and symplecticity give yaw equivariance in
the peeled coordinates. This produces the required attitude chart.

Shrinking the band also gives the symmetry detection property.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Base.Patch

open Set Filter Symp Triple Geographic FullPort
open scoped ContDiff FastNormed Topology Real RealInnerProductSpace

/-! ### Generalities -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {Ω : Bil E} {Ψ : Bil F} {x : E}

lemma preserves_drop {f : E → F × Pair}
    (hd : DifferentiableAt ℝ f x)
    (hp : Preserves Ω (prodForm Ψ (canon ℝ)) (fderiv ℝ f x))
    {c : ℝ} (hc : ∀ᶠ y in 𝓝 x, (f y).2.2 = c) :
    Preserves Ω Ψ (fderiv ℝ (fun y => (f y).1) x) := by
  have hz : ∀ a, (fderiv ℝ f x a).2.2 = 0 :=
    let e : (fun y => (f y).2.2) =ᶠ[𝓝 x] fun _ => c := hc
    let q := hd.hasFDerivAt.snd.snd.fderiv.symm.trans
      (e.fderiv_eq.trans (fderiv_const_apply _))
    fun a => DFunLike.congr_fun q a
  rw [hd.hasFDerivAt.fst.fderiv]
  intro a b
  rw [← hp, prodForm_apply, canon_apply, hz, hz, inner_zero_right, inner_zero_right,
    sub_self, add_zero]
  rfl

/-- Conservation of a linear Hamiltonian gives local translation equivariance. -/
lemma intertwine {f : E → F} {u : E} {v : F}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hΩ : IsSymp Ω) (hΨ : IsSymp Ψ)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ Preserves Ω Ψ (fderiv ℝ f y))
    (he : ∀ᶠ y in 𝓝 x, Ψ v (f y) = Ω u y) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), x), f (p.2 + p.1 • u) = f p.2 + p.1 • v := by
  have dk : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ fderiv ℝ f y u = v := by
    filter_upwards [hf, he.eventually_nhds] with y hy hy'
    refine ⟨hy.1, hΨ.ext_right fun b => ?_⟩
    have surj : Function.Surjective (fderiv ℝ f y) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
        (f := (fderiv ℝ f y).toLinearMap)).mp (hy.2.injective hΩ)
    obtain ⟨a, rfl⟩ := surj b
    rw [hy.2]
    exact DFunLike.congr_fun ((Ω u).hasFDerivAt.unique
      (((Ψ v).hasFDerivAt.comp y hy.1.hasFDerivAt).congr_of_eventuallyEq
        (hy'.mono fun _ h => h.symm))) a
  have t : Tendsto (fun p : ℝ × E => p.2 + p.1 • u) (𝓝 (0, x)) (𝓝 x) := by
    have c : Continuous (fun p : ℝ × E => p.2 + p.1 • u) :=
      continuous_snd.add (continuous_fst.smul continuous_const)
    simpa only [zero_smul, add_zero] using c.tendsto (0, x)
  obtain ⟨U, hu, V, hv, h⟩ := mem_nhds_prod_iff.mp (t.eventually dk)
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [continuousAt_fst.eventually (Metric.ball_mem_nhds _ hr),
    continuousAt_snd.eventually hv] with p hp hp'
  let g (s : ℝ) := f (p.2 + s • u) - s • v
  have dg : ∀ s ∈ Metric.ball 0 r, HasDerivAt g 0 s := by
    intro s hs
    obtain ⟨hd, eq⟩ := h (show (s, p.2) ∈ U ×ˢ V from ⟨sub hs, hp'⟩)
    have a {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (z : G) :
        HasDerivAt (fun t : ℝ => t • z) z s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const z
    refine ((hd.hasFDerivAt.comp_hasDerivAt s ((a u).const_add p.2)).sub (a v)).congr_deriv ?_
    exact sub_eq_zero.mpr eq
  have e := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball _ _).isPreconnected
    (fun _ hs => (dg _ hs).differentiableAt.differentiableWithinAt)
    (fun _ hs => (dg _ hs).deriv) hp (Metric.mem_ball_self hr)
  simpa only [g, zero_smul, add_zero, sub_zero, sub_eq_iff_eq_add] using e

/-! ### Canonical peeled state -/

abbrev State := Peel.State Osc.Z
abbrev stateForm := Peel.stateForm Osc.form

def reorder : FullPort →L[ℝ] Peel.Ext Osc.Z :=
  LinearMap.toContinuousLinearMap {
    toFun y := (((-y.2.2.2, y.2.2.1), y.1, y.2.1), 0)
    map_add' _ _ := Prod.ext (Prod.ext (Prod.ext (neg_add _ _) rfl) rfl) (zero_add _).symm
    map_smul' _ _ := Prod.ext (Prod.ext (Prod.ext (smul_neg _ _).symm rfl) rfl)
      (smul_zero _).symm }

lemma preserves_reorder : Preserves (formAt 1) (Peel.extForm Osc.form) reorder := by
  intro a b
  have e (y : FullPort) : reorder y = (((-y.2.2.2, y.2.2.1), y.1, y.2.1), 0) := rfl
  simp only [e, Peel.extForm, Peel.stateForm, formAt_one, fullPortForm, portForm, Osc.form,
    prodForm_apply]
  have h (p q : Pair) : canon ℝ (-p.2, p.1) (-q.2, q.1) = canon ℝ p q := by
    rw [canon_apply, canon_apply]
    vector
  rw [map_zero, add_zero, h, add_comm, add_assoc]

variable {A : Patch} {m : M} {h c : ℝ} {z : FullPort}

lemma seed_deriv : HasFDerivAt (fun y => (A.seed (m, h, y) c).2) reorder z := by
  let b : Peel.Ext Osc.Z := (((0, binaryAction A.s m h 0), 0), 0, -h)
  refine (reorder.hasFDerivAt.const_add b).congr_of_eventuallyEq (.of_forall fun y => ?_)
  exact Prod.ext (Prod.ext (Prod.ext (zero_add _).symm rfl) (zero_add _).symm) (add_zero _).symm

def state (A : Patch) (m : M) (h c : ℝ) (y : FullPort) : State :=
  (A.arc (m, h, y) c).2.1

variable (hf : ∀ᶠ y in 𝓝 z, A.Fit c (m, h, y))
include hf

lemma state_canon : DifferentiableAt ℝ (A.state m h c) z ∧
    Preserves (formAt 1) stateForm (fderiv ℝ (A.state m h c) z) := by
  have hz := hf.self_of_nhds.cut
  let f (y : FullPort) := (A.seed (m, h, y) c).2
  let g (v : Peel.Ext Osc.Z) := (A.peel.C ((m, c), v)).2
  have df : HasFDerivAt f reorder z := seed_deriv
  have dg : DifferentiableAt ℝ g (f z) :=
    ((hz.smooth.differentiableAt (by decide)).comp
      (f := fun v => ((m, c), v)) (f z) ((differentiableAt_const _).prodMk differentiableAt_id)).snd
  have d := dg.comp z df.differentiableAt
  refine ⟨d.fst, preserves_drop d ?_ (c := -h) (hc := hf.mono fun _ hy => hy.cut.energy)⟩
  exact Preserves.fderiv_comp (g := g) (f := f) hz.preserves
    (by rw [df.fderiv]; exact preserves_reorder) dg df.differentiableAt

lemma out_pull :
    pull2 (regForm 3) (fun y => A.out c (m, h, y)) z = formAt 1 := by
  let v := A.arc (m, h, z) c
  have hz := hf.self_of_nhds.cut
  have law : Osc.Laws A.setup A.osc.decode A.osc.clock v := hz.laws
  let g (u : State) := A.osc.decode (v.1, u, v.2.2)
  have e : (fun y => A.out c (m, h, y)) =ᶠ[𝓝 z] g ∘ A.state m h c := by
    filter_upwards [hf] with y hy
    have e₂ : v.2.2 = (v.t, -h) := Prod.ext rfl hz.energy
    have e₁ : v.1 = (m, c) := A.arc_params _ _
    simp only [Function.comp_apply, g, e₂, e₁]
    exact (hy.cut.decode_eq _).symm
  have dg : DifferentiableAt ℝ g v.2.1 :=
    law.analytic.differentiableAt.comp (f := fun u => (v.1, u, v.2.2)) v.2.1
      ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _)))
  rw [pull2, e.fderiv_eq]
  have p := state_canon hf
  exact preserves_iff.mp (Preserves.fderiv_comp (g := g) (f := A.state m h c)
    law.preserves p.2 dg p.1)

/-! ### Yaw equivariance -/

omit hf

def yawAxis : Center 3 := ((1, 0), 0)

lemma pair_yawAxis (w : Center 3) :
    centerForm 3 yawAxis w = w.1.2 := by
  rw [centerForm_three, yawAxis, prodForm_apply]
  simp [canon_apply]

def yawFull : FullPort := (yawAxis, 0)
def yawState : State := (0, yawAxis, 0)

lemma full_pair (y : FullPort) :
    formAt 1 yawFull y = y.1.1.2 := by
  simp [yawFull, formAt_one, fullPortForm, prodForm_apply, pair_yawAxis]

lemma state_pair (v : State) :
    stateForm yawState v = v.2.1.1.2 := by
  simp [yawState, stateForm, Osc.form, Peel.stateForm, prodForm_apply, pair_yawAxis]

lemma yaw_add (y : FullPort) (a : ℝ) :
    yaw a y = y + a • yawFull := by
  rw [yaw, yawFull, yawAxis]
  congr 1
  vector

lemma yaw_add_state (v : State) (a : ℝ) :
    v + a • yawState = (v.1, Osc.yaw a v.2) := by
  rw [yawState, yawAxis, Osc.yaw]
  vector

lemma inner_mom {v : Osc.Z} (hv : FullOK v.1) :
    ⟪Osc.mom v, north 3⟫ = v.1.1.2 :=
  inner_attJ_north (.inr rfl) hv _

include hf

lemma yaw_state : ∀ᶠ p in 𝓝 ((0 : ℝ), z),
    A.state m h c (yaw p.1 p.2) = A.state m h c p.2 + p.1 • yawState := by
  simp only [yaw_add]
  have hs : IsSymp stateForm := (isSymp_canon _).prodForm A.setup.symplectic
  refine intertwine (isSymp_formAt one_ne_zero) hs ?_
    (hf.eventually_nhds.mono fun _ hy => state_canon hy) ?_
  · rw [finrank_fullPort]
    simp [State, Peel.State, Osc.Z, Peel.Pair, finrank_center]
  · filter_upwards [hf] with y hy
    rw [state_pair, full_pair]
    exact (inner_mom hy.cut.lat).symm.trans
      ((congrArg (fun a => ⟪a, north 3⟫) hy.cut.mom).trans (inner_mom hy.lat))

lemma yaw_out : ∀ᶠ p in 𝓝 ((0 : ℝ), z),
    A.out c (m, h, yaw p.1 p.2) = mapR (azimuth 3 p.1) (A.out c (m, h, p.2)) := by
  have t : Tendsto (fun p => yaw p.1 p.2) (𝓝 ((0 : ℝ), z)) (𝓝 z) := by
    have t : Continuous (fun p : ℝ × FullPort => p.2 + p.1 • yawFull) :=
      continuous_snd.add (continuous_fst.smul continuous_const)
    simpa only [yaw_add, zero_smul, add_zero] using t.tendsto (0, z)
  filter_upwards [continuousAt_fst.eventually A.osc.yaw, continuousAt_snd.eventually hf,
    t.eventually hf, yaw_state hf] with p hy hp hp' e
  let v := A.arc (m, h, p.2) c
  refine Eq.trans ?_ (hy v hp.cut.safe)
  rw [← hp'.cut.decode_eq v.t]
  rw [yaw_add_state] at e
  refine congrArg _ (Prod.ext (A.arc_params (m, h, p.2) c).symm ?_)
  exact Prod.ext e (Prod.ext rfl hp.cut.energy.symm)

/-! ### Attitude chart -/

omit hf

lemma Fit.out_good {x : Label} (hx : A.Fit c x) :
    (sys x.m 3).Good x.h (A.out c x) := by
  have hv : (A.arc x c).h = -x.h := hx.cut.energy
  rw [← A.arc_mass x c, ← neg_neg x.h, ← hv]
  exact hx.cut.laws.good

lemma out_at {x : Label} (hh : ∀ᶠ y in 𝓝 x, A.Fit c y) :
    At ∞ (A.out c) x := by
  have hx := hh.self_of_nhds
  have t : ContDiff ℝ ∞ (fun y : FullPort => (x.m, x.h, y)) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have hf := (t.continuous.tendsto x.2.2).eventually hh
  refine ⟨hx.smooth_out, one_pos, ?_, hx.lat, ?_, yaw_out hf, ?_, ?_⟩
  · exact ⟨by decide, hx.mass, isSymp_formAt one_ne_zero, .inr rfl, finrank_fullPort,
      hf.mono fun _ hy => hy.smooth_out.comp (f := fun y => (x.m, x.h, y)) _ t.contDiffAt,
      hf.mono fun _ hy => hy.out_good,
      hf.eventually_nhds.mono fun _ hy => out_pull hy⟩
  · filter_upwards [hf] with y hy
    rw [FullPort.mom, one_mul]
    exact hy.cut.laws.angular.trans hy.cut.mom
  · exact hf.mono fun _ hy =>
      (congrArg A.osc.decode (hy.cut.sym _ meridian_mem)).trans hy.cut.laws.meridian
  · exact hf.mono fun _ hy =>
      (congrArg A.osc.decode (hy.cut.sym _ equator_mem)).trans hy.cut.laws.equator

/-! ### Shrinking for detection -/

lemma detect_width {r : ℝ} (h : A.Wide c r) :
    ∃ r', A.Wide c r' ∧ ∀ x ∈ A.domain r', DetectPlane (A.out c) x := by
  have ev (β : ℝ) : ∀ᶠ y in 𝓝 (whole A.base β), DetectPlane (A.out c) y := by
    have mem := A.base_mem h.radius β
    apply (out_at (h.eventually_fit mem)).eventually_detect
    exact equator_axial (0, β)
  obtain ⟨s, hs, hd⟩ := uniform_band
    (isCompact_Icc (a := 0) (b := 2 * π)) (fun β _ => ev β)
  have w : A.Wide c (min r s) :=
    ⟨lt_min h.radius hs, fun _ hx => h.fit ⟨hx.1.trans_le (min_le_left ..), trivial⟩⟩
  refine ⟨_, w, ?_⟩
  intro x hx he
  obtain ⟨i, hi⟩ := (existsUnique_add_zsmul_mem_Ico Real.two_pi_pos (phase x) 0).exists
  rw [zero_add, zsmul_eq_mul, mul_comm (i : ℝ)] at hi
  let y := reset x (phase x + 2*π*i)
  have e := hd y ⟨hx.1.trans_le (min_le_right ..), Ico_subset_Icc_self hi⟩
    (((w.fit ((A.window _).eqr hx)).periodic i).trans (he.trans ((w.fit hx).periodic i).symm))
  exact congrArg (fun v => (v.1, v.2.1, x.2.2.2.2)) e

end

/-- Find a positive cut and band with all required properties. -/
public theorem exists_sound (A : Patch) (hq : A.peel.Quasi) :
    ∃ c r, A.Sound c r := by
  obtain ⟨c, ⟨_, w⟩, hc⟩ := (A.eventually_wide.and hq).exists
  obtain ⟨r, w, hd⟩ := detect_width w
  exact ⟨c, r, w,
    ⟨le_rfl, A.window r, fun _ hx => out_at (w.eventually_fit hx), hd⟩, hc⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Base.Patch
