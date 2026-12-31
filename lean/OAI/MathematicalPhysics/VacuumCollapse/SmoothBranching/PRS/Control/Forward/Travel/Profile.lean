module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel.Terms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The transport profile

Three parts of PRS III.G.4: damping argument, application to the profile,
and estimates for the modulation of a traveling pulse by this profile.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix FilterAll Ultra.Grow Ultra.JGrow

/-!
# Angular gain via damping

Estimate for transport in twisted null coordinates [PRS III.G.4].
We work in coordinates (τ, φ, y) where y has dimension two.

Given a compact source f satisfying a wave bound, we estimate the angular
Hessian of its τ-primitive Y without inverting the angular operator.
Specifically the equation of f is elliptic in y modulo terms involving a τ
derivative (and small couplings to φ). After integration in τ, to absorb
the commutation error where τ-differentiation hits a coefficient, we first
use a damped primitive U; we recover Y from U by direct integration.

Only L² estimates; no angular weights or commutation beyond two derivatives.
No special form of the elliptic operator is required, thanks to dimension two.
Top-order estimate: square the equation and use that det(∂²yy U) integrates
to zero, so even in non-divergence form the errors do not involve derivatives
of coefficients.
-/

section
namespace Damp

open WJ Ultra Stab.Laser Stab.Laser.Focus
open _root_.Filter Gauge MeasureTheory
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-- Angular slots in (τ,φ, y). -/
abbrev sky (α : Fin 2) : Fin 4 := α.succ.succ

abbrev d2 (i j : Fin 4) (f : X → ℝ) := pd i (pd j f)

/-- Compact smooth. -/
structure CS (f : X → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

namespace CS

variable {f g : X → ℝ}

lemma diff (h : CS f) : Differentiable ℝ f := h.smooth.differentiable (by decide)

lemma add (hf : CS f) (hg : CS g) : CS (f + g) :=
  ⟨hf.smooth.add hg.smooth, hf.compact.add hg.compact⟩

lemma sub (hf : CS f) (hg : CS g) : CS (f - g) :=
  ⟨hf.smooth.sub hg.smooth, hf.compact.sub hg.compact⟩

lemma times (hg : CS g) (hf : ContDiff ℝ ∞ f) : CS (f * g) :=
  ⟨hf.mul hg.smooth, hg.compact.mul_left⟩

lemma mul (hf : CS f) (hg : CS g) : CS (f * g) := hg.times hf.smooth

lemma D (hf : CS f) (i) : CS (pd i f) :=
  ⟨hf.smooth.pd i (by decide), hf.compact.fderiv_apply ℝ _⟩

lemma int (hf : CS f) : Integrable f :=
  hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact

lemma sym (hf : CS f) (i j) : d2 i j f = d2 j i f :=
  funext fun _ => pd_comm (hf.smooth.contDiffAt.of_le (by decide)) i j

lemma ibp (hf : CS f) (hg : CS g) (i) :
    ∫ x, f x * pd i g x = -∫ x, pd i f x * g x := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := Pi.single i 1) ((hf.D i).mul hg).int (hf.mul (hg.D i)).int
    (hf.mul hg).int (fun x _ => hf.diff x) (fun x _ => hg.diff x)

lemma mixed (hf : CS f) (i j) :
    ∫ x, (d2 i j f x)^2 = ∫ x, d2 i i f x * d2 j j f x := by
  have h : ∫ x, d2 i j f x * d2 i j f x =
      ∫ x, d2 j j f x * d2 i i f x := by
    nth_rw 2 [hf.sym i j]
    rw [← neg_neg (∫ _, _), ← (hf.D j).ibp ((hf.D i).D j) i,
      show pd i (pd j _) = pd j (pd i _) from (hf.D i).sym i j,
      (hf.D j).ibp ((hf.D i).D i) j, neg_neg]
  rw [show (∫ x, (d2 i j f x)^2) = _ by simpa only [pow_two] using h]
  simp only [mul_comm]

lemma test (hf : CS f) (i) (m : ℝ) :
    ∫ x, f x * (pd i f x + m * f x) = m * ∫ x, (f x)^2 := by
  have h : ∫ x, f x * pd i f x = 0 := by
    have e := hf.ibp hf i
    simp_rw [mul_comm _ (f _)] at e
    linarith only [e]
  simp only [mul_add, mul_left_comm (f _) m, ← pow_two]
  rw [integral_add, h, zero_add, integral_const_mul]
  · exact (hf.mul (hf.D i)).int
  · simpa [pow_two] using (hf.mul hf).int.const_mul m

end CS

/-- Budgeted L² estimate. -/
abbrev Size (b : Budget) (f : Hy (X → ℝ)) (M : Hy ℝ) : Prop :=
  f ≲g[b, L2 volume] M

def mass (f : X → ℝ) := √(∫ x, (f x)^2)

lemma mass_sq (f : X → ℝ) : mass f ^ 2 = ∫ x, (f x)^2 :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

variable {b : Budget} {f g : Hy (X → ℝ)} {M N : Hy ℝ}

lemma size_mass (b : Budget) (hf : Ev (CS f)) : Size b f (mass f) := by
  apply GBound.lof_integral_sq
  · filter_upwards [hf] with n h
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [pow_two]
    exact (h.mul h).int
  · simp only [Real.norm_eq_abs, sq_abs, mass_sq]
    ugrow []

lemma size_iff (hf : Ev (CS f)) : Size b f M ↔ mass f ≲[b] M := by
  refine ⟨fun h => ?_, (size_mass b hf).trans⟩
  have t := h.lintegral_sq
  simp only [Real.norm_eq_abs, sq_abs, ← mass_sq] at t
  ugrow [t]

lemma integral_prod (hf : Size b f M) (hg : Size b g N) :
    (∫ x, f x * g x) ≲[b] M * N :=
  (hf.lcs hg fun x => by ugrow []).lintegral_real

lemma mixed (cf : Ev (CS f)) (i j) (hi : Size b (d2 i i f) M) (hj : Size b (d2 j j f) N) :
    Size b (d2 i j f) (√|M * N|) := by
  rw [size_iff (filter_all _ => ((¡cf).D j).D i)]
  have e : Ev (mass (d2 i j f)^2 = ∫ x, d2 i i f x * d2 j j f x) :=
    filter_all _ => (mass_sq _).trans ((¡cf).mixed i j)
  ugrow [integral_prod hi hj, e]

lemma interp (cf : Ev (CS f)) (i) (h : Size b f M) (hi : Size b (d2 i i f) N) :
    Size b (pd i f) (√|M * N|) := by
  rw [size_iff (filter_all _ => (¡cf).D i)]
  have e : Ev ((∫ x, f x * d2 i i f x) = -(mass (pd i f)^2)) := by
    filter_upwards [cf] with n c
    rw [mass_sq]
    simp only [pow_two]
    exact c.ibp (c.D i) i
  ugrow [integral_prod h hi, e]

lemma resolvent (cf : Ev (CS f)) (i) {m : Hy ℝ} (p : Ev (0 < m))
    (h : Size b (fun x => pd i f x + m * f x) N) : Size b f (N / m) := by
  rw [size_iff cf]
  have e : Ev ((∫ x, f x * (pd i f x + m * f x)) = m * mass f ^ 2) := by
    filter_upwards [cf] with n c
    rw [mass_sq, c.test]
  ugrow [e, integral_prod (size_mass b cf) h, p]

/-! ### Elliptic estimate -/

/-- The angular form and its couplings to φ. We list scalar fields (two angular dimensions). -/
structure Form where
  a : X → ℝ
  b : X → ℝ
  c : X → ℝ
  d : X → ℝ
  e : X → ℝ

namespace Form

variable (A : Form)

def det := A.a * A.c - A.b * A.b

def angular (f : X → ℝ) :=
  A.a * d2 2 2 f + A.b * (d2 2 3 f + d2 2 3 f) + A.c * d2 3 3 f

def cross (f : X → ℝ) :=
  A.d * d2 2 1 f + A.e * d2 3 1 f

def op (f : X → ℝ) := A.angular f + A.cross f

structure Good : Prop where
  a : ContDiff ℝ ∞ A.a
  b : ContDiff ℝ ∞ A.b
  c : ContDiff ℝ ∞ A.c
  d : ContDiff ℝ ∞ A.d
  e : ContDiff ℝ ∞ A.e
  det : ∀ x, 0 < A.det x

variable {A} {f : X → ℝ}

lemma Good.den (h : A.Good) : ContDiff ℝ ∞ (fun x => (A.det x)⁻¹) :=
  ((h.a.mul h.c).sub (h.b.mul h.b)).inv fun x => (h.det x).ne'

lemma Good.ang (h : A.Good) (s : CS f) : CS (A.angular f) :=
  .add (.add (((s.D _).D _).times h.a)
    ((CS.add ((s.D _).D _) ((s.D _).D _)).times h.b))
    (((s.D _).D _).times h.c)

lemma Good.op (h : A.Good) (s : CS f) : CS (A.op f) :=
  (h.ang s).add (.add (.times ((s.D _).D _) h.d) (.times ((s.D _).D _) h.e))

variable (A f)

private def dens (x : X) := (A.det x)⁻¹ * (A.angular f x)^2

private def coercive (x : X) :=
  A.dens f x - 2 * (d2 2 2 f x * d2 3 3 f x - (d2 2 3 f x)^2)

private lemma coercive_int (h : A.Good) (s : CS f) :
    Integrable (A.coercive f) ∧ ∫ x, A.coercive f x = ∫ x, A.dens f x := by
  have z := h.ang s
  have v : Integrable (A.dens f) := by
    unfold dens
    simp only [pow_two]
    exact ((z.mul z).times h.den).int
  have p : Integrable (fun x => d2 2 2 f x * d2 3 3 f x) :=
    (((s.D _).D _).mul ((s.D _).D _)).int
  have q : Integrable (fun x => (d2 2 3 f x)^2) := by
    simp only [pow_two]
    exact (((s.D _).D _).mul ((s.D _).D _)).int
  have r := (p.sub q).const_mul (2 : ℝ)
  refine ⟨v.sub r, ?_⟩
  unfold coercive
  rw [integral_sub, integral_const_mul, integral_sub p q, s.mixed, sub_self, mul_zero, sub_zero]
  · exact v
  · exact r

private lemma algebra {a b c d t : ℝ} (x y z : ℝ) (hd : d = a*c - b*b) (p : 0 < d)
    (h : t = d⁻¹ * (a*x + b*(y+y) + c*z)^2 - 2*(x*z-y^2)) :
    0 ≤ t ∧ d * z^2 ≤ a^2 * t := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [hd, zero_mul] at p
    linarith only [p, sq_nonneg b]
  have s : a^2 * t - d * z^2 =
      (a^2*x + b*a*(y+y) + b^2*z)^2/d + 2*(a*y+b*z)^2 := by
    rw [h]
    field_simp
    rw [hd]
    ring
  have q : d * z^2 ≤ a^2 * t := sub_nonneg.mp (by rw [s]; positivity)
  exact ⟨nonneg_of_mul_nonneg_right (le_trans (by positivity) q) (sq_pos_of_ne_zero ha), q⟩

private lemma lower (h : A.Good) (x : X) :
    0 ≤ A.coercive f x ∧
    A.det x * (d2 2 2 f x)^2 ≤ (A.c x)^2 * A.coercive f x ∧
    A.det x * (d2 3 3 f x)^2 ≤ (A.a x)^2 * A.coercive f x := by
  let y := d2 2 3 f x
  have e := algebra (t := A.coercive f x) (a := A.a x) (b := A.b x) (c := A.c x)
    (d2 2 2 f x) y (d2 3 3 f x) (d := A.det x) rfl (h.det x) rfl
  refine ⟨e.1, (algebra (b := A.b x) (c := A.a x) (d2 3 3 f x) y _ ?_ (h.det x) ?_).2, e.2⟩
  · rw [mul_comm (A.c x)]; rfl
  · simp only [coercive, dens, angular, Pi.add_apply, Pi.mul_apply, y]
    rw [mul_comm (d2 2 2 f x), add_right_comm, add_comm (_ * _) (_ * _), add_right_comm]

end Form

structure Entries (b : Budget) (A : Hy Form) (k : Hy ℝ) : Prop where
  a (x : Hy X) : A.a x ≲[b] 1
  b_ (x : Hy X) : A.b x ≲[b] 1
  c (x : Hy X) : A.c x ≲[b] 1
  d (x : Hy X) : A.d x ≲[b] k
  e (x : Hy X) : A.e x ≲[b] k

variable {A : Hy Form} {k : Hy ℝ}

structure Elliptic (b : Budget) (A : Hy Form) (k : Hy ℝ) : Prop
    extends Entries b A k where
  good : Ev A.Good
  det (x : Hy X) : 1 ≲[b] A.det x

def Diag (b : Budget) (f : Hy (X → ℝ)) (M : Hy ℝ) : Prop :=
  Size b (d2 2 2 f) M ∧ Size b (d2 3 3 f) M

lemma elliptic (cf : Ev (CS f)) (H : Elliptic b A k) (h : Size b (A.angular f) M) :
    Diag b f M := by
  have e : (∫ x, A.dens f x) ≲[b] M^2 := by
    apply GBound.lintegral_real
    rw [gbound_major_one]
    majorize [h.major] with x B z
    unfold Form.dens
    ugrow [z, H.det x]
  have g : A.coercive f ≲g[b, L1 volume] M^2 := by
    apply GBound.lof_integral
    · exact filter_all _ => (A.coercive_int f ¡H.good ¡cf).1.norm
    · have eq : Ev ((∫ x, ‖A.coercive f x‖) = ∫ x, A.dens f x) := by
        filter_upwards [cf, H.good] with n c h
        rw [← (A.coercive_int f h c).2]
        exact integral_congr_ae (.of_forall fun x => Real.norm_of_nonneg (A.lower f h x).1)
      ugrow [e, eq]
  constructor
  · rw [Size, gbound_major_two]
    majorize [g.major1] with x B z
    have lo : Ev (A.det x * (d2 2 2 f x)^2 ≤ (A.c x)^2 * A.coercive f x) :=
      filter_all _ => (A.lower f ¡H.good x).2.1
    have p : Ev (0 < A.det x) := filter_all _ => (¡H.good).det x
    ugrow [z, lo, p, H.det x, H.c x]
  · rw [Size, gbound_major_two]
    majorize [g.major1] with x B z
    have lo : Ev (A.det x * (d2 3 3 f x)^2 ≤ (A.a x)^2 * A.coercive f x) :=
      filter_all _ => (A.lower f ¡H.good x).2.2
    have p : Ev (0 < A.det x) := filter_all _ => (¡H.good).det x
    ugrow [z, lo, p, H.det x, H.a x]

def high (f : X → ℝ) := mass (d2 2 2 f) + mass (d2 3 3 f)

lemma diag_iff (cf : Ev (CS f)) : Diag b f M ↔ high f ≲[b] M := by
  rw [Diag, size_iff (filter_all _ => ((¡cf).D _).D _), size_iff (filter_all _ => ((¡cf).D _).D _)]
  unfold high mass
  constructor
  · intro h; ugrow [h]
  · intro h; ugrow [h]

lemma Entries.ang (cf : Ev (CS f)) (H : Entries b A k) (g : Diag b f M) :
    Size b (A.angular f) M := by
  rw [Size, gbound_major_two]
  majorize [g.1.major, g.2.major, (mixed cf 2 3 g.1 g.2).major] with x t a c u
  simp only [Form.angular, Pi.add_apply, Pi.mul_apply]
  ugrow [a, c, u, H.a x, H.b_ x, H.c x]

lemma Entries.cross (cf : Ev (CS f)) (H : Entries b A k) (g : Diag b f M)
    (p : Size b (d2 1 1 f) N) :
    Size b (A.cross f) (k * √|M*N|) := by
  rw [Size, gbound_major_two]
  majorize [(mixed cf 2 1 g.1 p).major, (mixed cf 3 1 g.2 p).major] with x t a c
  simp only [Form.cross, Pi.add_apply, Pi.mul_apply]
  ugrow [a, c, H.d x, H.e x]

/-! ### Finite retarded primitive -/

def e₀ : X := Pi.single 0 1

def delay (T : ℝ) (v : X → ℝ) (x : X) := v (x - T • e₀)

def fade (T m : ℝ) := Real.exp (-m*T)

def run (T m : ℝ) (v : X → ℝ) (x : X) :=
  ∫ s in Set.Icc (0 : ℝ) 1, T * fade (T*s) m * delay (T*s) v x

/-- Undamped primitive. The finite length will be longer than the experiment. -/
def primitive (T : ℝ) := run T 0

namespace CS

section

variable (T m : ℝ) {v : X → ℝ}

private lemma both (h : CS v) :
    ContDiff ℝ ∞ (fun z : X × ℝ => T * fade (T*z.2) m * delay (T*z.2) v z.1) :=
  (contDiff_const.mul ((contDiff_const.mul (contDiff_const.mul contDiff_snd)).exp)).mul
    (h.smooth.comp (contDiff_fst.sub ((contDiff_const.mul contDiff_snd).smul contDiff_const)))

private lemma integ (h : CS v) (x : X) :
    IntegrableOn (fun s => T * fade (T*s) m * delay (T*s) v x) (Set.Icc (0:ℝ) 1) :=
  ((h.both T m).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
    isCompact_Icc

lemma delay_pd (h : CS v) (i) : pd i (delay T v) = delay T (pd i v) := by
  funext x
  refine (pd_comp (f := fun y => id y - T • e₀) (h.diff _) (differentiableAt_id.sub_const _)).trans ?_
  rw [pd_sub_const, pd_id]; rfl

lemma run_pd (h : CS v) (i) : pd i (run T m v) = run T m (pd i v) := by
  funext x
  unfold run
  rw [pd_setIntegral_compact isCompact_Icc
    (fun _ _ => ((h.both T m).of_le (by decide)).contDiffAt)]
  simp only [pd_const_mul, h.delay_pd]

lemma run_d2 (h : CS v) (i j) : d2 i j (run T m v) = run T m (d2 i j v) := by
  rw [d2, h.run_pd, (h.D j).run_pd]

lemma footprint (x : X) (hx : run T m v x ≠ 0) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, delay (T*s) v x ≠ 0 := by
  by_contra! e
  apply hx
  unfold run
  refine (setIntegral_congr_fun measurableSet_Icc (g := fun _ => 0) ?_).trans (integral_zero _ _)
  exact fun s hs => by simp only [e s hs, mul_zero]

lemma ran (h : CS v) : CS (run T m v) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_setIntegral_compact isCompact_Icc
    (fun _ _ => (h.both T m).contDiffAt) (by decide), ?_⟩
  refine .of_support_subset_isCompact
    ((h.compact.prod (isCompact_Icc (a := 0) (b := 1))).image (f := fun z : X × ℝ => z.1 + (T*z.2) • e₀)
      (by fun_prop)) ?_
  intro x hx
  obtain ⟨s, hs, e⟩ := footprint T m x hx
  exact ⟨(_, s), ⟨subset_tsupport _ e, hs⟩, sub_add_cancel ..⟩

lemma eqn (h : CS v) (x : X) :
    pd 0 (run T m v) x + m * run T m v x = v x - fade T m * delay T v x := by
  let back (s : ℝ) := x - (T*s) • e₀
  have d (s : ℝ) :
      HasDerivAt (fun s => -(fade (T*s) m * v (back s)))
        (T * fade (T*s) m * pd 0 v (back s) + m * (T * fade (T*s) m * v (back s))) s := by
    have w := (hasDerivAt_id' s).const_mul T
    have p : HasDerivAt back (-(T*1) • e₀) s := by
      simpa only [neg_smul] using (w.smul_const e₀).const_sub x
    have q := (h.diff _).hasFDerivAt.comp_hasDerivAt s p
    have e := ((w.const_mul (-m)).exp.mul q).neg
    unfold fade
    rw [map_smul, show fderiv ℝ v (back s) e₀ = pd 0 v (back s) from rfl] at e
    apply e.congr_deriv
    simp only [Function.comp_apply, smul_eq_mul]
    ring
  have i := (h.D 0).integ T m x
  have j := (h.integ T m x).const_mul m
  rw [h.run_pd, run, run, ← integral_const_mul, ← integral_add i j,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  unfold delay
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)]
  · simp [back, fade]; ring
  · exact intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one |>.mpr (i.add j)

lemma primitive_source (h : CS v) (x) :
    pd 0 (primitive T v) x = v x - delay T v x := by
  simpa [primitive, fade] using h.eqn T 0 x

lemma primitive_d (h : CS v) (x) :
    primitive T (pd 0 v) x = v x - delay T v x := by
  simpa only [primitive, h.run_pd] using h.primitive_source T x

lemma primitive_sub {u} (g : CS u) (h : CS v) :
    primitive T (u - v) = primitive T u - primitive T v := by
  funext x
  simp only [primitive, run, Pi.sub_apply]
  rw [← integral_sub (g.integ ..) (h.integ ..)]
  simp only [delay, Pi.sub_apply, mul_sub]

end

end CS

lemma size_delay (h : Size b f M) (T : Hy ℝ) : Size b (delay T f) M :=
  h.lmp (.of_forall (measurePreserving_sub_right ..))

lemma size_run {T m : Hy ℝ} (p : Ev (0 ≤ T)) (q : T ≲[b] 1) (r : Ev (0 ≤ m))
    (cf : Ev (CS f)) (h : Size b f M) :
    Size b (run T m f) M := by
  unfold run
  refine GBound.lminkowskiOn (.of_forall ⟨by simp⟩) (.of_forall inferInstance) ?_
    (fun s => s ∈ Set.Icc 0 1) (.of_forall (ae_restrict_mem measurableSet_Icc)) ?_
  · exact filter_all _ => ((¡cf).both T m).continuous.comp continuous_swap |>.aestronglyMeasurable
  intro s hs
  have e : Ev (0 < fade (T*s) m ∧ fade (T*s) m ≤ 1) := by
    filter_upwards [p, r, hs] with n t a d
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a) (mul_nonneg t d.1))⟩
  exact (size_delay h (T*s)).ldom fun x => by ugrow [e, q]

lemma size_primitive {T : Hy ℝ} (p : Ev (0 ≤ T)) (q : T ≲[b] 1)
    (cf : Ev (CS f)) (h : Size b f M) :
    Size b (primitive T f) M :=
  size_run p q (.of_forall le_rfl) cf h

private lemma return_primitive {T m : Hy ℝ} (p : Ev (0 ≤ T)) (q : T ≲[b] 1)
    (hm : 1 ≲[b] m) (cf : Ev (CS f))
    (hf : Size b f N) (edge : fade T m * N ≲[b] M) (h : Size b (run T m f) M) :
    Size b (primitive T f) (m * M) := by
  let u : Hy (X → ℝ) := run T m f
  have cu : Ev (CS u) := filter_all _ => (¡cf).ran ..
  have g : Size b (f - pd 0 u) (m * M) := by
    rw [Size, gbound_major_two]
    majorize [h.major, (size_delay hf T).major] with x t z y
    have eq : Ev ((f - pd 0 u) x = m * u x + fade T m * delay T f x) := by
      filter_upwards [cf] with n c
      rw [Pi.sub_apply]
      exact sub_eq_iff_eq_add.mpr <| by
        rw [← sub_add_cancel (f x) (fade T m * delay T f x), ← c.eqn]
        dsimp [u]; ring
    dsimp [u] at eq ⊢
    ugrow [hm, edge, eq, z, y]
  have gp := size_primitive p q (filter_all _ => (¡cf).sub ((¡cu).D 0)) g
  rw [Size, gbound_major_two]
  majorize [gp.major, h.major, (size_delay h T).major] with x t z y w
  have eq : Ev (primitive T (f - pd 0 u) x = primitive T f x - (u x - delay T u x)) := by
    filter_upwards [cf, cu] with n c d
    rw [c.primitive_sub T (d.D 0), Pi.sub_apply, d.primitive_d]
  dsimp [u] at eq z
  ugrow [eq, z, y, w, hm]

/-! ### Commuting the equation -/

def Form.prime (A : Form) : Form :=
  ⟨pd 0 A.a, pd 0 A.b, pd 0 A.c, pd 0 A.d, pd 0 A.e⟩

private structure Law (T m : ℝ) (u s f e : X → ℝ) : Prop where
  cs : CS u
  eqn (x : X) : pd 0 u x + m * u x = s x + (f x - fade T m * e x)

section

variable {T m : ℝ}

private lemma Law.add {u s f e v r g d} (a : Law T m u s f e) (b : Law T m v r g d) :
    Law T m (u+v) (s+r) (f+g) (e+d) := by
  refine ⟨a.cs.add b.cs, fun x => ?_⟩
  rw [pd_add (a.cs.diff x) (b.cs.diff x)]
  simp only [Pi.add_apply, mul_add]
  rw [add_add_add_comm, a.eqn, b.eqn]
  ring

private lemma Law.times {u f e w} (a : Law T m u 0 f e) (h : ContDiff ℝ ∞ w) :
    Law T m (w*u) (pd 0 w * u) (w*f) (w*e) := by
  refine ⟨a.cs.times h, fun x => ?_⟩
  rw [pd_mul (h.differentiable (by decide) x) (a.cs.diff x)]
  simp only [Pi.mul_apply]
  rw [add_assoc, mul_left_comm m, ← mul_add, a.eqn, Pi.zero_apply, zero_add]
  ring

lemma CS.delay_d2 {v} (h : CS v) (T) (i j) :
    d2 i j (delay T v) = delay T (d2 i j v) := by
  rw [d2, h.delay_pd, (h.D j).delay_pd]

private lemma law {v} (h : CS v) (T m) {A : Form} (good : A.Good) :
    Law T m (A.op (run T m v)) (A.prime.op (run T m v)) (A.op v) (A.op (delay T v)) := by
  have d (i j) : Law T m (d2 i j (run T m v)) 0 (d2 i j v) (d2 i j (delay T v)) := by
    rw [h.run_d2, h.delay_d2]
    exact ⟨((h.D j).D i).ran .., fun x => by rw [Pi.zero_apply, zero_add]; exact ((h.D j).D i).eqn ..⟩
  have p := (d 2 3).add (d 2 3)
  rw [add_zero] at p
  exact ((((d 2 2).times good.a).add (p.times good.b)).add ((d 3 3).times good.c)).add
    (((d 2 1).times good.d).add ((d 3 1).times good.e))

end

/-! ### Absorption -/

lemma Entries.op (cf : Ev (CS f)) (H : Entries b A k) (g : Diag b f M)
    (p : Size b (d2 1 1 f) N) (pay : k^2 * N ≲[b] M) :
    Size b (A.op f) M :=
  (H.ang cf g).ladd ((H.cross cf g p).trans (by ugrow [pay]))

lemma Entries.shift (cf : Ev (CS f)) (H : Entries b A k) (g : Diag b f M)
    (p : Size b (d2 1 1 f) N) (pay : k^2 * N ≲[b] M) (T : Hy ℝ) :
    Size b (A.op (delay T f)) M := by
  have c : Ev (CS (delay T f)) :=
    filter_all _ => ⟨(¡cf).smooth.comp (contDiff_id.sub contDiff_const),
      (¡cf).compact.comp_homeomorph (Homeomorph.subRight (T • e₀))⟩
  exact H.op c ⟨(size_delay g.1 T).congr (filter_all _ => ((¡cf).delay_d2 ..).symm),
    (size_delay g.2 T).congr (filter_all _ => ((¡cf).delay_d2 ..).symm)⟩
    ((size_delay p T).congr (filter_all _ => ((¡cf).delay_d2 ..).symm)) pay

/-- Weak equation in f, including a total derivative in the τ coordinate. -/
def Source (b : Budget) (A : Hy Form) (f : Hy (X → ℝ)) (L : Hy ℝ) : Prop :=
  ∃ g : Hy (X → ℝ), Ev (CS g) ∧ Size b g L ∧ Size b (A.op f - pd 0 g) L

variable {L T m : Hy ℝ}

private lemma commute (cf : Ev (CS f)) (good : Ev A.Good)
    (pos : Ev (0 < m)) (large : 1 ≲[b] m)
    (s : Source b A f L) (hL : L ≲[b] M)
    (u : Size b (A.prime.op (run T m f)) (m * M))
    (edge : Size b (A.op (delay T f)) N)
    (small : fade T m * N ≲[b] m * M) :
    Size b (A.op (run T m f)) M := by
  obtain ⟨g, cg, v, r⟩ := s
  let w : Hy (X → ℝ) := A.op (run T m f) - g
  have cw : Ev (CS w) := filter_all _ => ((¡good).op ((¡cf).ran ..)).sub ¡cg
  have rhs : Size b (fun x => pd 0 w x + m * w x) (m * M) := by
    rw [Size, gbound_major_two]
    majorize [u.major, edge.major, v.major, r.major] with x B p e a d
    have eq : Ev (pd 0 w x + m * w x =
        A.prime.op (run T m f) x + (A.op f x - pd 0 g x) -
          m * g x - fade T m * A.op (delay T f) x) := by
      filter_upwards [cf, cg, good] with i c g' h
      dsimp [w]
      rw [pd_sub ((h.op (c.ran ..)).diff x) (g'.diff x)]
      linear_combination (law c T m h).eqn x
    simp only [Pi.sub_apply] at d
    ugrow [eq, p, e, a, d, hL, small, large]
  have t : Size b w M := (resolvent cw 0 pos rhs).trans (by ugrow [])
  exact (t.ladd (v.trans hL)).congr (filter_all _ => sub_add_cancel _ _)

private lemma absorb (cf : Ev (CS f))
    (H : Elliptic b A k) (d : Entries b A.prime k)
    (s : Source b A f L)
    (p : Ev (0 ≤ T)) (q : T ≲[b] 1) (phi : Size b (d2 1 1 f) N)
    (scale : k^2 * N ≲[b] L)
    (pos : Ev (0 < m)) (large : 1 ≺[b] m)
    (edge : Size b (A.op (delay T f)) M) (small : fade T m * M ≲[b] L) :
    Diag b (run T m f) L := by
  have cm : Ev (CS (run T m f)) := filter_all _ => (¡cf).ran ..
  have kphi : Size b (d2 1 1 (run T m f)) N :=
    (size_run p q (filter_all _ => (¡pos).le)
      (filter_all _ => ((¡cf).D _).D _) phi).congr
      (filter_all _ => ((¡cf).run_d2 ..).symm)
  let Z : Hy ℝ := high (run T m f)
  have highZ : Diag b (run T m f) Z := (diag_iff cm).mpr (by ugrow [])
  rw [diag_iff cm]
  change Z ≲[b] L
  by_contra fail
  have win : L ≺[b] Z := fail
  let E : Hy ℝ := |Z/m| + √|L*Z|
  have esc : E ≺[b] Z ∧ L ≲[b] E ∧ Z ≲[b] m * E := by
    dsimp only [E]
    ugrow [win, large]
  have dc := d.op cm highZ kphi (scale.trans (by ugrow [win]))
  have op := commute cf H.good pos (by ugrow [large]) s esc.2.1 (dc.trans esc.2.2) edge
    (by ugrow [small, win, esc])
  have c := H.toEntries.cross cm highZ kphi
  have h : Size b (A.angular (run T m f)) E :=
    (op.lsub (c.trans (by dsimp only [E]; ugrow [scale]))).congr
      (filter_all _ => add_sub_cancel_right _ _)
  have endgame : Z ≲[b] E := (diag_iff cm).mp (elliptic cm H h)
  exact esc.1 endgame

private lemma edge_tiny (W : Scale) (hm : 1 ≺[W.sub] m * T) (p : Ev (0 < m * T)) :
    fade T m ≺[W.poly] 1 := by
  rw [W.negl_iff]
  intro n
  have e : Ev ((n:ℝ) * Real.log W.K < m * T) := by
    ugrow [hm, p, W.huge.log_subpow]
  filter_upwards [W.K_pos, e] with i k h
  unfold fade
  rw [abs_of_pos (Real.exp_pos _), abs_one]
  nth_rw 1 [← Real.exp_log k]
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_one_iff]
  linarith only [h]

private lemma angular_loss (cf : Ev (CS f))
    (H : Elliptic b A k) (d : Entries b A.prime k)
    (s : Source b A f L)
    (p : Ev (0 ≤ T)) (q : T ≲[b] 1) (phi : Size b (d2 1 1 f) N)
    (scale : k^2 * N ≲[b] L)
    (rough : Diag b f M) (enough : L ≲[b] M)
    (pos : Ev (0 < m)) (large : 1 ≺[b] m) (small : fade T m * M ≲[b] L) :
    Diag b (primitive T f) (m * L) := by
  have edge := H.toEntries.shift cf rough phi (scale.trans enough) T
  have du := absorb cf H d s p q phi scale pos large edge small
  have ret (i)
      (a : Size b (d2 i i f) M)
      (e : Size b (d2 i i (run T m f)) L) :
      Size b (d2 i i (primitive T f)) (m * L) := by
    exact (return_primitive p q (by ugrow [large]) (filter_all _ => ((¡cf).D _).D _)
      a small (e.congr (filter_all _ => (¡cf).run_d2 ..))).congr
      (filter_all _ => ((¡cf).run_d2 ..).symm)
  exact ⟨ret 2 rough.1 du.1, ret 3 rough.2 du.2⟩

/-- **Two-angular-derivative gain** for the primitive in τ.

`A` is the angular form and its φ-cross terms. We need
`Source`: L²-size of `A.op f` bounded by L modulo a total τ-derivative.
`phi`: size of (φ,φ)-Hessian bounded by N.
`scale`: k²N ≤ L where k controls the φ-cross coefficients.
`rough`: size of angular Hessian polynomial compared with L.

There is a polynomially large damping parameter m in the proof.
It can have arbitrarily small exponent. -/
theorem angular (W : Scale) (cf : Ev (CS f))
    (H : Elliptic W.sub A k) (d : Entries W.sub A.prime k)
    (s : Source W.sub A f L)
    (p : Ev (0 ≤ T)) (q : T ≐[W.sub] 1) (phi : Size W.sub (d2 1 1 f) N)
    (scale : k^2 * N ≲[W.sub] L)
    (rough : Diag W.sub f M) (enough : L ≲[W.sub] M)
    (poly : M ≲[W.poly] L) (nz : Ev (L ≠ 0)) :
    Diag W.sub (primitive T f) L := by
  have c : Ev (CS (primitive T f)) := filter_all _ => (¡cf).ran ..
  rw [diag_iff c]
  by_contra bad
  let m : Hy ℝ := √|high (primitive T f) / L|
  have large : 1 ≺[W.sub] m ∧ Ev (0 < m) ∧ m * L ≺[W.sub] high (primitive T f) := by
    dsimp only [m]
    ugrow [bad, nz]
  have tiny := edge_tiny (T := T) (m := m) W (by ugrow [large, q]) (by ugrow [large, q, p])
  exact large.2.2 ((diag_iff c).mp (angular_loss cf H d s p q.1 phi scale rough enough
    large.2.1 large.1 (by ugrow [tiny, poly, W.sub_le])))

/-! ### Localization and crude derivatives -/

/-- Global slow jets at a fixed isotropic scale. -/
def Slow (b : Budget) (s M : Hy ℝ) (v : Hy (X → ℝ)) : Prop :=
  ∀ x : Hy X, SmoothJetAt b M (fun z => v (x + s • z)) 0

lemma Slow.primitiveBound {s : Hy ℝ} (h : Slow b s M f) (cf : Ev (CS f)) (q : T ≲[b] 1) :
    Slow b s M (primitive T f) := by
  intro x
  unfold primitive run
  simp only [fade, neg_zero, zero_mul, Real.exp_zero, mul_one]
  let F : Hy (X → ℝ → ℝ) := fun z a => T * delay (T*a) f (x+s • z)
  have joint : Ev (ContDiff ℝ ∞ (Function.uncurry F)) :=
    filter_all _ => contDiff_const.mul ((¡cf).smooth.comp
      (by fun_prop))
  refine ⟨fun n => ?_, fun _ => filter_all _ =>
    contDiffAt_setIntegral_compact isCompact_Icc (fun _ _ => (¡joint).contDiffAt) (by decide)⟩
  have slice (a : Hy ℝ) : SmoothJetAt b M (fun z => F z a) 0 := by
    have t : SmoothJetAt b M (fun z => delay (T*a) f (x+s • z)) 0 := by
      unfold delay
      simp only [add_sub_right_comm]
      exact h _
    dsimp only [F]
    jgrow [t, q]
  exact (JetAt.setIntegral_compact' (k := n) (f := F) (K := Set.Icc 0 1)
    (.of_forall fun [i : UIdx] => isCompact_Icc)
    (fun _ _ => filter_all _ => ((¡joint).of_le (by exact_mod_cast le_top)).contDiffAt)
    (fun a _ => (slice a).jet n)).mono (by ugrow [])

lemma size_primitive_pd (cf : Ev (CS f)) (p : Ev (0 ≤ T)) (q : T ≲[b] 1)
    {i} (h : Size b (pd i f) M) : Size b (pd i (primitive T f)) M :=
  (size_primitive p q (filter_all _ => (¡cf).D i) h).congr
    (filter_all _ => ((¡cf).run_pd ..).symm)

lemma size_primitive_d2 (cf : Ev (CS f)) (p : Ev (0 ≤ T)) (q : T ≲[b] 1)
    {i j} (h : Size b (d2 i j f) M) : Size b (d2 i j (primitive T f)) M :=
  (size_primitive p q (filter_all _ => ((¡cf).D j).D i) h).congr
    (filter_all _ => ((¡cf).run_d2 ..).symm)

lemma size_primitive_star (cf : Ev (CS f)) (T : Hy ℝ) {i}
    (h : Size b (pd i f) M) : Size b (d2 0 i (primitive T f)) M := by
  refine (h.lsub (size_delay h T)).congr ?_
  filter_upwards [cf] with n s
  unfold d2 primitive
  rw [s.run_pd]
  exact (funext ((s.D i).primitive_source T)).symm

lemma sky_cases {motive : Fin 4 → Prop} (t : motive 0) (p : motive 1)
    (h : ∀ α, motive (sky α)) : ∀ i, motive i :=
  Fin.cases t (Fin.cases p h)

lemma sky_ne (α) : sky α ≠ 1 := by fin_cases α <;> decide

lemma Diag.sky_bound (g : Diag b f L) (α) : Size b (d2 (sky α) (sky α) f) L := by
  fin_cases α
  · exact g.1
  · exact g.2

structure Strength (b : Budget) (v : Hy (X → ℝ)) (L s N : Hy ℝ) : Prop where
  cs : Ev (CS v)
  field : Size b v (L * s^8)
  d (i) : i ≠ 1 → Size b (pd i v) (L * s^4)
  ph : Size b (pd 1 v) 1
  h (i j) : i ≠ 1 → j ≠ 1 → Size b (d2 i j v) L
  ph2 : Size b (d2 1 1 v) N
  phmix (i) : i ≠ 1 → Size b (d2 i 1 v) (√|L*N|)
  anchor : Size b (d2 0 1 v) 1

/-- Gathering the estimates once the angular bound is known. -/
theorem strength {s : Hy ℝ} (cf : Ev (CS f)) (p : Ev (0 ≤ T)) (q : T ≲[b] 1)
    (ang : Diag b (primitive T f) L)
    (lo : Size b f (L * s^8)) (dt : Size b (pd 0 f) L) (dp : Size b (pd 1 f) 1)
    (hpp : Size b (d2 1 1 f) N) :
    Strength b (primitive T f) L s N := by
  have cv : Ev (CS (primitive T f)) := filter_all _ => (¡cf).ran ..
  have diag : ∀ i, i ≠ 1 → Size b (d2 i i (primitive T f)) L :=
    sky_cases (fun _ => size_primitive_star cf T dt) (fun h => (h rfl).elim)
      (fun α _ => ang.sky_bound α)
  have low := size_primitive p q cf lo
  have pp := size_primitive_d2 cf p q hpp
  exact ⟨cv, low, fun i hi => (interp cv i low (diag i hi)).trans (by ugrow []),
    size_primitive_pd cf p q dp,
    fun i j hi hj => (mixed cv i j (diag i hi) (diag j hj)).trans (by ugrow []),
    pp, fun i hi => mixed cv i 1 (diag i hi) pp, size_primitive_star cf T dp⟩

end Damp
end

/-!
# Profile estimates in twisted null coordinates

[PRS III.G.4]. We use almost-ray coordinates (τ,φ,y) (log-time along the
tube, actual phase, angular label). This file: estimates under hypotheses
on the metric in these coordinates. Normalize it with a weight ρ comparable
to distance-scale in the tube; it obeys a simple rule (cost ρ for every phase
index), with much better estimates for phase-angle and phase-phase entries.

The profile Y is a primitive of f with a metric trace bound on the Hessian.
By the damping argument it has an angular gain (`gain`). No spatial cutoff
of Y is needed. Further, we get pointwise composition estimates for f and Y
under the coordinate change, for checking the hypotheses on f and to get
a metric trace and transport bound on the actual spacetime profile.

* s small power of K⁻¹, L a scale envelope (two choices later)
* cost K^o(1) understood
* y=(x₂,x₃) in our 4-vector of coordinates
* metric here means the principal symbol
-/

section

open WJ Ultra Stab.Laser Stab.Laser.Focus
open _root_.Filter Gauge MeasureTheory
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Damp

local notation "M4" => Mat 4 4

def ProfileBudget (W : Scale) (s L : Hy ℝ) : Prop :=
  Fine W s ∧ Ev (0 < L) ∧ L ≲[W.sub] 1 ∧ W.a^2 ≲[W.sub] L

variable {W : Scale} {s L : Hy ℝ}

lemma ProfileBudget.info (a : ProfileBudget W s L) :
    (Ev (0 < s ∧ 0 < W.a ∧ 0 < W.K ∧ 0 < h W ∧ (h W)^2 = W.a^7 ∧ W.a^4 = W.K⁻¹) ∧
      s ≺[W.sub] 1 ∧ W.a ≺[W.sub] s^100) ∧
    Ev (0 < L) ∧ L ≲[W.sub] 1 ∧ W.a^2 ≲[W.sub] L :=
  ⟨a.1.info, a.2⟩

def pitch (i : Fin 4) (ρ : ℝ) : ℝ := if i = 1 then ρ else 1

def minor (p : M4) : ℝ := p 2 2 * p 3 3 - p 2 3 * p 2 3

/-- Estimates for the principal symbol multiplied by ρ² in ray coordinates. -/
structure Symbol (W : Scale) (s ρ : Hy ℝ) (P : Hy (X → M4)) (z : Hy X) : Prop where
  size : Ev (0 < ρ) ∧ ρ ≲[W.sub] 1 ∧ W.K⁻¹ ≲[W.sub] ρ
  symm : Ev (P z).IsSymm
  cost (i j) : SmoothJetAt W.sub (pitch i ρ * pitch j ρ) (fun x => P x i j) z
  skew (j) : SmoothJetAt W.sub (ρ * (W.a^2 / s^2)) (fun x => P x 1 (sky j)) z
  cone : P z 1 1 ≲[W.sub] ρ * W.a^2 / W.K
  lead : ρ ≲[W.sub] P z 1 0
  pos : Ev (0 < minor (P z))
  det : 1 ≲[W.sub] minor (P z)

variable {ρ T : Hy ℝ} {P : Hy (X → M4)} {z : Hy X}

lemma Symbol.pitch_ok (m : Symbol W s ρ P z) (i) :
    Ev (0 < pitch i ρ) ∧ pitch i ρ ≲[W.sub] 1 ∧ ρ ≲[W.sub] pitch i ρ := by
  by_cases e : i = 1 <;> simp only [pitch, e, ↓reduceIte] <;> ugrow [m.size]

lemma Symbol.val (m : Symbol W s ρ P z) (i j) :
    P z i j ≲[W.sub] pitch i ρ * pitch j ρ := by ugrow [(m.cost i j).val]

@[simp] lemma pitch_phase (r) : pitch 1 r = r := rfl

lemma Symbol.inv22 (m : Symbol W s ρ P z) : 1 ≲[W.sub] P z 2 2 := by
  have h : Ev (minor (P z) ≤ P z 2 2 * P z 3 3) :=
    .of_forall (sub_le_self _ (mul_self_nonneg _))
  ugrow [m.det, m.pos, h, m.val 3 3, m.pitch_ok 3]

/-! ### Extension of just the angular operator -/

private def coeP (p : X → M4) (v : X → ℝ) (i j : Fin 4) (z : X) :=
  (v z / p z 2 2) * p z i j

private def angularForm (p : X → M4) (v : X → ℝ) : Form :=
  ⟨fun _ => 1,
   coeP p v 2 3, fun z => coeP p v 3 3 z + (1 - v z),
   fun z => 2 * coeP p v 1 2 z, fun z => 2 * coeP p v 1 3 z⟩

private lemma mix_det (p : X → M4) (v : X → ℝ) (x : X) (h : p x 2 2 ≠ 0)
    (a : v x ∈ Set.Icc (0:ℝ) 1) :
    (v x) * (minor (p x) / (p x 2 2)^2) + (1 - v x) ≤ (angularForm p v).det x := by
  simp only [minor, angularForm, Form.det, Pi.sub_apply, Pi.mul_apply, coeP]
  have g : 0 ≤ (v x) * (1 - v x) * (p x 2 3 / p x 2 2)^2 :=
    mul_nonneg (mul_nonneg a.1 (sub_nonneg.mpr a.2)) (sq_nonneg _)
  apply sub_nonneg.mp
  convert g using 1
  field_simp
  ring

variable {f v : Hy (X → ℝ)}

def dRate (i : Fin 4) (L : ℝ) : ℝ := if i = 1 then 1 else L

structure Bound (W : Scale) (s L : Hy ℝ) (P : Hy (X → M4)) (f : Hy (X → ℝ))
    (z : Hy X) (M : Hy ℝ) : Prop where
  val : f z ≲[W.sub] M * L * s^8
  d (i) : pd i f z ≲[W.sub] M * dRate i L
  rough (i j) : d2 i j f z ≲[W.sub] M / h W
  wave : boxJet (P z) (hess f z) ≲[W.sub] M * L

structure System (W : Scale) (s L : Hy ℝ) (P : Hy (X → M4))
    (f v : Hy (X → ℝ)) : Prop where
  cs : Ev (CS f)
  mask (z : Hy X) : SmoothJetAt W.sub 1 v z
  range : Ev (∀ x, 0 ≤ v x ∧ v x ≤ 1)
  inside : Ev (∀ x ∈ tsupport f, v x = 1)
  symbol (z : Hy X) : Ev (z ∈ tsupport v) →
    ∃ ρ : Hy ℝ, ρ ≲[W.sub] L ∧ Symbol W s ρ P z
  bound : Major volume (Bound W s L P f)

namespace System

private lemma minor_ok (d : System W s L P f v) (z : Hy X) :
    Ev (0 < (angularForm P v).det z) ∧ 1 ≲[W.sub] (angularForm P v).det z := by
  by_cases hv : Ev (z ∈ tsupport v)
  · obtain ⟨ρ,_,m⟩ := d.symbol z hv
    have b := ev_forall.mp d.range z
    have e : Ev (P z 2 2 ≠ 0) := by ugrow [m.inv22]
    have t := b.mp (e.mono fun e => mix_det _ _ _ e)
    ugrow [m.det, m.pos, m.val 2 2, m.pitch_ok 2, t, b, e]
  · have g : Ev ((angularForm P v).det z = 1) := by
      filter_upwards [ev_not.mpr hv] with i a
      simp [angularForm, Form.det, coeP, image_eq_zero_of_notMem_tsupport a]
    ugrow [g]

private lemma coe_jet (d : System W s L P f v) {i j} {M : Hy ℝ}
    (h : ∀ ρ : Hy ℝ, Symbol W s ρ P z → ρ ≲[W.sub] L →
      SmoothJetAt W.sub M (fun x => P x i j) z) :
    SmoothJetAt W.sub M (coeP P v i j) z := by
  unfold coeP
  by_cases hv : Ev (z ∈ tsupport v)
  · obtain ⟨ρ,le,m⟩ := d.symbol z hv
    have g : SmoothJetAt W.sub 1 (fun x => v x / P x 2 2) z := by
      jgrow [d.mask z, m.cost 2 2, m.inv22, m.pitch_ok 2, m.val 2 2]
    jgrow [g, h ρ m le]
  · apply JAt.zero.congr
    filter_upwards [ev_not.mpr hv] with i a
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp a] with y e
    simp [e]

private lemma coe_one (d : System W s L P f v) (z : Hy X) (i j) :
    SmoothJetAt W.sub 1 (coeP P v i j) z :=
  d.coe_jet fun _ m _ => (m.cost i j).mono (by ugrow [m.pitch_ok i, m.pitch_ok j])

private lemma coe_skew (d : System W s L P f v) (z : Hy X) (j) :
    SmoothJetAt W.sub (L * (W.a^2 / s^2)) (coeP P v 1 (sky j)) z :=
  d.coe_jet fun _ m le => (m.skew j).mono (by ugrow [le])

private lemma coe_pair (d : System W s L P f v) (z : Hy X) (i) :
    SmoothJetAt W.sub (pitch i L) (coeP P v 0 i) z := by
  by_cases hi : i = 1
  · subst i
    apply d.coe_jet
    intro ρ m le
    exact (m.cost 0 1).mono (by simp only [pitch_phase]; ugrow [m.pitch_ok 0, le])
  · simp only [pitch, ite_eq_right hi]
    exact d.coe_one ..

private lemma global {A : Hy ℝ} {u : Hy (X → ℝ)}
    (h : ∀ z : Hy X, SmoothJetAt W.sub A u z) : Ev (ContDiff ℝ ∞ u) := by
  simp only [contDiff_iff_contDiffAt, ev_forall]
  exact fun z => (h z).sm

private lemma e0 {A : Hy ℝ} {u : Hy (X → ℝ)}
    (h : ∀ z : Hy X, SmoothJetAt W.sub A u z) (z : Hy X) : u z ≲[W.sub] A := by
  ugrow [(h z).val]

private lemma e1 {A : Hy ℝ} {u : Hy (X → ℝ)}
    (h : ∀ z : Hy X, SmoothJetAt W.sub A u z) (z : Hy X) : pd 0 u z ≲[W.sub] A := by
  ugrow [((h z).pd 0).val]

private lemma elliptic (r : System W s L P f v) :
    Elliptic W.sub (angularForm P v) (L * (W.a^2 / s^2)) ∧
      Entries W.sub (angularForm P v).prime (L * (W.a^2 / s^2)) := by
  have a (z : Hy X) : SmoothJetAt W.sub 1 (angularForm P v).a z := by
    dsimp only [angularForm]
    jgrow []
  have b (z : Hy X) : SmoothJetAt W.sub 1 (angularForm P v).b z := r.coe_one ..
  have c (z : Hy X) : SmoothJetAt W.sub 1 (angularForm P v).c z := by
    dsimp only [angularForm]
    jgrow [r.coe_one z 3 3, r.mask z]
  have d (z : Hy X) : SmoothJetAt W.sub (L * (W.a^2/s^2)) (angularForm P v).d z := by
    change SmoothJetAt _ _ (fun x => 2 * coeP P v 1 (sky 0) x) z
    jgrow [r.coe_skew z 0]
  have e (z : Hy X) : SmoothJetAt W.sub (L * (W.a^2/s^2)) (angularForm P v).e z := by
    change SmoothJetAt _ _ (fun x => 2 * coeP P v 1 (sky 1) x) z
    jgrow [r.coe_skew z 1]
  have det : Ev (∀ z, 0 < (angularForm P v).det z) := ev_forall.mpr fun z => (r.minor_ok z).1
  exact ⟨⟨⟨e0 a, e0 b, e0 c, e0 d, e0 e⟩,
    filter_all _ => ⟨¡(global a), ¡(global b), ¡(global c), ¡(global d), ¡(global e), ¡det⟩,
    fun z => (r.minor_ok z).2⟩, ⟨e1 a, e1 b, e1 c, e1 d, e1 e⟩⟩

private def row (p : X → M4) (f v : X → ℝ) (i : Fin 4) := coeP p v 0 i * d2 0 i f

private def band (p : X → M4) (f v : X → ℝ) :=
  let r := row p f v
  (r 0 + r 1 + r 2 + r 3) + (r 1 + r 2 + r 3)

private def Weak (b : Budget) (L : Hy ℝ) (u : Hy (X → ℝ)) : Prop :=
  ∃ g : Hy (X → ℝ), Ev (CS g) ∧ Size b g L ∧ Size b (u + pd 0 g) L

private lemma Weak.add {u w : Hy (X → ℝ)} {b : Budget}
    (r : Weak b L u) (s : Weak b L w) : Weak b L (u + w) := by
  obtain ⟨g,c,h,q⟩ := r
  obtain ⟨g',c',h',q'⟩ := s
  exact ⟨g+g', filter_all _ => (¡c).add ¡c', h.ladd h', (q.ladd q').congr
    (filter_all _ => funext fun x => by
      simp only [Pi.add_apply, pd_add ((¡c).diff x) ((¡c').diff x)]
      abel)⟩

lemma pitch_rate (i : Fin 4) (L : Hy ℝ) :
    Ev (pitch i L * dRate i L = L) := .of_forall (by unfold pitch dRate; split <;> simp)

private lemma weak_row (d : System W s L P f v) (i) :
    Weak W.sub L (row P f v i) := by
  let c : Hy (X → ℝ) := fun x => -coeP P v 0 i x
  have cj (x : Hy X) : SmoothJetAt W.sub (pitch i L) c x := by
    dsimp only [c]
    jgrow [d.coe_pair x i]
  refine ⟨c * pd i f, filter_all _ => ((¡(d.cs)).D i).times ¡(global cj), ?_, ?_⟩
  · apply gbound_major_two.mpr
    majorize [d.bound] with x M b
    simp only [Pi.mul_apply]
    ugrow [(cj x).val, b.d i, pitch_rate i L]
  · apply gbound_major_two.mpr
    majorize [d.bound] with x M b
    have eq : Ev ((row P f v i + pd 0 (c * pd i f)) x = pd 0 c x * pd i f x) := by
      filter_upwards [global cj, d.cs] with n h k
      simp only [Pi.add_apply, pd_mul ((h.differentiable (by decide)) x) ((k.D i).diff x),
        row, Pi.mul_apply, d2, c]
      ring
    ugrow [eq, ((cj x).pd 0).val, b.d i, pitch_rate i L]

private lemma weak (d : System W s L P f v) :
    Weak W.sub L (band P f v) :=
  let a := d.weak_row
  (((a 0).add (a 1)).add (a 2) |>.add (a 3)).add (((a 1).add (a 2)).add (a 3))

private lemma inside_eq (p : X → M4) {f v : X → ℝ} (x : X) (s : CS f)
    (k : v x = 1) (symm : (p x).IsSymm) (nz : p x 2 2 ≠ 0) :
    ((angularForm p v).op f + band p f v) x =
      (1 / p x 2 2) * (boxJet (p x) (hess f x) - p x 1 1 * d2 1 1 f x) := by
  have eq : (angularForm p v).a x = coeP p v 2 2 x := by simp [angularForm, coeP, k, nz]
  simp only [band, row, Form.op, Form.angular, Form.cross, Pi.add_apply, Pi.mul_apply, eq]
  show _ = (1 / _) * ((∑ i, ∑ j, p x i j * d2 i j f x) - _)
  simp only [angularForm, coeP, k, Fin.sum_univ_four, s.sym, symm.apply]
  ring

lemma d2_off {f : X → ℝ} (x : X) (off : x ∉ tsupport f) (i j) : d2 i j f x = 0 := by
  have h := (notMem_tsupport_iff_eventuallyEq.mp off).pd j
  rw [show pd j (0:X→ℝ) = 0 from funext fun _ => pd_zero] at h
  exact h.pd_eq.trans pd_zero

private lemma outside_eq (p : X → M4) {f v : X → ℝ} (x : X) (off : x ∉ tsupport f) :
    ((angularForm p v).op f + band p f v) x = 0 := by
  simp [band, row, Form.op, Form.angular, Form.cross, d2_off x off]

private lemma source (d : System W s L P f v) (cost : ProfileBudget W s L) :
    Source W.sub (angularForm P v) f L := by
  have main : Size W.sub ((angularForm P v).op f + band P f v) L := by
    apply gbound_major_two.mpr
    majorize [d.bound] with x M b
    by_cases off : Ev (x ∈ tsupport f)
    · have k : Ev (v x = 1) := filter_all _ => (¡d.inside) _ ¡off
      obtain ⟨ρ,le,m⟩ := d.symbol x (filter_all _ =>
        subset_tsupport _ (by simp [Function.mem_support, ¡k]))
      have nz : Ev (P x 2 2 ≠ 0) := by ugrow [m.inv22]
      have eq : Ev (((angularForm P v).op f + band P f v) x =
          (1 / P x 2 2) * (boxJet (P x) (hess f x) - P x 1 1 * d2 1 1 f x)) :=
        filter_all _ => inside_eq _ _ ¡d.cs ¡k ¡m.symm ¡nz
      ugrow [eq, m.inv22, m.cone, cost.info, le, b.wave, b.rough 1 1]
    · have eq : Ev (((angularForm P v).op f + band P f v) x = 0) :=
        filter_all _ => outside_eq _ _ ¡(ev_not.mpr off)
      ugrow [eq]
  obtain ⟨g,c,h,a⟩ := d.weak
  exact ⟨g,c,h,(main.lsub a).congr (.of_forall (by intro; ext; simp; abel))⟩

/-- Main profile estimate. -/
theorem gain (d : System W s L P f v) (cost : ProfileBudget W s L)
    (p : Ev (0 ≤ T)) (q : T ≐[W.sub] 1) :
    Strength W.sub (primitive T f) L s (h W)⁻¹ := by
  have wf : Size W.sub f (L*s^8) := by
    rw [Size, gbound_major_two]
    majorize [d.bound] with x M b; ugrow [b.val]
  have w1 (i) : Size W.sub (pd i f) (dRate i L) := by
    rw [Size, gbound_major_two]
    majorize [d.bound] with x M b; ugrow [b.d i]
  have w2 (i j) : Size W.sub (d2 i j f) (h W)⁻¹ := by
    rw [Size, gbound_major_two]
    majorize [d.bound] with x M b; ugrow [b.rough i j]
  apply strength d.cs p q.1 _ wf (w1 0) (w1 1) (w2 1 1)
  obtain ⟨a,b⟩ := d.elliptic
  refine angular W d.cs a b (d.source cost) p q (w2 1 1) ?_
    ⟨w2 2 2, w2 3 3⟩ ?_ ?_ ?_ <;> ugrow [cost.info, W.sub_le, W.K_poly]

end System

section Utilities

variable {b : Budget} {I E : Type*} [NormedAddCommGroup E] {A : Hy ℝ}

lemma via {x y : Hy ℝ} (e : Ev (x = y)) (h : y ≲[b] A) : x ≲[b] A := by ugrow [e,h]

lemma viaNorm {x y : Hy E} (e : Ev (x = y)) (h : ‖y‖ ≲[b] A) : ‖x‖ ≲[b] A := by vgrow [e,h]

lemma addNorm {x y : Hy E} (h : ‖x‖ ≲[b] A) (k : ‖y‖ ≲[b] A) : ‖x+y‖ ≲[b] A := by
  vgrow [h,k]

lemma subNorm {x y : Hy E} (h : ‖x‖ ≲[b] A) (k : ‖y‖ ≲[b] A) : ‖x-y‖ ≲[b] A := by
  vgrow [h,k]

lemma sumNorm {t : Finset I} {a : Hy (I → E)} (h : ∀ i, ‖a i‖ ≲[b] A) :
    ‖∑ i ∈ t, a i‖ ≲[b] A := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, norm_zero]; ugrow []
  | @insert i t hi ih => simp only [Finset.sum_insert hi]; exact addNorm (h i) ih

lemma sumCost {t : Finset I} {a : Hy (I → ℝ)} (h : ∀ i, a i ≲[b] A) :
    ∑ i ∈ t, a i ≲[b] A := by
  have g : ‖∑ i ∈ t, a i‖ ≲[b] A := sumNorm fun i => by ugrow [h i]
  ugrow [g]

lemma piNorm [Fintype I] {a : Hy (I → E)} (h : ∀ i, ‖a i‖ ≲[b] A) : ‖a‖ ≲[b] A := by
  have g : ∑ i, ‖a i‖ ≲[b] A := sumCost h
  have e : Ev (‖a‖ ≤ ∑ i, ‖a i‖) :=
    .of_forall ((pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
      fun i => Finset.single_le_sum (fun j _ => norm_nonneg (a j)) (Finset.mem_univ i))
  ugrow [g,e]

variable [NormedSpace ℝ E]

lemma pd_chart {a : X → X} {u : X → E} {x z : X}
    (ha : ContDiffAt ℝ 2 a z) (hu : ContDiffAt ℝ 2 u x) (ex : a z = x) (i) :
    pd i (u ∘ a) z = ∑ k, pd i a z k • pd k u x := by
  subst x
  exact congrArg (fun j => j.1.2 i) (j2_comp hu ha)

lemma hess_chart {a : X → X} {u : X → E} {x z : X}
    (ha : ContDiffAt ℝ 2 a z) (hu : ContDiffAt ℝ 2 u x) (ex : a z = x) (i j) :
    hess (u ∘ a) z i j =
      (∑ k, ∑ l, (pd i a z k * pd j a z l) • hess u x k l) +
      ∑ k, hess a z i j k • pd k u x := by
  subst x
  exact congrArg (fun v => v.2 i j) (j2_comp hu ha)

def carry (r : ℝ) (g J : M4) := r • (J * g * Jᵀ)

def tail (a : X → X) (u : X → E) (z x : X) : Hess E :=
  fun i j => ∑ k, hess a z i j k • pd k u x

private lemma carry_entry (a : X → X) (z : X) (g : M4) (r : ℝ) (k l) :
    carry r g (jacmat a z) k l =
      ∑ i, ∑ j, r * (g i j * (pd i a z k * pd j a z l)) := by
  simp only [carry, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  show r * (pd i a z k * g i j * pd j a z l) = _
  ring

lemma box_chart {a : X → X} {u : X → E} {x z : X}
    (ha : ContDiffAt ℝ 2 a z) (hu : ContDiffAt ℝ 2 u x) (ex : a z = x)
    (g : M4) (r : ℝ) :
    r • boxJet g (hess (u ∘ a) z) =
      boxJet (carry r g (jacmat a z)) (hess u x) +
      r • boxJet g (tail a u z x) := by
  simp only [boxJet, hess_chart ha hu ex, smul_add, Finset.sum_add_distrib, carry_entry,
    Finset.sum_smul, Finset.smul_sum, tail, ← mul_smul]
  refine congrArg (· + _) ?_
  simp only [← Fintype.sum_prod_type' (α₁ := Fin 4) (α₂ := Fin 4)]
  rw [Finset.sum_comm]

lemma hess_germ {u v : X → E} {x : X} (he : u =ᶠ[𝓝 x] v) :
    hess u x = hess v x := funext fun _ => funext fun j => (he.pd j).pd_eq

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def remainder (c : X → E →L[ℝ] F) (u : X → E) (x : X) : Hess F :=
  fun i j => hess c x i j (u x) + pd j c x (pd i u x) + pd i c x (pd j u x)

lemma hess_act {c : X → E →L[ℝ] F} {u : X → E} {x : X}
    (hc : ContDiffAt ℝ 2 c x) (hu : ContDiffAt ℝ 2 u x) (i j) :
    hess (fun y => c y (u y)) x i j = remainder c u x i j + c x (hess u x i j) := by
  have g : pd j (fun y => c y (u y)) =ᶠ[𝓝 x]
      fun y => pd j c y (u y) + c y (pd j u y) := by
    filter_upwards [hc.eventually (by decide), hu.eventually (by decide)] with y a b
    exact pd_clm_apply (a.differentiableAt (by decide)) (b.differentiableAt (by decide))
  have c0 := hc.differentiableAt (by decide)
  have u0 := hu.differentiableAt (by decide)
  have c1 := (hc.pd j (m := 1) (by decide)).differentiableAt (by decide)
  have u1 := (hu.pd j (m := 1) (by decide)).differentiableAt (by decide)
  rw [hess, g.pd_eq, pd_fun_add (c1.clm_apply u0) (c0.clm_apply u1),
    pd_clm_apply c1 u0, pd_clm_apply c0 u1, ← add_assoc]
  rfl

lemma box_act {c : X → E →L[ℝ] F} {u : X → E} {x : X}
    (hc : ContDiffAt ℝ 2 c x) (hu : ContDiffAt ℝ 2 u x) (g : M4) :
    boxJet g (hess (fun y => c y (u y)) x) =
      boxJet g (remainder c u x) + c x (boxJet g (hess u x)) := by
  simp [boxJet, hess_act hc hu, smul_add, Finset.sum_add_distrib]

end Utilities

/-! ### In ray coordinates -/

/-- Pointwise change of variables to ray coordinates (`back`).
The costs reflect the block Jacobian. -/
structure Patch (W : Scale) (s ρ : Hy ℝ)
    (P : Hy (X → M4)) (z : Hy X) (g : Hy M4) (x : Hy X)
    (go back : Hy (X → X)) : Prop extends Symbol W s ρ P z where
  mag : ‖g‖ ≲[W.sub] 1
  carry_eq : Ev (P z = carry (ρ^2) g (jacmat back x))
  eq : Ev (go z = x)
  rev : Ev (back x = z)
  germ : Ev (∀ᶠ y in 𝓝 x, go (back y) = y)
  cd : Ev (ContDiffAt ℝ 2 go z)
  cd' : Ev (ContDiffAt ℝ 2 back x)
  go1 (i) : ‖pd i go z‖ ≲[W.sub] ρ / pitch i ρ
  go2 : ‖hess go z‖ ≲[W.sub] 1
  back1 (i k) : pd i back x k ≲[W.sub] pitch k ρ / ρ
  back2 (i j k) : hess back x i j k ≲[W.sub] pitch k ρ / ρ^2

variable {x : Hy X} {go back : Hy (X → X)} {g : Hy M4}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u : Hy (X → E)} {M : Hy ℝ}

namespace Patch

lemma tail_cost (p : Patch W s ρ P z g x go back)
    (du : ∀ i, ‖pd i u z‖ ≲[W.sub] M / pitch i ρ) :
    ‖tail back u x z‖ ≲[W.sub] M / ρ^2 := by
  apply piNorm; intro i; apply piNorm; intro j
  unfold tail; apply sumNorm (I := Fin 4); intro k
  vgrow [p.back2 i j k, du k]

lemma wave_iff [FiniteDimensional ℝ E] (p : Patch W s ρ P z g x go back)
    (cu : Ev (ContDiffAt ℝ 2 u z))
    (du : ∀ i, ‖pd i u z‖ ≲[W.sub] M / pitch i ρ) :
    (ρ^2 * ‖boxJet g (hess (u ∘ back) x)‖ ≲[W.sub] M) ↔
      ‖boxJet (P z) (hess u z)‖ ≲[W.sub] M := by
  have eq : Ev (ρ^2 • boxJet g (hess (u ∘ back) x) = boxJet (P z) (hess u z) +
      ρ^2 • boxJet g (tail back u x z)) :=
    filter_all _ => by rw [¡p.carry_eq, box_chart ¡p.cd' ¡cu ¡p.rev]
  have t : ‖ρ^2 • boxJet g (tail back u x z)‖ ≲[W.sub] M := by
    fvgrow [p.mag, p.tail_cost du]
  constructor <;> intro h <;> vgrow! [h,t,eq]

end Patch

namespace Patch

private structure Reads (W : Scale) (s ρ : Hy ℝ) (P : Hy (X → M4))
    (z : Hy X) (u : Hy (X → E)) (M : Hy ℝ) : Prop where
  cd : Ev (ContDiffAt ℝ 2 u z)
  val : ‖u z‖ ≲[W.sub] M
  lo : ρ * ‖u z‖ ≲[W.sub] M * s^8
  d (i) : ‖pd i u z‖ ≲[W.sub] M / pitch i ρ
  rough (i j) : ‖hess u z i j‖ ≲[W.sub] M / (h W * ρ)
  wave : ‖boxJet (P z) (hess u z)‖ ≲[W.sub] M

private lemma chart [FiniteDimensional ℝ E] (p : Patch W s ρ P z g x go back)
    (price : Fine W s) (cu : Ev (ContDiffAt ℝ 2 u x)) (a : Level W s ρ g x u M) :
    Reads W s ρ P z (u ∘ go) M := by
  have c : Ev (ContDiffAt ℝ 2 (u ∘ go) z) :=
    filter_all _ => (show ContDiffAt ℝ 2 u (go z) from by rw [¡p.eq]; exact ¡cu).comp z ¡p.cd
  have e : Ev ((u ∘ go) z = u x) := filter_all _ => congrArg u ¡p.eq
  have d (k : Fin 4) : ‖pd k u x‖ ≲[W.sub] M / ρ := by
    change ‖grad u x k‖ ≲[W.sub] _
    vgrow [a.d, p.size]
  have b (i) : ‖pd i (u ∘ go) z‖ ≲[W.sub] M / pitch i ρ := by
    apply viaNorm (filter_all _ => pd_chart ¡p.cd ¡cu ¡p.eq i)
    apply sumNorm (I := Fin 4); intro k
    vgrow [p.go1 i, d k, p.pitch_ok i, p.size]
  refine ⟨c, by vgrow [e,a.val], by vgrow [e,a.lo], b, ?_, (p.wave_iff c b).mp ?_⟩
  · intro i j
    apply viaNorm (filter_all _ => hess_chart ¡p.cd ¡cu ¡p.eq i j)
    apply addNorm
    · apply sumNorm (I := Fin 4); intro k; apply sumNorm (I := Fin 4); intro l
      vgrow [p.go1 i, p.pitch_ok i, p.go1 j, p.pitch_ok j, a.rough, price.info, p.size]
    · apply sumNorm (I := Fin 4); intro k
      vgrow [p.go2, d k, price.info]
  · refine via ?_ a.wave
    filter_upwards [p.germ] with _ q
    rw [hess_germ (show (u ∘ go) ∘ back =ᶠ[𝓝 x] u from q.mono fun _ e => congrArg u e)]

variable {c : Hy (X → E →L[ℝ] ℝ)}

private lemma Reads.bound (m : Symbol W s ρ P z) (d : Reads W s ρ P z u M)
    (price : ProfileBudget W s L)
    (hc : SmoothJetAt W.sub ρ c z) (he : Ev (f =ᶠ[𝓝 z] fun y => c y (u y)))
    (le : ρ ≲[W.sub] L) (split : (1 ≲[W.sub] L) ∨ ρ ≲[W.sub] L*s^8) :
    Bound W s L P f z M := by
  have hd (i) := (hc.pd i).val
  have hh (i j) : ‖hess c z i j‖ ≲[W.sub] ρ := ((hc.pd j).pd i).val
  have cd : Ev (ContDiffAt ℝ 2 c z) := hc.sm.mono fun h => h.of_le (by decide)
  have rem (i j) : remainder c u z i j ≲[W.sub] M * ρ / (pitch i ρ * pitch j ρ) := by
    unfold remainder
    vgrow [hh i j, d.val, hd j, hd i, d.d i, d.d j, m.pitch_ok i, m.pitch_ok j]
  -- To bound rough, only one possible phase derivative cost per summand.
  have soft (i j) : remainder c u z i j ≲[W.sub] M := by
    unfold remainder
    vgrow [hh i j, d.val, hd j, hd i, d.d i, d.d j, m.pitch_ok i, m.pitch_ok j, m.size]
  constructor
  · apply via (filter_all _ => (¡he).eq_of_nhds)
    rcases split with s | s
    · vgrow [hc.val, d.lo, s]
    · vgrow [hc.val, d.val, s]
  · intro i
    have pi : ρ / pitch i ρ ≲[W.sub] dRate i L := by
      by_cases e : i = 1 <;> simp only [pitch, dRate, e, ↓reduceIte] <;> ugrow [le, m.size]
    apply via (filter_all _ => (¡he).pd_eq.trans (pd_clm_apply
      ((¡cd).differentiableAt (by decide)) ((¡d.cd).differentiableAt (by decide))))
    vgrow [pi, hd i, hc.val, m.pitch_ok i, d.val, d.d i]
  · intro i j
    change hess f z i j ≲[W.sub] _
    apply via (filter_all _ => (congrFun (congrFun (hess_germ ¡he) i) j).trans
      (hess_act ¡cd ¡d.cd i j))
    vgrow [soft i j, hc.val, d.rough i j, m.size, price.info]
  · apply via (filter_all _ => (congrArg (boxJet (P z)) (hess_germ ¡he)).trans
      (box_act ¡cd ¡d.cd _))
    apply Budget.Bound.add
    · unfold boxJet
      apply sumCost; intro i; apply sumCost; intro j
      vgrow [rem i j, m.val i j, le]
    · vgrow [hc.val, d.wave, le]

/-- Source pointwise bounds after change of variables. -/
lemma bound [FiniteDimensional ℝ E] (p : Patch W s ρ P z g x go back)
    (price : ProfileBudget W s L)
    (cu : Ev (ContDiffAt ℝ 2 u x)) (a : Level W s ρ g x u M)
    (hc : SmoothJetAt W.sub ρ c z) (he : Ev (f =ᶠ[𝓝 z] fun y => c y (u (go y))))
    (le : ρ ≲[W.sub] L) (split : (1 ≲[W.sub] L) ∨ ρ ≲[W.sub] L*s^8) :
    Bound W s L P f z M :=
  (p.chart price.1 cu a).bound p.toSymbol price hc he le split

end Patch

/-! ### Returning from ray coordinates -/

/-- Pointwise part of the strength bounds for the profile Y. -/
structure Rate (W : Scale) (s L : Hy ℝ) (Y : Hy (X → ℝ)) (z : Hy X) (M : Hy ℝ) : Prop where
  val : Y z ≲[W.sub] M * (L*s^8)
  d (i) : i ≠ 1 → pd i Y z ≲[W.sub] M * (L*s^4)
  ph : pd 1 Y z ≲[W.sub] M
  h2 (i j) : i ≠ 1 → j ≠ 1 → d2 i j Y z ≲[W.sub] M*L
  mixed (i) : i ≠ 1 → d2 i 1 Y z ≲[W.sub] M*√(L / h W)
  ph2 : d2 1 1 Y z ≲[W.sub] M / h W
  anchor : d2 0 1 Y z ≲[W.sub] M

variable {Y : Hy (X → ℝ)}

lemma rate (price : ProfileBudget W s L) (t : Strength W.sub Y L s (h W)⁻¹) :
    Major volume (Rate W s L Y) := by
  majorize [t.field.major, .all fun i => .all fun e => (t.d i e).major,
    t.ph.major, t.ph2.major, t.anchor.major,
    .all fun i => .all fun e => (t.phmix i e).major,
    .all fun i => .all fun j => .all fun ei => .all fun ej => (t.h i j ei ej).major]
      with z M v d p q a r b
  exact ⟨by ugrow [v], fun i ei => by ugrow [d i ei], by ugrow [p],
    fun i j ei ej => by ugrow [b i j ei ej],
    fun i e => by ugrow [r i e, price.info], by ugrow [q], by ugrow [a]⟩

namespace Rate
variable (price : ProfileBudget W s L) (m : Symbol W s ρ P z)
  (r : Rate W s L Y z M) (cu : Ev (ContDiffAt ℝ 2 Y z))
include price m r

lemma one (i) : pd i Y z ≲[W.sub] M*(L+ρ) / pitch i ρ := by
  by_cases e : i = 1
  · subst i; simp only [pitch_phase]; ugrow [r.ph, price.info, m.size]
  · ugrow [r.d i e, price.info, m.pitch_ok i, m.size]

include cu

lemma weighted (i j) :
    d2 i j Y z ≲[W.sub] M*(L+ρ)*(W.K*ρ) / (pitch i ρ * pitch j ρ) := by
  have aux (i) :
      d2 i 1 Y z ≲[W.sub] M*(L+ρ)*(W.K*ρ) / (pitch i ρ * pitch 1 ρ) := by
    by_cases e : i = 1
    · subst i; simp only [pitch_phase]; ugrow [r.ph2, price.info, m.size]
    · simp only [pitch_phase]; ugrow [r.mixed i e, price.info, m.pitch_ok i, m.size]
  by_cases ej : j = 1
  · subst j; exact aux i
  by_cases ei : i = 1
  · subst i
    apply via (filter_all _ => pd_comm ¡cu 1 j)
    change d2 j 1 Y z ≲[W.sub] _
    ugrow [aux j]
  ugrow [r.h2 i j ei ej, price.info, m.pitch_ok i, m.pitch_ok j, m.size]

lemma wave : boxJet (P z) (hess Y z) ≲[W.sub] M*(L+ρ) := by
  have aux : ∀ i, P z 1 i * d2 i 1 Y z ≲[W.sub] M*(L+ρ) := by
    apply sky_cases
    · have h := m.val 1 0; simp only [pitch_phase] at h
      ugrow [h, m.pitch_ok 0, m.size, r.anchor, price.info]
    · ugrow [m.cone, r.ph2, m.size, price.info]
    · intro j
      ugrow [(m.skew j).val, r.mixed _ (sky_ne j), m.size, price.info]
  unfold boxJet
  apply sumCost; intro i; apply sumCost; intro j
  change P z i j * d2 i j Y z ≲[W.sub] _
  by_cases ej : j = 1
  · subst j
    refine via ?_ (aux i)
    filter_upwards [m.symm] with _ e; rw [e.apply 1 i]
  by_cases ei : i = 1
  · subst i
    exact via (filter_all _ => congrArg (P z 1 j * ·) (pd_comm ¡cu 1 j)) (aux j)
  ugrow [m.val i j, r.h2 i j ei ej, price.info, m.pitch_ok i, m.pitch_ok j, m.size]

omit cu

/-- Error on replacing the Hamilton derivative by a longitudinal derivative. -/
lemma skew_cost :
    (∑ i, P z 1 i * pd i Y z) - P z 1 0 * pd 0 Y z ≲[W.sub] M*ρ*W.a^2*s^2 := by
  have aux (j) : P z 1 (sky j) * pd (sky j) Y z ≲[W.sub] M*ρ*W.a^2*s^2 := by
    ugrow [(m.skew j).val, r.d _ (sky_ne j), price.info]
  simp only [Fin.sum_univ_four, add_assoc, add_sub_cancel_left]
  exact Budget.Bound.add (by ugrow [m.cone, r.ph, price.info])
    (Budget.Bound.add (aux 0) (aux 1))

end Rate

/-- Covector pairing. -/
def pairG (g : M4) (v w : X) := v ⬝ᵥ (g *ᵥ w)

lemma pairG_chart {a : X → X} {u : X → ℝ} {x z : X}
    (ha : ContDiffAt ℝ 2 a z) (hu : ContDiffAt ℝ 2 u x) (ex : a z = x)
    (g : M4) (r : ℝ) (i) :
    r * pairG g (grad (fun y => a y i) z) (grad (u ∘ a) z) =
      ∑ j, carry r g (jacmat a z) i j * pd j u x := by
  have e (j) : pd j (fun y => a y i) z = pd j a z i :=
    pd_apply (ha.differentiableAt (by decide)) i
  simp only [pairG, dotProduct, Matrix.mulVec, grad, pd_chart ha hu ex, e, carry_entry,
    Finset.mul_sum, Finset.sum_mul, smul_eq_mul]
  symm; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

structure Delivered (W : Scale) (s L ρ : Hy ℝ) (x : Hy X) (g : Hy M4)
    (w : Hy (X → ℝ)) (M : Hy ℝ) : Prop where
  val : w x ≲[W.sub] M * L * s^8
  d : ‖grad w x‖ ≲[W.sub] M*(L+ρ) / ρ
  rough : ‖hess w x‖ ≲[W.sub] M*(L+ρ)*(W.K*ρ) / ρ^2
  wave : boxJet g (hess w x) ≲[W.sub] M*(L+ρ) / ρ^2

namespace Patch

variable (p : Patch W s ρ P z g x go back)
  (price : ProfileBudget W s L)
  (cu : Ev (ContDiffAt ℝ 2 Y z))
  (r : Rate W s L Y z M)

include p price cu r

lemma deliver : Delivered W s L ρ x g (Y ∘ back) M := by
  have d (k) := r.one price p.toSymbol k
  constructor
  · apply via (filter_all _ => congrArg Y ¡p.rev)
    ugrow [r.val]
  · apply piNorm; intro i
    unfold grad
    apply viaNorm (filter_all _ => pd_chart ¡p.cd' ¡cu ¡p.rev i)
    apply sumNorm; intro k
    vgrow [p.back1 i k, d k, p.pitch_ok k]
  · apply piNorm; intro i; apply piNorm; intro j
    apply viaNorm (filter_all _ => hess_chart ¡p.cd' ¡cu ¡p.rev i j)
    apply addNorm
    · apply sumNorm; intro k; apply sumNorm; intro l
      change ‖_ • d2 k l Y z‖ ≲[W.sub] _
      vgrow [p.back1 i k, p.back1 j l, r.weighted price p.toSymbol cu k l]
    · apply sumNorm; intro k
      vgrow [p.back2 i j k, d k, p.size, price.info]
  · have q := (p.wave_iff (M := M*(L+ρ)) cu (fun i => by ugrow [d i])).mpr
      (by ugrow [r.wave price p.toSymbol cu])
    ugrow [q,p.size]

lemma transport {φ : Hy (X → ℝ)} (e : Ev (φ =ᶠ[𝓝 x] fun y => back y 1)) :
    ρ^2 * pairG g (grad φ x) (grad (Y ∘ back) x) - P z 1 0 * pd 0 Y z
      ≲[W.sub] M * ρ * W.a^2 * s^2 := by
  refine via ?_ (r.skew_cost price p.toSymbol)
  filter_upwards [p.cd',cu,p.rev,e,p.carry_eq] with n b c a t h
  rw [show grad φ x = grad (fun y => back y 1) x from funext fun _ => t.pd_eq,
    pairG_chart b c a, h]

end Patch

/-! ### Determinants for certifying ellipticity -/

lemma det_bound {b : Budget} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Hy (Matrix ι ι ℝ)} {u : Hy (ι → ℝ)}
    (h : ∀ i j, A i j ≲[b] u j) :
    A.det ≲[b] ∏ j, u j := by
  simp only [Matrix.det_apply']
  apply sumCost; intro σ
  have c (t : Finset ι) : (∏ j ∈ t, A (σ j) j) ≲[b] ∏ j ∈ t, u j := by
    induction t using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; ugrow []
    | insert _ _ hi ih =>
      simp only [Finset.prod_insert hi]; exact (h ..).mul ih
  ugrow [c Finset.univ]

lemma det_both {b : Budget}
    (p : Ev (0 < ρ))
    (rev : Ev (back x = z)) (germ : Ev (∀ᶠ y in 𝓝 x, go (back y) = y))
    (cd : Ev (ContDiffAt ℝ 2 go z)) (cd' : Ev (ContDiffAt ℝ 2 back x))
    (d : ∀ i, ‖pd i go z‖ ≲[b] ρ / pitch i ρ)
    (d' : ∀ i k, pd i back x k ≲[b] pitch k ρ / ρ) :
    ((jacmat go z).det ≐[b] ρ^3) ∧ ((jacmat back x).det ≐[b] (ρ^3)⁻¹) := by
  have e : Ev ((jacmat go z).det * (jacmat back x).det = 1) := by
    filter_upwards [rev,germ,cd,cd'] with _ e h s t
    have k : (go ∘ back) =ᶠ[𝓝 x] id := h
    have a := congrArg Jet1.jac (j1_comp (show DifferentiableAt ℝ go (back x) from
      e.symm ▸ s.differentiableAt (by decide)) (t.differentiableAt (by decide)))
    rw [Jet1.jac_comp, e] at a
    have c : j1 (go ∘ back) x = Jet1.ident x := by
      rw [Jet1.ident_eq]
      exact Prod.ext k.eq_of_nhds (funext fun _ => k.pd_eq)
    rw [c, Jet1.jac_ident, Jet1.jac_j1, Jet1.jac_j1] at a
    rw [← Matrix.det_mul, ← a, Matrix.det_one]
  have a (i j : Fin 4) : jacmat go z i j ≲[b] ρ / pitch j ρ := by
    change pd j go z i ≲[b] _
    vgrow [d j]
  have c (i j) : (jacmat back x)ᵀ i j ≲[b] pitch j ρ / ρ := d' i j
  have l := det_bound (u := fun j => ρ / pitch j ρ) a
  have r := det_bound (u := fun j => pitch j ρ / ρ) c
  simp only [Fin.prod_univ_four, pitch, ↓reduceIte, show (0:Fin 4) ≠ 1 from by decide,
    show (2:Fin 4) ≠ 1 from by decide, show (3:Fin 4) ≠ 1 from by decide,
    Matrix.det_transpose] at l r
  ugrow [e,p,l,r]

private def errD (p : M4) : ℝ :=
  let a := p 0 0; let b := p 0 2; let c := p 0 3
  let d := p 2 2; let e := p 2 3; let f := p 3 3
  let x := p 1 0; let y := p 1 2; let z := p 1 3
  p 1 1 * (a*(d*f-e*e) + b*(c*e-b*f) + c*(b*e-c*d)) -
    y*(y*(a*f-c*c) + 2*x*(c*e-b*f) + z*(b*c-a*e)) -
    z*(z*(a*d-b*b) + 2*x*(b*e-c*d) + y*(b*c-a*e))

private lemma det_split {p : M4} (h : p.IsSymm) :
    p.det = -(p 1 0 ^ 2 * minor p) + errD p := by
  rw [Matrix.det_succ_row _ 1]
  simp only [errD, minor, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  erw [h.apply 0 1, h.apply 0 2, h.apply 0 3, h.apply 1 2, h.apply 1 3, h.apply 2 3]
  norm_num
  ring!

lemma symbol_of_det (price : Fine W s)
    (size : Ev (0 < ρ) ∧ ρ ≲[W.sub] 1 ∧ W.K⁻¹ ≲[W.sub] ρ)
    (symm : Ev (P z).IsSymm)
    (cost : ∀ i j, SmoothJetAt W.sub (pitch i ρ * pitch j ρ) (fun x => P x i j) z)
    (skew : ∀ j, SmoothJetAt W.sub (ρ * (W.a^2 / s^2)) (fun x => P x 1 (sky j)) z)
    (cone : P z 1 1 ≲[W.sub] ρ * W.a^2 / W.K)
    (neg : Ev ((P z).det < 0)) (det : ρ^2 ≲[W.sub] (P z).det) :
    Symbol W s ρ P z := by
  have cp (i) : pitch i ρ ≲[W.sub] 1 := by
    by_cases e : i = 1 <;> simp only [pitch, e, ↓reduceIte] <;> ugrow [size]
  have c (i j) : P z i j ≲[W.sub] 1 := by ugrow [cp i, cp j, (cost i j).val]
  have x : P z 1 0 ≲[W.sub] ρ :=
    (show P z 1 0 ≲[W.sub] pitch 1 ρ * pitch 0 ρ from by ugrow [(cost 1 0).val]).trans
      (by simp only [pitch_phase]; ugrow [cp 0])
  have y : P z 1 2 ≲[W.sub] ρ * (W.a^2 / s^2) := by
    change P z 1 (sky 0) ≲[W.sub] _
    ugrow [(skew 0).val]
  have t : P z 1 3 ≲[W.sub] ρ * (W.a^2 / s^2) := by
    change P z 1 (sky 1) ≲[W.sub] _
    ugrow [(skew 1).val]
  have mc : minor (P z) ≲[W.sub] 1 := by
    unfold minor; ugrow [c 2 2, c 3 3, c 2 3]
  have e : errD (P z) ≺[W.sub] ρ^2 := by
    dsimp only [errD]
    ugrow [cone,x,y,t,c 0 0,c 0 2,c 0 3,c 2 2,c 2 3,c 3 3,size,price.info]
  have l : Ev (0 < P z 1 0 ^ 2 * minor (P z)) ∧
      ρ^2 ≲[W.sub] P z 1 0 ^ 2 * minor (P z) := by
    ugrow [symm.mono det_split, e, det, neg]
  exact ⟨size, symm, cost, skew, cone,
    by ugrow [l,mc], by ugrow [l], by ugrow [l,x,size]⟩

lemma det_carry {p : Hy M4} {J : Hy M4} {b : Budget}
    (eq : Ev (p = carry (ρ^2) g J))
    (size : Ev (ρ ≠ 0))
    (neg : Ev (g.det < 0)) (lo : 1 ≲[b] g.det)
    (j : (ρ^3)⁻¹ ≲[b] J.det) :
    Ev (p.det < 0) ∧ ρ^2 ≲[b] p.det := by
  have e : Ev (p.det = (ρ^2)^4 * (J.det^2 * g.det)) := by
    filter_upwards [eq] with _ a
    rw [a, carry, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose]
    ring
  ugrow [e,size,neg,lo,j]

end

/-!
# Modulation in the outer region

Pointwise part of PRS III.G.4, composing with the fast wave.
The linearized comparison wave Q is in residual convention (minus
sign). The desired source correction is minus force, so we add force
in the residual. A second operator H measures interaction with the
modulated jet; its collinear cancellation controls this interaction.
These estimates also apply with a cutoff gluing to a plane wave, if the
jets agree on the seam to the matching tolerance.
-/

open WJ Ultra Stab.Laser Stab.Laser.Focus
open _root_.Filter Gauge MeasureTheory
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open scoped Real

variable {I : Type} [Fintype I]

structure Water (W : Scale) (ρ : Hy ℝ) (Q H : Hy (X → LC I ℝ)) (x : Hy X) : Prop where
  size : Ev (0 < ρ) ∧ ρ ≲[W.sub] 1 ∧ W.K⁻¹ ≲[W.sub] ρ
  symm : Ev (Q x).a.IsSymm
  a : ‖(Q x).a‖ ≲[W.sub] 1
  b : ‖(Q x).b‖ ≲[W.sub] 1 / ρ
  val : ‖H x‖ ≲[W.sub] 1 / ρ

/-- Tolerance d for the collinear approximation. -/
def MatchFee (W : Scale) (s L d ρ : Hy ℝ) : Prop :=
  L / (W.K*ρ) ≲[W.sub] d ∧ W.a^2*s^2 ≲[W.sub] d ∧ d ≲[W.sub] W.a^2*s

structure OnCourse (W : Scale) (s d ρ : Hy ℝ) (Q H : Hy (X → LC I ℝ))
    (F : Hy (I → ℝ)) (v : Hy (X → I → ℝ)) (x : Hy X) (M : Hy ℝ) : Prop
    extends Gain W s ρ Q F v x M where
  inter : ‖interaction W ρ H v x‖ ≲[W.sub] M * d

variable {W : Scale} {s L d ρ M : Hy ℝ} {x : Hy X} {Q H : Hy (X → LC I ℝ)}
  {A : Hy (X → (I → ℝ) × (I → ℝ))} {φ w : Hy (X → ℝ)}
  {F : Hy (I → ℝ)} {v : Hy (X → I → ℝ)}

section Comm

def skew (t : LC I ℝ) (u : X) (m : Fin 4 → I → ℝ) : I → ℝ :=
  ∑ i, ∑ j, t.a i j • u j • m i

def low (t : LC I ℝ) (k : Jet2 ℝ) (c : I → ℝ) : I → ℝ :=
  boxJet t.a k.2 • c + ∑ i, t.b i *ᵥ (k.1.2 i • c)

lemma res_comm {t : LC I ℝ} (hs : t.a.IsSymm) (k : Jet2 ℝ) (l : Jet1 (I → ℝ)) :
    t.resid (jcomm k l) = -(low t k l.1 + (2:ℝ) • skew t k.1.2 l.2) := by
  have e : (∑ i, ∑ j, t.a i j • k.1.2 i • l.2 j) =
      ∑ i, ∑ j, t.a i j • k.1.2 j • l.2 i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs.apply i j]
  simp only [LC.resid, jcomm, LC.lower, low, boxJet, skew, Matrix.mulVec_zero, add_zero,
    smul_add, Finset.sum_add_distrib, e, two_smul, smul_eq_mul, Finset.sum_smul, mul_smul]
  abel

lemma skew_shift (t : LC I ℝ) (u ξ : X) (m : Fin 4 → I → ℝ) (c : I → ℝ) (r : ℝ) :
    skew t u (m + r • modGrad ξ c) = skew t u m + (r * pairG t.a ξ u) • c := by
  simp only [skew, Pi.add_apply, Pi.smul_apply, modGrad, smul_add, Finset.sum_add_distrib,
    pairG, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_smul, smul_smul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (· • c) (by ring)

lemma entry {b : Budget} {E J : Type*} [Fintype J] [SeminormedAddCommGroup E]
    {r : Hy ℝ} {m : Hy (J → E)} (h : ‖m‖ ≲[b] r) (j : J) : ‖m j‖ ≲[b] r := by
  have e : Ev (‖m j‖ ≤ ‖m‖) := .of_forall (norm_le_pi_norm _ _)
  ugrow [e,h]

lemma skew_cost (h : Water W ρ Q H x) {u : Hy X} {m : Hy (Fin 4 → I → ℝ)} {B C : Hy ℝ}
    (p : ‖u‖ ≲[W.sub] B) (q : ‖m‖ ≲[W.sub] C) :
    ‖skew (Q x) u m‖ ≲[W.sub] B*C := by
  unfold skew
  apply sumNorm (I := Fin 4); intro i; apply sumNorm (I := Fin 4); intro j
  vgrow [entry (entry h.a i) j,p,q]

lemma low_cost (h : Water W ρ Q H x) {k : Hy (Jet2 ℝ)} {c : Hy (I → ℝ)} {B C : Hy ℝ}
    (g : ‖k.1.2‖ ≲[W.sub] B / ρ)
    (p : boxJet (Q x).a k.2 ≲[W.sub] B / ρ^2)
    (q : ‖c‖ ≲[W.sub] C) :
    ‖low (Q x) k c‖ ≲[W.sub] (B / ρ^2) * C := by
  unfold low
  refine addNorm (by vgrow [p,q]) (sumNorm (I := Fin 4) fun i => ?_)
  fvgrow [entry g i, entry h.b i,q]

lemma pairNorm {b : Budget} {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {r : Hy ℝ} {m : Hy E} {n : Hy G} (h : ‖m‖ ≲[b] r) (k : ‖n‖ ≲[b] r) :
    ‖(m,n)‖ ≲[b] r := by vgrow [h,k]

section

variable {b : Budget} {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
  {x y : Hy E} {z : Hy (E × G)} {A c r : Hy ℝ}

lemma approxNorm (y : Hy E) (h : ‖x-y‖ ≲[b] A) (k : ‖y‖ ≲[b] A) : ‖x‖ ≲[b] A := by
  vgrow! [h,k]

lemma fstNorm (h : ‖z‖ ≲[b] A) : ‖z.1‖ ≲[b] A := by vgrow [h]
lemma sndNorm (h : ‖z‖ ≲[b] A) : ‖z.2‖ ≲[b] A := by vgrow [h]

lemma smulNorm [NormedSpace ℝ E] (h : r * ‖x‖ ≲[b] A) : ‖r • x‖ ≲[b] A := by vgrow [h]

lemma of_smulNorm [NormedSpace ℝ E] (h : ‖r • x‖ ≲[b] A) : r * ‖x‖ ≲[b] A := by vgrow [h]

/-! Scalar-weighted vector estimates. -/

lemma viaW (e : Ev (x = y)) (h : c * ‖y‖ ≲[b] A) : c * ‖x‖ ≲[b] A := by vgrow [e,h]

lemma smulW [NormedSpace ℝ E] (h : c * r * ‖x‖ ≲[b] A) :
    c * ‖r • x‖ ≲[b] A := by vgrow [h]

lemma addW (h : c * ‖x‖ ≲[b] A) (k : c * ‖y‖ ≲[b] A) :
    c * ‖x+y‖ ≲[b] A := by vgrow [h,k]

lemma subW (h : c * ‖x‖ ≲[b] A) (k : c * ‖y‖ ≲[b] A) :
    c * ‖x-y‖ ≲[b] A := by vgrow [h,k]

lemma negW (h : c * ‖x‖ ≲[b] A) : c * ‖-x‖ ≲[b] A := by vgrow [h]

variable [NormedSpace ℝ E] [NormedSpace ℝ G]

lemma clmW {f : Hy (E →L[ℝ] G)}
    (h : c * ‖f‖ * ‖x‖ ≲[b] A) : c * ‖f x‖ ≲[b] A := by vgrow [h]

lemma bilW {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] (f : E →L[ℝ] G →L[ℝ] D)
    {t : Hy G} (h : c * ‖x‖ * ‖t‖ ≲[b] A) :
    c * ‖f x t‖ ≲[b] A := by vgrow [h]

lemma residW {f : Hy (LC I ℝ)} {t : Hy (Jet2 (I → ℝ))}
    (h : c * ‖f‖ * ‖t‖ ≲[b] A) :
    c * ‖f.resid t‖ ≲[b] A := by
  simp only [FCalc.r_res]
  exact bilW (x := f) (t := t) (FCalc.resid (i := I)) h

end

lemma comm_cost {k : Hy (Jet2 ℝ)} {l : Hy (Jet1 (I → ℝ))} {B C : Hy ℝ}
    (g : ‖k.1.2‖ ≲[W.sub] B) (h : ‖k.2‖ ≲[W.sub] B * W.K)
    (m : ‖l.1‖ ≲[W.sub] C) (n : ‖l.2‖ ≲[W.sub] C * W.K) :
    ‖scaleJ W.K⁻¹ (jcomm k l)‖ ≲[W.sub] B * C / W.K := by
  dsimp only [scaleJ,jcomm]
  apply pairNorm
  · refine pairNorm (by vgrow []) (piNorm fun i => ?_)
    simp only [Pi.smul_apply]
    apply smulNorm; apply smulW
    ugrow [entry g i,m]
  · refine piNorm fun i => piNorm fun j => ?_
    simp only [Pi.smul_apply]
    refine smulNorm (addW (addW (smulW ?_) (smulW ?_)) (smulW ?_))
    · ugrow [entry (entry h i) j,m]
    · ugrow [entry g j,entry n i]
    · ugrow [entry g i,entry n j]

lemma unscale {k : Hy (Jet2 (I → ℝ))} {C : Hy ℝ}
    (g : ‖scaleJ W.K⁻¹ k‖ ≲[W.sub] C) :
    ‖k.1.1‖ ≲[W.sub] C ∧ ‖k.1.2‖ ≲[W.sub] C * W.K := by
  unfold scaleJ at g; vgrow [g,W.K_pos]

end Comm

/-! ### Outer field -/

/-- The outer solution is a slow modulation of the beat.
`force` is the cost allowed for error in the transport equation. -/
structure Outer (W : Scale) (s L d ρ : Hy ℝ) (Q H : Hy (X → LC I ℝ)) (φ : Hy (X → ℝ))
    (A : Hy (X → (I → ℝ) × (I → ℝ))) (w : Hy (X → ℝ))
    (F : Hy (I → ℝ)) (v : Hy (X → I → ℝ)) (x : Hy X) (M : Hy ℝ) : Prop where
  price : ProfileBudget W s L
  fee : MatchFee W s L d ρ
  boat : Boat W ρ Q H φ A x
  wind : Wind W ρ φ A x
  water : Water W ρ Q H x
  cd : Ev (ContDiffAt ℝ 2 w x)
  rate : Delivered W s L ρ x (Q x).a w M
  eq : Ev (v =ᶠ[𝓝 x] W.a • (w • beat W φ A))
  force : ‖F + (2*W.a*W.K*pairG (Q x).a (grad φ x) (grad w x)) • pulse W φ A x‖
          ≲[W.sub] M * s / (W.a * ρ^2)

lemma MatchFee.info (h : MatchFee W s L d ρ) :
    L / (W.K*ρ) ≲[W.sub] d ∧ W.a^2*s^2 ≲[W.sub] d ∧ d ≲[W.sub] W.a^2*s := h

namespace Outer

variable (h : Outer W s L d ρ Q H φ A w F v x M)
include h

lemma size : ‖(j1 (beat W φ A) x).1‖ ≲[W.sub] 1/ρ ∧
    ‖(j1 (beat W φ A) x).2‖ ≲[W.sub] 1/ρ * W.K :=
  unscale (k := j2 (beat W φ A) x)
    (approxNorm _ (by ugrow [h.wind.slow,h.water.size]) h.wind.val)

lemma approx : ‖wavJet W ρ v x - ρ • w x • icon W φ A x‖ ≲[W.sub] M*d := by
  have e : Ev (wavJet W ρ v x - ρ • w x • icon W φ A x =
      ρ • scaleJ W.K⁻¹ (jcomm (j2 w x) (j1 (beat W φ A) x)) +
      ρ • w x • (scaleJ W.K⁻¹ (j2 (beat W φ A) x) - icon W φ A x)) := by
    filter_upwards [h.cd,h.wind.cd,h.eq,W.a_pos] with _ cw ca g p
    rw [wavJet, j2_congr g, j2_const_smul, j2_smul cw ca, scaleJ_smul, smul_smul,
      div_mul_cancel₀ _ p.ne', scaleJ_add, scaleJ_smul, smul_add, smul_sub, smul_sub, add_sub_assoc]
  refine viaNorm e (addNorm ?_ ?_)
  · have m := comm_cost (k := j2 w x) h.rate.d (by
      change ‖hess w x‖ ≲[W.sub] _
      ugrow [h.rate.rough]) h.size.1 h.size.2
    apply smulNorm; ugrow [m,h.fee.info,h.water.size,h.price.info]
  · apply smulNorm; apply smulW
    ugrow [h.wind.slow,h.rate.val,h.fee.info,h.price.info]

lemma jet : ‖wavJet W ρ v x‖ ≲[W.sub] M*s := by
  refine approxNorm (ρ • w x • icon W φ A x) ?_ (smulNorm (smulW ?_))
  · ugrow [h.approx,h.fee.info,h.price.info]
  · ugrow [h.rate.val,h.wind.val,h.price.info]

lemma inter : ‖interaction W ρ H v x‖ ≲[W.sub] M*d := by
  have e : Ev (interaction W ρ H v x =
      ρ • ((H x).resid (wavJet W ρ v x - ρ • w x • icon W φ A x) +
           ρ • w x • (H x).resid (icon W φ A x))) := by
    exact .of_forall (by intro; simp [interaction,FCalc.r_res])
  refine viaNorm e (smulNorm (addW (residW ?_) (smulW (smulW ?_))))
  · ugrow [h.approx,h.water.val]
  · ugrow [h.boat.collinear,h.rate.val,h.fee.info,h.price.info]

lemma slower : ‖grad (beat W φ A) x + W.K • modGrad (grad φ x) (pulse W φ A x)‖
    ≲[W.sub] 1 / ρ^2 := by
  have e : Ev (grad (beat W φ A) x + W.K • modGrad (grad φ x) (pulse W φ A x) =
      W.K • (scaleJ W.K⁻¹ (j2 (beat W φ A) x) - icon W φ A x).1.2) := by
    filter_upwards [W.K_pos] with _ p
    rw [Prod.fst_sub,Prod.snd_sub,smul_sub]
    dsimp only [scaleJ,j2,j1,pulse,icon,carrier]
    rw [smul_inv_smul₀ p.ne', wavelet_pow_shift]
    ext
    simp [modGrad]
  refine viaNorm e (smulNorm ?_)
  ugrow [sndNorm (fstNorm h.wind.slow)]

lemma wave : ρ^2 * ‖wc Q v x + F‖ ≲[W.sub] M * s / W.a := by
  have e : Ev (wc Q v x + F =
      (F + (2*W.a*W.K*pairG (Q x).a (grad φ x) (grad w x)) • pulse W φ A x) +
      W.a • w x • wc Q (beat W φ A) x -
      W.a • (low (Q x) (j2 w x) (j1 (beat W φ A) x).1 +
      (2:ℝ) • skew (Q x) (grad w x)
        (grad (beat W φ A) x + W.K • modGrad (grad φ x) (pulse W φ A x)))) := by
    filter_upwards [h.eq,h.cd,h.wind.cd,h.water.symm] with _ g cw ca cs
    rw [wc_congr rfl g,wc_const_smul,wc_smul Q cw ca,res_comm cs, skew_shift]
    dsimp only [j2,j1]
    module
  have k := low_cost h.water (k := j2 w x) h.rate.d h.rate.wave h.size.1
  refine viaW e (subW (addW ?_ (smulW (smulW ?_))) (smulW (addW ?_ (smulW ?_))))
  · ugrow [h.force]
  · ugrow [h.rate.val,h.boat.wave,h.price.info,h.fee.info]
  · ugrow [k,h.price.info,h.fee.info,h.water.size]
  · ugrow [skew_cost h.water h.rate.d h.slower,h.price.info,h.fee.info,h.water.size]

lemma onCourse : OnCourse W s d ρ Q H F v x M := ⟨⟨h.wave,h.jet⟩,h.inter⟩

end Outer

/-! ### Homogeneity -/

variable {r N : Hy ℝ}

lemma interaction_flat [UIdx] (ρ : ℝ) (H : X → LC I ℝ) (v : X → I → ℝ) (x : X) :
    interaction W ρ H v x = (ρ * (ρ / W.a)) • (H x).resid (scaleJ W.K⁻¹ (j2 v x)) := by
  rw [interaction,wavJet,LC.resid_smul,smul_smul]

lemma Gain.reset (h : Gain W s ρ Q F v x M) (e : r ≲[W.sub] ρ) (g : M ≲[W.sub] N) :
    Gain W s r Q F v x N := by
  have j := h.jet
  refine ⟨by ugrow [e,g,h.wave], ?_⟩
  unfold wavJet at j ⊢
  apply smulNorm; ugrow [e,g,of_smulNorm j]

lemma OnCourse.reset (h : OnCourse W s d ρ Q H F v x M) (e : r ≲[W.sub] ρ) (g : M ≲[W.sub] N) :
    OnCourse W s d r Q H F v x N := by
  have j := h.inter
  refine ⟨h.toGain.reset e g,?_⟩
  simp only [interaction_flat] at j ⊢
  apply smulNorm; ugrow [e,g,of_smulNorm j]

lemma Boat.reset (h : Boat W ρ Q H φ A x) (e : r ≐[W.sub] ρ) (p : Ev (0 < r)) :
    Boat W r Q H φ A x :=
  ⟨by ugrow [e,p,h.wave,W.K_pos], by ugrow [e,p,h.collinear,W.K_pos]⟩

lemma Wind.reset (h : Wind W ρ φ A x) (e : r ≐[W.sub] ρ) :
    Wind W r φ A x :=
  ⟨h.cd, by ugrow [e,h.val], by ugrow [e,h.pulse], by ugrow [e,h.slow]⟩

lemma Water.reset (h : Water W ρ Q H x) (e : r ≐[W.sub] ρ) (p : Ev (0 < r)) :
    Water W r Q H x :=
  ⟨by ugrow [h.size,e,p], h.symm, h.a, by ugrow [e,h.b], by ugrow [e,h.val]⟩

/-! ### Locality -/

variable {u : Hy (X → I → ℝ)} {G : Hy (I → ℝ)}

lemma Gain.congr (h : Gain W s ρ Q F v x M) (e : Ev (u =ᶠ[𝓝 x] v)) (f : Ev (G = F)) :
    Gain W s ρ Q G u x M := by
  refine ⟨via ?_ h.wave, viaNorm ?_ h.jet⟩
  · filter_upwards [e,f] with _ a b; rw [wc_congr rfl a,b]
  · filter_upwards [e] with _ a; rw [wavJet,wavJet,j2_congr a]

lemma OnCourse.congr (h : OnCourse W s d ρ Q H F v x M) (e : Ev (u =ᶠ[𝓝 x] v)) (f : Ev (G = F)) :
    OnCourse W s d ρ Q H G u x M := by
  refine ⟨h.toGain.congr e f, viaNorm ?_ h.inter⟩
  filter_upwards [e] with _ a; rw [interaction_flat,interaction_flat,j2_congr a]

lemma OnCourse.zero (e : Ev (v =ᶠ[𝓝 x] 0)) (f : Ev (F = 0)) :
    OnCourse W s d ρ Q H F v x M := by
  refine OnCourse.congr ?_ e f
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp only [wc_zero,add_zero,norm_zero]; ugrow []
  · simp only [wavJet,j2_zero,scaleJ_zero,smul_zero,norm_zero]; ugrow []
  · simp only [interaction,wavJet,j2_zero,scaleJ_zero,smul_zero,FCalc.r_res,map_zero,norm_zero]
    ugrow []

section
variable [UIdx] {ρ : ℝ} {x : X} {v u : X → I → ℝ} (H : X → LC I ℝ)
  (c : ContDiffAt ℝ 2 v x) (g : ContDiffAt ℝ 2 u x)
include c g

lemma wavJet_add : wavJet W ρ (v+u) x = wavJet W ρ v x + wavJet W ρ u x := by
  rw [wavJet,wavJet,wavJet,j2_add c g,scaleJ_add,smul_add]

lemma wavJet_sub : wavJet W ρ (v-u) x = wavJet W ρ v x - wavJet W ρ u x := by
  rw [wavJet,wavJet,wavJet,j2_sub c g,scaleJ_sub,smul_sub]

lemma interaction_add :
    interaction W ρ H (v+u) x = interaction W ρ H v x + interaction W ρ H u x := by
  rw [interaction,interaction,interaction,wavJet_add c g,LC.resid_add,smul_add]

end

lemma Gain.add (h : Gain W s ρ Q F v x M) (k : Gain W s ρ Q G u x M)
    (c : Ev (ContDiffAt ℝ 2 v x)) (g : Ev (ContDiffAt ℝ 2 u x)) :
    Gain W s ρ Q (F+G) (v+u) x M := by
  have e : Ev (wc Q (v+u) x + (F+G) = wc Q v x + F + (wc Q u x + G)) :=
    filter_all _ => by rw [wc_add Q ¡c ¡g]; abel
  exact ⟨viaW e (addW h.wave k.wave),
    viaNorm (filter_all _ => wavJet_add ¡c ¡g) (addNorm h.jet k.jet)⟩

lemma OnCourse.add (h : OnCourse W s d ρ Q H F v x M) (k : OnCourse W s d ρ Q H G u x M)
    (c : Ev (ContDiffAt ℝ 2 v x)) (g : Ev (ContDiffAt ℝ 2 u x)) :
    OnCourse W s d ρ Q H (F+G) (v+u) x M :=
  ⟨h.toGain.add k.toGain c g,
    viaNorm (filter_all _ => interaction_add _ ¡c ¡g) (addNorm h.inter k.inter)⟩

/-! ### Seam between inner and outer solutions

The solution is glued by $v + c(u-v)$; on the seam we have matching
of jets in the sense $\|wavJet(u-v)\| ≲ Md$. This tolerates derivatives
of the cutoff $c$ at the radius scale.
-/

structure Latch (W : Scale) (ρ : Hy ℝ) (c : Hy (X → ℝ)) (x : Hy X) : Prop where
  cd : Ev (ContDiffAt ℝ 2 c x)
  val : c x ≲[W.sub] 1
  grad : ‖grad c x‖ ≲[W.sub] 1/ρ
  hess : ‖hess c x‖ ≲[W.sub] 1/ρ^2

variable {c : Hy (X → ℝ)}

private lemma splice_aux (h : Water W ρ Q H x)
    (p : Fine W s) (fee : d ≲[W.sub] W.a^2*s)
    (l : Latch W ρ c x)
    (g : Ev (ContDiffAt ℝ 2 u x))
    (w : ρ^2 * ‖wc Q u x‖ ≲[W.sub] M*s/W.a)
    (e : ‖wavJet W ρ u x‖ ≲[W.sub] M*d) :
    OnCourse W s d ρ Q H 0 (c • u) x M := by
  have a : ‖scaleJ W.K⁻¹ (j2 u x)‖ ≲[W.sub] M*d*W.a/ρ := by
    unfold wavJet at e; ugrow [of_smulNorm e,h.size,W.a_pos]
  have a' : ‖(j1 u x).1‖ ≲[W.sub] M*d*W.a/ρ ∧
      ‖(j1 u x).2‖ ≲[W.sub] M*d*W.a/ρ*W.K := unscale (k := j2 u x) a
  have k := comm_cost (k := j2 c x) l.grad
    (by change ‖hess c x‖ ≲[W.sub] _; ugrow [l.hess,h.size,W.K_pos]) a'.1 a'.2
  have j : ‖wavJet W ρ (c • u) x‖ ≲[W.sub] M*d := by
    unfold wavJet
    have eq : Ev (scaleJ W.K⁻¹ (j2 (c • u) x) =
        scaleJ W.K⁻¹ (jcomm (j2 c x) (j1 u x)) + c x • scaleJ W.K⁻¹ (j2 u x)) :=
      filter_all _ => by rw [j2_smul ¡l.cd ¡g,scaleJ_add,scaleJ_smul]
    refine smulNorm (viaW eq (addW ?_ (smulW ?_)))
    · ugrow [k,h.size,W.K_pos]
    · ugrow [a,l.val]
  refine ⟨⟨?_, by ugrow [j,fee,p.info]⟩, smulNorm (residW (by ugrow [j,h.val]))⟩
  have b := low_cost h (k := j2 c x) l.grad
    (by change boxJet _ (hess c x) ≲[W.sub] _; fvgrow [l.hess,h.a]) a'.1
  have eq : Ev (wc Q (c • u) x + 0 =
      -(low (Q x) (j2 c x) (j1 u x).1 + (2:ℝ) • skew (Q x) (grad c x) (j1 u x).2)
      + c x • wc Q u x) :=
    filter_all _ => by rw [add_zero,wc_smul Q ¡l.cd ¡g,res_comm ¡h.symm]; rfl
  refine viaW eq (addW (negW (addW ?_ (smulW ?_))) (smulW ?_))
  · ugrow [b,fee,h.size,p.info]
  · ugrow [skew_cost h l.grad a'.2,fee,h.size,p.info]
  · ugrow [w,l.val]

lemma OnCourse.splice (k : OnCourse W s d ρ Q H F v x M)
    (i : Gain W s ρ Q F u x M)
    (h : Water W ρ Q H x) (p : Fine W s) (fee : d ≲[W.sub] W.a^2*s)
    (l : Latch W ρ c x)
    (g : Ev (ContDiffAt ℝ 2 v x)) (a : Ev (ContDiffAt ℝ 2 u x))
    (e : ‖wavJet W ρ u x - wavJet W ρ v x‖ ≲[W.sub] M*d) :
    OnCourse W s d ρ Q H F (v + c • (u-v)) x M := by
  have cu : Ev (ContDiffAt ℝ 2 (u-v) x) := filter_all _ => (¡a).sub ¡g
  have cm : Ev (ContDiffAt ℝ 2 (c • (u-v)) x) :=
    filter_all _ => (¡l.cd).smul ¡cu
  have b : ρ^2 * ‖wc Q (u-v) x‖ ≲[W.sub] M*s/W.a := by
    have eq : Ev (wc Q (u-v) x = wc Q u x + F - (wc Q v x + F)) :=
      filter_all _ => by rw [wc_sub Q ¡a ¡g]; abel
    exact viaW eq (subW i.wave k.wave)
  simpa only [add_zero] using k.add (splice_aux h p fee l cu b
    (viaNorm (filter_all _ => wavJet_sub ¡a ¡g) e)) g cm

/-! ### With ray coordinates -/

lemma Patch.outer {P : Hy (X → Mat 4 4)} {z : Hy X} {go back : Hy (X → X)}
    {Y : Hy (X → ℝ)}
    (p : Patch W s ρ P z (Q x).a x go back)
    (price : ProfileBudget W s L)
    (fee : MatchFee W s L d ρ)
    (boat : Boat W ρ Q H φ A x)
    (wind : Wind W ρ φ A x)
    (water : Water W ρ Q H x)
    (cd : Ev (ContDiffAt ℝ 2 Y z))
    (y : Rate W s L Y z M)
    (e : Ev (v =ᶠ[𝓝 x] W.a • ((Y ∘ back) • beat W φ A)))
    (ph : Ev (φ =ᶠ[𝓝 x] fun y => back y 1))
    (f : Ev (ρ^2 • F =
      -(2*W.a*W.K*(P z 1 0 * pd 0 Y z)) • pulse W φ A x)) :
    Outer W s L d ρ Q H φ A (Y ∘ back) F v x M := by
  have c : Ev (ContDiffAt ℝ 2 (Y ∘ back) x) :=
    filter_all _ => (show ContDiffAt ℝ 2 Y (back x) from by rw [¡p.rev]; exact ¡cd).comp x ¡p.cd'
  refine ⟨price,fee,boat,wind,water,c,p.deliver price cd y,e,?_⟩
  have g : Ev (ρ^2 • (F + (2*W.a*W.K*pairG (Q x).a (grad φ x) (grad (Y ∘ back) x)) •
      pulse W φ A x) =
      (2*W.a*W.K*(ρ^2 * pairG (Q x).a (grad φ x) (grad (Y ∘ back) x) -
        P z 1 0 * pd 0 Y z)) • pulse W φ A x) :=
    filter_all _ => by rw [smul_add,¡f,smul_smul,← add_smul]; congr 1; ring
  vgrow [g,p.transport price cd y ph, wind.pulse,p.size,price.info]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel
