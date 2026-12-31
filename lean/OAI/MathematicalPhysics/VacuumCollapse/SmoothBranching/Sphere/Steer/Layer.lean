module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.SteerLayer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Steering: rank via horizon moments (Ab)

Here we isolate a linear mechanism. Framewise estimates are fine since
we are in a finite angular band. The key is triangularity by size:

* scalar impulse in the xx and xs stresses contributes to the slope
  reading at size at least t^40;
* vector impulse in xA contributes to the drift at size at least t^50;
* scalar impulse contributes to the value at size at least t^60.

The shapes of all three contributions track those of the prescribed
targets. We use moments adapted to the leading radial system (i.e.,
combinations in which the intermediate trace response cancels),
so sign estimates are needed on the direct stress profile only.
Noise in a larger component need not be negligible on the scale of a
smaller one: we subtract the whole of the former after proving rank
for it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Layer

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix FilterAll RealArith Ultra.Grow

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## A comparison integral

The profiles in the assumptions needn't have regularity in the distance variable.
This minor nuisance can be avoided by using an upper integral of sorts: for bounded
`q` on `[0,l]` take
  `m = inf (f(l)-f(0))/A`
over majorants (`A > 0` and `f' ≥ A q`). Then for arbitrary `A`, `f' ≥ A q` implies
`f(l)-f(0) ≥ A m`, by comparing with all the majorants. In particular, if `f'` is
uniformly close to `A q`, then `f(l)-f(0)` is correspondingly close to `A m`. This
gives our single scalar moment, common to all amplitudes, along with the elementary
positive lower bound we need.
-/

section

variable {a b c d l e : ℝ}

lemma secant {f : ℝ → ℝ} {p : ℝ → ℝ → Prop} (h : a ≤ b)
    (hf : ∀ x ∈ Icc a b, ∃ v, HasDerivAt f v x ∧ p x v) :
    ∃ x ∈ Icc a b, ∃ v, p x v ∧ f b - f a = v * (b - a) := by
  rcases h.eq_or_lt with rfl | h
  · obtain ⟨v, -, hv⟩ := hf a (left_mem_Icc.mpr le_rfl)
    exact ⟨a, left_mem_Icc.mpr le_rfl, v, hv, by simp⟩
  obtain ⟨x, hx, eq⟩ := exists_deriv_eq_slope f h
    (fun x hx => (hf x hx).choose_spec.1.continuousAt.continuousWithinAt)
    (fun x hx => (hf x (Ioo_subset_Icc_self hx)).choose_spec.1.differentiableAt
      |>.differentiableWithinAt)
  obtain ⟨v, hd, hv⟩ := hf x (Ioo_subset_Icc_self hx)
  rw [hd.deriv] at eq
  exact ⟨x, Ioo_subset_Icc_self hx, v, hv, ((eq_div_iff (sub_pos.mpr h).ne').mp eq).symm⟩

def Above (q : ℝ → ℝ) (l A : ℝ) (f : ℝ → ℝ) :=
  ∀ x ∈ Icc 0 l, ∃ v, HasDerivAt f v x ∧ A * q x ≤ v

/-- Comparison with primitive majorants; no measurability required. -/
def Compares (q : ℝ → ℝ) (l m : ℝ) :=
  ∀ ⦃f A⦄, Above q l A f → A*m ≤ f l - f 0

variable {q : ℝ → ℝ}

lemma compare_int (hq : ∀ x ∈ Icc 0 l, q x ∈ Icc 0 c)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ l) (hd : ∀ x ∈ Icc a b, d ≤ q x) :
    ∃ m ∈ Icc (d*(b-a)) (c*l), Compares q l m := by
  have hl := ha.trans (hab.trans hb)
  let S := {r | ∃ A > 0, ∃ f, Above q l A f ∧ r = (f l - f 0)/A}
  have top : c*l ∈ S := by
    refine ⟨1, zero_lt_one, fun x => c*x, fun x hx => ⟨_, (hasDerivAt_id' x).const_mul c, ?_⟩,
      by simp⟩
    simpa using (hq x hx).2
  have lower : d*(b-a) ∈ lowerBounds S := by
    rintro _ ⟨A, hA, f, hf, rfl⟩
    have mono {x y} (hx : 0 ≤ x) (hy : y ≤ l) (h : x ≤ y) : f x ≤ f y := by
      obtain ⟨z, hz, v, hv, eq⟩ := secant h (fun z hz => hf z (Icc_subset_Icc hx hy hz))
      have nn := (mul_nonneg hA.le (hq z (Icc_subset_Icc hx hy hz)).1).trans hv
      exact sub_nonneg.mp (eq.symm ▸ mul_nonneg nn (sub_nonneg.mpr h))
    obtain ⟨z, hz, v, hv, eq⟩ := secant hab (fun z hz => hf z (Icc_subset_Icc ha hb hz))
    apply (le_div_iff₀ hA).mpr
    have hv' := (mul_le_mul_of_nonneg_left (hd z hz) hA.le).trans hv
    rarith [mul_le_mul_of_nonneg_right hv' (sub_nonneg.mpr hab), eq,
      mono le_rfl (hab.trans hb) ha, mono (ha.trans hab) le_rfl hb]
  refine ⟨sInf S, ⟨le_csInf ⟨_, top⟩ (fun _ hr => lower hr), csInf_le ⟨_, lower⟩ top⟩,
    fun {f A} hf => ?_⟩
  rcases lt_trichotomy 0 A with h | h | h
  · rw [mul_comm]
    exact (le_div_iff₀ h).mp (csInf_le ⟨_, lower⟩ ⟨A, h, f, hf, rfl⟩)
  · obtain ⟨x, _, v, hv, eq⟩ := secant hl hf
    rw [← h, zero_mul] at hv ⊢
    rw [eq, sub_zero]
    exact mul_nonneg hv hl
  rw [mul_comm, ← div_le_iff_of_neg h]
  refine le_csInf ⟨_, top⟩ ?_
  rintro _ ⟨B, hB, g, hg, rfl⟩
  have hn : 0 ≤ B*f l - A*g l - (B*f 0 - A*g 0) := by
    have h' : ∀ x ∈ Icc 0 l, ∃ v, HasDerivAt (fun x => B*f x-A*g x) v x ∧ 0 ≤ v := by
      intro x hx
      obtain ⟨v, hv, hv'⟩ := hf x hx
      obtain ⟨w, hw, hw'⟩ := hg x hx
      refine ⟨_, (hv.const_mul B).sub (hw.const_mul A), ?_⟩
      rarith [mul_le_mul_of_nonneg_left hv' hB.le, mul_le_mul_of_nonpos_left hw' h.le]
    obtain ⟨_, _, v, hv, eq⟩ := secant hl h'
    exact eq.ge.trans' (by simpa using mul_nonneg hv hl)
  rw [le_div_iff₀ hB, div_mul_eq_mul_div, div_le_iff_of_neg h]
  rarith [hn]

lemma Compares.bound {m A r : ℝ} {f : ℝ → ℝ} (h : Compares q l m) (he : |f l| ≤ r)
    (hf : ∀ x ∈ Icc 0 l, ∃ v, HasDerivAt f v x ∧ |v - A*q x| ≤ e) :
    |-(f 0) - A*m| ≤ r + e*l := by
  have ha : Above q l A (fun x => f x + e*x) := by
    intro x hx
    obtain ⟨_, hv, g⟩ := hf x hx
    exact ⟨_, hv.add ((hasDerivAt_id' x).const_mul e), by rarith [(abs_le.mp g).1]⟩
  have hb : Above q l (-A) (fun x => e*x - f x) := by
    intro x hx
    obtain ⟨_, hv, g⟩ := hf x hx
    exact ⟨_, ((hasDerivAt_id' x).const_mul e).sub hv, by rarith [(abs_le.mp g).2]⟩
  exact abs_le.mpr ⟨by rarith [h ha, (abs_le.mp he).2], by rarith [h hb, (abs_le.mp he).1]⟩

lemma bmul (hx : |a| ≤ c) (hy : |b| ≤ d) : |a*b| ≤ c*d :=
  (abs_mul ..).trans_le (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

lemma badd (hx : |a| ≤ c) (hy : |b| ≤ d) : |a+b| ≤ c+d :=
  (abs_add_le ..).trans (add_le_add hx hy)

lemma bsub (hx : |a| ≤ c) (hy : |b| ≤ d) : |a-b| ≤ c+d :=
  badd hx ((abs_neg _).trans_le hy)

lemma b0 (hx : 0 ≤ a) : |a| ≤ a := (abs_of_nonneg hx).le

lemma bicc (hx : a ∈ Icc 0 c) : |a| ≤ c := (b0 hx.1).trans hx.2

lemma from_edge {f : ℝ → ℝ} (he : |f l| ≤ b)
    (hf : ∀ x ∈ Icc 0 l, ∃ v, HasDerivAt f v x ∧ |v| ≤ d) {x} (hx : x ∈ Icc 0 l) :
    |f x| ≤ b + d*l := by
  obtain ⟨_, _, v, hv, eq⟩ := secant hx.2 (fun y hy => hf y ⟨hx.1.trans hy.1, hy.2⟩)
  rw [show f x = f l - v*(l-x) by rarith [eq]]
  exact bsub he (bmul hv (bicc ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩))

/-! ## The leading scalar system on one ray -/

/--
A reduced scalar system. Take distance z into the layer (independent variable),
starting at the horizon under consideration, running back into the past.

* f = one unknown of interest (signed metric component); g = its derivative.
* r = derivative of the angular trace (or zero).
* Leading system: g' = a r + A q, r' = -A p. Here a ≥ 0 and p, q are
  nonnegative profiles; A is the amplitude.
* Small errors: B at the outer edge; E on g', T on r'.

`first` tests with 1, `second` with z. In each case a corrected test cancels r.
-/
structure Ray (l A a B E T : ℝ) (p q f g r : ℝ → ℝ) : Prop where
  value : |f l| ≤ B
  slope : |g l| ≤ B
  trace : |r l| ≤ 2*B
  one : ∀ x ∈ Icc 0 l, HasDerivAt f (g x) x
  two : ∀ x ∈ Icc 0 l, ∃ v, HasDerivAt g v x ∧ |v - a*r x - A*q x| ≤ E
  three : ∀ x ∈ Icc 0 l, ∃ v, HasDerivAt r v x ∧ |v + A*p x| ≤ T

section
variable {p f g r : ℝ → ℝ} {A B E T : ℝ} (h : Ray l A a B E T p q f g r)
include h

lemma Ray.r_bound {M P} (hm : |A| ≤ M) (hp : ∀ x ∈ Icc 0 l, |p x| ≤ P)
    {x} (hx : x ∈ Icc 0 l) :
    |r x| ≤ 2*B + (T + M*P)*l := by
  refine from_edge h.trace (fun x hx => ?_) hx
  obtain ⟨v, d, hv⟩ := h.three x hx
  exact ⟨_, d, by simpa using bsub hv (bmul hm (hp x hx))⟩

lemma Ray.g_bound {M Q U} (hm : |A| ≤ M) (hq : ∀ x ∈ Icc 0 l, |q x| ≤ Q)
    (ha : 0 ≤ a) (hu : ∀ x ∈ Icc 0 l, |r x| ≤ U) {x} (hx : x ∈ Icc 0 l) :
    |g x| ≤ B + (E + M*Q + a*U)*l := by
  refine from_edge h.slope (fun x hx => ?_) hx
  obtain ⟨v, d, hv⟩ := h.two x hx
  exact ⟨_, d, by simpa using badd (badd hv (bmul hm (hq x hx))) (bmul (b0 ha) (hu x hx))⟩

lemma Ray.first (hl : 0 ≤ l) (ha : 0 ≤ a) {m}
    (hm : Compares (fun x => q x + a*x*p x) l m) :
    |-(g 0) - A*m| ≤ B + a*l*(2*B) + (E + a*l*T)*l := by
  rw [show g 0 = g 0 - a*0*r 0 by simp]
  refine hm.bound (f := fun x => g x - a*x*r x) (bsub h.slope
    (bmul (b0 (mul_nonneg ha hl)) h.trace)) (fun x hx => ?_)
  obtain ⟨_, gd, hg⟩ := h.two x hx
  obtain ⟨_, rd, hr⟩ := h.three x hx
  refine ⟨_, gd.sub (((hasDerivAt_id' x).const_mul a).mul rd), ?_⟩
  convert bsub hg (bmul (bmul (b0 ha) (bicc hx)) hr) using 2
  rarith

omit h in
lemma half_bound (ha : 0 ≤ a) {x} (hx : x ∈ Icc 0 l) :
    |a*x*x/2| ≤ a*l*l := by
  rw [abs_div, abs_of_nonneg (zero_le_two (α := ℝ))]
  exact (half_le_self (abs_nonneg _)).trans (bmul (bmul (b0 ha) (bicc hx)) (bicc hx))

lemma Ray.second (hl : 0 ≤ l) (ha : 0 ≤ a) {m}
    (hm : Compares (fun x => x*(q x + a*x*p x/2)) l m) :
    |f 0 - A*m| ≤ l*B + B + a*l*l*(2*B) + (l*E + a*l*l*T)*l := by
  rw [show f 0 = -(0*g 0-f 0-a*0*0/2*r 0) by simp]
  refine hm.bound (f := fun x => x*g x - f x - a*x*x/2*r x)
    (bsub (bsub (bmul (b0 hl) h.slope) h.value)
      (bmul (half_bound ha ⟨hl, le_rfl⟩) h.trace)) (fun x hx => ?_)
  obtain ⟨_, gd, hg⟩ := h.two x hx
  obtain ⟨_, rd, hr⟩ := h.three x hx
  have t := hasDerivAt_id' x
  refine ⟨_, ((t.mul gd).sub (h.one x hx)).sub
    ((((t.const_mul a).mul t).div_const _).mul rd), ?_⟩
  convert bsub (bmul (bicc hx) hg) (bmul (half_bound ha hx) hr) using 2
  simp only [Pi.mul_apply]
  rarith

end

/-- Nonnegative sources p, q with q bounded below on [0, d]. -/
structure Drive (p q : ℝ → ℝ) (l P Q d u : ℝ) : Prop where
  lo : 0 ≤ d
  hi : d ≤ l
  p' : ∀ x ∈ Icc 0 l, p x ∈ Icc 0 P
  q' : ∀ x ∈ Icc 0 l, q x ∈ Icc 0 Q
  lower : ∀ x ∈ Icc 0 d, u ≤ q x

lemma interval_mul (ha : a ∈ Icc 0 c) (hb : b ∈ Icc 0 d) :
    a*b ∈ Icc 0 (c*d) :=
  ⟨mul_nonneg ha.1 hb.1, mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)⟩

lemma interval_add (ha : a ∈ Icc 0 c) (hb : b ∈ Icc 0 d) :
    a+b ∈ Icc 0 (c+d) :=
  ⟨add_nonneg ha.1 hb.1, add_le_add ha.2 hb.2⟩

lemma interval_half (ha : a ∈ Icc 0 c) : a/2 ∈ Icc 0 c :=
  ⟨div_nonneg ha.1 zero_le_two, (half_le_self ha.1).trans ha.2⟩

section
variable {p : ℝ → ℝ} {P Q u : ℝ} (D : Drive p q l P Q d u)
include D

lemma Drive.term (ha : 0 ≤ a) {x} (hx : x ∈ Icc 0 l) :
    a*x*p x ∈ Icc 0 (a*l*P) :=
  interval_mul (interval_mul ⟨ha, le_rfl⟩ hx) (D.p' x hx)

lemma Drive.first (ha : 0 ≤ a) :
    ∃ m ∈ Icc (u*d) ((Q+a*l*P)*l), Compares (fun x => q x + a*x*p x) l m := by
  rw [show u*d = u*(d-0) by simp]
  refine compare_int (fun x hx => ?_) le_rfl D.lo D.hi (fun x hx => ?_)
  · exact interval_add (D.q' x hx) (D.term ha hx)
  · exact (D.lower x hx).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg ha hx.1) (D.p' x ⟨hx.1, hx.2.trans D.hi⟩).1))

lemma Drive.second (ha : 0 ≤ a) :
    ∃ m ∈ Icc (u*d*d/4) (l*(Q+a*l*P)*l),
      Compares (fun x => x*(q x + a*x*p x/2)) l m := by
  rw [show u*d*d/4 = d/2 * u * (d-d/2) by rarith]
  refine compare_int (fun x hx => ?_) (div_nonneg D.lo zero_le_two) (half_le_self D.lo) D.hi
    (fun x hx => ?_)
  · exact interval_mul hx (interval_add (D.q' x hx) (interval_half (D.term ha hx)))
  · have x0 := (div_nonneg D.lo zero_le_two).trans hx.1
    have xin : x ∈ Icc 0 l := ⟨x0, hx.2.trans D.hi⟩
    have hp := (D.p' x xin).1
    exact (mul_le_mul_of_nonneg_left (D.lower x ⟨x0, hx.2⟩) (div_nonneg D.lo zero_le_two)).trans
      (mul_le_mul hx.1 (le_add_of_nonneg_right (by positivity)) (D.q' x xin).1 x0)

end

end

/-! ## A certificate of scalar estimates

Finite (pre-limit) inequalities. `Score` keeps all the numbers in one place,
and is the interface between the ODE and asymptotics arguments.
`response_score` will yield such a certificate when layer gauge and profile
are available. The suprema D, R, U measure derivatives on the strip as
in `Bounds`. The quantities T, E, F are the errors to use in the `Ray`
formulation: T for the trace; E for the 00 (scalar) Ray and F for
the 0-angular (vector) Ray.
-/

abbrev Row := SO → Trio

/-- All the numbers we will track, including suprema, errors
and the three moments. -/
structure Stats where
  l : ℝ -- layer width
  d : ℝ -- core width
  B : ℝ -- right-edge bound
  D : ℝ
  R : ℝ
  U : ℝ
  K : ℝ
  T : ℝ
  E : ℝ
  F : ℝ
  slope : ℝ
  value : ℝ
  vector : ℝ

structure Score (σ a C t c M : ℝ) (A : SO → ℝ) (b : SO → V 2) (y : Row)
    (s : Stats) : Prop where
  l : s.l = t^19
  d : s.d = t^20/c
  B : s.B = C*t^100
  DU : 0 ≤ s.U ∧ s.U ≤ 2*s.D
  DR : 0 ≤ s.R ∧ s.R ≤ s.D
  K : s.K = t^100 + (s.B + s.D*s.l) + s.l*s.D
  T : s.T = C*(s.K+s.D) + 2*(c*t^5)
  E : s.E = C*(s.K+s.R) + 2*(c*t^25)
  F : s.F = C*(s.K+s.D) + 2*(c*t^15)
  D : s.D ≤ C*(s.K+s.R+s.U+c*t^20)
  U : s.U ≤ 2*s.B + (s.T + M*(2*c))*s.l
  R : s.R ≤ s.B + (s.E + M*(2*(c*t^20)) + a*s.U)*s.l ∨
      s.R ≤ s.B + (s.F + M*(2*(c*t^10)) + a*s.U)*s.l
  slope : s.slope ∈ Icc (s.d*s.d) ((2*(c*t^20)+a*s.l*(2*c))*s.l)
  value : s.value ∈ Icc (s.d*s.d*s.d/4) (s.l*(2*(c*t^20)+a*s.l*(2*c))*s.l)
  vector : s.vector ∈ Icc (t^10/c*s.d*s.d/4) (s.l*(2*(c*t^10)+a*s.l*(2*c))*s.l)
  d_close (g) : |-(2*(y g).2.1) - A g*s.slope| ≤
    s.B + a*s.l*(2*s.B) + (s.E + a*s.l*s.T)*s.l
  s_close (g) : |σ*(2*(y g).1) - A g*s.value| ≤
    s.l*s.B + s.B + a*s.l*s.l*(2*s.B) + (s.l*s.E + a*s.l*s.l*s.T)*s.l
  v_close (g i) : |-(y g).2.2 i - b g i*s.vector| ≤
    s.l*s.B + s.B + a*s.l*s.l*(2*s.B) + (s.l*s.F + a*s.l*s.l*s.T)*s.l

/-! ## Building the certificate -/

lemma entry {G : Mat 4 4} {r : ℝ} (h : ‖G‖ ≤ r) (i j) : |G i j| ≤ r :=
  (Matrix.norm_entry_le_entrywise_sup_norm G).trans h

lemma tr_le {G : Mat 4 4} {r : ℝ} (h : ‖G‖ ≤ r) : |tr G| ≤ 2*r := by
  rw [two_mul]
  exact badd (entry h _ _) (entry h _ _)

section Measures

lemma best {ι : Type} [Nonempty ι] {s : Set ℝ} (hs : s.Nonempty)
    (f : ℝ → ι → ℝ) {r} (h : ∀ x ∈ s, ∀ g, f x g ≤ r) :
    ∃ m : ℝ, ∀ b, (∀ x ∈ s, ∀ g, f x g ≤ b) ↔ m ≤ b := by
  let : Nonempty s := hs.to_subtype
  let v (p : s × ι) := f p.1 p.2
  have hb : BddAbove (range v) := ⟨r, forall_mem_range.mpr fun p => h _ p.1.2 _⟩
  exact ⟨⨆ p, v p, fun _ => ⟨fun h => ciSup_le fun p => h _ p.1.2 _,
    fun h x hx g => (le_ciSup hb (⟨x, hx⟩, g)).trans h⟩⟩

def rOK (h : Mat 4 4) (r : ℝ) :=
  |h 0 0| ≤ r ∧ ∀ i, |h 0 (idx i)| ≤ r

structure Minima (s : Set ℝ) (f : Field) (D R U : ℝ) : Prop where
  du : 0 ≤ U ∧ U ≤ 2*D
  dr : 0 ≤ R ∧ R ≤ D
  all {b} : (∀ z ∈ s, ∀ g, ‖f z g‖ ≤ b) ↔ D ≤ b
  reg {b} : (∀ z ∈ s, ∀ g, rOK (f z g) b) ↔ R ≤ b
  trace {b} : (∀ z ∈ s, ∀ g, |tr (f z g)| ≤ b) ↔ U ≤ b

lemma minima {s : Set ℝ} (hs : s.Nonempty) {f : Field} {r}
    (h : ∀ z ∈ s, ∀ g, ‖f z g‖ ≤ r) : ∃ D R U, Minima s f D R U := by
  obtain ⟨D, Dd⟩ := best hs _ h
  have d := (Dd _).mpr le_rfl
  have t := fun z hz g => tr_le (d z hz g)
  let read z (g : SO × Option (Fin 2)) := |f z g.1 0 (g.2.elim 0 idx)|
  have p : ∀ z ∈ s, ∀ g, read z g ≤ D := fun _ hz _ => entry (d _ hz _) _ _
  obtain ⟨U, u⟩ := best hs _ t
  obtain ⟨R, a⟩ := best hs _ p
  obtain ⟨z, hz⟩ := hs
  refine ⟨D, R, U, ⟨(abs_nonneg _).trans ((u _).mpr le_rfl z hz 1), (u _).mp t⟩,
    ⟨(abs_nonneg _).trans ((a _).mpr le_rfl z hz (1, none)), (a _).mp p⟩,
    Dd _, fun {b} => ?_, u _⟩
  rw [← a]
  refine forall₂_congr fun x _ => ⟨?_, fun h g => ⟨h (g, none), fun i => h (g, some i)⟩⟩
  rintro h ⟨g, _ | i⟩
  · exact (h g).1
  · exact (h g).2 i

end Measures

section Rectify

variable {σ x l a C p : ℝ} {T h : Field}

/-- Reparametrize by distance into the strip. -/
def orient (σ x : ℝ) (h : Field) : Field := fun z => h (x+σ*z)

structure StripData (σ l a C p Q : ℝ) (T h d dd : Field)
    (D R U K : ℝ) : Prop where
  sizes : Minima (Icc 0 l) d D R U
  err : K = p + (C*p + D*l) + l*D
  all : D ≤ C*(K + R + U + Q)
  first : ∀ z ∈ Icc 0 l, ∀ g, HasDerivAt (fun t => h t g) (σ • d z g) z
  second : ∀ z ∈ Icc 0 l, ∀ g, HasDerivAt (fun t => d t g) (σ • dd z g) z
  edge : ∀ g, ‖h l g‖ ≤ C*p ∧ ‖d l g‖ ≤ C*p
  eqs : ∀ z ∈ Icc 0 l, ∀ g,
    |tr (dd z g) + 2*T z g 1 1| ≤ C*(K+D) ∧
    (∀ i, |dd z g 0 (idx i) + 2*T z g 1 (idx i)| ≤ C*(K+D)) ∧
    |dd z g 0 0 - a * tr (d z g) + 2*T z g 1 0| ≤ C*(K+R)

lemma project {M : ℝ → Mat 4 4} {m : Mat 4 4} {z}
    (h : HasDerivAt M (σ • m) z) (i j) :
    HasDerivAt (fun z => M z i j) (σ * m i j) z :=
  hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j

lemma σ_dist (hs : |σ| = 1) (x z : ℝ) : σ*(x+σ*z-x) = z := by
  rcases (abs_eq zero_le_one).mp hs with e | e <;> rw [e] <;> rarith

lemma σ_abs (hs : |σ| = 1) (b) : |σ*b| = |b| := by rw [abs_mul, hs, one_mul]

lemma diff_orient {z g} (hd : DifferentiableAt ℝ (fun t => h t g) (x+σ*z)) :
    HasDerivAt (fun y => orient σ x h y g) (σ • orient σ x (dx h) z g) z := by
  have ht : HasDerivAt (fun z => x+σ*z) σ z := by
    simpa using ((hasDerivAt_id' z).const_mul σ).const_add x
  exact hd.hasDerivAt.scomp z ht

lemma rectify {Q} (hs : |σ| = 1) (hl : 0 ≤ l) (hb : 0 ≤ C*p)
    (hQ : 0 ≤ Q) (ang : AngBound (strip σ x l) T Q) (L : LayerGauge σ x l a C p T h) :
    ∃ D R U K, StripData σ l a C p Q (orient σ x T) (orient σ x h)
      (orient σ x (dx h)) (orient σ x (dx (dx h))) D R U K := by
  have strip {z} (hz : z ∈ Icc 0 l) : x+σ*z ∈ strip σ x l := by
    show σ*_ ∈ Icc 0 l
    rwa [σ_dist hs]
  have diff := fun z hz g => diff_orient (L.diff _ (strip (z := z) hz) g).1
  obtain ⟨_, b⟩ := L.bounded
  obtain ⟨D, R, U, m⟩ := minima (f := orient σ x (dx h)) (nonempty_Icc.mpr hl)
    (fun _ hz => b _ (strip hz))
  have hd := m.all.mpr le_rfl
  have nd := m.dr.1.trans m.dr.2
  have nn := add_nonneg hb (mul_nonneg nd hl)
  have bd : Bounds (Layer.strip σ x l) h (C*p + D*l) D R U := by
    intro w hw g
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Icc 0 l, w = x+σ*z := by
      refine ⟨_, hw, ?_⟩
      rcases (abs_eq zero_le_one).mp hs with e | e <;> rw [e] <;> rarith
    have reg := m.reg.mpr le_rfl z hz g
    refine ⟨(Matrix.norm_le_iff nn).mpr (fun i j => ?_), hd z hz g,
      reg.1, reg.2, m.trace.mpr le_rfl z hz g⟩
    exact from_edge (f := fun t => orient σ x h t g i j) (entry (L.edge g).1 i j)
      (fun t ht => ⟨_, project (diff t ht g) i j,
        (σ_abs hs _).trans_le (entry (hd t ht g) i j)⟩) hz
  have eqs := L.eqs _ _ _ _ _ nn nd m.dr.1 m.du.1 hQ bd ang
  exact ⟨D, R, U, _, m, rfl,
    m.all.mp (fun _ hz g => (eqs _ (strip hz) g).1), diff,
    (fun _ hz g => diff_orient (L.diff _ (strip hz) g).2),
    L.edge, fun _ hz g => (eqs _ (strip hz) g).2⟩

end Rectify

section Tune

variable {σ x l t c : ℝ} {T : Field} {A : SO → ℝ} {b : SO → V 2}

structure Tone (σ l t c : ℝ) (A : SO → ℝ) (b : SO → V 2) (T : Field)
    (u v w : ℝ → ℝ) : Prop where
  scalar : Drive u w l (2*c) (2*(c*t^20)) (t^20/c) (t^20/c)
  vector : Drive (fun _ => 0) v l (2*c) (2*(c*t^10)) (t^20/c) (t^10/c)
  noise : ∀ z ∈ Icc 0 l, ∀ g,
    |A g*u z - 2*T z g 1 1| ≤ 2*(c*t^5) ∧
    |A g*w z + σ*(2*T z g 1 0)| ≤ 2*(c*t^25) ∧
    ∀ i, |b g i*v z - 2*T z g 1 (idx i)| ≤ 2*(c*t^15)

lemma tune (hs : |σ| = 1) (hc : 0 < c) (h : t^20/c ≤ t^19)
    (P : Profile σ x t c A b T) :
    ∃ u v w, Tone σ (t^19) t c A b (orient σ x T) u v w := by
  have wd : 0 ≤ t^20/c := by positivity
  have rect (z) (hz : z ∈ Icc 0 (t^19)) : x+σ*z ∈ strip σ x (t^19) := by
    show σ*_ ∈ Icc 0 (t^19)
    rwa [σ_dist hs]
  choose! u pu v pv w pw low noise using fun z hz => P.force _ (rect z hz)
  have dbl {x d : ℝ} (hx : x ∈ Icc 0 d) : 2*x ∈ Icc 0 (2*d) :=
    ⟨by rarith [hx.1], by rarith [hx.2]⟩
  have bound (z) (hz : z ∈ Icc 0 (t^20/c)) :=
    low z (Icc_subset_Icc le_rfl h hz) (by rw [σ_dist hs]; exact hz.2)
  refine ⟨fun z => 2*u z, fun z => 2*v z, fun z => 2*w z,
    ⟨wd, h, fun z hz => dbl (pu z hz), fun z hz => dbl (pw z hz), fun z hz => ?_⟩,
    ⟨wd, h, fun _ _ => ⟨le_rfl, by positivity⟩, fun z hz => dbl (pv z hz), fun z hz => ?_⟩,
    fun z hz g => ?_⟩
  · rarith [wd, (bound z hz).2]
  · rarith [show 0 ≤ t^10/c by positivity, (bound z hz).1]
  · obtain ⟨h₁, h₂, h₃⟩ := noise z hz g
    simp only [orient]
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_, fun i => abs_le.mpr ⟨?_, ?_⟩⟩
    · rarith [(abs_le.mp h₁).2]
    · rarith [(abs_le.mp h₁).1]
    · rcases (abs_eq zero_le_one).mp hs with e | e <;> rw [e] at h₃ ⊢ <;>
        exact abs_le.mpr ⟨by rarith [abs_le.mp h₃], by rarith [abs_le.mp h₃]⟩
    · rarith [(abs_le.mp (h₂ i)).2]
    · rarith [(abs_le.mp (h₂ i)).1]

variable {a C p Q D R U K : ℝ} {u v w : ℝ → ℝ}
    {h d dd : Field} (hs : |σ| = 1) (S : StripData σ l a C p Q T h d dd D R U K)
    (L : Tone σ l t c A b T u v w)

include hs S L

lemma scalar_ray (g) :
    Ray l (A g) a (C*p) (C*(K+R) + 2*(c*t^25)) (C*(K+D) + 2*(c*t^5)) u w
      (fun z => σ*h z g 0 0) (fun z => d z g 0 0) (fun z => σ*tr (d z g)) where
  value := (σ_abs hs _).trans_le (entry (S.edge g).1 _ _)
  slope := entry (S.edge g).2 _ _
  trace := (σ_abs hs _).trans_le (tr_le (S.edge g).2)
  one z hz := by
    have hd := (project (S.first z hz g) 0 0).const_mul σ
    rwa [← mul_assoc, ← sq, ← sq_abs, hs, one_pow, one_mul] at hd
  two z hz := by
    refine ⟨_, project (S.second z hz g) 0 0, ?_⟩
    convert bsub ((σ_abs hs _).trans_le (S.eqs z hz g).2.2) (L.noise z hz g).2.1 using 2
    rarith
  three z hz := by
    have h₁ : HasDerivAt (fun z => tr (d z g)) (σ*tr (dd z g)) z := by
      unfold tr
      rw [mul_add]
      exact (project (S.second z hz g) 2 2).add (project (S.second z hz g) 3 3)
    have h₂ := h₁.const_mul σ
    rw [← mul_assoc, ← sq, ← sq_abs, hs, one_pow, one_mul] at h₂
    refine ⟨_, h₂, ?_⟩
    convert badd (S.eqs z hz g).1 (L.noise z hz g).1 using 2
    rarith

lemma vector_ray (g i) (nb : 0 ≤ C*p) (nt : 0 ≤ C*(K+D) + 2*(c*t^5)) :
    Ray l (b g i) a (C*p) (C*(K+D) + 2*(c*t^15)) (C*(K+D) + 2*(c*t^5)) (fun _ => 0) v
      (fun z => -h z g 0 (idx i)) (fun z => -(σ*d z g 0 (idx i))) (fun _ => 0) where
  value := (abs_neg _).trans_le (entry (S.edge g).1 _ _)
  slope := (abs_neg _).trans_le ((σ_abs hs _).trans_le (entry (S.edge g).2 _ _))
  trace := by rw [abs_zero]; exact mul_nonneg zero_le_two nb
  one z hz := (project (S.first z hz g) 0 (idx i)).neg
  two z hz := by
    have h₂ := ((project (S.second z hz g) 0 (idx i)).const_mul σ).neg
    rw [← mul_assoc, ← sq, ← sq_abs, hs, one_pow, one_mul] at h₂
    refine ⟨_, h₂, ?_⟩
    convert (abs_neg _).trans_le (badd ((S.eqs z hz g).2.1 i) ((L.noise z hz g).2.2 i)) using 2
    rarith
  three _ _ := ⟨_, hasDerivAt_const .., by simpa using nt⟩

end Tune

lemma response_score {σ x a C c t M : ℝ} {A : SO → ℝ} {b : SO → V 2} {T h : Field}
    (hs : |σ| = 1) (ha : 0 ≤ a) (hC : 0 ≤ C) (hc : 0 < c)
    (ht : 0 < t) (hd : t^20/c ≤ t^19)
    (P : Profile σ x t c A b T) (L : LayerGauge σ x (t^19) a C (t^100) T h)
    (hA : ∀ g, |A g| ≤ M) (hb : ∀ g i, |b g i| ≤ M) :
    ∃ s, Score σ a C t c M A b (response h x) s := by
  have hl : 0 ≤ t^19 := by positivity
  have nn : 0 ≤ C*t^100 := by positivity
  obtain ⟨D, R, U, K, S⟩ := rectify hs hl nn (by positivity) P.ang L
  obtain ⟨_, _, _, N⟩ := tune hs hc hd P
  have nu := S.sizes.du.1
  have nd := S.sizes.dr.1.trans S.sizes.dr.2
  have nk : 0 ≤ K := S.err.symm ▸ (by positivity)
  have sr := scalar_ray hs S N
  have vr := fun g i => vector_ray hs S N g i nn (by positivity)
  obtain ⟨s, bs, cs⟩ := N.scalar.first ha
  obtain ⟨v, bv, cv⟩ := N.scalar.second ha
  obtain ⟨w, bw, cw⟩ := N.vector.second ha
  have cancel (x : ℝ) : 2*(x/2) = x := by rarith
  refine ⟨⟨_, _, _, D, R, U, K,
    C*(K+D)+2*(c*t^5), C*(K+R)+2*(c*t^25), C*(K+D)+2*(c*t^15), s, v, w⟩,
    rfl, rfl, rfl, S.sizes.du, S.sizes.dr, S.err, rfl, rfl, rfl,
    S.all, ?_, ?_, bs, bv, bw, fun g => ?_, fun g => ?_, fun g i => ?_⟩
  · exact S.sizes.trace.mp fun _ hz g => (σ_abs hs _).symm.trans_le
      ((sr g).r_bound (hA g) (fun z hz => bicc (N.scalar.p' z hz)) hz)
  · rw [← le_max_iff]
    refine S.sizes.reg.mp fun _ hz g => ⟨le_max_of_le_left ?_, fun i => le_max_of_le_right ?_⟩
    · exact (sr g).g_bound (hA g) (fun z hz => bicc (N.scalar.q' z hz)) ha
        (fun z hz => (σ_abs hs _).trans_le (S.sizes.trace.mpr le_rfl z hz g)) hz
    · exact ((σ_abs hs _).symm.trans (abs_neg _).symm).trans_le
        ((vr g i).g_bound (hb g i) (fun z hz => bicc (N.vector.q' z hz)) ha
          (fun _ _ => (abs_zero).trans_le nu) hz)
  · simpa only [orient, response, cancel, mul_zero, add_zero] using (sr g).first hl ha cs
  · simpa only [orient, response, cancel, mul_zero, add_zero] using (sr g).second hl ha cv
  · simpa [orient, response] using (vr g i).second hl ha cw

/-! ## Reading the scores at separated scales

Now pass to infinitesimal t. The first step is absorption: D ≤ O(X)
for X dominating 1 implies D ≤ O(t^19 X), so D ≤ O(t^19).
Substituting back, R ≤ O(t^29). Then T, E and F are controlled by
the profile errors, giving the clean asymptotics summarized in the
introduction.

The rest of the proof proceeds within a single finite angular band.
Thus **pointwise** convergence in the angular variables suffices to
pass to the limit within any proposed response subspace.
-/

open Ultra

structure Small (σ a C c M : ℝ) (A : SO → ℝ) (b : SO → V 2) (t : Hy ℝ)
    (y : Hy Row) (s : Hy Stats) : Prop where
  σ_abs : |σ| = 1
  c_pos : 0 < c
  pos : Ev (0 < t)
  tiny : t ≺ 1
  score : Ev (Score σ a C t c M A b y s)

namespace Small

variable {σ a C c M : ℝ} {A : SO → ℝ} {b : SO → V 2} {t : Hy ℝ} {y : Hy Row}
  {s : Hy Stats} (h : Small σ a C c M A b t y s)
include h

lemma width : s.l ≲ t^19 :=
  Bound.of_ev_eq (filter_all _ => (¡h.score).l)

lemma edge : s.B ≲ t^100 := by
  have e : Ev (s.B = C*t^100) := filter_all _ => (¡h.score).B
  ugrow [e]

lemma shrink {X : Hy ℝ} (hx : 1 ≲ X) (hd : s.D ≲ X) :
    s.D ≲ X * t^19 := by
  have tiny := h.tiny
  have width := h.width
  have edge := h.edge
  have d := h.score
  have k : s.K ≲ X * t^19 := by
    ugrow [tiny, width, edge, hx, hd, d.mono Score.K]
  have k' : s.K ≲ X := by ugrow [k, tiny]
  have tr : s.T ≲ X := by ugrow [k', hd, hx, tiny, d.mono Score.T]
  have r : s.R ≲ X := by ugrow [hd, d.mono Score.DR]
  have e : s.E ≲ X := by ugrow [k', r, hx, tiny, d.mono Score.E]
  have f : s.F ≲ X := by ugrow [k', hd, hx, tiny, d.mono Score.F]
  have u : s.U ≲ X * t^19 := by
    ugrow [d.mono Score.U, d.mono (fun s => s.DU.1), width, edge, tr, hx, tiny]
  have ux : s.U ≲ X := by ugrow [u, tiny]
  have rr : s.R ≲ X * t^19 := by
    ugrow [d.mono Score.R, d.mono (fun s => s.DR.1), width, edge, ux, e, f, hx, tiny]
  ugrow [d.mono Score.D, d.mono Score.DR, k, rr, u, hx, tiny]

lemma D : s.D ≲ t^19 := by
  rcases bound_total s.D 1 with b | b
  · ugrow [h.shrink Bound.rfl b]
  · ugrow [b, h.shrink b Bound.rfl, h.tiny]

lemma errors : s.T ≲ t^5 ∧ s.E ≲ t^25 ∧ s.F ≲ t^15 := by
  have d := h.score
  have hd := h.D
  have tny := h.tiny
  have k : s.K ≲ t^38 := by ugrow [d.mono Score.K, hd, tny, h.width, h.edge]
  have tr : s.T ≲ t^5 := by ugrow [d.mono Score.T, k, hd, tny]
  have f : s.F ≲ t^15 := by ugrow [d.mono Score.F, k, hd, tny]
  have r : s.R ≲ t^19 := by ugrow [hd, d.mono Score.DR]
  have u : s.U ≲ t^19 := by ugrow [hd, d.mono Score.DU]
  have e : s.E ≲ t^19 := by ugrow [k, r, tny, d.mono Score.E]
  have rr : s.R ≲ t^29 := by
    ugrow [d.mono Score.R, d.mono (fun s => s.DR.1), u, e, f, h.width, h.edge, tny]
  exact ⟨tr, by ugrow [d.mono Score.E, k, rr, tny], f⟩

lemma close₁ (g) : -(2*(y g).2.1) - A g*s.slope ≲ t^43 := by
  ugrow [h.score.mono (fun s => s.d_close g), h.tiny, h.edge, h.width, h.errors]

lemma close₀ (g) : σ*(2*(y g).1) - A g*s.value ≲ t^62 := by
  ugrow [h.score.mono (fun s => s.s_close g), h.tiny, h.edge, h.width, h.errors]

lemma close_v (g i) : -(y g).2.2 i - b g i*s.vector ≲ t^53 := by
  ugrow [h.score.mono (fun s => s.v_close g i), h.tiny, h.edge, h.width, h.errors]

lemma slope : t^40 ≲ s.slope := by
  ugrow [h.c_pos, h.score.mono Score.d, h.score.mono (fun s => s.slope.1)]

lemma value : t^60 ≲ s.value ∧ s.value ≲ t^57 := by
  ugrow [h.c_pos, h.score.mono Score.d, h.width, h.pos, h.tiny,
    h.score.mono (fun s => s.value.1), h.score.mono (fun s => s.value.2)]

lemma vector : t^50 ≲ s.vector ∧ s.vector ≲ t^48 := by
  ugrow [h.c_pos, h.score.mono Score.d, h.width, h.pos, h.tiny,
    h.score.mono (fun s => s.vector.1), h.score.mono (fun s => s.vector.2)]

omit h in
lemma tiny_iff (y : Hy ℝ) : y ≺₀ 1 ↔ Near (𝓝 0) y :=
  little_iff_isLittleO.trans (Asymptotics.isLittleO_one_iff ℝ)

omit h in
lemma ratio {q A : ℝ} {y m : Hy ℝ} (g : q*y - A*m ≺ m) :
    Near (𝓝 A) (q/m*y) := by
  apply tendsto_sub_nhds_zero_iff.mp
  change Near (𝓝 0) (q/m*y - A)
  rw [← tiny_iff]
  have e : Ev ((q/m*y - A)*m = q*y - A*m) :=
    filter_all _ => by rw [sub_mul, mul_right_comm, div_mul_cancel₀ _ ¡(g.nz)]
  ugrow [g, e]

lemma value_near (g) : Near (𝓝 (A g)) ((σ*2)/s.value * (y g).1) := by
  apply ratio
  have e : σ * 2 * (y g).1 - A g * s.value ≲ t^62 := by
    simpa only [mul_assoc] using h.close₀ g
  ugrow [e, h.value.1, h.pos, h.tiny]

lemma value_size (g) : (y g).1 ≲ t^57 := by
  ugrow [h.close₀ g, h.value.2, h.σ_abs, h.tiny]

lemma vector_near (g i) : Near (𝓝 (b g i)) (-1/s.vector * (y g).2.2 i) := by
  apply ratio
  simp only [neg_mul, one_mul]
  ugrow [h.close_v g i, h.vector.1, h.pos, h.tiny]

lemma vector_limit : Near (𝓝 (fun g => (0, 0, b g) : Row))
    ((-1/s.vector) • (fun g => ((y g).1, 0, (y g).2.2) : Row)) := by
  refine near_pi.mpr fun g => ?_
  have v : Near (𝓝 0) (-1/s.vector * (y g).1) := by
    rw [← tiny_iff]
    ugrow [h.vector.1, h.pos, h.tiny, h.value_size g]
  have z : Near (𝓝 0) (-1/s.vector*(0:ℝ)) := by simp only [mul_zero]; exact .const _
  exact v.prodMk (z.prodMk ((near_pi (u := (-1/s.vector) • (y g).2.2)).mpr
    (fun i => h.vector_near g i)))

lemma slope_limit : Near (𝓝 (fun g => (0, A g, 0) : Row)) ((-2/s.slope) • y) := by
  refine near_pi.mpr fun g => ?_
  have z : Near (𝓝 (A g)) (-2/s.slope * (y g).2.1) := by
    apply ratio
    simp only [neg_mul]
    ugrow [h.close₁ g, h.slope, h.tiny, h.pos]
  have v : Near (𝓝 0) (-2/s.slope * (y g).1) := by
    rw [← tiny_iff]
    ugrow [h.slope, h.tiny, h.pos, h.value_size g]
  refine v.prodMk (z.prodMk ((near_pi (u := (-2/s.slope) • (y g).2.2)).mpr (fun i => ?_)))
  show Near (𝓝 0) (-2/s.slope * (y g).2.2 i)
  rw [← tiny_iff]
  ugrow [h.close_v g i, h.vector.2, h.slope, h.tiny, h.pos]

end Small

/-! ## Taking the triangular limit -/

section

variable {n : ℕ}

lemma targets {y : Row} (hy : y ∈ good n) :
    Target n (fun g => (y g).1) (fun g => (y g).2.2) ∧
    Target n (fun g => (y g).2.1) (fun g => (y g).2.2) := by
  obtain ⟨hp, t, rfl⟩ := mem_good.mp hy
  have hv := (IsPoly.const (0:ℝ)).pair ((hp.map (.snd ..)).map (.snd ..))
  exact ⟨mem_good.mpr ⟨(hp.map (.fst ..)).pair hv, fun x => ((t x).1, 0, (t x).2.2), rfl⟩,
    mem_good.mpr ⟨((hp.map (.snd ..)).map (.fst ..)).pair hv,
      fun x => ((t x).2.1, 0, (t x).2.2), rfl⟩⟩

variable {σ x a C : ℝ} {A : SO → ℝ} {b : SO → V 2} {L : Submodule ℝ Row}

def Reaches (σ x a C : ℝ) (L : Submodule ℝ Row) (A : SO → ℝ) (b : SO → V 2) : Prop :=
  ∃ c, 1 ≤ c ∧ ∃ᶠ t in 𝓝[>] (0:ℝ), ∃ T h, Profile σ x t c A b T ∧
    LayerGauge σ x (t^19) a C (t^100) T h ∧ response h x ∈ L

def HasSmall (σ a C : ℝ) (L : Submodule ℝ Row) (A : SO → ℝ) (b : SO → V 2) : Prop :=
  ∃ (c M : ℝ) (t : Hy ℝ) (y : Hy Row) (s : Hy Stats),
    Small σ a C c M A b t y s ∧ Ev (y ∈ L)

lemma hasSmall (hs : |σ| = 1) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (ht : Target n A b) (hr : Reaches σ x a C L A b) : HasSmall σ a C L A b := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((mem_good.mp ht).1.continuous rotCoord_continuous).continuousOn
  have hA : ∀ g, |A g| ≤ M := fun g =>
    (le_max_left ..).trans (hM g trivial)
  have hb : ∀ g i, |b g i| ≤ M := fun g i => (norm_le_pi_norm (b g) i).trans
    ((le_max_right ..).trans ((le_max_right ..).trans (hM g trivial)))
  obtain ⟨c, hc, h⟩ := hr
  have cp := zero_lt_one.trans_le hc
  by_contra bad
  refine h (eventually_iff_near.mpr (fun t ht => ev_not.mpr fun e => bad ?_))
  have pos : Ev (0 < t) := ht.mem_of_within
  have tiny := ((Small.tiny_iff t).mpr ht.of_within).strict (filter_all _ => one_ne_zero)
  have d : Ev (t^20/c ≤ t^19) := by ugrow [pos, tiny, cp]
  have g : Ev (∃ y s, Score σ a C t c M A b y s ∧ y ∈ L) := by
    filter_upwards [e, pos, d] with _ e pos d
    obtain ⟨_, _, p, l, y⟩ := e
    obtain ⟨_, s⟩ := response_score hs ha hC cp pos d p l hA hb
    exact ⟨_, _, s, y⟩
  obtain ⟨y, g⟩ := ev_exists.mp g
  obtain ⟨s, g⟩ := ev_exists.mp g
  exact ⟨_, _, _, _, _, ⟨hs, cp, pos, tiny, g.mono And.left⟩, g.mono And.right⟩

lemma full (sm : ∀ A b, Target n A b → HasSmall σ a C L A b) (sub : L ≤ good n) :
    L = good n := by
  let := Submodule.finiteDimensional_of_le sub
  have closed := L.closed_of_finiteDimensional
  have slope {y : Row} (hy : y ∈ good n) :
      (fun g => (0, (y g).2.1, 0) : Row) ∈ L := by
    obtain ⟨_, _, _, _, _, h, w⟩ := sm _ _ (targets hy).2
    exact h.slope_limit.closed closed (filter_all _ => L.smul_mem _ ¡w)
  have clip {y : Row} (hy : y ∈ L) : (fun g => ((y g).1, 0, (y g).2.2) : Row) ∈ L := by
    convert L.sub_mem hy (slope (sub hy)) using 1
    ext <;> simp
  have vec {y : Row} (hy : y ∈ good n) :
      (fun g => (0, 0, (y g).2.2) : Row) ∈ L := by
    obtain ⟨_, _, _, _, _, h, w⟩ := sm _ _ (targets hy).1
    exact h.vector_limit.closed closed (filter_all _ => L.smul_mem _ (clip ¡w))
  refine le_antisymm sub (fun z hz => ?_)
  obtain ⟨_, _, _, y, s, h, w⟩ := sm _ _ (targets hz).1
  have val : (fun g => ((z g).1, 0) : Row) ∈ L := by
    have near : Near (𝓝 (fun g => ((z g).1, 0) : Row))
        (fun g => ((σ*2)/s.value * (y g).1, 0)) :=
      near_pi.mpr (fun g => (h.value_near g).prodMk (.const _))
    apply near.closed closed
    filter_upwards [w] with _ w
    change _ ∈ L
    convert L.smul_mem ((σ*2)/s.value) (L.sub_mem (clip w) (vec (sub w))) using 1
    ext <;> simp
  convert L.add_mem (L.add_mem val (slope hz)) (vec hz) using 1
  ext <;> simp

end

public theorem rankAPI : RankAPI where
  rank := by
    intro σ x a C hσ ha hC n L sub h
    have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    exact full (fun A b ht => hasSmall hs ha.le hC.le ht (h A b ht)) sub

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Steer.Layer.rankAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Layer
