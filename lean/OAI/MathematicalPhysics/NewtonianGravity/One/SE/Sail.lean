module

public import OAI.MathematicalPhysics.NewtonianGravity.One.SE.Specs
public import OAI.MathematicalPhysics.NewtonianGravity.One.SE.Fork
import OAI.MathematicalPhysics.NewtonianGravity.One.Kinematic.Launch
import OAI.MathematicalPhysics.NewtonianGravity.Cluster
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sailing without cross encounters

Part of SE of Paper I. Here and throughout SE we call the two groups
*outer* and *core*. With the outer cells receding (`Kick`), we give
flight estimates conditional on staying far from cross encounters,
as encoded in the `Cross` hypothesis (which already includes exposure
bounds; later we'll have to bootstrap these). Used in several places
in SE.

To handle histories of possible close approaches, we have an *exposure* primitive
for each pair. Its derivative is the reciprocal of the squared distance. CM velocity
changes are bounded by increases in these primitives; we'll also bound the change
in a pair energy this way. This allows us to include exposure bounds in continuation
arguments.

We also give the extra alignment estimate when the cross distances
are of horizon size. Then we set up consequences for separated velocities
and the extension argument SE.6.
-/

@[expose] public section

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.SE

open Set Ul
open scoped Gauge

variable [World] {ι : Type} [Fintype ι] {m : Mass ι} {d : ℕ}
  {T : UArc m d} {c : Context} {g : Gauge (Ul ℝ)}
  {a b t u : Ul ℝ} {S : Finset ι} {i j : ι}
  {O : Outer ι}

/-! ## The primitive -/

private def primitive (l r : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  ∫ s in 0..t, f (max l (min s r))

omit [World] in
private lemma primitive_deriv {l r : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hf : ∀ s ∈ Icc l r, ContinuousAt f s) (ht : t ∈ Icc l r) :
    HasDerivAt (primitive l r f) (f t) t := by
  let w (s : ℝ) := f (max l (min s r))
  have hc : Continuous w := by
    refine continuous_iff_continuousAt.mpr fun s => ?_
    have : max l (min s r) ∈ Icc l r :=
      ⟨le_max_left _ _, max_le (ht.1.trans ht.2) (min_le_right ..)⟩
    exact (hf _ this).comp (f := fun x => max l (min x r)) (x := s)
      (continuous_const.max (continuous_id.min continuous_const)).continuousAt
  have he : w t = f t := by simp only [w, min_eq_left ht.2, max_eq_right ht.1]
  rw [← he]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter ..) hc.continuousAt

/-- Exposure: primitive of 1/distance² (on the arc). -/
@[no_expose] def exposure (T : UArc m d) (i j : ι) : Ul ℝ → Ul ℝ :=
  std primitive T.lo T.hi (pack (fun t => (pd T i j t ^ 2)⁻¹))

lemma exposure_deriv (ht : t ∈ T.I) (h : i ≠ j) :
    UDeriv (exposure T i j) ((pd T i j t ^ 2)⁻¹) t := by
  have hc (u) (hu : u ∈ T.I) :=
    ((pd_cont hu i j).pow 2).inv (pow_ne_zero _ (pd_pos hu h).ne')
  unfold exposure
  transfer [hc, ht]
  intro hc' ht'
  refine ⟨trivial, ?_⟩
  apply primitive_deriv _ ht'
  exact fun _ hu => (hc' _ hu).2

/-- Increase in exposure. -/
def bill (T : UArc m d) (i j : ι) (a b : Ul ℝ) := exposure T i j b - exposure T i j a

lemma bill_symm (T : UArc m d) (i j a b) : bill T i j a b = bill T j i a b := by
  unfold bill exposure
  rw [pd_comm]

lemma bill_mvt (s : Seg T a b) (h : i ≠ j) : ∃ t ∈ Icc a b,
    bill T i j a b = (b - a) * (pd T i j t ^ 2)⁻¹ := by
  obtain ⟨t, ht, he⟩ := umvt_real (exposure T i j) s.le
  exact ⟨t, ht, he (exposure_deriv (s.sub ht) h)⟩

lemma bill_nn (s : Seg T a b) (h : i ≠ j) : 0 ≤ bill T i j a b := by
  obtain ⟨t, ht, he⟩ := bill_mvt s h
  utrop [he, s.nn]

lemma bill_pre (s : Seg T a b) (h : i ≠ j) (ht : t ∈ Icc a b) :
    bill T i j a t ≤ bill T i j a b :=
  sub_le_sub_right (sub_nonneg.mp (bill_nn (s.post ht) h)) _

lemma bill_cont (ht : t ∈ T.I) (h : i ≠ j) (a) :
    UContinuousAt (bill T i j a) t :=
  (exposure_deriv ht h).continuous.sub (.const _)

/-- When distance dominates D plus time-distance from u.
Integrate the resulting inverse square. -/
lemma bill_cone (s : Seg T a b) (h : i ≠ j) {D} (hD : 0 < D) (u : Ul ℝ)
    (hc : ∀ t ∈ Icc a b, D + |t - u| ≼⟦g⟧ pd T i j t) :
    bill T i j a b ≼⟦g⟧ D⁻¹ := by
  let f t := std Real.arctan ((t - u) / D)
  have size (t) : f t ≼₀ 1 := by
    have : |f t| < std (Real.pi / 2) := by
      unfold f; transfer
      rw [abs_lt]
      exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    utrop [this]
  obtain ⟨t, ht, he⟩ := umvt_real_ratio (exposure T i j) f s.le
  have hd : UDeriv f (1 / (1 + ((t - u) / D) ^ 2) * (1 / D)) t := by
    unfold f; transfer
    exact ⟨trivial, (((hasDerivAt_id' _).sub_const _).div_const _).arctan⟩
  utrop <bill> [he (exposure_deriv (s.sub ht) h) hd, hD, hc t ht, size a, size b]

/-! ## From a derivative estimate by reciprocal squares to an increment estimate -/

section
variable {κ : Type*}

private lemma uderiv_sum {f : κ → Ul ℝ → Ul ℝ} {v : κ → Ul ℝ}
    (h : ∀ i, UDeriv (f i) (v i) t) (S : Finset κ) :
    UDeriv (fun t => ∑ i ∈ S, f i t) (∑ i ∈ S, v i) t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .const _
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private lemma multi_mvt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite κ]
    (hab : a ≤ b) (f : Ul ℝ → Ul E) (e e' : κ → Ul ℝ → Ul ℝ)
    (he : ∀ t ∈ Icc a b, ∀ i, UDeriv (e i) (e' i t) t ∧ 0 < e' i t)
    (hf : ∀ t ∈ Icc a b, ∃ v, UDeriv f v t ∧ ∃ i, un v ≼⟦g⟧ e' i t) :
    ∃ i, un (f b - f a) ≼⟦g⟧ e i b - e i a := by
  let := Fintype.ofFinite κ
  let w (t) := ∑ i, e i t
  obtain ⟨t, ht, hm⟩ := umvt f w hab
  obtain ⟨v, hd, i, hi⟩ := hf t ht
  have hi' : e' i t ≤ ∑ j, e' j t :=
    Finset.single_le_sum (fun j _ => (he t ht j).2.le) (Finset.mem_univ i)
  specialize hm hd (uderiv_sum (fun j => (he t ht j).1) _)
  have hd' : un (f b - f a) ≼⟦g⟧ w b - w a := by utrop [hi', hi, hm, (he t ht i).2]
  have : Nonempty κ := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => e i b - e i a
  have hn : 0 ≤ w b - w a :=
    sub_nonneg.mpr (Finset.sum_le_sum fun i _ => ule_of_deriv hab fun t ht =>
      ⟨_, (he t ht i).1, (he t ht i).2.le⟩)
  have hb : w b - w a ≤ std (Fintype.card κ : ℝ) * (e j b - e j a) := by
    have heq : std (Fintype.card κ : ℝ) = (Fintype.card κ : Ul ℝ) := by transfer; rfl
    rw [heq, ← nsmul_eq_mul]
    unfold w
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => hj i
  exact ⟨j, by utrop [hd', hb, hn]⟩

end

/-- Pointwise choose an edge (such as the closest) whose cost controls the derivative.
Then some one edge's bill pays for the whole interval. -/
lemma paid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Seg T a b) (f : Ul ℝ → Ul E)
    (hf : ∀ t ∈ Icc a b, ∃ v, UDeriv f v t ∧
      ∃ z : Edge S, un v ≼⟦g⟧ (pd T z.i z.j t ^ 2)⁻¹) :
    ∃ z : Edge S, un (f b - f a) ≼⟦g⟧ bill T z.i z.j a b := by
  unfold bill
  refine multi_mvt (κ := Edge S) s.le f (fun z => exposure T z.i z.j)
    (fun z t => (pd T z.i z.j t ^ 2)⁻¹) ?_ hf
  exact fun _ ht z => ⟨exposure_deriv (s.sub ht) z.ne,
    by utrop [pd_pos (s.sub ht) z.ne]⟩

lemma closest (hne : Nonempty (Edge S)) (T : UArc m d) (t) :
    ∃ z : Edge S, ∀ i ∈ S, ∀ j ∉ S, pd T z.i z.j t ≤ pd T i j t := by
  obtain ⟨z, hz⟩ := Finite.exists_min (fun z : Edge S => pd T z.i z.j t)
  exact ⟨z, fun i hi j hj => hz ⟨i, j, hi, hj⟩⟩

lemma acc_le (hne : Nonempty (Edge S)) (ht : t ∈ T.I) :
    ∃ z : Edge S, un (acc T S t) ≼₀ (pd T z.i z.j t ^ 2)⁻¹ := by
  obtain ⟨z, hz⟩ := closest hne T t
  have : un (acc T S t) ≤ std m.total / pd T z.i z.j t ^ 2 :=
    T.pos.uc_accel_exact S (pd_pos ht z.ne) hz
  exact ⟨z, by utrop [this]⟩

lemma vel_paid (hne : Nonempty (Edge S)) (s : Seg T a b) :
    ∃ z : Edge S, un (vel T S b - vel T S a) ≼₀ bill T z.i z.j a b :=
  paid s (vel T S) fun _ ht => ⟨_, vel_deriv (s.sub ht) S, acc_le hne (s.sub ht)⟩

/-- Controls across a cut, over an interval. -/
structure Cross (g : Gauge (Ul ℝ)) (T : UArc m d) (S : Finset ι)
    (a b : Ul ℝ) : Prop extends Seg T a b where
  far {t : Ul ℝ} : t ∈ Icc a b → ∀ z : Edge S, 1 ≺⟦g⟧ pd T z.i z.j t
  small (z : Edge S) : bill T z.i z.j a b ≺⟦g⟧ 1

namespace Cross

variable (h : Cross g T S a b)
include h

lemma pre (ht : t ∈ Icc a b) : Cross g T S a t where
  toSeg := h.toSeg.pre ht
  far hu := h.far ⟨hu.1, hu.2.trans ht.2⟩
  small z := by utrop [bill_nn (h.toSeg.pre ht) z.ne, bill_pre h.toSeg z.ne ht, h.small z]

end Cross

/-- Construct cross estimates when all distances are sufficiently large. -/
lemma Cross.of_far (s : Seg T a b)
    (h : ∀ t ∈ Icc a b, ∀ z : Edge S,
      1 ≺⟦g⟧ pd T z.i z.j t ∧ b - a ≼⟦g⟧ pd T z.i z.j t) :
    Cross g T S a b where
  toSeg := s
  far ht z := (h _ ht z).1
  small z := by
    obtain ⟨t, ht, he⟩ := bill_mvt s z.ne
    utrop [he, h t ht z]

/-! ## Pair-energy estimate; also virial estimate under strong separation -/

lemma en_deriv (ht : t ∈ T.I) (S) : UDeriv (en T S) (work T S t) t := by
  transfer [T.derivAt ht, T.ordinary ht]
  exact fun hd ho => ⟨trivial, T.pos.hasDerivAt_cH S hd ho⟩

/-- Derivative estimate for pair energy. At large pair diameter the
energy bound controls relative speed. At small diameter we control
the product of diameter with speed, and use the tidal gain. -/
lemma work_paid (ht : t ∈ T.I) (hs : S.card = 2) (hne : Nonempty (Edge S))
    (hf : ∀ z : Edge S, 1 ≺⟦g⟧ pd T z.i z.j t) (hb : en T S t ≼⟦g⟧ 1) :
    ∃ z : Edge S, un (work T S t) ≼⟦g⟧ (pd T z.i z.j t ^ 2)⁻¹ := by
  obtain ⟨z, hz⟩ := closest hne T t
  let r := pd T z.i z.j t
  have hp : 0 < r := pd_pos ht z.ne
  change ∀ i ∈ S, ∀ j ∉ S, r ≤ pd T i j t at hz
  refine ⟨z, ?_⟩
  by_cases hd : 1 ≼⟦g⟧ diam T S t
  · have hv : vdiam T S t ≼⟦g⟧ 1 := by
      utrop [hb, hd, pot_pair T t hs, en_eq T S t]
    have : |work T S t| ≤ std (m.weight S) * vdiam T S t * (std m.total / r ^ 2) := by
      transfer [hp, hz]
      exact T.pos.abs_work_le
    utrop [this, hv]
  · have hv : vdiam T S t * diam T S t ≼⟦g⟧ 1 := by
      utrop [hb, hd, pot_pair T t hs, en_eq T S t]
    have : |work T S t| ≤ std (m.weight S) * vdiam T S t *
        (4 * std m.total * diam T S t / r ^ 3) := by
      transfer [hp, hz]
      exact T.pos.abs_work_tidal
    utrop [this, hv, hf z]

lemma Cross.energy (h : Cross g T S a b) (hs : S.card = 2)
    (hne : Nonempty (Edge S)) (ha : en T S a ≼⟦g⟧ 1) :
    en T S b - en T S a ≺⟦g⟧ 1 := by
  let f t := un (en T S t - en T S a)
  have hc (t) (ht : t ∈ Icc a b) : UContinuousAt f t :=
    ((en_deriv (h.sub ht) S).sub_const _).continuous.un
  have h0 : f a ≤ 1 := by simp only [f, sub_self, un_zero, zero_le_one]
  obtain ⟨u, hu, hw, he⟩ := (Fence.le hc (fun _ _ => .const 1)).stop h.le h0
  have k := h.pre hu
  have hp : ∃ z : Edge S, f u ≼⟦g⟧ bill T z.i z.j a u := by
    refine paid k.toSeg (en T S) fun t ht => ?_
    exact ⟨_, en_deriv (k.sub ht) S,
      work_paid (k.sub ht) hs hne (k.far ht) (by utrop [hw t ht, ha])⟩
  obtain ⟨z, hz⟩ := hp
  rw [← he (by utrop [hz, k.small z])]
  utrop [hz, k.small z]

lemma vir_deriv (ht : t ∈ T.I) (hne : Nonempty (Edge S))
    (hf : ∀ z : Edge S, 1 ≺⟦g⟧ pd T z.i z.j t)
    (hd : diam T S t ≼⟦g⟧ 1) :
    ∃ w, w ≺⟦g⟧ 1 ∧ UDeriv (vir T S) (2 * en T S t + pot T S t + w) t := by
  let w := std (fun q : Config ι d => m.work S (q, q)) (T.q t)
  obtain ⟨z, hz⟩ := closest hne T t
  have hw : |w| ≤ std (m.weight S) * diam T S t * (std m.total / pd T z.i z.j t ^ 2) := by
    unfold w
    transfer [pd_pos ht z.ne, hz]
    intro hp h
    refine T.pos.abs_work_le hp ?_
    exact h
  refine ⟨w, by utrop [hw, hf z, hd], ?_⟩
  rw [en_eq, mul_sub, two_mul (pot T S t), ← sub_sub, sub_add_cancel]
  unfold w
  transfer [T.derivAt ht]
  exact fun h => ⟨trivial, T.pos.hasDerivAt_cVir S h⟩

/-! ## Set-up for sailing -/

/-- Core reserve: when the core is a pair, energy is near zero
(in ordinary terms) and its negative part still closer to zero. -/
def Cool (c : Context) (T : UArc m d) (O : Outer ι) (t : Ul ℝ) : Prop :=
  O.core.card = 2 → en T O.core t ≺₀ 1 ∧ max (-en T O.core t) 0 ≺⟦c.f⟧ 1

/-- Receding outer cells; core reserve. -/
structure Kick (c : Context) (T : UArc m d) (O : Outer ι) (a : Ul ℝ) : Prop where
  centered : T.Centered
  energy : T.energy ≺⟦c.g⟧ 1
  unit : O.f.speed T a ≍⟦c.f⟧ 1
  spaced : c.X ≼₀ O.f.gap T a
  radial : 0 ≤ O.f.dot T a
  thin : O.f.Thin T a c.f
  cool : Cool c T O a

/-- Stability (endpoint statement). -/
structure Stable (c : Context) (T : UArc m d) (O : Outer ι) (a b : Ul ℝ) : Prop where
  drift (k : Bool) : O.f.drift T k a b ≺⟦c.f⟧ 1
  thin : O.f.Thin T b c.f
  cool : Cool c T O b

/-- Stability throughout. -/
structure Cruise (c : Context) (T : UArc m d) (O : Outer ι) (a b : Ul ℝ) : Prop
    extends Kick c T O a, Seg T a b where
  stable_on {t : Ul ℝ} : t ∈ Icc a b → Stable c T O a t

/-- Regime of good cross estimates. -/
structure Sail (c : Context) (T : UArc m d) (O : Outer ι) (a b : Ul ℝ) : Prop
    extends Kick c T O a, Cross c.f T O.core a b

/-! ## Consequences of velocity stability -/

lemma Stable.trans (h : Stable c T O a t) (k : Stable c T O t b) : Stable c T O a b :=
  ⟨(fun i => by vtrop [h.drift i, k.drift i]), k.thin, k.cool⟩

lemma Kick.clear (h : Kick c T O a) : O.f.Clear T a := h.thin.clear (by utrop [h.spaced])

namespace Cruise
variable (h : Cruise c T O a b)
include h

lemma pre (ht : t ∈ Icc a b) : Cruise c T O a t where
  toKick := h.toKick
  toSeg := h.toSeg.pre ht
  stable_on hu := h.stable_on ⟨hu.1, hu.2.trans ht.2⟩

lemma stable : Stable c T O a b := h.stable_on h.finish

lemma rel : un (O.f.z T b - O.f.z T a) ≺⟦c.f⟧ 1 := by
  vtrop <Fork.z> [h.stable.drift true, h.stable.drift false]

lemma speed : O.f.speed T b ≍₀ O.f.speed T a := by utrop [h.rel, h.unit]

private lemma travel :
    un (O.f.y T b - (O.f.y T a + (b - a) • O.f.z T a)) ≺₀
      O.f.gap T a + (b - a) * O.f.speed T a := by
  obtain ⟨t, ht, he⟩ := O.f.secant h.toSeg (O.f.z T a)
  rw [← sub_sub]
  utrop [he, (h.pre ht).rel, h.nn, h.spaced, h.unit]

lemma gap : O.f.gap T b ≍₀ O.f.gap T a + (b - a) * O.f.speed T a := by
  utrop [h.travel, recede h.radial h.nn]

lemma clear_end : O.f.Clear T b :=
  h.stable.thin.clear (by utrop [h.gap, h.spaced, h.nn])

lemma expansion : (b - a) * O.f.speed T a ≼₀ T.R b := by
  utrop [h.gap, h.nn, O.f.gap_radius h.centered h.right]

/-- Eventually receding (immediate if starting very radial). -/
lemma outward (hbig : O.f.gap T a * O.f.speed T a ≼₀
    O.f.dot T a + (b - a) * O.f.speed T a ^ 2) :
    0 < O.f.dot T b ∧ O.f.dot T b ≍₀ O.f.gap T b * O.f.speed T a := by
  let y := O.f.y T a + (b - a) • O.f.z T a
  have hy : un (O.f.y T b - y) ≺₀ O.f.gap T b := by
    utrop [h.travel, h.gap]
  have hd := dot_free (O.f.y T a) (O.f.z T a) (b - a)
  have hp : 0 < inn y (O.f.z T a) ∧ inn y (O.f.z T a) ≍₀ O.f.gap T b * O.f.speed T a := by
    utrop [hd, hbig, h.gap, h.radial, h.nn, h.spaced, h.unit]
  utrop [dot_delta y (O.f.z T a) (O.f.y T b) (O.f.z T b),
    hp, hy, h.rel, h.unit]

end Cruise

/-! ## The sailing estimate -/

namespace Sail
variable (h : Sail c T O a b)
include h

lemma pre (ht : t ∈ Icc a b) : Sail c T O a t :=
  ⟨h.toKick, h.toCross.pre ht⟩

private lemma reserve : Cool c T O b := by
  intro hs
  have he := h.toCross.energy hs O.edges (by utrop [h.cool hs])
  utrop [he, h.cool hs]

/-- The bootstrap uses a linear barrier on distances between the outer cells.
As long as they stay on or above it the velocities are steady, the cells
thin, the core amenable to splitting. -/
private lemma sustain
    (hb : ∀ t ∈ Icc a b, ∀ k, ∀ i ∈ O.f.cell k, ∀ j ∈ O.f.cell (!k),
      O.f.gap T a + (t - a) ≼⟦c.f⟧ pd T i j t) :
    Stable c T O a b ∧ Splittable c.f T O.core b := by
  -- Drift bound: the bill toward the core is already paid;
  -- we pay toward the other outer cell by linear growth.
  have drift (k) : O.f.drift T k a b ≺⟦c.f⟧ 1 := by
    obtain ⟨z, hz⟩ := vel_paid (O.f.edges k) h.toSeg
    by_cases hj : z.j ∈ O.core
    · rw [bill_symm] at hz
      utrop [hz, h.small ⟨z.j, z.i, hj, O.not_core (O.f.sub k z.hi)⟩]
    have hz' : bill T z.i z.j a b ≼⟦c.f⟧ (O.f.gap T a)⁻¹ :=
      bill_cone h.toSeg z.ne (by utrop [h.spaced]) a fun t ht => by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
        exact hb t ht k _ z.hi _ (O.f.other (O.out hj) z.hj)
    utrop [hz, hz', h.spaced]
  have energy : en T Finset.univ b ≺⟦c.f⟧ 1 := by
    rw [en_univ h.centered h.right]; utrop [h.energy]
  have cost : O.f.cost T b ≺⟦c.f⟧ 1 := by
    obtain ⟨i, hi, j, hj, hp⟩ := O.f.cost_at h.right
    utrop [hp, hb _ h.finish false _ hi _ hj, h.spaced, h.nn]
  obtain ⟨thin, paid⟩ := O.tighten energy (O.root_small h.right (h.far h.finish)) cost
    (by vtrop <Fork.z> [drift true, drift false, h.unit]) (fun hs => (h.reserve hs).2)
  exact ⟨⟨drift, thin, h.reserve⟩, O.split h.right paid⟩

private lemma sustain_full : Cruise c T O a b ∧ Splittable c.f T O.core b := by
  let f t := (O.f.gap T a + (t - a) * O.f.speed T a) / c.B
  have hf (t) (_ : t ∈ Icc a b) : UContinuousAt f t :=
    ((UContinuousAt.const _).add ((UContinuousAt.id.sub (.const _)).mul (.const _))).div
      (.const _) c.B_pos.ne'
  have hfence := Fence.all fun k =>
    Fence.all fun i => Fence.all fun (_ : i ∈ O.f.cell k) =>
    Fence.all fun j => Fence.all fun (_ : j ∈ O.f.cell (!k)) =>
    Fence.le hf (fun _ ht => pd_cont (h.sub ht) i j)
  have start k i (hi : i ∈ O.f.cell k) j (hj : j ∈ O.f.cell (!k)) :
      f a ≤ pd T i j a := by
    simp only [f, sub_self, zero_mul, add_zero]
    utrop [h.clear.between hi hj, h.spaced]
  obtain ⟨u, hu, hw, he⟩ := hfence.stop h.le start
  have p := h.pre hu
  have r t (ht : t ∈ Icc a u) := (p.pre ht).sustain (fun v hv k i hi j hj => by
    utrop [hw v ⟨hv.1, hv.2.trans ht.2⟩ k i hi j hj, hv, h.unit])
  have cse : Cruise c T O a u := ⟨p.toKick, p.toSeg, fun ht => (r _ ht).1⟩
  obtain rfl := he (fun k i hi j hj => by
    utrop [cse.clear_end.between hi hj, cse.gap, hu, h.spaced])
  exact ⟨cse, (r _ p.finish).2⟩

lemma cruise : Cruise c T O a b := h.sustain_full.1
lemma split : Splittable c.f T O.core b := h.sustain_full.2

end Sail

/-! ## Alignment -/

lemma Context.log_bound (c : Context) {r : Ul ℝ} (hr : 1 ≤ r) (h : r ≼⟦c.f⟧ c.L) :
    log r ≼⟦c.g⟧ 1 := by
  have hp : r ≤ c.L ^ 2 := by utrop [hr, h]
  have : 0 ≤ log r ∧ log r ≤ 2 * log c.L := by
    transfer [hr, hp]
    intro hlo hhi
    refine ⟨Real.log_nonneg hlo, ?_⟩
    have hlog := Real.log_le_log (zero_lt_one.trans_le hlo) hhi
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog
  utrop [this, c.log_le]

namespace Sail
variable (h : Sail c T O a b)
include h

private lemma cell_acc (hd : b - a ≼⟦c.f⟧ c.L)
    (hc : ∀ z : Edge O.core, c.L ≼⟦c.f⟧ pd T z.i z.j b) (k) :
    un (acc T (O.f.cell k) b) * (1 + (b - a)) ^ 2 ≼⟦c.f⟧ 1 := by
  obtain ⟨z, hz⟩ := acc_le (O.f.edges k) h.right
  by_cases hj : z.j ∈ O.core
  · vtrop [hz, hd, hc ⟨z.j, z.i, hj, O.not_core (O.f.sub k z.hi)⟩]
  have hgap : 1 + (b - a) ≼⟦c.f⟧ O.f.gap T b := by
    utrop [h.cruise.gap, h.unit, h.spaced, h.nn]
  utrop [hgap, hz, h.cruise.clear_end.between z.hi (O.f.other (O.out hj) z.hj)]

/-- With all cross distances of horizon size and small initial outer spacing,
integrate to obtain the sharper (subpower) alignment error, for the late-cut
version of free flight. -/
lemma alignment (hd : b - a ≼⟦c.f⟧ c.L)
    (hc : ∀ t ∈ Icc a b, ∀ z : Edge O.core, c.L ≼⟦c.f⟧ pd T z.i z.j t)
    (hi : O.f.gap T a ≼⟦c.g⟧ 1) :
    un (O.f.y T b - (b - a) • O.f.z T b) ≼⟦c.g⟧ 1 := by
  -- Logarithmic integral of time * acceleration
  let F t := O.f.y T t - (t - a) • O.f.z T t
  let G (t : Ul ℝ) := log (1 + (t - a))
  obtain ⟨t, ht, hm⟩ := umvt F G h.le
  let A := acc T (O.f.cell true) t - acc T (O.f.cell false) t
  have hF : UDeriv F (-((t - a) • A)) t :=
    ((O.f.deriv_y (h.sub ht)).sub
      ((UDeriv.id.sub_const a).smul (O.f.deriv_z (h.sub ht)))).congr
        (by rw [one_smul, add_comm, ← sub_sub, sub_self, zero_sub])
  have hG : UDeriv G (1 / (1 + (t - a))) t :=
    (((UDeriv.const 1).add (UDeriv.id.sub_const a)).congr (zero_add _)).log (by utrop [ht])
  have hacc : un A * (1 + (t - a)) ^ 2 ≼⟦c.f⟧ 1 := by
    have ha := (h.pre ht).cell_acc (by utrop [hd, ht]) (hc t ht)
    utrop [ha true, ha false]
  have hg (u) (hu : u ∈ Icc a b) : G u ≼⟦c.g⟧ 1 :=
    c.log_bound (le_add_of_nonneg_right (sub_nonneg.mpr hu.1)) (by utrop [hd, hu])
  have hdif : un (F b - F a) ≼⟦c.g⟧ 1 := by
    utrop [hm hF hG, hacc, ht, hg a h.start, hg b h.finish]
  have he : F a = O.f.y T a := by simp only [F, sub_self, zero_smul, sub_zero]
  rw [he] at hdif
  utrop [hi, hdif]

end Sail

/-! ## Tools for separated subsets and their velocities -/

variable {G : Finset ι} {D : Ul ℝ}

/-- Proxy displacement bound from Paper I planar argument. -/
lemma particle_move (s : Seg T a b) (hp : 0 < D) (hi : i ∈ G) (w) :
    ∃ t ∈ Icc a b, ∃ S, USepIn (T.q t) D G S ∧
      un (pos T i b - pos T i a - (b - a) • w) ≼₀ D + (b - a) * un (vel T S t - w) :=
  Kinematic.moveIn T s.left s.right s.le hp hi w

lemma proper_sep (hs : USepIn (T.q t) D G S) (hne : S ≠ G) : D ≤ diam T G t := by
  obtain ⟨⟨i, hi⟩, hsub, hd⟩ := hs
  obtain ⟨j, hj, hj'⟩ := Finset.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  exact (hd i hi j hj hj').trans (pd_le T t (hsub hi) hj)

namespace Fork

lemma max_vel (F : Fork G) (T : UArc m d) (t) (w : Ul (V d)) :
    ∃ k, un (vel T G t - w) ≼₀ un (F.v T k t - w) := by
  obtain ⟨k, hk⟩ := Finite.exists_max fun k => un (F.v T k t - w)
  have hv : F.speed T t ≼₀ un (F.v T k t - w) := by
    vtrop <z> [hk true, hk false]
  have hd : un (F.v T k t - vel T G t) ≼₀ F.speed T t := by
    rw [F.v_rel]; utrop
  exact ⟨k, by vtrop [hv, hd]⟩

lemma max_speed (F : Fork G) (T : UArc m d) (t) :
    ∃ k, un (vel T G t) ≼₀ un (F.v T k t) := by
  simpa only [sub_zero] using F.max_vel T t 0

lemma descend (F : Fork G) (hs : USepIn (T.q t) D G S) (w : Ul (V d)) :
    ∃ k A, USepIn (T.q t) D (F.cell k) A ∧
      un (vel T S t - w) ≼₀ un (vel T A t - w) := by
  classical
  obtain ⟨hn, hsub, hd⟩ := hs
  by_cases hw : ∃ k, S ⊆ F.cell k
  · obtain ⟨k, hk⟩ := hw
    exact ⟨k, S, ⟨hn, hk, fun i hi j hj => hd i hi j (F.sub k hj)⟩, by utrop⟩
  have ne (k) : (S ∩ F.cell (!k)).Nonempty := by
    obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp (not_exists.mp hw k)
    exact ⟨i, Finset.mem_inter.mpr ⟨hi, F.other (hsub hi) hi'⟩⟩
  let P : Fork S :=
    { cell := fun k => S ∩ F.cell k
      ne := by rintro (_ | _); exact ne true; exact ne false
      disj := F.disj.mono Finset.inter_subset_right Finset.inter_subset_right
      union := by
        intro i
        rw [Finset.mem_inter, Finset.mem_inter, ← and_or_left, ← F.union]
        exact (and_iff_left_of_imp (fun hi => hsub hi)).symm }
  obtain ⟨k, hk⟩ := P.max_vel T t w
  refine ⟨k, _, ⟨P.ne k, Finset.inter_subset_right, ?_⟩, hk⟩
  exact fun i hi j hj hj' => hd i (P.sub k hi) j (F.sub k hj)
    (fun h => hj' (Finset.mem_inter.mpr ⟨h, hj⟩))

lemma descend_zero (F : Fork G) (hs : USepIn (T.q t) D G S) :
    ∃ k A, USepIn (T.q t) D (F.cell k) A ∧ un (vel T S t) ≼₀ un (vel T A t) := by
  simpa only [sub_zero] using F.descend hs 0

lemma sep_vel (F : Fork G) (hs : USepIn (T.q t) D G S)
    (h : ∀ k, F.width T k t < D) :
    un (vel T S t - vel T G t) ≼₀ F.speed T t := by
  obtain ⟨k, A, ha, hv⟩ := F.descend hs (vel T G t)
  have : A = F.cell k :=
    of_not_not fun hn => (h k).not_ge (proper_sep ha hn)
  subst A
  change _ ≼₀ un (F.v T k t - _) at hv
  rw [F.v_rel] at hv
  utrop [hv]

end Fork

lemma pair_sep_vel (hs : USepIn (T.q t) D G S) (hg : G.card = 2)
    (hp : 0 < D) (hd : 1 ≺₀ D) (he : en T G t ≺₀ 1) :
    un (vel T S t - vel T G t) ≺₀ 1 := by
  rcases eq_or_ne S G with rfl | hne
  · rw [sub_self, un_zero]; utrop
  have hdiam := proper_sep hs hne
  obtain ⟨F⟩ := Fork.exists_fork hg.ge
  have hv := F.sep_vel hs (fun k => (F.width_pair T t hg k).trans_lt hp)
  utrop [hdiam, hd, hp, hv, he, en_eq T G t, pot_pair T t hg, F.speed_bound T t]

/-! ## CM velocity estimates -/

namespace Outer
variable (O : Outer ι)

lemma v_cell (hc : T.Centered) (ht : t ∈ T.I) (k) :
    vel T (O.root.cell k) t = O.root.coeff T k • O.root.z T t := by
  simpa only [Fork.v, vel_univ hc ht, sub_zero] using O.root.v_rel T t k

lemma v_cmp (hc : T.Centered) (ht : t ∈ T.I) :
    un (vel T O.outer t) ≍₀ un (vel T O.core t) := by
  rw [O.v_cell hc ht false, O.v_cell hc ht true]
  utrop

lemma drift_cmp (hc : T.Centered) (ha : a ∈ T.I) (hb : b ∈ T.I) :
    un (vel T O.outer b - vel T O.outer a) ≍₀ un (vel T O.core b - vel T O.core a) := by
  rw [O.v_cell hc hb false, O.v_cell hc ha false,
    O.v_cell hc hb true, O.v_cell hc ha true, ← smul_sub, ← smul_sub]
  utrop

end Outer

lemma Cruise.core_drift (h : Cruise c T O a b) :
    un (vel T O.core b - vel T O.core a) ≺⟦c.f⟧ 1 := by
  have he : (O.f.v T true b - O.f.v T true a) - (vel T O.outer b - vel T O.outer a)
      = O.f.coeff T true • (O.f.z T b - O.f.z T a) := by
    rw [sub_sub_sub_comm]
    rw [O.f.v_rel, O.f.v_rel, smul_sub]
  utrop [h.stable.drift true, h.rel, congrArg un he, O.drift_cmp h.centered h.left h.right]

/-- Additional hypotheses at the launch (for the forward conclusion). -/
structure Rest (T : UArc m d) (O : Outer ι) (a : Ul ℝ) : Prop where
  slow : un (vel T O.core a) ≺₀ 1
  bounded : O.f.speed T a ≼₀ 1

/-- Extra conclusion in case the core's a triple. For the forward
flight, we'll actually only need this case with straight flight. -/
def Calm (c : Context) (T : UArc m d) (O : Outer ι) (b : Ul ℝ) : Prop :=
  O.core.card = 3 → ∃ P : Fork O.core, P.Thin T b c.f ∧ P.speed T b ≺₀ 1

namespace Cruise
variable (h : Cruise c T O a b) (r : Rest T O a)
include h r

lemma slow : un (vel T O.core b) ≺₀ 1 := by
  utrop [h.core_drift, r.slow]

lemma core_ceiling (hk : Calm c T O b) (hs : USepIn (T.q b) (c.X / c.B) O.core S) :
    un (vel T S b) ≺₀ 1 := by
  rcases O.alt with ⟨_, he⟩ | ⟨_, he⟩
  · obtain ⟨P, hp, hv⟩ := hk he
    utrop [P.sep_vel hs (fun k => by utrop [hp k]), hv, h.slow r]
  · utrop [pair_sep_vel hs he (by utrop) (by utrop) (h.stable.cool he).1, h.slow r]

/-- Velocity conclusions for all separated subsets. -/
lemma ceiling (hk : Calm c T O b) (hs : USep (T.q b) (c.X / c.B) S) :
    un (vel T S b) ≼₀ 1 ∧ (O.f.speed T a ≺₀ 1 → un (vel T S b) ≺₀ 1) := by
  have hs' : USepIn (T.q b) (c.X / c.B) Finset.univ S :=
    ⟨hs.1, Finset.subset_univ S, fun i hi j _ => hs.2 i hi j⟩
  obtain ⟨k, A, ha, hv⟩ := O.root.descend_zero hs'
  cases k
  · have hp := O.f.sep_vel ha (fun k => by utrop [h.stable.thin k])
    utrop [hp, hv, h.speed, r.bounded, h.slow r, O.v_cmp h.centered h.right]
  · utrop [hv, h.core_ceiling r hk ha]

end Cruise

/-! ## Extension past the horizon (SE.6)

This is needed only in the case of a noninfinitesimal launch speed and a
pair core. We go to a point within the horizon, but many launch radii
*in ordinary comparison* out. Cruise to such a point (and beyond)
implies a linear lower bound for cross distances (`Cruise.far`);
in turn this allows us to sail from such a point (`Cruise.cone`).
-/

namespace Cruise

lemma trans (h : Cruise c T O a u) (k : Cruise c T O u b) : Cruise c T O a b where
  toKick := h.toKick
  toSeg := ⟨h.left, k.right, h.le.trans k.le⟩
  stable_on {t} ht :=
    match le_total t u with
    | .inl ht' => h.stable_on ⟨ht.1, ht'⟩
    | .inr ht' => h.stable.trans (k.stable_on ⟨ht', ht.2⟩)

section
variable (h : Cruise c T O a b) (r : Rest T O a)
  (hv : 1 ≼₀ O.f.speed T a) (hs : O.core.card = 2)
  (hl : T.R a ≺₀ b - a) (hd : c.X ≺⟦c.f⟧ b - a)
include h r hv hl

private lemma long_gap : O.f.gap T b ≍₀ b - a := by
  utrop [h.gap, hl, h.nn, hv, r.bounded, O.f.gap_radius h.centered h.left]

include hd

private lemma restart : Kick c T O b := by
  exact {
    centered := h.centered
    energy := h.energy
    unit := by utrop [h.unit, h.speed]
    spaced := by utrop [h.long_gap r hv hl, hd]
    radial := (h.outward (by
      utrop [hv, r.bounded, h.radial, hl, h.nn, O.f.gap_radius h.centered h.left])).1.le
    thin := h.stable.thin
    cool := h.stable.cool
  }

include hs

private lemma far (z : Edge O.core) : pd T z.i z.j b ≍₀ b - a := by
  -- Core particle stays near the origin on this scale.
  have hi : un (pos T z.i b) ≺₀ b - a := by
    obtain ⟨t, ht, S, hS, hm⟩ := particle_move h.toSeg (show 0 < c.X / c.B by utrop) z.hi 0
    have hk : Calm c T O t := fun he => by omega
    utrop [hm, (h.pre ht).core_ceiling r hk hS, pos_le h.centered h.left z.i, hd, hl]
  -- Outer CM likewise.
  have hm : un (loc T O.outer b) ≺₀ b - a := by
    obtain ⟨t, ht, he⟩ := loc_secant h.toSeg O.outer 0
    utrop [he, (h.pre ht).slow r, O.v_cmp h.centered (h.sub ht),
      loc_le_R h.centered h.left O.f.nonempty, hl]
  -- But outer cells are far from the origin.
  obtain ⟨k, hk⟩ := O.f.cover (O.out z.hj)
  have hx : un (O.f.x T k b) ≍₀ b - a := by
    utrop [hm, congrArg un (O.f.x_rel T b k), h.long_gap r hv hl]
  utrop [hi, hx, loc_le T b hk, h.clear_end k, h.long_gap r hv hl]

private lemma enforce (z : Edge O.core) : (b - a) / c.B < pd T z.i z.j b := by
  utrop [h.far r hv hs hl hd z, hd]

/-- Start the cone bootstrap. -/
private lemma cone (s : Seg T b u) : Cruise c T O a u := by
  have hf := Fence.all fun z : Edge O.core =>
    Fence.le (fun _ _ =>
      (UContinuousAt.id.sub (.const a)).div (.const c.B) c.B_pos.ne')
      (fun _ ht => pd_cont (s.sub ht) z.i z.j)
  obtain ⟨t, ht, hw, hend⟩ := hf.stop s.le (fun z => (h.enforce r hv hs hl hd z).le)
  have hc (z : Edge O.core) (x) (hx : x ∈ Icc b t) :
      (b - a) + |x - b| ≼⟦c.f⟧ pd T z.i z.j x := by
    utrop [hw x hx z, show b ∈ Icc a x from ⟨h.le, hx.1⟩]
  have hsail : Sail c T O b t :=
    ⟨h.restart r hv hl hd, {
      toSeg := s.pre ht
      far hx z := by utrop [hc z _ hx, hd, hx, h.nn]
      small z := by
        have hp : 0 < b - a := by utrop [hd, h.nn]
        utrop [bill_cone (s.pre ht) z.ne hp b (hc z), hd]
    }⟩
  have res := h.trans hsail.cruise
  have hb : b ∈ Icc a t := ⟨h.le, ht.1⟩
  have he := hend (res.enforce r hv hs (by utrop [hb, hl]) (by utrop [hb, hd]))
  exact he ▸ res

end

/-- Extend stability past horizon. -/
lemma extend (r : Rest T O a) (hv : 1 ≼₀ O.f.speed T a)
    (hs : O.core.card = 2) (hr : T.R a ≍⟦c.f⟧ c.L) (s : Seg T a b)
    (through : ∀ t ∈ Icc a b, t - a ≼⟦c.f⟧ c.L → Cruise c T O a t) :
    Cruise c T O a b := by
  by_cases hd : b - a ≼⟦c.f⟧ c.L
  · exact through b s.finish hd
  let t := c.B * T.R a + a
  have he : t - a = c.B * T.R a := add_sub_cancel_right ..
  have ht : t ∈ Icc a b :=
    ⟨sub_nonneg.mp (by utrop [he]), (le_sub_iff_add_le).mp (by utrop [hr, hd, s.nn])⟩
  exact (through t ht (by utrop [hr, he])).cone r hv hs
    (by utrop [hr, he]) (by utrop [hr, he]) (s.post ht)

end Cruise
end OAI.MathematicalPhysics.NewtonianGravity.One.SE
