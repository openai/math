module

public import Mathlib.RingTheory.PowerSeries.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Word
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# A calculus for coefficient estimates

In the radial power series, multiply coefficient bounds by
`W^k w(k) / (k+1)^m`, where w is a basic summable sequence. Derivative losses
and gains are tracked as steps in m.

We need to keep track of largeness/smallness through the impulses, with
different bounds for different coefficient ranges. We encode the
possible sizes as a few `Tone`s (whose order is uniform), and simple
piecewise-constant profiles assigning one of these to each k. In a Cauchy
product, if the sizes multiply favorably, the basic sequences also convolve
favorably; one can check the former condition once for all using a finite
calculation (here often just `rfl` to the kernel).

`Fine` puts this together with bandwidth estimates linear in k, working
up to constants uniform over whole families of estimates. In particular
the constants can be uniform even as the depth of derivatives tracked
by the tests increases.

Navigation:

* `Spot` bundles a point, budget, and a small parameter η. We will
  eventually take η to be a large fixed multiple of κ.
* `Ink` is the range-dependent profile, with `.mix` checking Cauchy
  product compatibility and `.cap` including also the geometric and
  summable factors.
* `Coat`: literal estimates at a spot.
* `Fine`, `FineR`, `FineB`: uniform estimates with the constants left
  implicit, also for angular tensors.
* `Palette` and following: applying this calculus to the hierarchy.
  The estimates are organized around (a) the angular derivative losses,
  (b) a critical growth allowed at very low orders, and (c) improved
  estimates using Killing cancellations. For (c), for instance, one can
  allow a term of size √s while still bounding its symmetric derivative
  by just s.
* `Coat.clock`: Time-primitive gain (using the word calculus). This
  gain will ultimately allow the bootstrap to close.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Series

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped RealArith
open Set Filter
open scoped Topology ContDiff
open scoped FastInstances

/-! ## Summable weights -/

def w (k : ℕ) := 1 / ((k + 1 : ℝ) * (k + 2))
def weight (m k : ℕ) := w k / (k + 1 : ℝ) ^ m

variable {i j k n m : ℕ}

lemma w_pos (k) : 0 < w k := by unfold w; positivity
lemma succ_one (k : ℕ) : (1 : ℝ) ≤ k + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)

lemma weight_pos (m k) : 0 < weight m k :=
  div_pos (w_pos k) (pow_pos (by positivity) _)

lemma weight_anti (h : m ≤ n) (k) : weight n k ≤ weight m k :=
  div_le_div_of_nonneg_left (w_pos k).le (by positivity)
    (pow_le_pow_right₀ (succ_one _) h)

lemma weight_le (m k) : weight m k ≤ 1 :=
  (div_le_self (w_pos k).le (one_le_pow₀ (succ_one _))).trans
    (div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le (succ_one _) (by
      rarith [Nat.cast_nonneg (α := ℝ) k])))

lemma weight_succ (m k) : weight (m + 1) k * (k + 1) = weight m k := by
  unfold weight
  rw [pow_succ]
  field_simp

lemma w_sum (n : ℕ) : ∑ i ∈ Finset.range n, w i ≤ 1 := by
  suffices ∑ i ∈ Finset.range n, w i = 1 - 1 / (n + 1) by
    rw [this]
    exact sub_le_self _ (by positivity)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, w, Nat.cast_succ,
      show (n : ℝ) + 1 + 1 = n + 2 by ring]
    field_simp
    ring

lemma w_mul (i j) : w i * w j ≤ w (i + j) * (2 * (w i + w j)) := by
  unfold w
  rw [Nat.cast_add]
  field_simp
  rarith [sq_nonneg ((i : ℝ) - j), Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]

def leak (i j) := 2 * (w i + w j)

lemma leak_nn (i j) : 0 ≤ leak i j :=
  mul_nonneg (by norm_num) (add_nonneg (w_pos i).le (w_pos j).le)

lemma leak_sum (k) : ∑ r ∈ Finset.antidiagonal k, leak r.1 r.2 ≤ 4 := by
  have h : ∑ r ∈ Finset.antidiagonal k, w r.1 ≤ 1 := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact w_sum _
  have h' : ∑ r ∈ Finset.antidiagonal k, w r.2 ≤ 1 := by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    exact h
  unfold leak
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rarith [h, h']

lemma weight_mul (m i j) :
    weight m i * weight m j ≤ weight m (i + j) * leak i j := by
  unfold weight
  rw [div_mul_div_comm, ← mul_pow, div_mul_eq_mul_div]
  apply div_le_div₀
  · exact mul_nonneg (w_pos _).le (leak_nn _ _)
  · exact w_mul i j
  · positivity
  · apply pow_le_pow_left₀ (by positivity)
    rw [Nat.cast_add]
    rarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg j)]

/-! ## Impulse-sensitive sizes -/

structure Spot where
  b : Budget
  x : X
  x0 : 0 ≤ x.u
  ok : b.Ok x.u
  /-- Allow a multiple of κ. -/
  η : ℝ
  lo : b.κ ≤ η
  hi : η ≤ 1

namespace Spot

variable (p : Spot)

abbrev test := p.b.test p.x.u
abbrev s := p.b.s p.x.u
abbrev W := p.b.W p.x.u

lemma endpt : p.b.OkAt p.x.u := p.ok.endpt p.x0
lemma W_one : 1 ≤ p.W := p.ok.one_le p.x0
lemma W_nn : 0 ≤ p.W := zero_le_one.trans p.W_one
lemma W_le : p.W ≤ 9 / 8 := p.ok.le p.x0

/-- A larger scale allowed for j (spin). -/
def root := Real.sqrt p.s
/-- Impulsive size (of news). -/
def high := max 1 (p.b.a p.x.u)
/-- A finer size allowed at higher orders. Even hit with news, costs at most s. -/
def fine := min (p.η * p.s) (p.s / p.high)

lemma eta_nn : 0 ≤ p.η := p.ok.pos.le.trans p.lo
lemma κ_le : p.b.κ ≤ 1 := p.lo.trans p.hi
lemma s_nn : 0 ≤ p.s := p.ok.s_nn p.x0
lemma root_nn : 0 ≤ p.root := Real.sqrt_nonneg _
lemma root_le : p.root ≤ p.b.κ :=
  (Real.sqrt_le_iff).mpr ⟨p.ok.pos.le, p.endpt.small⟩
lemma root_one : p.root ≤ 1 := p.root_le.trans p.κ_le
lemma root_sq : p.root * p.root = p.s := Real.mul_self_sqrt p.s_nn
lemma s_root : p.s ≤ p.root := p.root_sq ▸ mul_le_of_le_one_right p.root_nn p.root_one
lemma s_one : p.s ≤ 1 := p.s_root.trans p.root_one
lemma s_k : p.s ≤ p.b.κ := p.s_root.trans p.root_le
lemma high_one : 1 ≤ p.high := le_max_left ..
lemma high_pos : 0 < p.high := one_pos.trans_le p.high_one

lemma s_high : p.s * p.high ≤ 1 := by
  rw [mul_comm, high]
  rcases max_choice 1 (p.b.a p.x.u) with h | h
  · rw [h, one_mul]; exact p.s_one
  · rw [h]; exact p.endpt.cross

lemma high_le : p.high ≤ p.b.ℓ p.x.u :=
  max_le p.endpt.ℓ p.endpt.news.2

lemma fine_le : p.fine ≤ p.η * p.s := min_le_left ..

lemma s_sq : p.s * p.s ≤ p.fine :=
  le_min (mul_le_mul_of_nonneg_right (p.s_k.trans p.lo) p.s_nn)
    ((le_div_iff₀ p.high_pos).mpr (by
      rw [mul_assoc]; exact mul_le_of_le_one_right p.s_nn p.s_high))

lemma fine_nn : 0 ≤ p.fine := (mul_nonneg p.s_nn p.s_nn).trans p.s_sq

lemma fine_high : p.fine * p.high ≤ p.s :=
  (le_div_iff₀ p.high_pos).mp (min_le_right ..)

lemma eta_eps : p.η * p.b.ε ≤ p.fine :=
  le_min (mul_le_mul_of_nonneg_left (p.ok.eps_le p.x0) p.eta_nn)
    ((le_div_iff₀ p.high_pos).mpr (by
      rw [mul_assoc, mul_comm p.b.ε]
      exact (mul_le_of_le_one_left (mul_nonneg p.high_pos.le p.ok.eps) p.hi).trans
        (mul_le_mul_of_nonneg_right p.high_le p.ok.eps)))

end Spot

/-! ## Small bookkeeping calculus

There are six tones (sizes). At a given coefficient the rules below recognize
simple product estimates between them, including e.g. that the loud news times
a fine error is still a small error.

`Tone.sound`, `Ink.sound`: correctness of these checks (all we need; no
completeness claim). The checks on concrete profiles reduce by computation.
-/

abbrev Tone := ℕ

namespace Tone

def fine : Tone := 0
/-- η s. -/
def soft : Tone := 1
/-- s. -/
def small : Tone := 2
/-- √s. -/
def spin : Tone := 3
def plain : Tone := 4
def loud : Tone := 5

def val (p : Spot) : Tone → ℝ
  | 0 => p.fine
  | 1 => p.η * p.s
  | 2 => p.s
  | 3 => p.root
  | 4 => 1
  | _ + 5 => p.high

variable (p : Spot)

lemma mono : Monotone (val p) := by
  apply monotone_nat_of_le_succ
  rintro (_|(_|(_|(_|(_|_)))))
  · exact p.fine_le
  · exact mul_le_of_le_one_left p.s_nn p.hi
  · exact p.s_root
  · exact p.root_one
  · exact p.high_one
  · exact le_rfl

lemma nn (a) : 0 ≤ val p a :=
  p.fine_nn.trans (mono p (Nat.zero_le a))

def via (a b c x y z : Tone) : Bool := a ≤ x && b ≤ y && z ≤ c

def checkL (a b c : Tone) : Bool :=
  via a b c c plain c ||
  via a b c small small fine ||
  via a b c small spin soft ||
  via a b c spin spin small ||
  via a b c fine loud small ||
  via a b c small loud plain

def check (a b c : Tone) : Bool := checkL a b c || checkL b a c

variable {a b c : Tone}

private lemma transfer {x y z : Tone} (h : via a b c x y z)
    (hm : val p x * val p y ≤ val p z) :
    val p a * val p b ≤ val p c := by
  simp only [via, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (mul_le_mul (mono p h.1.1) (mono p h.1.2) (nn ..) (nn ..)).trans
    (hm.trans (mono p h.2))

private lemma soundL (h : checkL a b c) :
    val p a * val p b ≤ val p c := by
  simp only [checkL, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h | h | h
  · exact transfer p h (mul_one _).le
  · exact transfer p h p.s_sq
  · exact transfer p h ((mul_comm p.s p.root).trans_le
      (mul_le_mul_of_nonneg_right (p.root_le.trans p.lo) p.s_nn))
  · exact transfer p h p.root_sq.le
  · exact transfer p h p.fine_high
  · exact transfer p h p.s_high

lemma sound (h : check a b c) :
    val p a * val p b ≤ val p c := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact soundL p h
  · rw [mul_comm]
    exact soundL p h

end Tone

structure Ink where
  t0 : Tone
  t1 : Tone
  t2 : Tone
  rest : Tone

namespace Ink

def tone (A : Ink) : ℕ → Tone
  | 0 => A.t0
  | 1 => A.t1
  | 2 => A.t2
  | _ + 3 => A.rest

def val (A : Ink) (p : Spot) (k) := Tone.val p (A.tone k)

def four (f : ℕ → Bool) := f 0 && f 1 && f 2 && f 3
def fits (A B : Ink) := four fun i => A.tone i ≤ B.tone i
def mix (A B C : Ink) :=
  four fun i => four fun j => Tone.check (A.tone i) (B.tone j) (C.tone (i + j))

variable {A B C : Ink}

lemma nn (A : Ink) (p k) : 0 ≤ A.val p k := Tone.nn ..

lemma tone_min (A : Ink) (i) : A.tone (min i 3) = A.tone i := by
  rcases i with _|(_|(_|i))
  · rfl
  · rfl
  · rfl
  · rw [min_eq_right (by omega)]
    rfl

lemma four_min {f} (h : four f) (i) : f (min i 3) := by
  simp only [four, Bool.and_eq_true] at h
  rcases i with _|(_|(_|i))
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · rw [min_eq_right (by omega)]
    exact h.2

lemma mono (h : fits A B) (p k) : A.val p k ≤ B.val p k := by
  have hk := four_min h k
  simp only [tone_min, decide_eq_true_eq] at hk
  exact Tone.mono p hk

lemma sound (h : mix A B C) (p i j) :
    A.val p i * B.val p j ≤ C.val p (i + j) := by
  have hh := four_min (four_min h i) j
  rw [tone_min, tone_min, ← tone_min C,
    show min (min i 3 + min j 3) 3 = min (i + j) 3 by omega, tone_min] at hh
  exact Tone.sound p hh

def skip (A : Ink) : Ink := { A with t0 := Tone.fine }

def solid (t : Tone) : Ink := ⟨t, t, t, t⟩

lemma solid_tone (t k) : (solid t).tone k = t := by
  rcases k with _|(_|(_|_)) <;> rfl

lemma skip_pos (A : Ink) (p k) : A.skip.val p (k + 1) = A.val p (k + 1) := by
  rcases k with _|(_|_) <;> rfl

lemma self (A : Ink) : fits A A := by simp [fits, four]

/-- The full envelope. -/
def cap (A : Ink) (p : Spot) (m k : ℕ) :=
  weight m k * p.W ^ k * A.val p k

variable (p : Spot)

lemma cap_nn (A : Ink) (p m k) : 0 ≤ A.cap p m k :=
  mul_nonneg (mul_nonneg (weight_pos ..).le (pow_nonneg p.W_nn _)) (nn ..)

lemma cap_mono (hm : m ≤ n) (h : fits A B) (k) :
    A.cap p n k ≤ B.cap p m k :=
  mul_le_mul (mul_le_mul_of_nonneg_right (weight_anti hm k) (pow_nonneg p.W_nn _))
    (mono h p k) (nn ..) (mul_nonneg (weight_pos ..).le (pow_nonneg p.W_nn _))

lemma cap_mul (h : mix A B C) (m i j) :
    A.cap p m i * B.cap p m j ≤ C.cap p m (i + j) * leak i j := by
  have hw := pow_nonneg p.W_nn (i + j)
  calc
    _ = (weight m i * weight m j) * p.W ^ (i + j) * (A.val p i * B.val p j) := by
      rw [pow_add]; unfold cap; rarith
    _ ≤ (weight m (i + j) * leak i j) * p.W ^ (i + j) * C.val p (i + j) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (weight_mul ..) hw)
        (sound h ..) (mul_nonneg (nn ..) (nn ..))
        (mul_nonneg (mul_nonneg (weight_pos ..).le (leak_nn ..)) hw)
    _ = _ := by unfold cap; rarith

lemma cap_succ (A : Ink) (p m k) :
    A.cap p (m + 1) k * (k + 1) = A.cap p m k := by
  unfold cap; rw [← weight_succ m]; rarith

end Ink

/-! ## Formal series -/

abbrev PS := PowerSeries Base

def coef (f : PS) (k : ℕ) := PowerSeries.coeff k f
def mon (k : ℕ) (f : Base) : PS := PowerSeries.monomial k f
def v : PS := PowerSeries.X

lemma coef_mk (f k) : coef (PowerSeries.mk f) k = f k := PowerSeries.coeff_mk ..
lemma coef_ext {f g : PS} (h : ∀ k, coef f k = coef g k) : f = g :=
  PowerSeries.ext h

lemma coef_zero (k) : coef 0 k = 0 := rfl
lemma coef_add (f g k) : coef (f + g) k = coef f k + coef g k := rfl
lemma coef_neg (f k) : coef (-f) k = -coef f k := rfl
lemma coef_sub (f g k) : coef (f - g) k = coef f k - coef g k := rfl
lemma coef_scale (r : ℝ) (f k) : coef (r • f) k = r • coef f k := rfl

lemma coef_mul (f g k) :
    coef (f * g) k = ∑ r ∈ Finset.antidiagonal k, coef f r.1 * coef g r.2 :=
  PowerSeries.coeff_mul ..

lemma coef_mon (n f k) : coef (mon n f) k = if k = n then f else 0 :=
  PowerSeries.coeff_monomial ..

lemma coef_vbase (f) : coef (v * f) 0 = 0 :=
  PowerSeries.coeff_zero_X_mul _

lemma coef_vsucc (f k) : coef (v * f) (k + 1) = coef f k :=
  PowerSeries.coeff_succ_X_mul ..

lemma v_mon : v = mon 1 1 := by
  apply coef_ext
  intro k
  rw [coef_mon]
  exact PowerSeries.coeff_X _

lemma real_mon (r : ℝ) : algebraMap ℝ PS r = mon 0 (fun _ => r) := by
  rw [PowerSeries.algebraMap_apply, mon, PowerSeries.monomial_zero_eq_C_apply]
  rfl

instance : Ang PS :=
  ⟨fun f i => PowerSeries.mk fun k => ang (coef f k) i⟩

lemma coef_ang (f i k) : coef (ang f i) k = ang (coef f k) i :=
  coef_mk _ _

def euler (f : PS) : PS := PowerSeries.mk fun k => (-(k : ℝ)) • coef f k

lemma coef_euler (f k) : coef (euler f) k = (-(k : ℝ)) • coef f k := coef_mk _ _

/-- Solve high radial coefficients with shift s: (P+s) g = f.
Only used above the resonances. -/
def radialSolve (n : ℕ) (s : ℝ) (f : PS) : PS :=
  PowerSeries.mk fun k => if n ≤ k then (s - (k : ℝ))⁻¹ • coef f k else 0

lemma coef_radial (n s f k) :
    coef (radialSolve n s f) k = if n ≤ k then (s - (k : ℝ))⁻¹ • coef f k else 0 :=
  coef_mk _ _

/-- Variant: same Solve, shifted by v. -/
lemma v_radial (n s f) :
    v * radialSolve n s f = radialSolve (n + 1) (s + 1) (v * f) := by
  apply coef_ext
  rintro (_|k)
  · rw [coef_vbase, coef_radial, ite_eq_right (by omega)]
  · rw [coef_vsucc, coef_radial, coef_radial, coef_vsucc]
    simp

/-! ## Uniform bounds -/

/-- At a spot, bounds with the frequency-linear bandwidth. -/
abbrev Spot.band (p : Spot) (k : ℕ) (f : Base) (c : ℝ) :=
  Band p.test p.x f (32 * k) c

/-- All coefficient estimates, up to an explicit constant. -/
def Coat (p : Spot) (A : Ink) (m : ℕ) (f : PS) (c : ℝ) :=
  ∀ k, p.band k (coef f k) (c * A.cap p m k)

/-- Estimates uniform over an index set of spots. -/
def Fine {I : Type} (s : I → Spot) (A : Ink) (m : ℕ) (f : I → PS) :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ i, Coat (s i) A m (f i) c

variable {I : Type} {s : I → Spot} {A B C : Ink}

lemma Coat.enlarge {p : Spot} {f c d} (h : Coat p A m f c) (hle : c ≤ d) :
    Coat p A m f d :=
  fun k => (h k).enlarge (mul_le_mul_of_nonneg_right hle (Ink.cap_nn ..))

lemma Fine.family {J : Type} [Finite J] {f : J → I → PS}
    (h : ∀ j, Fine s A m (f j)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i j, Coat (s i) A m (f j i) c := by
  choose d hd h' using h
  obtain ⟨c, hc⟩ := (finite_range d).bddAbove
  exact ⟨_, le_max_right c 0, fun i j =>
    (h' j i).enlarge ((hc (mem_range_self j)).trans (le_max_left ..))⟩

namespace Fine

variable {f g : I → PS}

lemma congr (h : Fine s A m f) (he : ∀ i, g i = f i) : Fine s A m g :=
  funext he ▸ h

lemma mono (h : Fine s A m f) (B : Ink) (n : ℕ)
    (hab : A.fits B := by rfl) (hn : n ≤ m := by decide) :
    Fine s B n f := by
  obtain ⟨c, hc, h'⟩ := h
  exact ⟨_, hc, fun i k =>
    (h' i k).enlarge (mul_le_mul_of_nonneg_left (Ink.cap_mono _ hn hab k) hc)⟩

lemma tint (h : Fine s A m f) (B : Ink) (hab : A.fits B := by rfl) :
    Fine s B m f := h.mono B m hab le_rfl

lemma relax (h : Fine s A m f) (n : ℕ) (hn : n ≤ m := by decide) :
    Fine s A n f := h.mono A n A.self hn

lemma zero : Fine s A m (fun _ => 0) := by
  refine ⟨0, le_rfl, fun i k => ?_⟩
  rw [zero_mul, coef_zero]
  exact Band.zero (by positivity)

lemma add (hf : Fine s A m f) (hg : Fine s A m g) :
    Fine s A m (fun i => f i + g i) := by
  obtain ⟨c, hc, h⟩ := hf
  obtain ⟨d, hd, h'⟩ := hg
  refine ⟨_, add_nonneg hc hd, fun i k => ?_⟩
  rw [add_mul]
  exact (h i k).add (h' i k)

lemma neg (hf : Fine s A m f) : Fine s A m (fun i => -f i) := by
  obtain ⟨c, hc, h⟩ := hf
  exact ⟨_, hc, fun i k => (h i k).neg⟩

lemma sub (hf : Fine s A m f) (hg : Fine s A m g) :
    Fine s A m (fun i => f i - g i) :=
  (hf.add hg.neg).congr fun _ => sub_eq_add_neg ..

lemma scale (hf : Fine s A m f) (r : ℝ) :
    Fine s A m (fun i => r • f i) := by
  obtain ⟨c, hc, h⟩ := hf
  refine ⟨_, mul_nonneg (abs_nonneg r) hc, fun i k => ?_⟩
  rw [mul_assoc]
  exact (h i k).smul r

lemma half_mul (hf : Fine s A m f) :
    Fine s A m (fun i => half * f i) :=
  (hf.scale (1 / 2)).congr fun _ => (Algebra.smul_def ..).symm

lemma two_mul (hf : Fine s A m f) :
    Fine s A m (fun i => 2 * f i) :=
  (hf.add hf).congr fun _ => _root_.two_mul _

lemma monomial (A : Ink) (m : ℕ) {q : I → Base} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, (s i).band k (q i) (c * A.val (s i) k)) :
    Fine s A m (fun i => mon k (q i)) := by
  let d := c / weight m k
  have hd : 0 ≤ d := div_nonneg hc (weight_pos ..).le
  refine ⟨_, hd, fun i j => ?_⟩
  dsimp only
  rw [coef_mon]
  split
  · next he =>
      subst j
      apply (h i).enlarge
      have he : d * weight m k = c := div_mul_cancel₀ _ (weight_pos ..).ne'
      rw [Ink.cap, ← mul_assoc, ← mul_assoc, he]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hc (one_le_pow₀ (s i).W_one)) (Ink.nn ..)
  · exact (Band.zero (by positivity)).enlarge (mul_nonneg hd (Ink.cap_nn ..))

lemma realCoeff (A : Ink) (m k : ℕ) (r : ℝ)
    (h : Tone.plain ≤ A.tone k := by decide) :
    Fine s A m (fun _ => mon k (fun _ => r)) := by
  refine monomial A m (abs_nonneg r) (fun i => (Band.const r).mono (by positivity) ?_)
  exact le_mul_of_one_le_right (abs_nonneg _) (Tone.mono _ h)

lemma scalar (A : Ink) (m) (r : ℝ) (h : Tone.plain ≤ A.t0 := by decide) :
    Fine s A m (fun _ => algebraMap ℝ PS r) := by
  rw [real_mon]
  exact realCoeff A m 0 r h

lemma one (A : Ink) (m) (h : Tone.plain ≤ A.t0 := by decide) :
    Fine s A m (fun _ => 1) := by
  simpa only [map_one] using scalar (s := s) A m 1 h

lemma half (A : Ink) (m) (h : Tone.plain ≤ A.t0 := by decide) :
    Fine s A m (fun _ => half) := scalar A m _ h

lemma freq (A : Ink) (m) (h : Tone.plain ≤ A.t1 := by decide) :
    Fine s A m (fun _ => v) := by
  rw [v_mon]
  exact realCoeff A m 1 1 h

lemma mul (hf : Fine s A m f) (hg : Fine s B m g)
    (C : Ink) (hm : A.mix B C := by rfl) :
    Fine s C m (fun i => f i * g i) := by
  obtain ⟨c, hc, h⟩ := hf
  obtain ⟨d, hd, h'⟩ := hg
  refine ⟨c * d * 4, by positivity, fun i k => ?_⟩
  dsimp only
  rw [coef_mul]
  refine (Band.sum _ (s := fun r : ℕ × ℕ =>
    c * d * C.cap (s i) m k * leak r.1 r.2)
    (by positivity) ?_).enlarge ?_
  · intro r hr
    rw [← Finset.mem_antidiagonal.mp hr, Nat.cast_add, mul_add]
    apply ((h i r.1).mul (h' i r.2)).enlarge
    rw [mul_mul_mul_comm c, mul_assoc (c * d)]
    exact mul_le_mul_of_nonneg_left (Ink.cap_mul _ hm ..) (mul_nonneg hc hd)
  · rw [← Finset.mul_sum, mul_right_comm (c * d) _ (C.cap _ _ _)]
    exact mul_le_mul_of_nonneg_left (leak_sum _) (mul_nonneg (mul_nonneg hc hd) (Ink.cap_nn ..))

private lemma derivative (hf : Fine s A (m + 1) f)
    (h : ∀ i k c, (s i).band k (coef (f i) k) c →
      (s i).band k (coef (g i) k) (c * (32 * k))) :
    Fine s A.skip m g := by
  obtain ⟨c, hc, hf'⟩ := hf
  refine ⟨c * 32, by positivity, fun i k => (h _ _ _ (hf' i k)).enlarge ?_⟩
  cases k with
  | zero =>
    simp only [Nat.cast_zero, mul_zero]
    exact mul_nonneg (by positivity) (Ink.cap_nn ..)
  | succ k =>
    have he : A.skip.cap (s i) m (k + 1) = A.cap (s i) m (k + 1) := by
      simp only [Ink.cap, Ink.skip_pos]
    rw [he, ← Ink.cap_succ A _ m, mul_mul_mul_comm c]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Ink.cap_nn ..))
      (by positivity)

lemma angle_skip (hf : Fine s A (m + 1) f) (i : Fin 2) :
    Fine s A.skip m (fun j => ang (f j) i) := by
  apply derivative hf
  intro j k c h
  rw [coef_ang]
  exact h.ang i

lemma euler_skip (hf : Fine s A (m + 1) f) :
    Fine s A.skip m (fun j => euler (f j)) := by
  apply derivative hf
  intro j k c h
  rw [coef_euler]
  apply (h.smul (-(k : ℝ))).enlarge
  rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _), mul_comm c]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)) h.size

end Fine

lemma Ink.skip_fits (A : Ink) : A.skip.fits A := by
  simp [Ink.fits, Ink.skip, Ink.four, Ink.tone, Tone.fine]

lemma Fine.angle {f} (hf : Fine s A (m + 1) f) (i : Fin 2) :
    Fine s A m (fun j => ang (f j) i) :=
  (hf.angle_skip i).tint A A.skip_fits

/-- Above a cut we may have a better comparison of inks. -/
def Ink.above (A B : Ink) (n : ℕ) :=
  Ink.four fun i => decide (i < min n 3) || decide (A.tone i ≤ B.tone i)

lemma Ink.tone_above (h : A.above B n) (hk : n ≤ k) : A.tone k ≤ B.tone k := by
  have hh := four_min h k
  simp only [Bool.or_eq_true, decide_eq_true_eq, tone_min] at hh
  exact hh.resolve_left (by omega)

lemma Ink.cap_above (h : A.above B n) (hk : n ≤ k) (p m) :
    A.cap p m k ≤ B.cap p m k :=
  mul_le_mul_of_nonneg_left (Tone.mono _ (tone_above h hk))
    (mul_nonneg (weight_pos ..).le (pow_nonneg p.W_nn _))

lemma shifted_le {b : ℝ} (hb : b + 1 ≤ n) (hk : n ≤ k) :
    |(b - (k : ℝ))⁻¹| * (k + 1) ≤ n + 1 := by
  have h : (n : ℝ) ≤ k := by exact_mod_cast hk
  rw [abs_inv, abs_of_neg (by rarith [hb, h]), inv_mul_le_iff₀ (by rarith [hb, h])]
  rarith [hb, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ (k : ℝ) - b - 1 by rarith [hb, h])]

lemma Fine.radial {f} (hf : Fine s A m f)
    (n : ℕ) (b : ℝ) (B : Ink) (h : A.above B n := by rfl)
    (hb : b + 1 ≤ n := by norm_num) :
    Fine s B (m + 1) (fun i => radialSolve n b (f i)) := by
  obtain ⟨c, hc, hf'⟩ := hf
  refine ⟨(n + 1) * c, by positivity, fun i k => ?_⟩
  rw [coef_radial]
  split
  · next hk =>
      apply ((hf' i k).smul ((b - (k : ℝ))⁻¹)).enlarge
      rw [← Ink.cap_succ A]
      have hh := mul_le_mul (shifted_le hb hk)
        (Ink.cap_above h hk (s i) (m + 1)) (Ink.cap_nn ..) (by positivity)
      rarith [mul_le_mul_of_nonneg_left hh hc]
  · exact (Band.zero (by positivity)).enlarge (mul_nonneg (by positivity) (Ink.cap_nn ..))

/-! ## Tensor estimates -/

abbrev FineR (s : I → Spot) (A : Ink) (m : ℕ) (x : I → Row PS) :=
  ∀ j, Fine s A m (fun i => x i j)

abbrev FineB (s : I → Spot) (A : Ink) (m : ℕ) (x : I → Two PS) :=
  ∀ j, FineR s A m (fun i => x i j)

abbrev FineT (s : I → Spot) (A : Ink) (m : ℕ) (x : I → Three PS) :=
  ∀ j, FineB s A m (fun i => x i j)

variable {f : I → PS} {x y : I → Row PS} {u z : I → Two PS}

lemma Fine.ang (h : Fine s A (m + 1) f) :
    FineR s A m (fun i => ang (f i)) :=
  h.angle

namespace FineR

lemma congr (h : FineR s A m x) (he : ∀ i, y i = x i) : FineR s A m y :=
  funext he ▸ h

lemma tint (h : FineR s A m x) (B : Ink) (hab : A.fits B := by rfl) :
    FineR s B m x :=
  fun j => (h j).tint B hab

lemma relax (h : FineR s A m x) (n : ℕ) (hn : n ≤ m := by decide) :
    FineR s A n x :=
  fun j => (h j).relax n hn

lemma add (h : FineR s A m x) (h' : FineR s A m y) :
    FineR s A m (fun i => x i + y i) :=
  fun j => (h j).add (h' j)

lemma neg (h : FineR s A m x) : FineR s A m (fun i => -x i) :=
  fun j => (h j).neg

lemma sub (h : FineR s A m x) (h' : FineR s A m y) :
    FineR s A m (fun i => x i - y i) :=
  fun j => (h j).sub (h' j)

lemma half_smul (h : FineR s A m x) :
    FineR s A m (fun i => (half : PS) • x i) :=
  fun j => (h j).half_mul

lemma two_smul (h : FineR s A m x) :
    FineR s A m (fun i => (2 : PS) • x i) :=
  fun j => (h j).two_mul

lemma smul (h : FineR s A m x) (hf : Fine s B m f)
    (C : Ink) (hm : B.mix A C := by rfl) :
    FineR s C m (fun i => f i • x i) :=
  fun j => hf.mul (h j) C hm

lemma radial (hx : FineR s A m x)
    (n : ℕ) (b : ℝ) (B : Ink) (h : A.above B n := by rfl)
    (hb : b + 1 ≤ n := by norm_num) :
    FineR s B (m + 1) (fun i => rows (radialSolve n b) (x i)) :=
  fun j => (hx j).radial n b B h hb

lemma angle (h : FineR s A (m + 1) x) :
    FineB s A m (fun i => angR (x i)) :=
  fun j l => (h l).angle j

end FineR

namespace FineB

lemma congr (h : FineB s A m u) (he : ∀ i, z i = u i) : FineB s A m z :=
  funext he ▸ h

lemma tint (h : FineB s A m u) (B : Ink) (hab : A.fits B := by rfl) :
    FineB s B m u :=
  fun j => (h j).tint B hab

lemma relax (h : FineB s A m u) (n : ℕ) (hn : n ≤ m := by decide) :
    FineB s A n u :=
  fun j => (h j).relax n hn

lemma add (h : FineB s A m u) (h' : FineB s A m z) :
    FineB s A m (fun i => u i + z i) :=
  fun j => (h j).add (h' j)

lemma neg (h : FineB s A m u) : FineB s A m (fun i => -u i) :=
  fun j => (h j).neg

lemma sub (h : FineB s A m u) (h' : FineB s A m z) :
    FineB s A m (fun i => u i - z i) :=
  fun j => (h j).sub (h' j)

lemma half_smul (h : FineB s A m u) :
    FineB s A m (fun i => (half : PS) • u i) :=
  fun j => (h j).half_smul

lemma two_smul (h : FineB s A m u) :
    FineB s A m (fun i => (2 : PS) • u i) :=
  fun j => (h j).two_smul

lemma smul (h : FineB s A m u) (hf : Fine s B m f)
    (C : Ink) (hm : B.mix A C := by rfl) :
    FineB s C m (fun i => f i • u i) :=
  fun j => (h j).smul hf C hm

lemma radial (hx : FineB s A m u)
    (n : ℕ) (b : ℝ) (B : Ink) (h : A.above B n := by rfl)
    (hb : b + 1 ≤ n := by norm_num) :
    FineB s B (m + 1) (fun i => rows (rows (radialSolve n b)) (u i)) :=
  fun j => (hx j).radial n b B h hb

lemma angle (h : FineB s A (m + 1) u) :
    FineT s A m (fun i => angB (u i)) :=
  fun j l r => (h l r).angle j

end FineB

lemma FineR.inner (hx : FineR s A m x) (hy : FineR s B m y)
    (C : Ink) (hm : A.mix B C := by rfl) :
    Fine s C m (fun i => innerR (x i) (y i)) :=
  ((hx 0).mul (hy 0) C hm).add ((hx 1).mul (hy 1) C hm)

lemma FineB.contract (h : FineB s A m u) (hz : FineB s B m z)
    (C : Ink) (hm : A.mix B C := by rfl) :
    Fine s C m (fun i => contract (u i) (z i)) :=
  ((h 0).inner (hz 0) C hm).add ((h 1).inner (hz 1) C hm)

lemma FineB.flp (h : FineB s A m u) :
    FineB s A m (fun i => flp (u i)) :=
  fun j l => h l j

lemma FineB.mv (h : FineB s A m u) (hx : FineR s B m x)
    (C : Ink) (hm : A.mix B C := by rfl) :
    FineR s C m (fun i => mv (u i) (x i)) :=
  fun j => (h j).inner hx C hm

lemma FineB.mm (h : FineB s A m u) (hz : FineB s B m z)
    (C : Ink) (hm : A.mix B C := by rfl) :
    FineB s C m (fun i => mm (u i) (z i)) :=
  fun j l => (h j).inner (hz.flp l) C hm

lemma FineB.sum (h : FineB s A m u) :
    Fine s A m (fun i => sumD (u i)) :=
  (h 0 0).add (h 1 1)

lemma FineR.div (h : FineR s A (m + 1) x) :
    Fine s A m (fun i => divR (x i)) :=
  h.angle.sum

lemma FineB.div (h : FineB s A (m + 1) u) :
    FineR s A m (fun i => divB (u i)) :=
  (h.angle 0 0).add (h.angle 1 1)

lemma FineB.sym (h : FineB s A m u) :
    FineB s A m (fun i => symB (u i)) :=
  (h.add h.flp).half_smul

lemma Fine.rd (h : Fine s A m f) :
    FineB s A m (fun i => f i • (rd : Two PS)) := by
  intro j l
  change Fine s A m (fun i => f i * if j = l then 1 else 0)
  by_cases hj : j = l
  · simpa [hj] using h
  · simpa [hj] using (Fine.zero (s := s) (A := A) (m := m))

lemma FineB.rd (A : Ink) (m) (h : Tone.plain ≤ A.t0 := by decide) :
    FineB s A m (fun _ => rd) :=
  ((Fine.one A m h).rd).congr fun _ => (one_smul PS _).symm

lemma FineB.adj (h : FineB s A m u) :
    FineB s A m (fun i => adjB (u i)) :=
  h.sum.rd.sub h

/-! ## Some specific profiles -/

namespace Palette

open Tone

def full := Ink.solid plain
def spinny := Ink.solid spin
def mist := Ink.solid small
def dry := Ink.solid soft
def faint := Ink.solid fine

/-- Essentially constant, with errors. -/
def calm : Ink := ⟨plain, small, fine, fine⟩
/-- Small, with finer high orders. -/
def spray : Ink := ⟨small, small, fine, fine⟩
/-- Small, with softer high orders. -/
def ripple : Ink := ⟨small, small, soft, soft⟩

/-- O(1), small beyond the constant order. -/
def mild : Ink := ⟨plain, small, small, small⟩

/-- Allows large news at low orders. Beyond degree 2, asks for smallness. -/
def critical : Ink := ⟨loud, loud, plain, small⟩
/-- Same, not yet asking for smallness. -/
def loose : Ink := ⟨loud, loud, plain, plain⟩

end Palette

open Palette

lemma FineB.det (h : FineB s calm m u) :
    Fine s calm m (fun i => detB (u i)) :=
  (h.mm h.adj calm).sum.half_mul

lemma FineB.tf (h : FineB s calm m u) (hz : FineB s A m z)
    (hl : calm.mix A A := by rfl) (hr : A.mix calm A := by rfl) :
    FineB s A m (fun i => tf (u i) (z i)) :=
  (hz.sym.smul h.det A hl).sub
    (h.sym.smul (h.adj.contract hz.sym A hl).half_mul A hr)

lemma FineB.angle_calm (h : FineB s calm (m + 1) u) :
    FineT s spray m (fun i => angB (u i)) :=
  fun j l r => ((h l r).angle_skip j).tint spray

lemma FineB.raise (h : FineB s calm m u) (hz : FineB s spray m z) :
    FineB s spray m (fun i => raise (u i) (z i)) :=
  h.adj.mm (hz.mm h.adj spray) spray

lemma FineB.rhsB (h : FineB s calm m u) (hz : FineB s spray m z) :
    Fine s faint m (fun i => rhsB (u i) (z i)) :=
  ((h.raise hz).contract hz faint).half_mul

lemma FineB.divSphere (h : FineB s calm (m + 1) u) (hz : FineB s spray (m + 1) z) :
    FineR s spray m (fun i => divSphere (u i) (z i)) := by
  have ht : FineR s spray m (fun i => testAng (u i) (Cassette.raise (u i) (z i))) :=
    fun j => (h.angle_calm j).contract ((h.raise hz).relax m (Nat.le_succ _)) spray
  exact (h.adj.mm hz spray).div.sub ht.half_smul

lemma FineB.rhsZ (h : FineB s calm (m + 1) u) (hz : FineB s spray (m + 1) z)
    (hf : Fine s spray (m + 1) f) :
    FineR s spray m (fun i => rhsZ (u i) (z i) (f i)) :=
  (h.divSphere hz).neg.sub hf.ang.two_smul

def lowered (H : Two PS) :=
  let n := angB H
  let v := flp n
  (half : PS) • (v + rows flp v - n)

lemma FineB.lowered (h : FineB s calm (m + 1) u) :
    FineT s spray m (fun i => lowered (u i)) := by
  intro j l r
  have g := h.angle_calm
  exact (((g l j r).add (g r j l)).sub (g j l r)).half_mul

lemma FineB.conn (h : FineB s calm (m + 1) u) :
    FineT s spray m (fun i => diffConn (u i)) := by
  intro j
  have g := h.adj.relax m (Nat.le_succ _)
  exact ((h.lowered 0).smul (g j 0) spray).add ((h.lowered 1).smul (g j 1) spray)

/-- Here the symmetric derivative has a better estimate than the vector. -/
lemma FineB.strain (h : FineB s calm (m + 1) u) (hx : FineR s full m x)
    (hs : FineB s mist m (fun i => symB (angR (x i)))) :
    FineB s mist m (fun i => strain (u i) (x i)) :=
  hs.sub (((h.conn 0).smul (hx 0) mist).add ((h.conn 1).smul (hx 1) mist))

lemma FineB.wind (h : FineB s calm (m + 1) u) (hx : FineR s spinny m x)
    (hs : FineB s mist m (fun i => symB (angR (x i)))) :
    FineB s mist m (fun i => wind (u i) (x i)) :=
  (h.strain (hx.tint full) hs).add (fun j l => (hx j).mul (hx l) mist)

lemma FineT.slice {f : I → Three PS} (h : FineT s spray m f) (j) :
    FineB s spray m (fun i => flp (f i) j) :=
  fun l => h l j

lemma FineT.div {f : I → Three PS} (h : FineT s A (m + 1) f) :
    FineB s A m (fun i => sumD (angT (f i))) :=
  ((h 0).angle 0).add ((h 1).angle 1)

lemma FineB.gauss (h : FineB s calm (m + 1 + 1) u) :
    Fine s calm m (fun i => gauss (u i)) := by
  let g i := diffConn (u i)
  have hr (j) : FineB s spray m (fun i => Cassette.flp (g i) j) :=
    (h.conn.slice j).relax _ (Nat.le_succ _)
  have hp : FineB s calm m (fun i =>
      outer Cassette.contract (Cassette.flp (g i)) (rows Cassette.flp (Cassette.flp (g i)))) :=
    fun j l => (hr j).contract (hr l).flp calm
  exact ((h.adj.relax m (by omega)).contract
    (((FineB.rd calm m).add (h.conn.div.tint calm)).sub hp) calm).half_mul

lemma FineB.rhsY (h : FineB s calm (m + 1 + 1) u) (hf : Fine s calm m f)
    (hw : FineB s mist m (fun i => Cassette.wind (u i) (x i))) :
    Fine s mild m (fun i => rhsY (u i) (f i) (x i)) :=
  hf.half_mul.neg.mul ((h.gauss.tint mild).sub
    ((h.adj.relax m (by omega)).contract hw mild)) mild

section

variable {R : Type} [CommRing R]

lemma adj_sub_rd (u : Two R) : adjB (u - rd) = adjB u - rd := by
  have h : sumD (u - rd) = sumD u - (1 + 1) := by
    simp only [sumD, Pi.sub_apply, rd, ↓reduceIte]
    abel
  rw [adjB, h, sub_smul, add_smul, one_smul, adjB]
  abel

lemma mv_sub_rd (u : Two R) (x) : mv (u - rd) x = mv u x - x := by
  funext j
  change innerR (u j - rd j) x = innerR _ _ - _
  rw [show x j = innerR (rd j) x from (rd_innerR ..).symm]
  simp only [innerR_eq, Pi.sub_apply]
  ring

lemma q_sub_spin (u : Two R) (E z W w) :
    rhsQ u E z W - (2 : R) • w =
      (E - 1) • mv (adjB u) (z + W) +
      mv (adjB (u - rd)) (z + W) +
      ((z - w) + (W - w)) := by
  rw [rhsQ, sub_smul, one_smul, adj_sub_rd, mv_sub_rd,
    show (2 : R) = 1 + 1 by ring, add_smul, one_smul]
  abel

lemma contract_scale (u z : Two R) (a : R) :
    contract u (a • z) = a * contract u z := by
  change innerR (u 0) (a • z 0) + innerR (u 1) (a • z 1) =
    a * (innerR _ _ + innerR _ _)
  rw [innerR_smul, innerR_smul, mul_add]

variable [Algebra ℝ R]

lemma sym_scale (a : R) (u : Two R) : symB (a • u) = a • symB u := by
  rw [symB, show flp (a • u) = a • flp u from rfl, ← smul_add,
    smul_comm (half : R), symB]

lemma sym_add (u z : Two R) : symB (u + z) = symB u + symB z := by
  rw [symB, show flp (u + z) = flp u + flp z from rfl,
    add_add_add_comm, smul_add, symB, symB]

lemma sym_diag (u : Two R) (i) : symB u i i = u i i := by
  change half * (u i i + u i i) = _
  rw [mul_add, ← add_mul, half, ← map_add,
    show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, map_one, one_mul]

lemma tf_scale (a : R) (u z : Two R) : tf u (a • z) = a • tf u z := by
  rw [tf, sym_scale, smul_comm _ a, contract_scale, mul_left_comm (half : R),
    mul_smul, ← smul_sub, tf]

variable [Ang R]

lemma scale_rhsT (a : R) (H S : Two R) (E y W T) :
    a • rhsT H S E y W T =
    -(a • y • S) + contract (raise H S) (a • T) • H +
      a • E • tf H (wind H W) := by
  rw [rhsT, smul_add, smul_add, smul_neg, contract_scale, mul_smul]

lemma scale_rhsH (a : R) (H S : Two R) (Q F T) :
    a • rhsH H S Q F T =
    (2 : R) • tf H (a • T + a • F • S - a • strain H (mv H Q)) := by
  rw [rhsH, smul_comm a, ← tf_scale, smul_sub, smul_add]

end

/-- Propagation through the T equation; a loose input gives a better output,
since the T on the RHS is multiplied by (raised) shear. Estimated after
multiplying by v: this avoids carrying a bandwidth offset. -/
lemma estimate_rhsT {H S T : I → Two PS} {E y : I → PS} {W : I → Row PS}
    (h : FineB s calm m H) (hs : FineB s spray m S)
    (he : Fine s full m E) (hy : Fine s full m y)
    (hw : FineB s mist m (fun i => wind (H i) (W i)))
    (ht : FineB s loose m (fun i => v • T i)) :
    FineB s critical m
      (fun i => v • rhsT (H i) (S i) (E i) (y i) (W i) (T i)) := by
  simp_rw [scale_rhsT]
  have hv := Fine.freq (s := s) full m
  exact ((((hs.smul hy mist).smul hv mist).neg.tint critical).add
    (h.smul ((h.raise hs).contract ht critical) critical)).add
    ((((h.tf hw).smul he mist).smul hv mist).tint critical)

/-- Same critical bound through to the time integrand for H. -/
lemma estimate_rhsH {H S T : I → Two PS} {F : I → PS} {Q : I → Row PS}
    (h : FineB s calm m H) (hs : FineB s spray m S)
    (hf : Fine s full m F)
    (hx : FineB s mist m (fun i => strain (H i) (mv (H i) (Q i))))
    (ht : FineB s critical m (fun i => v • T i)) :
    FineB s critical m (fun i => v • rhsH (H i) (S i) (Q i) (F i) (T i)) := by
  simp_rw [scale_rhsH]
  have hv := Fine.freq (s := s) full m
  exact (h.tf ((ht.add ((hs.smul hf mist).smul hv critical)).sub
    (hx.smul hv critical))).two_smul

lemma FineB.calm_of_sub (h : FineB s spray m (fun i => u i - Cassette.rd)) :
    FineB s calm m u :=
  ((h.tint calm).add (FineB.rd calm m)).congr (fun _ => (sub_add_cancel ..).symm)

/-- Propagation of the leading spin size (and a better remainder) through
the shift equation. -/
lemma estimate_rhsQ {H : I → Two PS} {E : I → PS} {z W w : I → Row PS}
    (h : FineB s spray m (fun i => H i - rd))
    (he : Fine s faint m (fun i => E i - 1))
    (hz : FineR s spinny m z) (hW : FineR s spinny m W)
    (hdz : FineR s spray m (fun i => z i - w i))
    (hdW : FineR s spray m (fun i => W i - w i)) :
    FineR s ripple m
      (fun i => rhsQ (H i) (E i) (z i) (W i) - (2 : PS) • w i) := by
  simp_rw [q_sub_spin]
  have hzW := hz.add hW
  exact (((h.calm_of_sub.adj.mv hzW spinny).smul he ripple).add
    (h.adj.mv hzW ripple)).add ((hdz.add hdW).tint ripple)

/-! ## Symmetric derivative improvement -/

def Silky (f : PS) := ∀ k, Silk (coef f k)

lemma Fine.silky (h : Fine s A m f) (i) : Silky (f i) := by
  obtain ⟨_, _, hh⟩ := h
  exact fun _ => (hh i _).cd

lemma ang_add {f g : PS} (hf : Silky f) (hg : Silky g) (i) :
    ang (f + g) i = ang f i + ang g i := by
  apply coef_ext
  intro k
  rw [coef_ang, coef_add, coef_add, coef_ang, coef_ang]
  funext x
  rw [X.ang_apply, fderiv_add ((hf k).diff _) ((hg k).diff _)]
  rfl

lemma symAng_add {x y : Row PS} (hx : ∀ j, Silky (x j)) (hy : ∀ j, Silky (y j)) :
    symB (angR (x + y)) = symB (angR x) + symB (angR y) := by
  rw [← sym_add]
  congr 1
  funext i j
  exact ang_add (hx j) (hy j) i

lemma FineR.symAng (hx : FineR s spinny (m + 1) x)
    (hs : FineB s mist m (fun i => symB (angR (x i))))
    (hd : FineR s mist (m + 1) (fun i => y i - x i)) :
    FineB s mist m (fun i => symB (angR (y i))) := by
  refine (hd.angle.sym.add hs).congr ?_
  intro i
  rw [← symAng_add (fun j => (hd j).silky i) (fun j => (hx j).silky i), sub_add_cancel]

lemma Fine.div_sym {x : I → Row PS}
    (hs : FineB s A m (fun i => symB (angR (x i)))) :
    Fine s A m (fun i => divR (x i)) :=
  hs.sum.congr fun i => by simp only [divR, sumD, sym_diag]

lemma estimate_strain (h : FineB s spray (m + 1) (fun i => u i - rd))
    (hx : FineR s spinny (m + 1) x)
    (hs : FineB s mist m (fun i => symB (angR (x i)))) :
    FineB s mist m (fun i => strain (u i) (mv (u i) (x i))) := by
  have hh := h.calm_of_sub
  apply hh.strain (((hh.mv hx spinny).tint full).relax m (Nat.le_succ _))
  exact hx.symAng hs ((h.mv hx mist).congr (fun _ => (mv_sub_rd ..).symm))

/-! ## Using estimates on a whole segment -/

/-- Time primitive above order 2. -/
def clockSolve (f : PS) : PS :=
  PowerSeries.mk fun k => if 3 ≤ k then primitive (coef f k) else 0

lemma coef_clock (f k) :
    coef (clockSolve f) k = if 3 ≤ k then primitive (coef f k) else 0 :=
  coef_mk _ _

def Spot.earlier (p : Spot) (z) (hz : z ∈ Icc 0 p.x.u) : Spot :=
  { p with
    x := (z, p.x.2)
    x0 := hz.1
    ok := p.ok.shorter hz.2 }

/-- With a suitable η (a multiple of κ), primitive of the high tail
even at critical sizes meets the fine envelope with constant 1. -/
lemma Coat.clock {p : Spot} {g : PS} {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ r hr, Coat (p.earlier r hr) critical m g c)
    (hη : 9 * c * p.b.κ ≤ p.η) :
    Coat p faint (m + 1) (clockSolve g) 1 := by
  intro k
  rw [coef_clock, one_mul]
  split
  · next hk =>
      have hn : (k : ℝ) + 1 ≤ 32 * k := by
        have : (3 : ℝ) ≤ k := by exact_mod_cast hk
        rarith [this]
      have he : critical.tone k = Tone.small := by
        rw [← Ink.tone_min, min_eq_right hk]
        rfl
      have hpath (r) (hr : r ∈ Icc 0 p.x.u) :
          Band (p.b.test r) (r, p.x.2) (coef g k) (32 * k)
            (c * weight m k * p.b.W r ^ k * p.b.s r) := by
        have hh := h r hr k
        rw [Ink.cap, Ink.val, he, ← mul_assoc, ← mul_assoc] at hh
        exact hh
      refine (Band.primitive_gain p.ok p.x0 hn
        (mul_nonneg hc (weight_pos ..).le) hpath).enlarge ?_
      have hz : 9 * c * p.b.κ * p.b.ε ≤ faint.val p k := by
        refine (mul_le_mul_of_nonneg_right hη p.ok.eps).trans ?_
        rw [Ink.val, faint, Ink.solid_tone]
        exact p.eta_eps
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), Ink.cap_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hz
        (mul_nonneg (weight_pos m k).le (pow_nonneg p.W_nn k)))
      exact le_of_eq (by unfold Spot.W; rarith)
  · exact (Band.zero (by positivity)).enlarge (Ink.cap_nn ..)

namespace Coat

variable {p : Spot} {g : PS} {c d : ℝ}

/-- Absorb a small size. -/
lemma absorb (h : Coat p mist m g c) (hc : 0 ≤ c)
    (hle : c * p.b.κ ≤ 1) : Coat p full m g 1 := by
  intro k
  apply (h k).enlarge
  rw [Ink.cap, Ink.cap, Ink.val, Ink.val, mist, full,
    Ink.solid_tone, Ink.solid_tone, mul_left_comm c, one_mul]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left p.s_k hc).trans hle)
    (mul_nonneg (weight_pos ..).le (pow_nonneg p.W_nn _))

lemma cap_le (hc : 0 ≤ c) (hle : c * A.val p k ≤ d) :
    c * A.cap p m k ≤ d * (9 / 8) ^ k := by
  rw [Ink.cap, mul_left_comm c, mul_comm d]
  apply mul_le_mul _ hle (mul_nonneg hc (Ink.nn ..)) (by positivity)
  exact (mul_le_of_le_one_left (pow_nonneg p.W_nn _) (weight_le ..)).trans
    (pow_le_pow_left₀ p.W_nn p.W_le _)

lemma rad (h : Coat p A m g c) (hc : 0 ≤ c)
    (hle : c * A.val p k ≤ d) :
    RadBand p.test p.x (coef g k) k d :=
  (h k).mono (by rarith) (cap_le hc hle)

lemma rad_full (h : Coat p full m g c) (hc : 0 ≤ c) (k) :
    RadBand p.test p.x (coef g k) k c := by
  apply rad h hc
  rw [Ink.val, full, Ink.solid_tone]
  exact (mul_one _).le

lemma rad_shift (h : Coat p loose m (v * g) c) (hc : 0 ≤ c) (hk : 1 ≤ k) :
    RadBand p.test p.x (coef g k) k (c * (9 / 8)) := by
  have hh := h (k + 1)
  rw [coef_vsucc] at hh
  unfold Spot.band at hh
  rw [Nat.cast_succ] at hh
  unfold RadBand
  apply hh.enlarge
  rw [mul_assoc c, ← pow_succ']
  apply cap_le hc
  have he : loose.tone (k + 1) = Tone.plain := by
    rcases k with _|(_|k)
    · omega
    · rfl
    · rfl
  rw [Ink.val, he]
  exact (mul_one _).le

lemma rad_mist (h : Coat p mist m g c) (hc : 0 ≤ c) (k) :
    RadBand p.test p.x (coef g k) k (c * p.s) := by
  apply rad h hc
  rw [Ink.val, mist, Ink.solid_tone]
  exact le_rfl

lemma rad_dry (h : Coat p dry m g c) (hc : 0 ≤ c) (k) :
    RadBand p.test p.x (coef g k) k (c * (p.η * p.s)) := by
  apply rad h hc
  rw [Ink.val, dry, Ink.solid_tone]
  exact le_rfl

end Coat

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Series
