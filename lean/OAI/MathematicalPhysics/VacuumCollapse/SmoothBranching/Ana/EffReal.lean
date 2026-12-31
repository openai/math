module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Eff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.PrimitiveRecursion
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.OfDigits

/-!
# Effective analysis: real arithmetic and metric approximations

* Overtness (`Overt`) and admissibility of ℝ. Existential real quantifiers
  preserve semidecidability.
* Tactic rules for arithmetic. Division generates a nonzero side condition.
* A metric interface to produce effective maps by approximations.
* Bridges with standard computability for real values.
* Dense sequences and KC instances (including the Hilbert cube).
* Supremum, special functions and interval integration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

set_option autoImplicit false

public section

noncomputable section
open scoped EffTactic

section
open scoped Computation.Orac

open scoped Topology Matrix.Norms.Elementwise
open Filter Encodable

variable {X Y Z I : Type} [Rep X] [Rep Y] [Rep Z] [Rep I]

/-! ### Discrete arithmetic -/

instance : StdRep ℚ := StdRep.of_encode
instance : EffDiscrete ℚ := StdRep.discrete
instance : Overt ℚ := StdRep.overt
instance : Admissible ℚ := StdRep.admissible

namespace Eff
open Computation.Extensions

@[effective] lemma encode_eff [Primcodable X] [StdRep X] : Eff (encode : X → ℕ) :=
  prim Primrec.encode

@[effective] lemma int_add : Eff ((· + ·) : ℤ → ℤ → ℤ) := prim₂ Primrec.int_add
@[effective] lemma int_mul : Eff ((· * ·) : ℤ → ℤ → ℤ) := prim₂ Primrec.int_mul
@[effective] lemma int_neg : Eff ((- ·) : ℤ → ℤ) := prim Primrec.int_neg
@[effective] lemma int_div : Eff ((· / ·) : ℤ → ℤ → ℤ) := prim₂ Primrec.int_div
@[effective] lemma int_mod : Eff ((· % ·) : ℤ → ℤ → ℤ) := prim₂ Primrec.int_mod
@[effective] lemma int_min : Eff (min : ℤ → ℤ → ℤ) := prim₂ Primrec.int_min
@[effective] lemma int_max : Eff (max : ℤ → ℤ → ℤ) := prim₂ Primrec.int_max
@[effective] lemma int_abs : Eff ((|·|) : ℤ → ℤ) := prim Primrec.int_abs
@[effective] lemma int_le : Eff ((· ≤ ·) : ℤ → ℤ → Prop) := primRel Primrec.int_le
@[effective] lemma int_lt : Eff ((· < ·) : ℤ → ℤ → Prop) := primRel Primrec.int_lt

@[effective] lemma int_toNat : Eff Int.toNat := prim Primrec.int_toNat

@[effective] lemma rat_add : Eff ((· + ·) : ℚ → ℚ → ℚ) := prim₂ Primrec.rat_add
@[effective] lemma rat_mul : Eff ((· * ·) : ℚ → ℚ → ℚ) := prim₂ Primrec.rat_mul
@[effective] lemma rat_neg : Eff ((- ·) : ℚ → ℚ) := prim Primrec.rat_neg
@[effective] lemma rat_div : Eff ((· / ·) : ℚ → ℚ → ℚ) := prim₂ Primrec.rat_div
@[effective] lemma rat_inv : Eff ((·⁻¹) : ℚ → ℚ) := prim Primrec.rat_inv
@[effective] lemma rat_min : Eff (min : ℚ → ℚ → ℚ) := prim₂ Primrec.rat_min
@[effective] lemma rat_max : Eff (max : ℚ → ℚ → ℚ) := prim₂ Primrec.rat_max
@[effective] lemma rat_abs : Eff ((|·|) : ℚ → ℚ) := prim Primrec.rat_abs
@[effective] lemma rat_le : Eff ((· ≤ ·) : ℚ → ℚ → Prop) := primRel Primrec.rat_le
@[effective] lemma rat_lt : Eff ((· < ·) : ℚ → ℚ → Prop) := primRel Primrec.rat_lt

@[effective] lemma rat_num : Eff Rat.num := prim Computation.Randomness.primrec_rat_num
@[effective] lemma rat_den : Eff Rat.den := prim Computation.Randomness.primrec_rat_den
@[effective] lemma rat_intCast : Eff (Int.cast : ℤ → ℚ) := prim Primrec.rat_intCast

end Eff

/-! ### Reals -/

private def bothCuts (x : ℝ) : Info :=
  fun i => (∃ q : ℚ, i = Nat.pair 0 (encode q) ∧ (q : ℝ) < x) ∨
    (∃ q : ℚ, i = Nat.pair 1 (encode q) ∧ x < (q : ℝ))

private lemma cuts_names (x : ℝ) : names (bothCuts x) x := by
  constructor <;> intro q <;> simp [Info.col, bothCuts]

namespace Eff

lemma real_of_cuts {f : X → ℝ}
    (l : Eff fun x (q : ℚ) => (q : ℝ) < f x)
    (u : Eff fun x (q : ℚ) => f x < (q : ℝ)) : Eff f :=
  Eff.by_names (fun x => bothCuts (f x)) (by unfold bothCuts; effective) fun _ => cuts_names _

private lemma lowerCut : Eff fun (x : ℝ) (q : ℚ) => (q : ℝ) < x :=
  Eff.on_names (fun p q => p (Nat.pair 0 (encode q))) (by effective)
    fun _ _ h => funext fun q => propext (h.1 q)

private lemma upperCut : Eff fun (x : ℝ) (q : ℚ) => x < (q : ℝ) :=
  Eff.on_names (fun p q => p (Nat.pair 1 (encode q))) (by effective)
    fun _ _ h => funext fun q => propext (h.2 q)

@[effective] lemma real_lt : Eff ((· < ·) : ℝ → ℝ → Prop) := by
  apply Eff.curry
  have := lowerCut
  have := upperCut
  have h : Eff fun t : ℝ × ℝ => ∃ q : ℚ, t.1 < (q : ℝ) ∧ (q : ℝ) < t.2 := by effective
  exact h.iff fun _ => ⟨fun ⟨_, a, b⟩ => a.trans b, exists_rat_btwn⟩

@[effective] lemma real_cast : Eff (Rat.cast : ℚ → ℝ) := by
  apply real_of_cuts <;> simp only [Rat.cast_lt] <;> effective

lemma real {f : X → ℝ}
    (l : Eff fun x t => t < f x)
    (u : Eff fun x t => f x < t) : Eff f := by
  apply real_of_cuts <;> effective

end Eff

instance : Admissible ℝ where
  from_cont := by
    intro X _ f h
    apply Eff.real
    · exact Eff.curry ((h.comp Eff.fst).apps (Eff.real_lt.comp Eff.snd))
    · exact Eff.curry ((h.comp Eff.fst).apps
        (show Eff fun (t : X × ℝ) y => y < t.2 from by effective))

instance : EffT2 ℝ where
  ne := by
    change Eff fun x y : ℝ => x ≠ y
    simp only [ne_iff_lt_or_gt]
    effective

lemma Named.isOpen_real {P : ℝ → Prop} (h : Named P) : IsOpen {x | P x} := by
  obtain ⟨r, hr⟩ := h
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have gain : ∀ᶠ y in 𝓝 x, r.app (bothCuts y) 0 := by
    apply Info.app_eventually _ ((hr _ _ (cuts_names x)).mpr hx)
    rintro k (⟨q, rfl, h⟩ | ⟨q, rfl, h⟩)
    · exact (eventually_gt_nhds h).mono fun _ h => .inl ⟨q, rfl, h⟩
    · exact (eventually_lt_nhds h).mono fun _ h => .inr ⟨q, rfl, h⟩
  exact gain.mono fun _ => (hr _ _ (cuts_names _)).mp

/-- Existential quantification over the reals. The algorithm just tests on the
rationals; for nameable predicates these suffice. -/
instance : Overt ℝ where
  ex := by
    refine (show Eff fun P : ℝ → Prop => ∃ q : ℚ, P q from by effective).agree fun P h =>
      propext ⟨fun ⟨_, h⟩ => ⟨_, h⟩, ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨_, hy, q, rfl⟩ := mem_closure_iff_nhds.mp (Rat.denseRange_cast x) _ (h.isOpen_real.mem_nhds hx)
    exact ⟨q, hy⟩

/-! ### Real operations -/

namespace Eff

lemma monotone_dense {f : X → ℝ → ℝ} (m : ∀ x, Monotone (f x))
    (c : ∀ x, Continuous (f x))
    (h : Eff fun x (q : ℚ) => f x q) : Eff f := by
  apply Eff.curry
  apply Eff.real
  · apply Eff.curry
    have h' : Eff fun t : (X × ℝ) × ℝ =>
        ∃ q : ℚ, (q : ℝ) < t.1.2 ∧ t.2 < f t.1.1 q := by effective
    refine h'.iff ?_
    rintro ⟨⟨x, y⟩, z⟩
    refine ⟨fun ⟨_, a, b⟩ => b.trans_le (m x a.le), fun hz => ?_⟩
    obtain ⟨_, _, ⟨a, b⟩, k⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((c x).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hz))
    obtain ⟨q, l, r⟩ := exists_rat_btwn a
    exact ⟨q, r, k ⟨l, r.trans b⟩⟩
  · apply Eff.curry
    have h' : Eff fun t : (X × ℝ) × ℝ =>
        ∃ q : ℚ, t.1.2 < (q : ℝ) ∧ f t.1.1 q < t.2 := by effective
    refine h'.iff ?_
    rintro ⟨⟨x, y⟩, z⟩
    refine ⟨fun ⟨_, a, b⟩ => (m x a.le).trans_lt b, fun hz => ?_⟩
    obtain ⟨_, _, ⟨a, b⟩, k⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((c x).continuousAt.preimage_mem_nhds (Iio_mem_nhds hz))
    obtain ⟨q, l, r⟩ := exists_rat_btwn b
    exact ⟨q, l, k ⟨a.trans l, r⟩⟩

lemma monotone_symmetric {f : ℝ → ℝ → ℝ} (symm : ∀ x y, f x y = f y x)
    (m : ∀ x, Monotone (f x))
    (c : ∀ x, Continuous (f x))
    (h : Eff fun p q : ℚ => f p q) : Eff f := by
  have g : Eff fun p : ℚ => f p := monotone_dense (fun _ => m _) (fun _ => c _) h
  apply monotone_dense m c
  exact (show Eff fun x (q : ℚ) => f q x from by effective).congr fun x =>
    funext fun _ => symm _ _

@[effective] lemma real_zero : Eff (0 : ℝ) := by
  simpa using real_cast.app (Eff.any 0)

@[effective] lemma real_one : Eff (1 : ℝ) := by
  simpa using real_cast.app (Eff.any 1)

@[effective] lemma real_intCast : Eff (Int.cast : ℤ → ℝ) := by
  simpa using real_cast.comp rat_intCast

@[effective] lemma real_decimal (m : ℕ) (s : Bool) (e : ℕ) :
    Eff (OfScientific.ofScientific m s e : ℝ) := by
  rw [← Rat.cast_ofScientific]
  effective

@[effective] lemma real_neg : Eff ((- ·) : ℝ → ℝ) := by
  apply real_of_cuts
  · apply Eff.curry
    refine (show Eff fun t : ℝ × ℚ => t.1 < ((-t.2 : ℚ) : ℝ) from by effective).iff fun t => ?_
    rw [Rat.cast_neg]
    exact lt_neg
  · apply Eff.curry
    refine (show Eff fun t : ℝ × ℚ => ((-t.2 : ℚ) : ℝ) < t.1 from by effective).iff fun t => ?_
    rw [Rat.cast_neg]
    exact _root_.neg_lt

@[effective] lemma real_add : Eff ((· + ·) : ℝ → ℝ → ℝ) := by
  apply monotone_symmetric add_comm (fun _ _ _ h => add_le_add le_rfl h)
    (fun _ => continuous_const.add continuous_id)
  simp only [← Rat.cast_add]
  effective

@[effective] lemma real_max : Eff (max : ℝ → ℝ → ℝ) := by
  apply Eff.curry
  apply Eff.real
  · simp only [lt_max_iff]
    effective
  · simp only [max_lt_iff]
    effective

@[effective] lemma real_min : Eff (min : ℝ → ℝ → ℝ) := by
  apply Eff.curry
  apply Eff.real
  · simp only [lt_min_iff]
    effective
  · simp only [min_lt_iff]
    effective

@[effective] lemma real_abs : Eff ((|·|) : ℝ → ℝ) := by
  simp only [abs_eq_max_neg]
  effective

@[effective] lemma real_mul : Eff ((· * ·) : ℝ → ℝ → ℝ) := by
  let g := fun x y : ℝ => max x 0 * max y 0
  have hg : Eff g := by
    unfold g
    refine monotone_symmetric (fun _ _ => mul_comm _ _)
      (fun _ _ _ h => mul_le_mul_of_nonneg_left (max_le_max h le_rfl) (le_max_right ..))
      (fun _ => continuous_const.mul (continuous_id.max continuous_const)) ?_
    have e := show Eff (fun p q : ℚ => ((max p 0 * max q 0 : ℚ) : ℝ)) from by effective
    simpa only [Rat.cast_mul, Rat.cast_max, Rat.cast_zero] using e
  have h : Eff fun x y => g x y - g x (-y) - (g (-x) y - g (-x) (-y)) := by effective
  simpa only [g, ← mul_sub, ← sub_mul, max_zero_sub_max_neg_zero_eq_self] using h

/-- Effective iff both strict inequalities, possibly scaled by a positive factor,
are semidecidable. Here both comparisons are on uncurried functions for convenience. -/
lemma real_scale {f : X → ℝ} (g : X → ℝ) (pos : ∀ x, 0 < g x)
    (l : Eff fun t : X × ℝ => t.2 * g t.1 < f t.1 * g t.1)
    (u : Eff fun t : X × ℝ => f t.1 * g t.1 < t.2 * g t.1) : Eff f :=
  Eff.real (Eff.curry (l.iff fun _ => mul_lt_mul_iff_of_pos_right (pos _)))
    (Eff.curry (u.iff fun _ => mul_lt_mul_iff_of_pos_right (pos _)))

@[effective] lemma real_inv {f : X → ℝ} (hf : Eff f) (nz : ∀ x, f x ≠ 0) :
    Eff fun x => (f x)⁻¹ := by
  apply real_scale (fun x => f x ^ 2) (fun x => sq_pos_of_ne_zero (nz x)) <;>
    simp only [pow_two, inv_mul_cancel_left₀ (nz _)] <;> effective

@[effective] lemma real_div {f g : X → ℝ} (hf : Eff f) (hg : Eff g) (nz : ∀ x, g x ≠ 0) :
    Eff fun x => f x / g x := by
  simp only [div_eq_mul_inv]
  have := hg.real_inv nz
  effective

@[effective] lemma real_sqrt : Eff Real.sqrt := by
  apply Eff.real
  · apply Eff.curry
    refine (show Eff fun t : ℝ × ℝ => t.2 < 0 ∨ t.2 ^ 2 < t.1 from by effective).iff fun t => ?_
    rcases lt_or_ge t.2 0 with h | h
    · exact iff_of_true (.inl h) (h.trans_le (Real.sqrt_nonneg _))
    · exact (or_iff_right h.not_gt).trans (Real.lt_sqrt h).symm
  · apply Eff.curry
    refine (show Eff fun t : ℝ × ℝ => 0 < t.2 ∧ t.1 < t.2 ^ 2 from by effective).iff fun t => ?_
    refine ⟨fun ⟨p, h⟩ => (Real.sqrt_lt' p).mpr h, fun h => ?_⟩
    have p := (Real.sqrt_nonneg _).trans_lt h
    exact ⟨p, (Real.sqrt_lt' p).mp h⟩

/-! ### Complex operations -/

private lemma complex_parts : Eff fun z : ℂ => (z.re, z.im) := Eff.via _

@[effective] lemma complex_re : Eff Complex.re := Eff.fst.comp complex_parts
@[effective] lemma complex_im : Eff Complex.im := Eff.snd.comp complex_parts

lemma complex {f : X → ℂ} (r : Eff fun x => (f x).re) (i : Eff fun x => (f x).im) :
    Eff f :=
  Eff.of_via (fun z : ℂ => (z.re, z.im)) (r.prod i)

@[effective] lemma complex_mk : Eff Complex.mk := Eff.curry (complex Eff.fst Eff.snd)

@[effective] lemma complex_ofReal : Eff Complex.ofReal :=
  show Eff (fun x => Complex.mk x 0) from by effective

@[effective] lemma complex_I : Eff Complex.I :=
  show Eff (Complex.mk 0 1) from by effective

@[effective] lemma complex_zero : Eff (0 : ℂ) := complex_ofReal.app real_zero
@[effective] lemma complex_one : Eff (1 : ℂ) := complex_ofReal.app real_one

@[effective] lemma complex_intCast : Eff (Int.cast : ℤ → ℂ) := by
  simpa using complex_ofReal.comp real_intCast

@[effective] lemma complex_ratCast : Eff (Rat.cast : ℚ → ℂ) := by
  simpa using complex_ofReal.comp real_cast

@[effective] lemma complex_decimal (m : ℕ) (s : Bool) (e : ℕ) :
    Eff (OfScientific.ofScientific m s e : ℂ) := by
  rw [← Rat.cast_ofScientific]
  effective

@[effective] lemma complex_neg : Eff ((- ·) : ℂ → ℂ) := by
  apply complex <;> simp only [Complex.neg_re, Complex.neg_im] <;> effective

@[effective] lemma complex_add : Eff ((· + ·) : ℂ → ℂ → ℂ) := by
  apply Eff.curry
  apply complex <;> simp only [Complex.add_re, Complex.add_im] <;> effective

@[effective] lemma complex_mul : Eff ((· * ·) : ℂ → ℂ → ℂ) := by
  apply Eff.curry
  apply complex <;> simp only [Complex.mul_re, Complex.mul_im] <;> effective

@[effective] lemma complex_real_smul : Eff ((· • ·) : ℝ → ℂ → ℂ) := by
  simp only [Complex.real_smul]
  effective

@[effective] lemma complex_conj : Eff (starRingEnd ℂ : ℂ → ℂ) := by
  apply complex <;> simp only [Complex.conj_re, Complex.conj_im] <;> effective

@[effective] lemma complex_star : Eff (star : ℂ → ℂ) := complex_conj

@[effective] lemma complex_normSq : Eff (Complex.normSq : ℂ → ℝ) := by
  change Eff fun z => Complex.normSq z
  simp only [Complex.normSq_apply]
  effective

@[effective] lemma complex_inv {f : X → ℂ} (hf : Eff f) (nz : ∀ x, f x ≠ 0) :
    Eff fun x => (f x)⁻¹ := by
  apply complex <;>
    simp only [Complex.inv_re, Complex.inv_im] <;>
    effective <;>
    exact fun x => by simpa [Complex.normSq_eq_norm_sq] using nz x

@[effective] lemma complex_div {f g : X → ℂ} (hf : Eff f) (hg : Eff g) (nz : ∀ x, g x ≠ 0) :
    Eff fun x => f x / g x := by
  simp only [div_eq_mul_inv]
  have := hg.complex_inv nz
  effective

end Eff

instance : Overt ℂ :=
  Overt.surj _ Eff.complex_mk.uncurry fun z => ⟨(z.re, z.im), rfl⟩

instance : EffT2 ℂ where
  ne := by
    apply Eff.curry
    simp only [Ne, Complex.ext_iff]
    effective

instance : Admissible ℂ := Admissible.via (fun z : ℂ => (z.re, z.im))

/-! ### Metric approximation -/

/-- A family of certified approximations. No structure on the indices needed:
we just ask that we can semidecide whether there exists an approximant satisfying
any given effective open test. In particular, this holds for effective families
with an overt index type. -/
structure Approximated [PseudoMetricSpace Y] (f : X → Y) where
  Idx : X → Type
  val (x : X) : Idx x → Y
  err (x : X) : Idx x → ℝ
  bound (x : X) (i : Idx x) : dist (f x) (val x i) ≤ err x i
  small (x : X) (r : ℝ) : 0 < r → ∃ i, err x i < r
  eff : Eff fun x (P : Y → ℝ → Prop) => ∃ i, P (val x i) (err x i)

/-- Computational interface for a metric space: compute the distance, and
recover an element from certified approximations. -/
class EffMetric (Y : Type) [Rep Y] [PseudoMetricSpace Y] : Prop where
  distance : Eff (dist : Y → Y → ℝ)
  ofApprox : ∀ {X : Type} [Rep X] {f : X → Y}, Approximated f → Eff f

attribute [effective] EffMetric.distance

namespace Approximated

variable [PseudoMetricSpace Y] {f : X → Y} (a : Approximated f)

lemma test {u : Z → X} {P : Z → Y → ℝ → Prop} (hu : Eff u) (h : Eff P) :
    Eff fun z => ∃ i, P z (a.val (u z) i) (a.err (u z) i) :=
  (a.eff.comp hu).apps h

include a in
lemma project [PseudoMetricSpace Z] [EffMetric Z]
    (g : Y → Z) (hg : Eff g) (h : ∀ y y', dist (g y) (g y') ≤ dist y y') :
    Eff fun x => g (f x) :=
  EffMetric.ofApprox {
    Idx := a.Idx
    val := fun x i => g (a.val x i)
    err := a.err
    bound := fun x i => (h _ _).trans (a.bound x i)
    small := a.small
    eff := Eff.curry <| a.test Eff.fst
      (show Eff fun (t : X × (Z → ℝ → Prop)) y => t.2 (g y) from by effective)
  }

end Approximated

namespace Eff

variable [PseudoMetricSpace Y] [EffMetric Y] {f : X → Y} [Overt I]

/-- To show `f` effective, give approximants with arbitrarily small error bound. -/
lemma approx (a : X → I → Y) (e : X → I → ℝ) (ha : Eff a) (he : Eff e)
    (bound : ∀ x i, dist (f x) (a x i) ≤ e x i)
    (small : ∀ x r, 0 < r → ∃ i, e x i < r) : Eff f :=
  EffMetric.ofApprox ⟨fun _ => I, a, e, bound, small, by effective⟩

lemma approx_guard (D : X → I → Prop)
    (a : {t : X × I // D t.1 t.2} → Y) (e : {t : X × I // D t.1 t.2} → ℝ)
    (hd : Eff D) (ha : Eff a) (he : Eff e)
    (bound : ∀ t, dist (f t.val.1) (a t) ≤ e t)
    (small : ∀ x r, 0 < r → ∃ i h, e ⟨(x, i), h⟩ < r) : Eff f := by
  refine EffMetric.ofApprox {
    Idx := fun x => {i // D x i}
    val := fun x i => a ⟨(x, i.val), i.property⟩
    err := fun x i => e ⟨(x, i.val), i.property⟩
    bound := fun x i => bound ⟨(x, i.val), i.property⟩
    small := ?_
    eff := ?_
  }
  · simpa only [Subtype.exists] using small
  · simp only [Subtype.exists]
    effective

end Eff

instance : EffMetric ℝ where
  distance := by
    change Eff fun x y : ℝ => |x - y|
    effective
  ofApprox := by
    intro X _ f a
    have b (x : X) (i : a.Idx x) := abs_le.mp (show |f x - a.val x i| ≤ _ from a.bound x i)
    apply Eff.real
    · apply Eff.curry
      refine (a.test Eff.fst
        (show Eff fun (t : X × ℝ) (y r : ℝ) => t.2 < y - r from by effective)).iff ?_
      rintro ⟨x, t⟩
      dsimp only
      constructor
      · rintro ⟨i, h⟩; linarith only [h, (b x i).1]
      intro h
      obtain ⟨i, hi⟩ := a.small x _ (half_pos (sub_pos.mpr h))
      exact ⟨i, by linarith only [hi, (b x i).2]⟩
    · apply Eff.curry
      refine (a.test Eff.fst
        (show Eff fun (t : X × ℝ) (y r : ℝ) => y + r < t.2 from by effective)).iff ?_
      rintro ⟨x, t⟩
      dsimp only
      constructor
      · rintro ⟨i, h⟩; linarith only [h, (b x i).2]
      intro h
      obtain ⟨i, hi⟩ := a.small x _ (half_pos (sub_pos.mpr h))
      exact ⟨i, by linarith only [hi, (b x i).1]⟩

instance : EffMetric ℂ where
  distance := by
    change Eff fun z w : ℂ => dist z w
    simp only [dist_eq_norm, Complex.norm_def]
    effective
  ofApprox a :=
    Eff.complex
      (a.project _ Eff.complex_re fun z w => by
        simpa [dist_eq_norm] using Complex.abs_re_le_norm (z - w))
      (a.project _ Eff.complex_im fun z w => by
        simpa [dist_eq_norm] using Complex.abs_im_le_norm (z - w))

section
variable [PseudoMetricSpace Y] [EffMetric Y]

instance {P : Y → Prop} : EffMetric (Subtype P) where
  distance := show Eff fun x y : Subtype P => dist x.val y.val from by effective
  ofApprox a := Eff.subtype (a.project _ Eff.subtype_val fun _ _ => le_rfl)

instance [PseudoMetricSpace Z] [EffMetric Z] : EffMetric (Y × Z) where
  distance := by
    change Eff fun x y : Y × Z => dist x y
    simp only [Prod.dist_eq]
    effective
  ofApprox a :=
    (a.project _ Eff.fst fun _ _ => le_max_left ..).prod
      (a.project _ Eff.snd fun _ _ => le_max_right ..)

variable [Fintype I] [EffDiscrete I]

instance : EffMetric (I → Y) where
  distance := by
    apply Eff.curry
    apply Eff.real
    · have h (x y : I → Y) (r : ℝ) :
          r < dist x y ↔ ¬ (0 ≤ r ∧ ∀ i, dist (x i) (y i) ≤ r) := by
        rw [← not_le]
        exact not_congr
          ⟨fun h => ⟨dist_nonneg.trans h, (dist_pi_le_iff (dist_nonneg.trans h)).mp h⟩,
            fun h => (dist_pi_le_iff h.1).mpr h.2⟩
      simp only [h]
      effective
    · have h (x y : I → Y) (r : ℝ) :
          dist x y < r ↔ 0 < r ∧ ∀ i, dist (x i) (y i) < r :=
        ⟨fun h => ⟨dist_nonneg.trans_lt h, (dist_pi_lt_iff (dist_nonneg.trans_lt h)).mp h⟩,
          fun h => (dist_pi_lt_iff h.1).mpr h.2⟩
      simp only [h]
      effective
  ofApprox a :=
    Eff.of_pointwise fun i =>
      a.project (fun g => g i) (by effective) (fun x y => dist_le_pi_dist x y i)

end

instance {J : Type} [Rep J] [Fintype I] [Fintype J] [EffDiscrete I] [EffDiscrete J]
    [SeminormedAddCommGroup Y] [EffMetric Y] : EffMetric (Matrix I J Y) :=
  inferInstanceAs (EffMetric (I → J → Y))

@[effective]
lemma Eff.norm_eff [SeminormedAddCommGroup Y] [EffMetric Y] (h : Eff (0 : Y)) :
    Eff (norm : Y → ℝ) := by
  simpa using (show Eff fun y : Y => dist y 0 from by effective)

example : Eff fun A : Matrix (Fin 3) (Fin 3) ℂ => ‖A‖ := by effective

example : Eff fun A : (Fin 3 → ℝ) × ℝ => ‖A‖ := by effective

example : Eff fun A B : Matrix (Fin 3) (Fin 3) ℝ => dist A B := by effective

example [Fintype I] [EffDiscrete I] [DecidableEq I] :
    Eff fun A : {A : Matrix I I ℝ // A.det ≠ 0} => ‖A.val⁻¹‖ := by
  effective
  exact fun x => x.property

/-! ### Standard computability of real values -/

lemma eff_real_iff_cuts (x : ℝ) :
    Eff x ↔ REPred (fun q : ℚ => (q : ℝ) < x) ∧ REPred (fun q : ℚ => x < (q : ℝ)) := by
  rw [← eff_RE, ← eff_RE]
  refine ⟨fun h => ⟨by effective, by effective⟩, fun h => ?_⟩
  exact (Eff.real_of_cuts (f := fun _ : Unit => x) h.1.const h.2.const).app (Eff.any ())

variable {A : Type} [Rep A] [Primcodable A] [StdRep A]

lemma eff_uniform_cuts (f : A → ℝ) :
    Eff f ↔ REPred (fun t : A × ℚ => (t.2 : ℝ) < f t.1) ∧
      REPred (fun t : A × ℚ => f t.1 < (t.2 : ℝ)) := by
  rw [← eff_RE, ← eff_RE]
  exact ⟨fun h => ⟨by effective, by effective⟩,
    fun h => Eff.real_of_cuts (Eff.curry h.1) (Eff.curry h.2)⟩

/-- In a space with effective metric interface and a dense enumeration,
uniform computability (on a discrete type) amounts to a computable sequence
of approximations by those dense points. -/
lemma eff_uniform_approx {B : Type} [Rep B] [Primcodable B] [StdRep B]
    [PseudoMetricSpace Y] [EffMetric Y] {d : B → Y} (hd : Eff d) (dense : DenseRange d)
    (f : A → Y) :
    Eff f ↔ ∃ g : A × ℕ → B, Computable g ∧ ∀ x n, dist (f x) (d (g (x, n))) ≤ (1 / 2 : ℝ) ^ n := by
  constructor
  · intro h
    have k : Eff fun t : (A × ℕ) × B => dist (f t.1.1) (d t.2) < (1 / 2 : ℝ) ^ t.1.2 := by
      effective
      exact fun _ => two_ne_zero
    obtain ⟨g, hg, G⟩ := RE.choose (eff_RE.mp k)
      fun t => dense.exists_dist_lt (f t.1) (pow_pos (half_pos zero_lt_one) t.2)
    exact ⟨g, hg, fun x n => (G (x, n)).le⟩
  · rintro ⟨g, hg, G⟩
    have := eff_computable.mpr hg
    exact Eff.approx (fun x n => d (g (x, n))) (fun _ n => (1 / 2 : ℝ) ^ n)
      (by effective) (by effective; exact fun _ => two_ne_zero) G
      (fun _ _ hr => exists_pow_lt_of_lt_one hr (half_lt_self zero_lt_one))

lemma eff_real_iff_approx (x : ℝ) :
    Eff x ↔ ∃ g : ℕ → ℚ, Computable g ∧ ∀ n, dist x (g n : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
  have k := eff_uniform_approx Eff.real_cast Rat.denseRange_cast (fun _ : Unit => x)
  constructor
  · intro h
    obtain ⟨g, hg, G⟩ := k.mp h.const
    exact ⟨_, hg.comp ((Computable.const ()).pair Computable.id), G ()⟩
  · rintro ⟨g, hg, G⟩
    exact (k.mpr ⟨_, hg.comp Computable.snd, fun _ => G⟩).app (Eff.any ())

/-! ### Precision-access interpretation -/

lemma Eff.of_graph [Overt Y] [Admissible Y] {f : X → Y}
    (h : Eff fun x y => y = f x) : Eff f := by
  apply Admissible.from_cont
  have g : Eff fun x (P : Y → Prop) => ∃ y, y = f x ∧ P y := by effective
  simpa using g

lemma Eff.eopen_std {P : X → A → Prop} (h : Eff P) :
    ∃ g : Info → A → Prop, EOpen g ∧ ∀ p x, names p x → ∀ a, g p a ↔ P x a := by
  obtain ⟨r, hr, H⟩ := h.out
  obtain ⟨u, hu, hu'⟩ := StdRep.uniform (A := A)
  exact ⟨fun p a => (Info.app r p).app (u a) 0,
    EOpen.app' ((EOpen.of_re hr).app EOpen.id) (EOpen.of_re hu) (Primrec.const 0),
    fun p x hx a => H p x hx _ a (hu' a)⟩

section
variable {B : Type} [Rep B] [Primcodable B] [StdRep B]

private def transcript (q : ℕ → A) : Info := fun k => ∃ n, k = encode (n, q n)

omit [Rep A] [StdRep A] [Rep B] [StdRep B] in
private lemma transcript_test {g : Info → B → Prop} (h : EOpen g) :
    ∃ R : (List (ℕ × A) × B) × ℕ → Prop, PrimrecPred R ∧
      ∀ q : ℕ → A, ∀ b, g (transcript q) b ↔ ∃ l t, R ((l, b), t) ∧ ∀ z ∈ l, q z.1 = z.2 := by
  have k : REPred fun z : List (ℕ × A) × B => g (Info.table (z.1.map encode)) z.2 :=
    RE.comp h.re (show Primrec (fun z : List (ℕ × A) × B => (z.1.map encode, z.2)) from by primrec)
  obtain ⟨R, r, H, -⟩ := RE.stages k
  refine ⟨R, r, fun q b => ?_⟩
  constructor
  · intro hb
    obtain ⟨s, hs, gain⟩ := h.scott b _ hb
    let l := s.attach.map fun i =>
      let n := (hs i.val i.property).choose
      (n, q n)
    have incl : Info.table s ≤ Info.table (l.map encode) := by
      intro i hi
      apply List.mem_map.mpr
      exact ⟨_, List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_attach .., rfl⟩,
        (hs i hi).choose_spec.symm⟩
    obtain ⟨t, ht⟩ := (H (l, b)).mp (gain _ incl)
    exact ⟨l, t, ht, fun _ hz => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; rfl⟩
  · rintro ⟨l, t, ht, hq⟩
    refine ((h.scott b).subst _).mpr ⟨_, (H (l, b)).mpr ⟨t, ht⟩, fun i hi => ?_⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hi
    exact ⟨z.1, by rw [hq z hz]⟩

variable [PseudoMetricSpace X] [EffMetric X]

private structure Request (P : X → Prop) (d : A → X) where
  x : Subtype P
  q : ℕ → A
  approx (n : ℕ) : dist x.val (d (q n)) ≤ (1 / 2 : ℝ) ^ n

variable {P : X → Prop} {d : A → X}

private instance : Rep (Request P d) :=
  Rep.via (fun s => Raw.mk (transcript s.q))

private lemma eff_request (hd : Eff d) :
    Eff fun s : Request P d => s.x := by
  have hq : Eff fun s : Request P d => s.q := by
    let : Overt A := StdRep.overt
    let : Admissible A := StdRep.admissible
    apply Eff.curry
    apply Eff.of_graph
    have := Eff.raw_bits.comp (Eff.via (fun s : Request P d => Raw.mk (transcript s.q)))
    change Eff (fun s : Request P d => transcript s.q) at this
    have h : Eff fun (t : Request P d × ℕ) b => transcript t.1.q (encode (t.2, b)) := by effective
    simpa [transcript] using h
  exact Eff.subtype <| Eff.approx (fun s n => d (s.q n)) (fun _ n => (1 / 2 : ℝ) ^ n)
    (by effective) (by effective; exact fun _ => two_ne_zero) Request.approx
    (fun _ _ hr => exists_pow_lt_of_lt_one hr (half_lt_self zero_lt_one))

/-- What `Eff` gives on e.g. Euclidean spaces, even with additional discrete
parameters and an input promise.

One primitive-recursive check (test `R` on finite query answers and extra natural)
semidecides that `b` is a good approximation to the result, given precision
access to the input. Thus, if `e` has dense range, we can compute such an
approximation by searching (the search just has to work with a fixed input oracle
throughout the particular computation). -/
lemma Eff.precision_access {U : Type} [Rep U] [Primcodable U] [StdRep U]
    [PseudoMetricSpace Y] [EffMetric Y]
    {f : U → Subtype P → Y} (hf : Eff f)
    (hd : Eff d) {e : B → Y} (he : Eff e) :
    ∃ R : (List (ℕ × A) × (U × ℕ × B)) × ℕ → Prop, PrimrecPred R ∧
      ∀ (x : Subtype P) (q : ℕ → A), (∀ n, dist x.val (d (q n)) ≤ (1 / 2 : ℝ) ^ n) →
        ∀ u n b, (dist (f u x) (e b) < (1 / 2 : ℝ) ^ n ↔
          ∃ l t, R ((l, u, n, b), t) ∧ ∀ z ∈ l, q z.1 = z.2) := by
  have := eff_request (P := P) hd
  have h : Eff fun (s : Request P d) (t : U × ℕ × B) =>
      dist (f t.1 s.x) (e t.2.2) < (1 / 2 : ℝ) ^ t.2.1 := by
    effective
    exact fun _ => two_ne_zero
  obtain ⟨_, hg, H⟩ := h.eopen_std
  obtain ⟨_, r, T⟩ := transcript_test (A := A) hg
  exact ⟨_, r, fun x q a u n b => (H _ ⟨x, q, a⟩ rfl (u, n, b)).symm.trans (T q _)⟩

end

/-! ### Dense sequences -/

/-- Spaces with an effective dense sequence (in particular nonempty). -/
class EffSeparable (Y : Type) [Rep Y] [TopologicalSpace Y] : Prop where
  dense : ∃ d : ℕ → Y, Eff d ∧ DenseRange d

lemma eff_surj_std [Nonempty A] : ∃ d : ℕ → A, Eff d ∧ Function.Surjective d := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨fun n => (decode n).getD a, Eff.prim (Primrec.option_getD.comp .decode (.const _)),
    fun x => ⟨encode x, by simp⟩⟩

lemma EffSeparable.of_dense [TopologicalSpace Y] [Nonempty A] {d : A → Y} (hd : Eff d)
    (h : DenseRange d) : EffSeparable Y :=
  let ⟨_, he, s⟩ := eff_surj_std (A := A)
  ⟨_, hd.comp he, Dense.mono (by rintro _ ⟨a, rfl⟩; obtain ⟨n, rfl⟩ := s a; exact ⟨n, rfl⟩) h⟩

instance : EffSeparable ℝ := EffSeparable.of_dense Eff.real_cast Rat.denseRange_cast

section
variable [TopologicalSpace Y] [TopologicalSpace Z] [EffSeparable Y]

lemma EffSeparable.image {f : Y → Z} (h : Eff f) (c : Continuous f)
    (d : DenseRange f) : EffSeparable Z :=
  let ⟨_, he, de⟩ := EffSeparable.dense (Y := Y)
  ⟨_, h.comp he, d.comp de c⟩

instance [EffSeparable Z] : EffSeparable (Y × Z) :=
  let ⟨_, hf, df⟩ := EffSeparable.dense (Y := Y)
  let ⟨_, hg, dg⟩ := EffSeparable.dense (Y := Z)
  EffSeparable.of_dense ((hf.comp Eff.fst).prod (hg.comp Eff.snd)) (df.prodMap dg)

instance : EffSeparable ℂ :=
  EffSeparable.image Eff.complex_mk.uncurry Complex.equivRealProdCLM.symm.continuous
    Complex.equivRealProdCLM.symm.surjective.denseRange

variable [Finite I] [EffDiscrete I]

lemma eff_surj_pi_nat : ∃ d : ℕ → I → ℕ, Eff d ∧ Function.Surjective d := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let get := fun (k i : ℕ) => (((decode k).getD [] : List ℕ)[i]?).getD 0
  have : Eff get := Eff.prim₂ (by unfold get; primrec)
  refine ⟨fun k i => get k (e i).val, by effective, fun f => ?_⟩
  exact ⟨encode (List.ofFn fun j => f (e.symm j)), funext fun i => by simp [get]⟩

instance : EffSeparable (I → Y) := by
  obtain ⟨f, hf, df⟩ := EffSeparable.dense (Y := Y)
  obtain ⟨g, hg, s⟩ := eff_surj_pi_nat (I := I)
  refine ⟨fun n i => f (g n i), by effective, ?_⟩
  refine Dense.mono ?_ (DenseRange.piMap (f := fun _ : I => f) fun _ => df)
  rintro _ ⟨a, rfl⟩
  obtain ⟨n, rfl⟩ := s a
  exact ⟨n, rfl⟩

instance {J : Type} [Rep J] [Finite J] [EffDiscrete J] : EffSeparable (Matrix I J Y) :=
  inferInstanceAs (EffSeparable (I → J → Y))

end

/-! ### Effective compactness of the interval and Hilbert cube -/

private lemma eff_digits : Eff (@Real.ofDigits 2) := by
  refine Eff.approx
    (fun x n => ∑ i ∈ Finset.range n, Real.ofDigitsTerm x i)
    (fun _ n => ((2 : ℝ)⁻¹) ^ n) ?_ ?_ ?_ ?_
  · unfold Real.ofDigitsTerm
    effective
    intro; positivity
  · effective
    exact fun _ => two_ne_zero
  · intro x n
    rw [Real.ofDigits_eq_sum_add_ofDigits x n, Real.dist_eq, add_sub_cancel_left,
      abs_of_nonneg (mul_nonneg (by positivity) (Real.ofDigits_nonneg _)), Nat.cast_ofNat, inv_pow]
    exact mul_le_of_le_one_right (by positivity) (Real.ofDigits_le_one _)
  · exact fun _ _ hr => exists_pow_lt_of_lt_one hr (by norm_num)

/-- Effective image of Cantor space, by binary expansion. -/
lemma eff_interval_image :
    ∃ f : (ℕ → Bool) → Set.Icc (0 : ℝ) 1, Eff f ∧ Function.Surjective f := by
  refine ⟨fun x => ⟨Real.ofDigits (fun i => finTwoEquiv.symm (x i)),
    Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩,
    Eff.subtype (eff_digits.comp (by effective)), ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨x, _, hx⟩ := Real.ofDigits_SurjOn (by decide : 1 < 2) hy
  exact ⟨fun i => finTwoEquiv (x i), Subtype.ext (by simpa)⟩

instance : KC (Set.Icc (0 : ℝ) 1) :=
  let ⟨_, h, s⟩ := eff_interval_image
  KC.surj _ h s

lemma KC.pi_of_cantor {f : (ℕ → Bool) → Y} (hf : Eff f) (s : Function.Surjective f) :
    KC (A → Y) := by
  refine KC.surj (fun (x : ℕ → Bool) (a : A) => f fun n => x (encode (a, n))) (by effective) ?_
  intro g
  choose y hy using fun a => s (g a)
  refine ⟨Function.extend encode (fun t : A × ℕ => y t.1 t.2) (fun _ => false),
    funext fun a => ?_⟩
  simp only [encode_injective.extend_apply, hy]

lemma KC.cube : KC (A → Set.Icc (0 : ℝ) 1) :=
  let ⟨_, h, s⟩ := eff_interval_image
  KC.pi_of_cantor h s

instance : KC (ℕ → Set.Icc (0 : ℝ) 1) := KC.cube

variable {a b : ℝ}

lemma KC.Icc (ha : Eff a) (hb : Eff b) : KC (Set.Icc a b) := by
  obtain h | h := le_or_gt a b
  · rw [← segment_eq_Icc h, segment_eq_image, Set.image_eq_range]
    exact KC.range (by effective)
  · have : IsEmpty (Set.Icc a b) := ⟨fun x => h.not_ge (x.property.1.trans x.property.2)⟩
    exact KC.empty

@[effective]
lemma Eff.projIcc (ha : Eff a) (hb : Eff b) (h : a ≤ b) : Eff (Set.projIcc a b h) := by
  apply Eff.subtype
  change Eff (fun x ↦ max a (min b x))
  effective

lemma Overt.Icc (ha : Eff a) (hb : Eff b) : Overt (Set.Icc a b) := by
  obtain h | h := le_or_gt a b
  · exact Overt.surj _ (Eff.projIcc ha hb h) fun x => ⟨_, Set.projIcc_of_mem h x.property⟩
  · have : IsEmpty (Set.Icc a b) := ⟨fun x => h.not_ge (x.property.1.trans x.property.2)⟩
    exact Overt.empty

instance : Overt (Set.Icc (0 : ℝ) 1) := Overt.Icc Eff.real_zero Eff.real_one

namespace Eff

variable {f g t : X → ℝ}

@[effective]
lemma mem_Ioo (h : Eff fun x => f x < t x ∧ t x < g x) :
    Eff fun x => t x ∈ Set.Ioo (f x) (g x) := h

@[effective]
lemma not_mem_Icc (h : Eff fun x => ¬ (f x ≤ t x ∧ t x ≤ g x)) :
    Eff fun x => t x ∉ Set.Icc (f x) (g x) := h

@[effective]
lemma mem_Ioi (h : Eff fun x => f x < t x) :
    Eff fun x => t x ∈ Set.Ioi (f x) := h

@[effective]
lemma mem_Iio (h : Eff fun x => t x < g x) :
    Eff fun x => t x ∈ Set.Iio (g x) := h

@[effective]
lemma not_mem_Ici (h : Eff fun x => ¬ f x ≤ t x) :
    Eff fun x => t x ∉ Set.Ici (f x) := h

@[effective]
lemma not_mem_Iic (h : Eff fun x => ¬ t x ≤ g x) :
    Eff fun x => t x ∉ Set.Iic (g x) := h

@[effective]
lemma forall_Icc {P : ∀ x t, t ∈ Set.Icc (f x) (g x) → Prop} (hf : Eff f) (hg : Eff g)
    (h : Eff fun x t => ∀ ht, P x t ht) :
    Eff fun x => ∀ t ht, P x t ht := by
  have h' : Eff fun x => ∀ r : Set.Icc (0 : ℝ) 1,
      ∀ ht, P x ((1 - r.val) * f x + r.val * g x) ht := by effective
  refine h'.iff fun x => ⟨fun h t ht => ?_, fun h r => h _⟩
  have k := ht
  rw [← segment_eq_Icc (ht.1.trans ht.2), segment_eq_image] at k
  obtain ⟨r, hr, rfl⟩ := k
  exact h ⟨r, hr⟩ ht

/-- Consensus with a family of nonempty co-CE sets of candidates inside
an effectively compact space. -/
lemma consensus_family [KC Z] [Admissible Y] {v : X → Y}
    (good : X → Z → Prop) (ne : ∀ x, ∃ z, good x z) (hg : Eff fun x z => ¬ good x z)
    (h : Eff fun t : {t : X × Z // good t.1 t.2} => v t.val.1) :
    Eff v := by
  let w := fun t : {t : X × Z // good t.1 t.2} => v t.val.1
  have : Eff w := h
  have H : Eff fun x (P : Y → Prop) => ∀ z (hz : good x z), P (w ⟨(x, z), hz⟩) := by effective
  apply Admissible.from_cont
  exact H.congr fun x => funext fun _ => propext
    ⟨fun h => let ⟨_, hz⟩ := ne x; h _ hz, fun h _ _ => h⟩

end Eff

/-! ### Supremum -/

variable [KC I]

/-- On an effectively compact space every nameable real function is bounded
above. Use openness of the nameable predicate "r is so small that all the
values scaled by r are below 1". -/
lemma Named.bddAbove {f : I → ℝ} (h : Named f) : BddAbove (Set.range f) := by
  have g : Eff fun (f : I → ℝ) (r : ℝ) => ∀ i, f i * r < 1 := by effective
  have n := (g.named.app h).isOpen_real.mem_nhds (x := 0) (by simp)
  obtain ⟨_, r, ⟨a, b⟩, k⟩ := mem_nhds_iff_exists_Ioo_subset.mp n
  have kr := k ⟨a.trans (half_pos b), half_lt_self b⟩
  exact ⟨1 / (r / 2), Set.forall_mem_range.mpr fun i => ((lt_div_iff₀ (half_pos b)).mpr (kr i)).le⟩

variable [Overt I]

@[effective]
lemma Eff.sup_eff : Eff (iSup : (I → ℝ) → ℝ) := by
  cases isEmpty_or_nonempty I with
  | inl _ =>
    change Eff fun f : I → ℝ => ⨆ i, f i
    simp
    effective
  | inr _ =>
    apply Eff.real
    · apply Eff.curry
      refine (show Eff fun t : (I → ℝ) × ℝ => ∃ i, t.2 < t.1 i from by effective).agree
        fun t ht => propext (lt_ciSup_iff (Eff.fst.named.app ht).bddAbove).symm
    · apply Eff.curry
      have h : Eff fun t : (I → ℝ) × ℝ => ∃ r < t.2, ∀ i, t.1 i < r := by effective
      refine h.agree fun t ht => propext ?_
      have b := (Eff.fst.named.app ht).bddAbove
      refine ⟨fun ⟨_, hr, k⟩ => (ciSup_le fun i => (k i).le).trans_lt hr, fun h => ?_⟩
      obtain ⟨_, l, r⟩ := exists_between h
      exact ⟨_, r, fun i => (le_ciSup b i).trans_lt l⟩

@[effective]
lemma Eff.inf_eff : Eff (iInf : (I → ℝ) → ℝ) := by
  refine (show Eff fun f : I → ℝ => -(⨆ i, -f i) from by effective).congr fun f => ?_
  have h := Real.mul_iInf_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num) f
  simp only [neg_one_mul] at h
  rw [← h, _root_.neg_neg]

end

open scoped Topology
open Filter

variable {X Y : Type} [Rep X] [Rep Y]

/-! ### Special functions -/

namespace Eff

@[effective] lemma factorial : Eff Nat.factorial :=
  Eff.by_nat (Eff.any _) (fun i n => (i + 1) * n) (by effective) fun _ => rfl

@[effective] lemma complex_exp : Eff Complex.exp := by
  refine Eff.approx_guard (fun x (n : ℕ) => ‖x‖ / n.succ < (1 / 2 : ℝ))
    (fun t => ∑ m ∈ Finset.range t.val.2, t.val.1 ^ m / m.factorial)
    (fun t => ‖t.val.1‖ ^ t.val.2 / t.val.2.factorial * 2) ?_ ?_ ?_ ?_ ?_
  · effective <;> (intro; positivity)
  · effective
    intro; exact_mod_cast Nat.factorial_ne_zero _
  · effective
    intro; positivity
  · intro t
    rw [dist_eq_norm]
    exact Complex.exp_bound' t.property.le
  · intro x r hr
    have h : Tendsto (fun n : ℕ => ‖x‖ / n.succ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have g := ((Real.summable_pow_div_factorial ‖x‖).mul_right 2).tendsto_atTop_zero
    obtain ⟨n, hn, gn⟩ := ((h.eventually_lt_const (half_pos zero_lt_one)).and
      (g.eventually_lt_const hr)).exists
    exact ⟨n, hn, gn⟩

@[effective] lemma complex_sin : Eff Complex.sin := by
  unfold Complex.sin
  effective
  exact fun _ => two_ne_zero

@[effective] lemma complex_cos : Eff Complex.cos := by
  unfold Complex.cos
  effective
  exact fun _ => two_ne_zero

@[effective] lemma real_exp : Eff Real.exp := by unfold Real.exp; effective
@[effective] lemma real_sin : Eff Real.sin := by unfold Real.sin; effective
@[effective] lemma real_cos : Eff Real.cos := by unfold Real.cos; effective

@[effective] lemma real_log {f : X → ℝ} (hf : Eff f) (nz : ∀ x, f x ≠ 0) :
    Eff fun x => Real.log (f x) := by
  suffices Eff (fun x => Real.log |f x|) by simpa only [Real.log_abs]
  apply Eff.real
  · simp only [Real.lt_log_iff_exp_lt (abs_pos.mpr (nz _))]
    effective
  · simp only [Real.log_lt_iff_lt_exp (abs_pos.mpr (nz _))]
    effective

lemma of_unique [KC Y] [Admissible Y] (P : Y → Prop) (h : Eff fun y => ¬ P y)
    {y : Y} (hy : P y) (u : ∀ z, P z → z = y) : Eff y := by
  have := KC.subtype h
  have : Nonempty (Subtype P) := ⟨⟨y, hy⟩⟩
  exact Eff.consensus (X := Subtype P) (Eff.subtype_val.congr fun z => u z.val z.property)

@[effective] lemma real_pi : Eff Real.pi := by
  let p : Set.Icc (0 : ℝ) 2 :=
    ⟨Real.pi / 2, (half_pos Real.pi_pos).le, by linarith [Real.pi_le_four]⟩
  have : Eff p := by
    have : KC (Set.Icc (0 : ℝ) 2) := KC.Icc real_zero (by effective)
    refine of_unique (fun z => Real.cos z.val = 0) (by effective) Real.cos_pi_div_two
      (fun z hz => Subtype.ext ?_)
    have incl : Set.Icc 0 2 ⊆ Set.Icc 0 Real.pi := Set.Icc_subset_Icc_right Real.two_le_pi
    exact Real.strictAntiOn_cos.injOn (incl z.property) (incl p.property)
      (hz.trans Real.cos_pi_div_two.symm)
  simpa [p] using (show Eff (p.val + p.val) from by effective)

end Eff

/-! ### Interval integral -/

lemma Named.continuous_real [PseudoMetricSpace Y] [EffMetric Y] {f : ℝ → Y} (h : Named f) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε he => ?_
  have k : Eff fun (f : ℝ → Y) x ε y => dist (f y) (f x) < ε := by effective
  exact (((k.named.app h).app (Overt.named x)).app (Overt.named ε)).isOpen_real.mem_nhds (by simpa)

lemma Eff.on_named {f : X → Y} (h : Eff fun x : Subtype Named => f x.val) : Eff f :=
  let ⟨_, hr, H⟩ := h.out
  ⟨_, hr, fun p x hx => H p ⟨x, _, hx⟩ hx⟩

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open Set intervalIntegral

private def leftSum : ℕ → (ℝ → Y) → ℝ → ℝ → Y
  | 0, f, a, b => (b - a) • f a
  | n + 1, f, a, b => leftSum n f a ((a + b) / 2) + leftSum n f ((a + b) / 2) b

omit [Rep Y] in
private lemma leftSum_bound [CompleteSpace Y] {f : ℝ → Y} (hf : Continuous f)
    (n : ℕ) {ε a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      dist x y ≤ (b - a) * (1 / 2 : ℝ) ^ n → dist (f x) (f y) < ε) :
    dist (∫ x in a..b, f x) (leftSum n f a b) ≤ ε * (b - a) := by
  induction n generalizing a b with
  | zero =>
    rw [dist_eq_norm, leftSum, ← integral_const, ← integral_sub (hf.intervalIntegrable _ _)
      intervalIntegrable_const]
    have g : ∀ x ∈ uIoc a b, ‖f x - f a‖ ≤ ε := by
      intro x hx
      replace hx := uIoc_subset_uIcc hx
      rw [uIcc_of_le hab] at hx
      rw [← dist_eq_norm]
      refine (h _ hx _ (left_mem_Icc.mpr hab) ?_).le
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1), pow_zero, mul_one]
      exact sub_le_sub hx.2 le_rfl
    simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using norm_integral_le_of_norm_le_const g
  | succ n ih =>
    let m := (a + b) / 2
    have am : a ≤ m := by dsimp [m]; linarith only [hab]
    have mb : m ≤ b := by dsimp [m]; linarith only [hab]
    rw [leftSum, ← integral_add_adjacent_intervals (hf.intervalIntegrable a m)
      (hf.intervalIntegrable m b)]
    refine (dist_add_add_le ..).trans ?_
    rw [← sub_add_sub_cancel b m a, add_comm (b - m), mul_add]
    refine add_le_add (ih am ?_) (ih mb ?_)
    · have i : Icc a m ⊆ Icc a b := Icc_subset_Icc_right mb
      exact fun x hx y hy d => h _ (i hx) _ (i hy) (d.trans_eq (by rw [pow_succ]; dsimp [m]; ring))
    · have i : Icc m b ⊆ Icc a b := Icc_subset_Icc_left am
      exact fun x hx y hy d => h _ (i hx) _ (i hy) (d.trans_eq (by rw [pow_succ]; dsimp [m]; ring))

variable [CompleteSpace Y] [EffMetric Y]

namespace Eff

/-- Effective integration on the unit interval. No continuity assumption is
needed: the algorithm must work on nameable inputs, and nameability already
implies continuity here. We use effective compactness of `[0,1]` to check
that a given mesh is fine enough. -/
lemma integral_unit (add : Eff ((· + ·) : Y → Y → Y)) (smul : Eff ((· • ·) : ℝ → Y → Y)) :
    Eff fun f : ℝ → Y => ∫ x in (0 : ℝ)..1, f x := by
  have : Eff (leftSum (Y := Y)) := by
    apply Eff.by_nat _ (fun _ s f a b => s f a ((a + b) / 2) + s f ((a + b) / 2) b)
    · effective
      exact fun _ => two_ne_zero
    · intros; funext f a b; rw [leftSum]
    · change Eff fun (f : ℝ → Y) (a b : ℝ) => (b - a) • f a
      effective
  apply Eff.on_named
  refine Eff.approx_guard
    (fun f (t : ℕ × ℝ) => ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      dist x y ≤ (1 / 2 : ℝ) ^ t.1 → dist (f.val x) (f.val y) < t.2)
    (fun u => leftSum u.val.2.1 u.val.1.val 0 1)
    (fun u => u.val.2.2) ?_ (by effective) (by effective) ?_ ?_
  · effective
    exact fun _ => two_ne_zero
  · rintro ⟨⟨f, n, ε⟩, h⟩
    simpa using leftSum_bound f.property.continuous_real n zero_le_one
      (ε := ε) (by simpa using h)
  · intro f r hr
    obtain ⟨δ, pos, h⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
        f.property.continuous_real.continuousOn) (r / 2) (half_pos hr)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos (half_lt_self zero_lt_one)
    exact ⟨(n, r / 2), fun x hx y hy d => h x hx y hy (d.trans_lt hn), half_lt_self hr⟩

variable {a b : X → ℝ} {f : X → ℝ → Y}

@[effective]
lemma intervalIntegral (add : Eff ((· + ·) : Y → Y → Y)) (smul : Eff ((· • ·) : ℝ → Y → Y))
    (ha : Eff a) (hb : Eff b) (hf : Eff f) :
    Eff fun x => ∫ t in a x..b x, f x t := by
  have := integral_unit add smul
  have h : Eff fun x => (b x - a x) • ∫ t in (0 : ℝ)..1, f x (a x + (b x - a x) * t) := by effective
  refine h.congr fun x => ?_
  rw [smul_integral_comp_add_mul, mul_zero, add_zero, mul_one, add_sub_cancel]

@[effective guard]
lemma intervalIntegral_guard
    (add : Eff ((· + ·) : Y → Y → Y)) (smul : Eff ((· • ·) : ℝ → Y → Y))
    (ha : Eff a) (hb : Eff b)
    (hf : Eff fun u : {u : X × ℝ // u.2 ∈ uIcc (a u.1) (b u.1)} => f u.val.1 u.val.2) :
    Eff fun x => ∫ t in a x..b x, f x t := by
  let r x := Set.projIcc (min (a x) (b x)) (max (a x) (b x)) min_le_max
  have h : Eff fun x t => f x (r x t) := by
    apply Eff.curry
    apply hf.comp (g := fun u : X × ℝ => ⟨(u.1, r u.1 u.2), (r u.1 u.2).property⟩)
    apply Eff.subtype
    dsimp only [r, Set.projIcc]
    effective
  exact (intervalIntegral add smul ha hb h).congr fun x => integral_congr fun t ht => by
    unfold r
    rw [projIcc_of_mem _ ht]

end Eff

example : Eff fun f : ℝ → ℝ => ∫ t in (0 : ℝ)..1, f t := by effective

example : Eff fun x : ℝ => ∫ t in (0 : ℝ)..1, x / (t + 1) := by
  effective_guard
  rintro ⟨_, h⟩
  rw [uIcc_of_le zero_le_one] at h
  exact (add_pos_of_nonneg_of_pos h.1 zero_lt_one).ne'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana
