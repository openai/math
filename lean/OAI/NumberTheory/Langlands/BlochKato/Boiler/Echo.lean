module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

public import OAI.NumberTheory.Langlands.BlochKato.Grades
import OAI.NumberTheory.Langlands.BlochKato.FamilyBasic
import OAI.NumberTheory.Langlands.Surplus
import OAI.NumberTheory.Langlands.Concave.MoreauSlope
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Free echoes

Binary doubling estimate: an observable of independent products
is superadditive; it is also favored by symmetrizing one factor
over clones. Hence a sharp increment bound using only the slope
of the inserted factor, not the spectator.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Boiler

open EN Lab

variable {K : LabelKit} {X : Geo K} {A B : Lab K}

/-- The averaged double. -/
@[expose] def soft (x : State X A) := dilate (1/2) (x ⊗ₑ x)

variable (D : Grades X)

@[expose] def Still (x : State X A) (a : ℝ) : Prop :=
  (D A).h.SlopeLe x a ∧ (D A).v.SlopeLe x a

/-- Sharp slope hypothesis (also preservation under dilation). -/
structure Sharp : Prop where
  law : D.Law
  pair {A B : _} {x : State X A} {y : State X B} {a b}
    (hx : Still D x a) (hy : Still D y b) : Still D (x ⊗ₑ y) (√(a^2+b^2))
  scale {A : _} {x : State X A} {a} (hx : Still D x a) (t : ℝ) : Still D (dilate t x) a

/-- Scalar clone-test fields. -/
structure Echo (f : {A : Lab K} → State X A → ℝ) : Prop where
  push {A B : _} {x : State X A} {a} (hx : Still D x a) (e : Gate A B) :
    f (EN.push e x) = f x

  pad {A : _} {x : State X A} {a} (hx : Still D x a) (B : _) : f (x ⊗ₑ (0 : State X B)) = f x
  pair {A B : _} {x : State X A} {y : State X B} {a b} (hx : Still D x a) (hy : Still D y b) :
    f x + f y ≤ f (x ⊗ₑ y)
  soften {A B : _} {x : State X A} {y : State X B} {a b} (hx : Still D x a) (hy : Still D y b) :
    f (x ⊗ₑ y) ≤ f (x ⊗ₑ soft y)

structure Rings (f : {A : Lab K} → State X A → ℝ) (c : ℝ) : Prop extends Echo D f where
  nonneg : 0 ≤ c
  zero (A : _) : f (0 : State X A) = 0
  lip {A : _} {x y : State X A} {a} (hx : Still D x a) (hy : Still D y a) :
    |f x - f y| ≤ c * a * dist x y

variable {D} {x : State X A} {a b : ℝ}

theorem Still.nonneg (h : Still D x a) : 0 ≤ a := h.1.nonneg

theorem Still.mem (h : Still D x a) : x ∈ (D A).dom := ⟨h.1.mem, h.2.mem⟩

theorem Still.mono (h : Still D x a) (e : a ≤ b) : Still D x b :=
  ⟨h.1.mono e, h.2.mono e⟩

theorem Still.mix (h : Still D x a) : ((D A).mix 1 1).SlopeLe x (2*a) := by
  simpa [two_mul] using (D A).mix_slopeLe zero_lt_one zero_lt_one h.1 h.2


theorem still_of_mix (d : D.Law) (h : ((D A).mix 1 1).SlopeLe x a) :
    Still D x a := by
  have hl (t : ℝ) (ht : 0 < t) : t^2 * 0 ≤ (D A).surplus (t*1) (t*1) x := by
    simpa using d.reserve A ht ht x
  obtain ⟨h1,h2⟩ := DegreePair.slopeLe_of_mix one_pos one_pos hl h
  simp only [mul_zero, sub_zero, Real.sqrt_sq h.nonneg, div_one] at h1 h2
  exact ⟨h1,h2⟩

theorem still_zero (d : D.Law) (A) : Still D (0 : State X A) 0 :=
  have p {g : Family X} (hg : g.Law) : (g A).SlopeLe 0 0 :=
    ⟨hg.zero_mem _, le_rfl, fun _ hy => by rw [hg.zero, sub_zero, zero_mul]; exact hg.nonpos hy⟩
  ⟨p d.h, p d.v⟩

theorem Sharp.double (d : Sharp D) (h : Still D x a) : Still D (x ⊗ₑ x) (√2*a) := by
  have e : √(a^2+a^2) = √2*a := by
    rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq h.nonneg]
  rw [← e]
  exact d.pair h h

theorem dist_double (x : State X A) : dist (x ⊗ₑ x) 0 = √2 * dist x 0 := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt (by norm_num),
    dist_tens_zero_sq, two_mul]


variable {f : {A : Lab K} → State X A → ℝ} {c : ℝ}

theorem Rings.bound (r : Rings D f c) (d : D.Law) (h : Still D x a) :
    |f x| ≤ c * a * dist x 0 := by
  simpa [r.zero] using r.lip h ((still_zero d _).mono h.nonneg)

variable [IsCone X]

private theorem dist_soft (x : State X A) :
    √2 * dist (soft x) 0 = dist x 0 := by
  rw [soft, dist_dilate_zero _ (by norm_num), dist_double]
  nlinarith only [congrArg (· * dist x 0) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]

private theorem Rings.recurse (r : Rings D f c) (d : Sharp D) (hx : Still D x a) (n : ℕ)
    {B : Lab K} {y : State X B} {b : ℝ} (hy : Still D y b) :
    f (x ⊗ₑ y) - f x ≤ c * (a / √2 ^ n + b) * dist y 0 := by
  induction n generalizing B b with
  | zero =>
    rw [pow_zero, div_one, ← r.pad hx B]
    have le : √(a^2 + b^2) ≤ a+b := by
      rw [Real.sqrt_le_iff]
      exact ⟨add_nonneg hx.nonneg hy.nonneg,
        by nlinarith only [mul_nonneg hx.nonneg hy.nonneg]⟩
    simpa [dist_tens_tens_left] using
      (abs_le.mp (r.lip ((d.pair hx hy).mono le)
        ((d.pair hx ((still_zero d.law B).mono hy.nonneg)).mono le))).2

  | succ n ih =>
    calc
      _ ≤ f (x ⊗ₑ soft y) - f x := sub_le_sub_right (r.soften hx hy) _
      _ ≤ _ := (ih (d.scale (d.double hy) _)).trans_eq (by
        change _ * dist (soft y) _ = _
        rw [← dist_soft y, pow_succ]
        field_simp)

open Topology _root_.Filter

theorem Rings.increment (r : Rings D f c) (d : Sharp D)
    (hx : Still D x a) {y : State X B} (hy : Still D y b) :
    |f (x ⊗ₑ y) - f x| ≤ c * b * dist y 0 := by
  rw [abs_le]
  constructor
  · exact (abs_le.mp (r.bound d.law hy)).1.trans (le_sub_iff_add_le'.mpr (r.pair hx hy))
  · have ht : Tendsto (fun n : ℕ => a / √2 ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by rw [Real.lt_sqrt (by norm_num)]; norm_num))
    simpa using ge_of_tendsto'
      ((((ht.add_const b).const_mul c).mul_const (dist y 0)))
      (fun n => r.recurse d hx n hy)

end OAI.NumberTheory.Langlands.BlochKato.Boiler
