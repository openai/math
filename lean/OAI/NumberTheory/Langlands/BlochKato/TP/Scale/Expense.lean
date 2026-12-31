module

import Mathlib.Basic.ENNReal.Real
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length

/-!
# Expense: controlled losses in maps of radius systems
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open scoped ENNReal

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
variable (E : Point) [Module E.R X] [Module E.R Y] [Module E.R Z]
variable (P : ℝ → Set X) (Q : ℝ → Set Y) (S : ℝ → Set Z)

/-- Radius axioms needed for expense rules. Only balls of radii `r ≥ 1` matter. -/
structure Expense.Ball : Prop where
  mono : ∀ {r s : ℝ}, 1 ≤ r → r ≤ s → P r ⊆ P s
  stable : ∀ {r : ℝ}, 1 ≤ r → E.Stable (P r)
  zero : ∀ {r : ℝ}, 1 ≤ r → 0 ∈ P r
  zsmul : ∀ {r : ℝ}, 1 ≤ r → ∀ z : ℤ, ∀ {x}, x ∈ P r → z • x ∈ P ((4 * max |(z : ℝ)| 1) * r)
  add : ∀ {r s : ℝ}, 1 ≤ r → 1 ≤ s → ∀ {x y}, x ∈ P r → y ∈ P s → x+y ∈ P (4*max r s)

/-- Expense estimate: uniformly for inputs in a given ball, the cost of requiring the output
stay in the ball with radius inflated by factor `a` is at most `c`. -/
structure Expense (f : X →ₗ[E.R] Y) (a c : ℝ) : Prop where
  one_le : 1 ≤ a
  nonneg : 0 ≤ c
  le : ∀ r : ℝ, 1 ≤ r → E.h (P r) (f ⁻¹' Q (a*r)) ≤ ENNReal.ofReal c

namespace Expense

variable {E P Q S} {a b c d : ℝ} {f g : X →ₗ[E.R] Y}

theorem strict (hP : Ball E P) (ha : 1 ≤ a) (h : ∀ r, 1 ≤ r → Set.MapsTo f (P r) (Q (a*r))) :
    Expense E P Q f a 0 := ⟨ha, le_rfl, fun r hr => by
      rw [(hP.stable hr).h_subset (show P r ⊆ f ⁻¹' _ from h r hr)]
      exact zero_le⟩

theorem mono (hQ : Ball E Q) (h : Expense E P Q f a c) (hab : a ≤ b) (hcd : c ≤ d) :
    Expense E P Q f b d := ⟨h.one_le.trans hab, h.nonneg.trans hcd, fun r hr =>
      (E.h_mono Set.Subset.rfl (Set.preimage_mono (hQ.mono (one_le_mul_of_one_le_of_one_le h.one_le hr)
        (mul_le_mul_of_nonneg_right hab (zero_le_one.trans hr))))).trans
          ((h.le r hr).trans (ENNReal.ofReal_le_ofReal hcd))⟩

theorem comp (hP : Ball E P) {g : Y →ₗ[E.R] Z} (hg : Expense E Q S g b d)
    (hf : Expense E P Q f a c) :
    Expense E P S (g.comp f) (b*a) (d+c) :=
  ⟨one_le_mul_of_one_le_of_one_le hg.one_le hf.one_le, add_nonneg hg.nonneg hf.nonneg, fun r hr => by
    rw [add_comm d, ENNReal.ofReal_add hf.nonneg hg.nonneg, mul_assoc]
    exact ((hP.stable hr).h_triangle (f ⁻¹' Q (a*r)) (f ⁻¹' g ⁻¹' S (b*(a*r)))).trans (add_le_add (hf.le r hr)
      (((E.equivar_linearMap f).h_preimage_le _ _).trans (hg.le _
        (one_le_mul_of_one_le_of_one_le hf.one_le hr))))⟩

theorem add (hP : Ball E P) (hQ : Ball E Q) (hf : Expense E P Q f a c)
    (hg : Expense E P Q g b d) :
    Expense E P Q (f+g) (4*max a b) (c+d) :=
  ⟨one_le_mul_of_one_le_of_one_le (by norm_num) (hf.one_le.trans (le_max_left ..)),
    add_nonneg hf.nonneg hg.nonneg, fun r hr => by
      rw [mul_assoc, max_mul_of_nonneg _ _ (zero_le_one.trans hr), ENNReal.ofReal_add hf.nonneg hg.nonneg]
      refine (E.h_mono Set.Subset.rfl ?_).trans (((hP.stable hr).h_inter _ _).trans
        (add_le_add (hf.le r hr)
          ((E.h_mono Set.inter_subset_left Set.Subset.rfl).trans (hg.le r hr))))
      rintro x ⟨hx,hy⟩
      exact hQ.add (one_le_mul_of_one_le_of_one_le hf.one_le hr)
        (one_le_mul_of_one_le_of_one_le hg.one_le hr) (x := f x) (y := g x) hx hy⟩

theorem neg (hQ : Ball E Q) (hf : Expense E P Q f a c) :
    Expense E P Q (-f) (4*a) c :=
  ⟨one_le_mul_of_one_le_of_one_le (by norm_num) hf.one_le, hf.nonneg, by
    intro r hr
    refine (E.h_mono Set.Subset.rfl ?_).trans (hf.le r hr)
    intro x hx
    rw [mul_assoc]
    change -f x ∈ Q _
    simpa using hQ.zsmul (one_le_mul_of_one_le_of_one_le hf.one_le hr) (-1) (x := f x) hx⟩

theorem zero (hP : Ball E P) (hQ : Ball E Q) : Expense E P Q 0 1 0 :=
  strict hP le_rfl (fun _ hr _ _ => hQ.zero (by rwa [one_mul]))

theorem intCast (hP : Ball E P) (z : ℤ) :
    Expense E P P (z : Module.End E.R X) (4*max |(z : ℝ)| 1) 0 :=
  strict hP (one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_right ..))
    (fun _ hr _ hx => hP.zsmul hr z hx)

theorem one (hP : Ball E P) :
    Expense E P P (1 : Module.End E.R X) 1 0 :=
  strict hP le_rfl fun _ _ _ hx => by rwa [one_mul]

variable {u v : Module.End E.R X}

theorem mul (hP : Ball E P) (hu : Expense E P P u a c) (hv : Expense E P P v b d) :
    Expense E P P (u * v) (a*b) (c+d) := hu.comp hP hv

theorem pow (hP : Ball E P) (hu : Expense E P P u a c) (k : ℕ) :
    Expense E P P (u^k) (a^k) (k*c) := by
  induction k with
  | zero => simpa using one hP
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hP hu

/-- A geometrical inverse telescoping identity with radius control and linear cost.
Needed only as a left inverse, to show membership in the Jacobson radical. -/
theorem telescope (hP : Ball E P) (hu : Expense E P P u a c)
    (z : ℤ) (h : 4*a ≤ z) (k : ℕ) :
    ∃ g, Expense E P P g (16*(z:ℝ)^k) (k*c) ∧ g * (z-u) = z^(k+1) - u^(k+1) := by
  have hz : (1:ℝ) ≤ z := (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 4) hu.one_le).trans h
  induction k with
  | zero =>
    refine ⟨1, ?_, by simp⟩
    simpa using (one hP).mono hP (by norm_num : (1:ℝ) ≤ 16) le_rfl
  | succ k ih =>
    obtain ⟨g, hg, eq⟩ := ih
    refine ⟨(z:Module.End E.R X)^(k+1) + u*g, ?_, ?_⟩
    · have hz' := one_le_pow₀ hz (n := k+1)
      have h1 := intCast hP (z^(k+1))
      simp only [Int.cast_pow, abs_of_nonneg (zero_le_one.trans hz'), max_eq_left hz'] at h1
      refine (h1.add hP hP (hu.mul hP hg)).mono hP ?_ ?_
      · rw [mul_max_of_nonneg _ _ (by norm_num), max_le_iff, pow_succ']
        have i := mul_le_mul_of_nonneg_right h (pow_nonneg (zero_le_one.trans hz) k)
        constructor <;> linarith
      · simp [add_mul, add_comm]
    · rw [add_mul, mul_assoc u, eq, mul_sub, mul_sub,
        ((Int.commute_cast u z).pow_right (k+1)).eq, ← add_sub_assoc, sub_add_cancel,
        ← pow_succ, ← pow_succ']

end Expense

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
