module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Generating pregauges by cost estimates

Work on the commutative semiring (will be coupon supply classes)
with a nonnegative real-valued submultiplicative, subadditive tariff.
Offers, stabilization, Zorn steps all use the same envelope-of-costs trick.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

/-- Pregauge. -/
structure Tariff {R : Type} [CommSemiring R] [Preorder R] (g : R → ℝ) : Prop where
  nn (x) : 0 ≤ g x
  mono : Monotone g
  zero : g 0 = 0
  one : g 1 = 1
  times (x y) : g (x*y) ≤ g x * g y
  plus (x y) : g (x+y) ≤ g x + g y

variable {R : Type}

/-- Exact multiplier with indicated value. -/
def Exact [Mul R] (g : R → ℝ) (z : R) (a : ℝ) : Prop :=
  ∀ x, g (z*x) = a * g x

def floor (C : R → ℝ → Prop) (x : R) : ℝ :=
  sInf {a | C x a}

structure Menu [CommSemiring R] [Preorder R] (C : R → ℝ → Prop) : Prop where
  cover (x) : ∃ a, C x a
  nn {x a} : C x a → 0 ≤ a
  mono {x y a} : x ≤ y → C y a → ∃ c, C x c ∧ c ≤ a
  zero : C 0 0
  one : C 1 1
  unit {a} : C 1 a → 1 ≤ a
  times {x y a b} : C x a → C y b → ∃ c, C (x*y) c ∧ c ≤ a*b
  plus {x y a b} : C x a → C y b → ∃ c, C (x+y) c ∧ c ≤ a+b

/-- Lower bound multiplied by a nonnegative factor. -/
lemma le_cost_scale {P : ℝ → Prop} (existsP : ∃ a, P a)
    {r u : ℝ} (hu : 0 ≤ u) (h : ∀ a, P a → r ≤ a * u) :
    r ≤ sInf {a | P a} * u := by
  rcases hu.eq_or_lt with h0|hp
  · obtain ⟨a,ha⟩ := existsP
    subst u
    simpa using h a ha
  · exact (div_le_iff₀ hp).mp
      (le_csInf existsP (fun a ha => (div_le_iff₀ hp).mpr (h a ha)))

variable [CommSemiring R] [Preorder R] {g : R → ℝ}

lemma Tariff.value (hg : Tariff g) {z a} (h : Exact g z a) : g z = a := by
  simpa [hg.one] using h 1

lemma Tariff.power (hg : Tariff g) (x) (n : ℕ) : g (x^n) ≤ g x ^ n := by
  induction n with
  | zero => simp [hg.one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (hg.times ..).trans (mul_le_mul_of_nonneg_right ih (hg.nn x))

namespace Menu
variable {C : R → ℝ → Prop} (m : Menu C)
include m

lemma floor_le {x a} (h : C x a) : floor C x ≤ a :=
  csInf_le ⟨0, fun _ ha => m.nn ha⟩ h

lemma le_floor {x a} (h : ∀ b, C x b → a ≤ b) : a ≤ floor C x :=
  le_csInf (m.cover x) h

lemma floor_nn (x) : 0 ≤ floor C x := m.le_floor (fun _ => m.nn)

lemma tariff : Tariff (floor C) where
  nn := m.floor_nn
  mono _ _ h := m.le_floor fun _ ha => by
    obtain ⟨c,hc,hca⟩ := m.mono h ha
    exact (m.floor_le hc).trans hca
  zero := (m.floor_le m.zero).antisymm (m.floor_nn _)
  one := (m.floor_le m.one).antisymm (m.le_floor (fun _ => m.unit))
  times x y := by
    apply le_cost_scale (m.cover x) (m.floor_nn y)
    intro a ha
    rw [mul_comm a]
    apply le_cost_scale (m.cover y) (m.nn ha)
    intro b hb
    obtain ⟨c,hc,hcab⟩ := m.times ha hb
    rw [mul_comm b]
    exact (m.floor_le hc).trans hcab
  plus x y := by
    refine sub_le_iff_le_add.mp (m.le_floor fun a ha => ?_)
    rw [sub_le_iff_le_add, add_comm a]
    refine sub_le_iff_le_add.mp (m.le_floor fun b hb => ?_)
    obtain ⟨c,hc,hcab⟩ := m.plus ha hb
    rw [sub_le_iff_le_add, add_comm b]
    exact (m.floor_le hc).trans hcab

end Menu

/-- Order compatibility needed of the semiring. -/
def Compatible (R : Type) [CommSemiring R] [Preorder R] :=
  ∀ (x : R), Monotone (x * ·)

lemma Compatible.pow (cm : Compatible R) (n : ℕ) : Monotone (fun x : R => x ^ n) := by
  intro x y h
  change x ^ n ≤ y ^ n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine (cm _ h).trans ?_
    simpa only [mul_comm _ y] using cm y ih

/-- A smaller tariff preserving all exact multipliers. -/
structure Leaner (h g : R → ℝ) : Prop where
  tariff : Tariff h
  le : h ≤ g
  preserves {x a} : Exact g x a → Exact h x a

theorem Tariff.refl (hg : Tariff g) : Leaner g g := ⟨hg,le_rfl,id⟩

theorem Leaner.trans {f h : R → ℝ} (hf : Leaner f h) (hh : Leaner h g) : Leaner f g :=
  ⟨hf.tariff, hf.le.trans hh.le, hf.preserves ∘ hh.preserves⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
