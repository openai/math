module

public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Module.Submodule.Order
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic

/-!
# Abstract divisor system

Paper 9, sw-slopes. A divisor has horizontal and vertical degree. "Principal" divisors
will mean those obtained from axes and relative null profiles (so principal here means
trivial up to width shift). This file isolates the structure required for S4–7.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

/-- Width pair; false = horizontal, true = vertical. -/
abbrev Width := Bool → ℝ

/-- Width pair `(a, b)` in the order `i, !i`. -/
def wp (i : Bool) (a b : ℝ) : Width :=
  fun j => if i == j then a else b

section
variable (i : Bool) (a b c d : ℝ) (w v : Width)

@[simp] theorem wp_self : wp i a b i = a := by simp [wp]

@[simp] theorem wp_not : wp i a b (!i) = b := by cases i <;> rfl

theorem width_ext {w v : Width} (h : w i = v i) (h' : w (!i) = v (!i)) : w = v := by
  funext j
  cases i <;> cases j <;> assumption

theorem width_le {w v : Width} (h : w i ≤ v i) (h' : w (!i) ≤ v (!i)) : w ≤ v := by
  intro j; cases i <;> cases j <;> assumption

theorem width_le_iff : w ≤ v ↔ w i ≤ v i ∧ w (!i) ≤ v (!i) :=
  ⟨fun h => ⟨h _, h _⟩, fun h => width_le i h.1 h.2⟩

@[simp] theorem wp_le_wp : wp i a b ≤ wp i c d ↔ a ≤ c ∧ b ≤ d := by
  rw [width_le_iff i]; simp

@[simp] theorem wp_nonneg : 0 ≤ wp i a b ↔ 0 ≤ a ∧ 0 ≤ b := by
  rw [width_le_iff i]; simp

@[simp] theorem wp_eta : wp i (w i) (w (!i)) = w := by
  apply width_ext i <;> simp

theorem wp_flip : wp (!i) a b = wp i b a := by
  funext j; cases i <;> cases j <;> rfl

@[simp] theorem wp_zero : wp i 0 0 = 0 := wp_eta i 0

theorem wp_add : wp i a b + wp i c d = wp i (a + c) (b + d) := by
  apply width_ext i <;> simp

theorem wp_sub : wp i a b - wp i c d = wp i (a - c) (b - d) := by
  apply width_ext i <;> simp

theorem wp_neg : -wp i a b = wp i (-a) (-b) := by
  apply width_ext i <;> simp

end

/-- Product of positive parts. -/
def vol (w : Width) : ℝ := max (w false) 0 * max (w true) 0

theorem vol_eq (i : Bool) (w : Width) : vol w = max (w i) 0 * max (w (!i)) 0 := by
  cases i
  · rfl
  · exact mul_comm _ _

@[simp] theorem vol_wp (i : Bool) (a b : ℝ) : vol (wp i a b) = max a 0 * max b 0 := by
  rw [vol_eq i, wp_self, wp_not]

theorem vol_nonneg (w : Width) : 0 ≤ vol w := mul_nonneg (le_max_right ..) (le_max_right ..)

/-- A real vector lattice of divisors with positive bidegree;
a subspace of principal divisors, majorizing with arbitrarily small excess
in either specified coordinate; and an inexhaustible supply of principal axis slots. -/
structure DivSys where
  carrier : Type
  [group : AddCommGroup carrier]
  [lattice : Lattice carrier]
  [ordered : IsOrderedAddMonoid carrier]
  [module' : Module ℝ carrier]
  [orderedModule : PosSMulMono ℝ carrier]
  deg : carrier →ₗ[ℝ] Width
  deg_mono : Monotone deg
  pr : Submodule ℝ carrier
  majorize (i : Bool) (d : carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : pr, d ≤ p ∧ deg p i < deg d i + ε
  fresh (i : Bool) {d : carrier} (hd : 0 ≤ d) {a : ℝ} (ha : 0 ≤ a) :
    ∃ p : pr, 0 ≤ p ∧ d ⊓ (p : carrier) = 0 ∧ deg p = wp i a 0

attribute [instance] DivSys.group DivSys.lattice DivSys.ordered
  DivSys.module' DivSys.orderedModule

instance : CoeSort DivSys Type := ⟨DivSys.carrier⟩

namespace DivSys

variable (D : DivSys)

theorem deg_nonneg {d : D} (hd : 0 ≤ d) : 0 ≤ D.deg d := by
  simpa only [map_zero] using D.deg_mono hd

theorem axis (i : Bool) {a : ℝ} (ha : 0 ≤ a) :
    ∃ p : D.pr, 0 ≤ p ∧ D.deg p = wp i a 0 := by
  obtain ⟨p, hp, -, h⟩ := D.fresh i le_rfl ha
  exact ⟨p, hp, h⟩

theorem exists_ge (d : D) : ∃ p : D.pr, d ≤ p := by
  obtain ⟨p, hp, -⟩ := D.majorize false d one_pos
  exact ⟨p, hp⟩

theorem exists_le (d : D) : ∃ p : D.pr, (p : D) ≤ d := by
  obtain ⟨p, hp⟩ := D.exists_ge (-d)
  exact ⟨-p, (neg_le_neg hp).trans_eq (neg_neg d)⟩

instance : IsDirectedOrder D.pr := by
  refine ⟨fun p q => ?_⟩
  obtain ⟨r, h⟩ := D.exists_ge ((p : D) ⊔ q)
  exact ⟨r, le_sup_left.trans h, le_sup_right.trans h⟩

instance : IsCodirectedOrder D.pr := by
  refine ⟨fun p q => ?_⟩
  obtain ⟨r, h⟩ := D.exists_le ((p : D) ⊓ q)
  exact ⟨r, h.trans inf_le_left, h.trans inf_le_right⟩

end DivSys

end OAI.NumberTheory.Langlands.BlochKato.Section
