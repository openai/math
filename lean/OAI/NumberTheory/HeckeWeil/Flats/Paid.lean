module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

abbrev Point (k : ℕ) := EuclideanSpace ℝ (Fin k)

variable {k : ℕ}

/-- Both ends can see a shared wire. -/
def joint (p q : Point k) (Y : Type) : View (Point k) Y :=
  View.atom p Y ⊔ View.atom q Y

inductive Paid : {X : Type} → [Finite X] → View (Point k) X → (X → ℚ) → ℝ → Prop
  | mono {X : Type} [Finite X] {V : View (Point k) X}
      {f : X → ℚ} {a b : ℝ} (h : Paid V f a)
      (le : a ≤ b) : Paid V f b
  | zero {X : Type} [Finite X] {V : View (Point k) X}
      {a : ℝ} : Paid V (fun _ => 0) a
  | here {X : Type} [Finite X] {V : View (Point k) X}
      {f : X → ℚ} (p : Point k)
      (r : V.Has p f) : Paid V f 0
  | mul {X : Type} [Finite X] {V : View (Point k) X}
      {f g : X → ℚ} {a b : ℝ} (h : Paid V f a) (j : Paid V g b) :
      Paid V (fun x => f x * g x) (a + b)
  | pull {X : Type} [Finite X] {V : View (Point k) X}
      {Y : Type} [Finite Y] {W : View (Point k) Y} {f : X → ℚ} {a : ℝ}
      (h : Paid V f a) (s : Y → X) (read : V.comap s ≤ W) :
      Paid W (fun y => f (s y)) a
  | wires {X : Type} [Finite X] {V : View (Point k) X}
      {I : Type} [Fintype I] {Y : I → Type} [∀ i, Fintype (Y i)]
      {f : X × (∀ i, Y i) → ℚ} {a : ℝ} (p q : I → Point k)
      (h : Paid (V.prod (View.pi fun i => joint (p i) (q i) (Y i))) f a) :
      Paid V (fun x => ∑ y, f (x, y))
        (a + ∑ i, dist (p i) (q i) * Nat.clog 2 (Nat.card (Y i)))
  | mix {X : Type} [Finite X] {V : View (Point k) X}
      {I : Type} [Fintype I] {a : ℝ}
      (f : I → X → ℚ) (h : ∀ i, Paid V (f i) a)
      (p : Point k) (r : ℝ) (nn : 0 ≤ r)
      (rad : ∀ q ∈ V.supp, dist q p ≤ r) :
      Paid V (fun x => ∑ i, f i x) (a + (8 * k * r) * Nat.clog 2 (Nat.card I))
  | place {X : Type} [Finite X] {V : View (Point k) X}
      {f : X → ℚ} {a : ℝ} (h : Paid V f a) (p : Point k) (r : ℝ) (pos : 0 < r) :
      Paid (V.map (fun x => r • x + p)) f (r * a)

namespace Paid

variable {X : Type} [Finite X] {V : View (Point k) X} {f g : X → ℚ} {a : ℝ}

theorem const (c : ℚ) : Paid V (fun _ => c) 0 := .here 0 (fun _ _ _ => rfl)

theorem congr (h : Paid V f a) (e : ∀ x, f x = g x) : Paid V g a :=
  funext e ▸ h

theorem mul_left (h : Paid V f a) (c : ℚ) : Paid V (fun x => c * f x) a := by
  simpa using (const c).mul h

theorem weaker (h : Paid V f a) {W : View (Point k) X} (le : V ≤ W) :
    Paid W f a :=
  h.pull id le

theorem prod {I : Type} [Fintype I] {f : I → X → ℚ} {cost : I → ℝ}
    (h : ∀ i, Paid V (f i) (cost i)) : Paid V (fun x => ∏ i, f i x) (∑ i, cost i) := by
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty => simpa using (const (V := V) 1)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

end Paid

end OAI.NumberTheory.HeckeWeil.Flats
