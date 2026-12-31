module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldPurchase

/-!
Assembling worlds by componentwise choice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}

namespace World

open scoped NNRat
variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {u v w : World D} {a b d t : ℝ} {S R : D.Basket}
variable {x : Book N} {Y Z : Raw p Ls} {q : ℚ≥0}

theorem Cost.of_spend
    (h : ∀ᶠ n in D.U, Spend (D.c n) (D.bg n) (u.k n) (v.k n) b) :
    u.Cost v b :=
  fun _ hr => h.mono fun _ h => h.mono hr.le

theorem eventually_select {ι : Type*} {F : Filter ι} {X : ι → Type*}
    (x₀ : ∀ i, X i) {P : ∀ i, X i → Prop}
    (h : ∀ᶠ i in F, ∃ x, P i x) :
    ∃ x : ∀ i, X i, ∀ᶠ i in F, P i (x i) := by
  classical
  refine ⟨fun i => if h : ∃ x, P i x then h.choose else x₀ i,h.mono fun i hi => ?_⟩
  simpa only [dite_eq_left hi] using hi.choose_spec

theorem choose_cost {P : ∀ n, Kit (D.c n).s p N (Ls n) → Prop}
    (h : ∀ᶠ n in D.U, ∃ K, Spend (D.c n) (D.bg n) (w.k n) K b ∧ P n K) :
    ∃ v, w.Cost v b ∧ ∀ᶠ n in D.U, P n (v.k n) := by
  obtain ⟨k,hk⟩ := eventually_select w.k h
  exact ⟨⟨k,hk.mono fun _ h => h.1.target⟩,
    Cost.of_spend (hk.mono fun _ h => h.1),hk.mono fun _ h => h.2⟩

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
