module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Certificate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Word
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Place
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Bits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.WideClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.EngineClosure

/-!
Simultaneous raw witnesses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

open Assembly Model

namespace Family.World

variable {A : Family p N κ} {u v w : A.World}
variable {X Y Z : Raw p Ls} {x : Book N} {S : A.Basket} {t a b : ℝ}

variable [Sound A]
variable {U : Model A.data}

/-- Positive certificates are available in a free extension,
even for countably many elements, times and projections simultaneously.
We ensure held bits have their raw realizations too. -/
theorem certify [Nontrivial N] [Good U]
    {I J : Type} [Countable I] [Countable J] (t : I → ℝ)
    (x : ∀ i, U.A w (t i)) (α : J → Apt N) (C : J → Cell Plane) :
    ∃ v, w.Free v ∧ ∃ d : w ≤ v, ∃ X : I → Raw p Ls,
      (∀ i, Word (X i) (U.map d (x i))) ∧
      (∀ i j, ∃ Y, v.Certificate (t i) (X i) (α j) (C j) Y) ∧
      (∀ i e, w.Holds (0, t i) e → v.Live (t i) (Raw.bit κ e)) := by
  have := engine
  have := narrowWide A
  apply attained
  have hold (i) (e) : ∀ᶠ v in w.future, w.Holds (0, t i) e → v.Live (t i) (Raw.bit κ e) := by
    by_cases h : w.Holds (0, t i) e
    · exact h.future_live.mono fun _ k _ => k
    · exact .of_forall fun _ k => (h k).elim
  filter_upwards [future_free, eventually_countable_forall.mpr (fun i => future_word (x i)),
    eventually_countable_forall.mpr (fun i => eventually_countable_forall.mpr (hold i)),
    eventually_countable_forall.mpr (fun i => eventually_countable_forall.mpr fun j =>
      future_certificate (x i) (α j) (C j))] with v d h k g
  choose X h using fun i => h i d.le
  exact ⟨d.le, X, h, fun i j => g i j d.le _ (h i), k⟩

end Family.World

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
