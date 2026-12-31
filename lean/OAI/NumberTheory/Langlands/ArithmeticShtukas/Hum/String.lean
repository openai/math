module

public import OAI.NumberTheory.Langlands.Jensen.MarkOn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.Spark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tone

/-! A sweep input for a measured variable in positive probes. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum
open BLine Cyc Rack

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A : Row C} {p : ℕ} [Fact p.Prime]
variable (W : Set (BLine (K p)) → Gens S (K p) → Prop)

/-- A linear-size family with a contact test. -/
structure Clear (x : K p → ℝ → S A) (e : ℝ) : Prop where
  linear : ∃ C : ℝ, ∀ ⦃z : K p⦄, Good z → ∀ ⦃t⦄, 0 < t → dist (x z t) 0 ≤ C*t
  hold : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ ⦃z y : K p⦄, Good z → Good y →
      ∀ ⦃t : ℝ⦄, 0 < t → Contact (C*t) z y → gap (x z t) (x y t) ≤ (e + ε)*t

structure Strum (x : K p → ℝ → S A) (e : ℝ) : Prop extends Clear x e where
  nonneg : 0 ≤ e
  spark (b : Box (K p)) : b.set ⊆ punct p →
    ∀ w, HarmOn b.set w → (∀ z ∈ b.set, 0 < extend w z) →
      ∀ T : b.Test, ∃ U g, W U g ∧ b.set ⊆ U ∧
        Spark T.test (Jensen.sample g b) (fun z => w z) e (fun z => x z (w z))


structure Lit (x : K p → ℝ → S A) : Prop extends Clear x 0 where
  pos {U g} : W U g →
    ∀ (b : Box (K p)), b.set ⊆ U →
      ∀ w, HarmOn b.set w → (∀ z ∈ b.set, 0 < extend w z) →
        ∀ T : b.Test, Signed T.test S (Jensen.sample g b) .pos (fun z => x z (w z))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum
