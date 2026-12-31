module

public import OAI.NumberTheory.Langlands.OC.Small
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Grade

/-!
The condition on varying sets of coefficients equivalent to admissibility of literal
matrices at a finite prime, independently of layout.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Filter OC

variable {p : ℕ} [Fact p.Prime]

/-- Uniformly bounded log size and simultaneous definition over a finite local extension. -/
structure LocalAdm (s : Scale) (S : s.ι → Set (QpBar p)) : Prop where
  fixed : ∀ᶠ E : IntermediateField ℚ_[p] (QpBar p) in stages p, ∀ᶠ i in s.U, S i ⊆ (E : Set _)
  bound : ∃ C : ℝ, ∀ᶠ i in s.U, ∀ x ∈ S i, Grade x (-C * s.K i)

variable {s : Scale}

theorem LocalAdm.mono {S T : s.ι → Set (QpBar p)} (h : LocalAdm s S)
    (e : ∀ᶠ i in s.U, T i ⊆ S i) : LocalAdm s T where
  fixed := by
    filter_upwards [h.fixed] with E hE
    filter_upwards [e, hE] with i hi hi'
    exact hi.trans hi'
  bound := by
    obtain ⟨C, hC⟩ := h.bound
    use C
    filter_upwards [e, hC] with i hi hi' x hx
    exact hi' x (hi hx)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
