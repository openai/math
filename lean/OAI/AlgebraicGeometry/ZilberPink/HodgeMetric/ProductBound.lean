module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Norms

/-!
# Pricing matrix products

Credits as throughout (including `FlagGeneration.GrowthBounds.Ops` powCheap).
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open FlagGeneration.GrowthBounds

variable {q s t : GrowthTerm}
variable {R : Type} [Semiring R] [HeightBound R] [BoundedArithmetic R]

lemma price_word : BoundExists fun u =>
    ∀ {r} {n : Type} [DecidableEq n] [Fintype n]
      {I : Type} (f : I → Matrix n n R) (w : List I),
      WithinBound r (Fintype.card n) q → (∀ i, WithinBound r (f i) s) →
      WithinBound r w.length t → WithinBound r (w.map f).prod u := by
  start_ticket
  intro r n _ _ I f w hc hf hw
  apply WithinBound.height List.length (fun w => (w.map f).prod) hw
  intro r' hr L ih
  apply WithinBound.split (L = [])
  · rintro rfl
    apply WithinBound.mat; intro i j
    rw [List.map_nil, List.prod_nil, one_apply]
    exact .ite _ .fixed .fixed
  · intro h
    obtain ⟨i,z,rfl⟩ := List.exists_cons_of_ne_nil h
    exact .matMul (hc.up hr) ((hf i).up hr) (ih z (by simp))

lemma price_power : BoundExists fun u =>
    ∀ {r} {n : Type} [DecidableEq n] [Fintype n] {A : Matrix n n R} {k : ℕ},
      WithinBound r (Fintype.card n) q → WithinBound r A s → WithinBound r k t →
      WithinBound r (A ^ k) u := by
  start_ticket
  intro r n _ _ A k hc hA hk
  rw [show A ^ k = ((List.replicate k ()).map (fun _ => A)).prod by simp]
  exact price_word.pay _ _ hc (fun _ => hA) (by simpa using hk)

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
