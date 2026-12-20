module

public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Law
public import OAI.NumberTheory.BSD.RADCOM.Region.Defs

/-!
# Volume deficits under two laws

The numerical estimates to extract fullness from the volume comparison.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.GridLaw

open Filter MeasureTheory Gauss HMat

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Hypotheses on deficits in step grids, on the effective-width scale.

`δ y W` is the volume deficit in the sample y at effective width W.
The only expected deficits needed are at shifts of fixed actual widths.
-/
structure Comparison (k : Kinds) (s : Finset ℕ) (C : HMat ℕ)
    (μ : Measure X) (ν : Measure Y) (g : X → HMat ℕ) (h : Y → HMat ℕ)
    (δ : Y → HMat ℕ → ℝ) : Prop where
  cost : k.Valid s true C
  psd : 0 ≤ C
  nonneg (y) {A} : k.Valid s true A → 0 ≤ δ y A
  mono (y) {A B} : k.Valid s true A → k.Valid s true B → A ≤ B → δ y A ≤ δ y B
  integrable {A} : k.Valid s true A → Integrable (fun y ↦ δ y (A + h y)) ν
  bound {A} : k.Valid s true A →
    avg ν (fun y ↦ δ y (A + h y)) ≤
      avg ν (fun y ↦ (diagId s).capacity C (A + h y)) -
      avg μ (fun x ↦ (diagId s).capacity C (A + g x))

/-- Consequences for an arbitrary step deficit. -/
structure Consequences (k : Kinds) (p : Pairs) (n : ℕ) (s : Finset ℕ) (C : HMat ℕ)
    (β : ℝ) (ν : Measure Y) (δ : Y → HMat ℕ → ℝ) : Prop where
  orth :
    C.TEq (p.form n) 0 →
    ∀ᵐ y ∂ν, ∀ A, k.Valid s true A → δ y A = 0
  cofinal : C = 0 →
    ∀ᵐ y ∂ν, ∀ c A, k.Valid s true A → (diagId s).Strict A →
      ∀ ε : ℝ, 0 < ε →
      ∃ t : ℕ, 0 < t ∧
        let B := A + (t : ℝ) • diagId (k.part c s)
        δ y B ≤ ε * (diagId s).capacity C B
  pair : 0 < n → C = diagId (s \ {p.axis false 0, p.axis true 0}) →
    ∃ H : Y → ℝ, Integrable H ν ∧ avg ν H ≤ β ∧
      ∀ᵐ y ∂ν, ∀ A, k.Valid s true A → δ y A ≤ H y

class DeficitService : Prop where
  result
    {k p n β M s pool}
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure Y} [IsProbabilityMeasure ν] {g h C δ} :
    Law k p n β M μ ν g h → p.Valid k pool → p.axes n ⊆ s →
    Comparison k s C μ ν g h δ →
    Consequences k p n s C β ν δ

end OAI.NumberTheory.BSD.RADCOM.C05.GridLaw
