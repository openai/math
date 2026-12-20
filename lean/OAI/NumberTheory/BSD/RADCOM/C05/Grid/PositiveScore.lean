module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Balanced
public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Law

/-!
# Selecting a positive score
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open MeasureTheory Gauss

/-- A grid together with its ambient sheet. -/
structure GridSample (T : Tower) where
  C : Sheet
  [length : C.Length]
  [complete : C.Complete]
  [honest : C.HonestMeets]
  [ab : C.Ab]
  [linear : C.Linear KB]
  grid : Grid T C

attribute [instance] GridSample.length GridSample.complete GridSample.honest
  GridSample.ab GridSample.linear

variable {k : Kinds} {T : Tower} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Kernel comparison for shifted diagrams. -/
structure GridCompare (s : Shape k) (μ : Measure X) (ν : Measure Y)
    (g : X → HMat ℕ) (h : Y → HMat ℕ)
    (L : X → GridSample T) (R : Y → GridSample T) : Prop where
  left (x) : (L x).grid.IsGrid s true 1
  right (y) : (R y).grid.IsGrid s true 1
  full (x) {F} : s.IsFace F → (L x).grid.Full s true 1 F
  int_left {τ : ResTest} {A} : τ.Valid s.Node → s.Valid true A →
    Integrable (fun x => τ.len (L x).grid (A + g x)) μ
  int_right {τ : ResTest} {A} : τ.Valid s.Node → s.Valid true A →
    Integrable (fun y => τ.len (R y).grid (A + h y)) ν
  le {τ : ResTest} {A} : τ.Valid s.Node → s.Valid true A →
    avg μ (fun x => τ.len (L x).grid (A + g x)) ≤
      avg ν (fun y => τ.len (R y).grid (A + h y))

/-- Positive score criterion. For two pairs, find a finite repertoire of
balanced tests. Whenever two grid distributions satisfy the comparison
and shift moment conditions, and given besides a nonnegative integrable cost with mean
at most β, there is a sample (in any prescribed full measure event)
where one of the scores, minus a positive multiple of the cost, is positive.
The margin of positivity, the multiple and the tests are fixed in advance. -/
class PositiveScore : Prop where
  exists_tests {k : Kinds} {p : Pairs} {pool} (hp : p.Valid k pool)
      {β : ℝ} (hβ : 0 < β) (M : ℕ → ℝ) :
    ∃ price > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ tests : Finset ScoreTest,
      (∀ S ∈ tests, S.Balanced (k.coord (p.axes 2))) ∧
      ∀ {T : Tower} [T.Laws] {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
        {μ : Measure X} [IsProbabilityMeasure μ]
        {ν : Measure Y} [IsProbabilityMeasure ν] {g h},
        GridLaw.Law k p 2 β M μ ν g h →
        ∀ {L : X → GridSample T} {R : Y → GridSample T},
          GridCompare (k.coord (p.axes 2)) μ ν g h L R →
          ∀ {cost : Y → ℝ}, Integrable cost ν → avg ν cost ≤ β →
          (∀ᵐ y ∂ν, 0 ≤ cost y) →
          ∀ {P : Y → Prop}, (∀ᵐ y ∂ν, P y) →
            ∃ S ∈ tests, ∃ y, P y ∧ ε ≤ S.eval (R y).grid 1 - price * cost y

end OAI.NumberTheory.BSD.RADCOM.C05
