module

public import OAI.NumberTheory.BSD.C11.G.Balanced
public import OAI.NumberTheory.BSD.C11.G.Comparison
public import OAI.NumberTheory.BSD.C11.F.Resolve.Defs
public import OAI.NumberTheory.BSD.C05.Energy.Limit.LimitAPI
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Tail

set_option autoImplicit false

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C11.G
open HeckeWeil.AR Paints MeasureTheory Filter Plane
open scoped RealInnerProductSpace Topology

variable {β : Set.Ioc (0 : ℝ) 1} {X : Type*} [RankLat X]
    {Ω : Type*} [MeasurableSpace Ω]

/-- System resolved by a plane score. -/
def Depicts (D : PlaneDegree β X) (ν : Measure Ω) (s : Ω → Plane) : Prop :=
  ∃ y : Label X Ω, y.mass = ν ∧ ∀ x : Fin 2 → ℝ,
    (D.pp (Herm.outer x)).Resolved y (fun z => (s z).quad x)

/-- The penalty of index k. -/
def penaltyK (k : ℕ) : ℝ := (k:ℝ)+1

/-- Family of modifications and comparisons, for all penalties. -/
structure Modifies (U : Ultrafilter ℕ) (f : Bool) (e : (twoInk β).Euler)
    (ν : Measure Ω) (s : Ω → Plane)
    {I : ℕ → Type 1} [∀ n, RankLat (I n)] (d₀ : (n : ℕ) → Degree (I n))
    {L : ℕ → ℕ → Type 1} [∀ n k, RankLat (L n k)]
    (D : ∀ n k, PlaneDegree β (L n k)) : Prop where
  safe : Degree.Safe U d₀
  tail (k : ℕ → ℕ) : ∀ᶠ n in U, ∀ t, penaltyK (k n) ≤ t →
    ((D n (k n)).pp (A f)).tailDensity t ≤ (d₀ n).tailDensity t
  mass (k : ℕ → ℕ) : ∃ C, ∀ᶠ n in U, total (L n (k n)) ≤ C
  limit (k : ℕ → ℕ)
    (hb : ∃ C, ∀ᶠ n in U, ((D n (k n)).pp (A f)).Bound C) :
    let d : ∀ n, PlaneDegree β (L n (k n)) := fun n => D n (k n)
    MatrixDegree.Fit U d e ∧
    ∃ (X : Type 1) (_ : RankLat X) (R : RLim U 1 (fun n => L n (k n)) X)
      (E : PlaneDegree β X), MatrixDegree.IsLimit R d E ∧
      (∀ m, (∀ n, k n = m) → ∃ (Y : Type 1) (_ : RankLat Y) (F : PlaneDegree β Y),
        Comparison f (penaltyK m) E F ∧ Depicts F ν s) ∧
      (Tendsto k U atTop → E.dm ⊤ = 0 ∧ Depicts E ν s)

class MidEnergy : Prop where
  balanced {β : Set.Ioc (0 : ℝ) 1} {Ω : Type} [MeasurableSpace Ω] {U : Ultrafilter ℕ}
    {f : Bool} {e : (twoInk β).Euler} {ν : Measure Ω} {s : Ω → Plane}
    {I : ℕ → Type 1} [∀ n, RankLat (I n)] {d₀ : (n : ℕ) → Degree (I n)}
    {L : ℕ → ℕ → Type 1} [∀ n k, RankLat (L n k)]
    {D : ∀ n k, PlaneDegree β (L n k)}
    (hfree : UFree U)
    (hs : Sized f ν s)
    (hm : Modifies U f e ν s d₀ D) :
    Balanced f β (e (sw β (basis 0)) (sw β (basis 1))) ν s

end OAI.NumberTheory.BSD.C11.G
