module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation

/-! # Scheduling observations at arithmetic places -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open MeasureTheory

/-- Coprime places with good specializations (only designated indices need be included). -/
structure Stations (R : Arith) (ι : Type) where
  place : ι → R.Place
  spec : ∀ p, Arith.Specialization (place p)
  coprime : Pairwise fun p q => (place p).Coprime (place q)
  good (p) : (spec p).Good

attribute [instance] Stations.good

namespace Stations

variable {R : Arith} {ι : Type}

/-- Choose an event at each index (only finitely many nonempty), with relative duration. -/
structure Schedule (D : Stations R ι) where
  time : ι → ℝ
  nonneg (p) : 0 ≤ time p
  event : ∀ p, Set (D.place p).Eval
  meas (p) : MeasurableSet (event p)
  finite : {p | event p ≠ ∅}.Finite

namespace Schedule

variable {D : Stations R ι} (f : D.Schedule)

def Apart (g : D.Schedule) : Prop := ∀ p, Disjoint (f.event p) (g.event p)

/-- Weighted observation time per unit relative duration. -/
def fee : ℝ :=
  ∑ᶠ p, (D.place p).weight * f.time p * (D.place p).law.real (f.event p)


/-- Accumulated directional gap through duration `d`. -/
def gap (d : ℝ) (A : R.Bundle) (x y : A.Cut) : ℝ :=
  ∑ᶠ p, (D.place p).weight *
    let x' := (D.spec p).sp 0 (d * f.time p) A x
    let y' := (D.spec p).sp 0 (d * f.time p) A y
    ∫ e in f.event p, e.len (x' ⊔ y').obj - e.len y'.obj ∂(D.place p).law

end Schedule
end Stations
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
