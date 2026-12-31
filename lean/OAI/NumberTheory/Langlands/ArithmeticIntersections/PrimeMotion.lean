module

public import OAI.MeasureTheory.Langlands.MapOrZero
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonLaw

/-!
# Prime motions

Data connecting prime places to a label group.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {R : Arith}

abbrev PrimePlaces.Eval (P : PrimePlaces R) (p : Nat.Primes) : Type := (P.place p).Eval

abbrev PrimePlaces.law (P : PrimePlaces R) (p : Nat.Primes) :
    Measure (P.Eval p) := (P.place p).law

/-- Returns `h_p` at retained primes.
The function everywhere else can be filled by constants. -/
structure PrimeMotion (P : PrimePlaces R) (G : Type) where
  retained : Set Nat.Primes
  h (p : Nat.Primes) : P.Eval p → G

namespace PrimeMotion

open MeasureTheory.Langlands

variable {P : PrimePlaces R} {G H : Type} (m : PrimeMotion P G)

/-- The full shift at the return (moves by log prime and by the group element).
It acts on the right. -/
def alpha (p : Nat.Primes) (e : P.Eval p) : TimeGroup G :=
  (Multiplicative.ofAdd (logPrime p), m.h p e)

/-- Distribution of the group element, even for dummy returns. -/
def law [MeasurableSpace G] (p : Nat.Primes) : Measure G :=
  mapOrZero (m.h p) (P.law p)

theorem law_eq_map [MeasurableSpace G] (p : Nat.Primes)
    (hm : AEMeasurable (m.h p) (P.law p)) :
    m.law p = (P.law p).map (m.h p) :=
  mapOrZero_eq_map hm

instance [MeasurableSpace G] (p : Nat.Primes) : IsFiniteMeasure (m.law p) := by
  unfold law; infer_instance

open Classical in
/-- Return law, with zero at omitted primes. -/
def measure [MeasurableSpace G] (p : Nat.Primes) : Measure G :=
  if p ∈ m.retained then m.law p else 0

lemma measure_of_mem [MeasurableSpace G] {p : Nat.Primes} (hp : p ∈ m.retained) :
    m.measure p = m.law p := ite_eq_left hp

lemma measure_of_notMem [MeasurableSpace G] {p : Nat.Primes} (hp : p ∉ m.retained) :
    m.measure p = 0 := ite_eq_right hp

instance [MeasurableSpace G] (p : Nat.Primes) : IsFiniteMeasure (m.measure p) := by
  unfold measure
  split <;> infer_instance

/-- Weighted horizons converge vaguely to Lebesgue × Haar probability. -/
def Horizon [MeasurableSpace G] [Group G] [TopologicalSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] : Prop :=
  HorizonLaw m.measure

/-- Change which primes are retained. -/
def withSet (s : Set Nat.Primes) : PrimeMotion P G := ⟨s,m.h⟩

/-- Change return element by a function of it. -/
def map (f : G → H) : PrimeMotion P H := ⟨m.retained,fun p ↦ f ∘ m.h p⟩

/-- Constant returns at identity. -/
def trivial (P : PrimePlaces R) (G : Type) [One G] (s : Set Nat.Primes) :
    PrimeMotion P G :=
  ⟨s,fun _ _ ↦ 1⟩

end PrimeMotion
end OAI.NumberTheory.Langlands.ArithmeticIntersections
