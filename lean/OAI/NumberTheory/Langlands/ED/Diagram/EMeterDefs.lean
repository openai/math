module

public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Meter.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {R : Arith} {d : Type} [Fintype d]

/-- A direct summand of a diagram. -/
structure Summand {C : Ac} (A : Diagram d C) where
  obj : Diagram d C
  i : ∀ W, Mor (obj W) (A W)
  p : ∀ W, Mor (A W) (obj W)
  nat_i : obj.Natural A Set.univ i
  nat_p : A.Natural obj Set.univ p
  id (W) : i W ≫ₐ p W = aid _

namespace Summand

def proj {C : Ac} {A : Diagram d C} (b : A.Summand) (W) : Mor (A W) (A W) :=
  b.p W ≫ₐ b.i W

instance {C : Ac} (A : Diagram d C) : Inhabited A.Summand := ⟨{
  obj := A
  i := fun _ ↦ aid _
  p := fun _ ↦ aid _
  nat_i := by intros _ _ _ _ _; simp
  nat_p := by intros _ _ _ _ _; simp
  id := by simp
}⟩

end Summand

/-- Candidate elliptic label on an arithmetic all-width family A. A meter
on its generic base; require it to extend naturally (`Paints`). -/
abbrev EMeter (A : Diagram d R.B) (S : Type*) [MeasurableSpace S] :=
  Meter (Sb (R.gen (A 0))) S

variable {S : Type*} [MeasurableSpace S]

/-- A natural integral projection for one event at base. -/
structure Projects (A : Diagram d R.B) (m : A.EMeter S) (E : Set S)
    (f : ∀ W, Mor (A W) (A W)) : Prop where
  nat : A.Natural A Set.univ f
  idem (W) : f W ≫ₐ f W = f W
  range : (R.gen.map (f 0)).range = m.cell E
  ker : (R.gen.map (f 0)).ker = m.cell Eᶜ

/-- Elliptic label, i.e., the idempotents extend naturally and integrally. -/
def Paints (A : Diagram d R.B) (m : A.EMeter S) : Prop :=
  ∀ E : Set S, MeasurableSet E → ∃ f, A.Projects m E f

open Classical in
/-- Chosen direct summand for an event. -/
def part (A : Diagram d R.B) (m : A.EMeter S) (E : Set S) : A.Summand :=
  if h : ∃ b : A.Summand, A.Projects m E b.proj then h.choose else default

/-- Family sliced by event. -/
def slice (A : Diagram d R.B) (m : A.EMeter S) (E : Set S) : Diagram d R.B :=
  (A.part m E).obj

/-- Event projector. -/
def proj (A : Diagram d R.B) (m : A.EMeter S) (E : Set S) (W) : Mor (A W) (A W) :=
  (A.part m E).proj W

/-- Event Gram price (linear first), normalized per base rank, not conditional. -/
def price (A : Diagram d R.B) (m : A.EMeter S) (x y : d → ℂ) (E : Set S) : ℂ :=
  m.law.real E • gram (A.slice m E) x y

def charge (A : Diagram d R.B) (s : Scalar R) (m : A.EMeter S)
    (x : d → ℂ) (E : Set S) : s.H :=
  m.law.real E • s.vec (A.slice m E) x

end OAI.NumberTheory.Langlands.ED.Diagram
