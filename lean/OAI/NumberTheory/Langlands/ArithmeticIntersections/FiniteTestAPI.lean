module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.KernelSection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.Charges

/-!
# Finite test estimate, interface

Paper 1, `transfer:finite`. For a list of requests (core targets with
profiles), place each request at a translate. Estimate the infimum of
the rank of the joint test over all placements. We give the lower bound
for any placement, and the upper bound up to an arbitrary positive
tolerance on a suitably chosen placement.

In the error term we specify the dependence on thickness and support
by a filter limit and a global bound. That is, for fixed target
the per-mass errors admit a uniform bound tending to zero as thickness
and support radius bounds go to zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open scoped NNReal Ac

namespace FiniteTest

variable {R : Arith}

/-- One request. -/
structure Request (G : Type) [TopologicalSpace G] [MeasurableSpace G] (A : R.Bundle) where
  target : A.Cut
  f : Profile G

/-- Placed request. -/
structure Placed (G : Type) [TopologicalSpace G] [MeasurableSpace G] (A : R.Bundle)
    extends Request G A where
  z : TimeGroup G

abbrev Trial (G : Type) [TopologicalSpace G] [MeasurableSpace G] (A : R.Bundle) :=
  List (Request G A)

abbrev Placement (G : Type) [TopologicalSpace G] [MeasurableSpace G] (A : R.Bundle) :=
  List (Placed G A)

variable {P : PrimePlaces R}
variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] {A : R.Bundle}

/-- Requests without placements. -/
def Placement.trial (p : Placement G A) : Trial G A :=
  p.map Placed.toRequest

variable [Group G]

/-- Valid trial: targets are core (neutrality separately). -/
def Trial.Valid (q : Trial G A) (s : Sample P G) : Prop :=
  ∀ i ∈ q, s.Core A i.target

variable [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Mass. -/
def Request.mass (i : Request G A) : ℝ≥0 :=
  ⟨i.f.mass, integral_nonneg i.f.nonneg⟩

/-- List of charges for a trial. -/
def Trial.tilt (q : Trial G A) : CutTilt A.Cut :=
  q.map fun i => (i.mass, i.target)

/-- Total error when per-mass errors are `e`. -/
def Trial.error (q : Trial G A) (e : Request G A → ℝ) : ℝ :=
  (q.map fun i => i.mass * e i).sum

open Classical in
/-- Sum of squares over nonbottom targets. -/
def Trial.squares (q : Trial G A) : ℝ :=
  (q.map fun i => if i.target = ⊥ then 0 else (i.mass : ℝ)^2).sum

/-- Value appearing in `transfer:finite`. -/
def Trial.value [Arith.Coherent R] (q : Trial G A) (v : ℝ) : ℝ :=
  (A.degree + q.tilt.charges).profit (-v)

/-- The cut for a placed request. -/
def Placed.cut (i : Placed G A) (k : KernelSource R G) (s : Sample P G) (v : ℝ) :
    Sb (A.gen ⊗ₒ (k.T v).gen) :=
  k.test s v A i.target i.f i.z

/-- Intersection of the placed tests. -/
def Placement.cut (p : Placement G A) (k : KernelSource R G) (s : Sample P G) (v : ℝ) :
    Sb (A.gen ⊗ₒ (k.T v).gen) :=
  (p.map fun i => i.cut k s v).foldr (· ⊓ ·) ⊤

/-- Specification of admissible error function. -/
structure Small (s : Sample P G) (e : Request G A → ℝ) : Prop where
  nonneg (i : Request G A) : 0 ≤ e i
  le (i : Request G A) : e i ≤ A.rank
  clear (i : Request G A) : A.Clear i.target → e i = 0
  small {X : A.Cut} (hx : s.Core A X) :
    Tendsto (fun f => e ⟨X, f⟩) (Profile.thin G) (𝓝 0)

/-- Finite test estimates. -/
structure Estimates [Arith.Coherent R] (k : KernelSource R G) (s : Sample P G)
    (A : R.Bundle) (e : Request G A → ℝ) : Prop where
  lower {v : ℝ} (hv : 0 ≤ v) (p : Placement G A) (hp : p.trial.Valid s) :
    p.trial.value v - p.trial.error e ≤ rk (p.cut k s v) / k.mult
  upper {v : ℝ} (hv : 0 ≤ v) (q : Trial G A) (hq : q.Valid s) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Placement G A, p.trial = q ∧
      rk (p.cut k s v) / k.mult ≤ q.value v + q.error e + A.rank * √q.squares + ε

end FiniteTest

open FiniteTest

class FiniteTestAPI : Prop where
  estimates {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
      (hs : s.Valid m) {A : R.Bundle} (ha : A.Neutral) :
    ∃ e, Small s e ∧ ∀ {k : KernelSource R G}, k.Good s m → Estimates k s A e

end OAI.NumberTheory.Langlands.ArithmeticIntersections
