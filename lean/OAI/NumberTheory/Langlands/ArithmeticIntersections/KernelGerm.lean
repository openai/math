module

public import OAI.MeasureTheory.Langlands.InMeasureFilter
public import OAI.MeasureTheory.Langlands.MapOrZero
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonLaw

/-!
# Return germs

Paper 1, §23.7 `transfer:germ`. We allow the ultrafilter on *all*
prime-evaluation pairs, then impose retention/selection by an eventual
condition. The `good` property exactly discards events as specified in
the manuscript (see `OAI.MeasureTheory.Langlands.inMeasureFilter.le_iff`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory.Langlands

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

/-- Evaluation spaces over primes. -/
class HasPrimeEvals (α : Type*) where
  PEval (P : α) (p : Nat.Primes) : Type
  space (P : α) (p : Nat.Primes) : MeasurableSpace (PEval P p)
  pLaw (P : α) (p : Nat.Primes) : @Measure (PEval P p) (space P p)

export HasPrimeEvals (PEval pLaw)
attribute [instance_reducible, instance] HasPrimeEvals.space

variable {α : Type*} [HasPrimeEvals α]

/-- Probability condition. -/
class ProbEvals (P : α) : Prop where
  isProb (p : Nat.Primes) : IsProbabilityMeasure (pLaw P p)

attribute [instance] ProbEvals.isProb

/-- Prime-evaluation pairs. -/
abbrev PPoint (P : α) := Σ p, PEval P p

/-- Base measure on prime-evaluation pairs. -/
def pBeta (P : α) : Measure (PPoint P) :=
  Measure.sum fun p => ENNReal.ofReal (deltaPrime p) •
    Measure.map (Sigma.mk p) (pLaw P p)

/-- Indices (shift, prime, evaluation). -/
abbrev PIndex (P : α) := ℝ × PPoint P

/-- Return time. -/
def pTime {P : α} (i : PIndex P) : ℝ := logPrime i.2.1 - i.1

/-- A return germ. -/
structure ReturnGerm (P : α) where
  ultra : Ultrafilter (PIndex P)
  tendsto_atTop : Tendsto Prod.fst ultra.toFilter atTop
  time : ℝ
  tendsto_time : Tendsto pTime ultra.toFilter (𝓝 time)
  good : ultra.toFilter ≤ inMeasureFilter (ultra.map Prod.fst) (fun _ => pBeta P)

namespace ReturnGerm

variable {P : α}

abbrev filter (γ : ReturnGerm P) := γ.ultra.toFilter
abbrev base (γ : ReturnGerm P) := γ.ultra.map Prod.fst

/-- Limit of an observable (used in compact or bounded settings). -/
def lim (γ : ReturnGerm P) {X : Type*} [TopologicalSpace X] [Nonempty X]
    (f : PIndex P → X) : X := limUnder γ.filter f

end ReturnGerm

/-- Motion and selected event. -/
structure Sample (P : α) (G : Type*) where
  h (p : Nat.Primes) : PEval P p → G
  sel (p : Nat.Primes) : Set (PEval P p)

variable {P : α} {G : Type*}

namespace Sample

def event (s : Sample P G) : Set (PPoint P) := {q | q.2 ∈ s.sel q.1}

def uses (s : Sample P G) : Set Nat.Primes := {p | (s.sel p).Nonempty}

def theta (s : Sample P G) (i : PIndex P) : TimeGroup G :=
  (Multiplicative.ofAdd (pTime i), s.h i.2.1 i.2.2)

variable [MeasurableSpace G]

/-- Scaled selected motion law at a prime. -/
def law (s : Sample P G) (scale : ℝ) (p : Nat.Primes) : Measure G :=
  ENNReal.ofReal scale • mapOrZero (s.h p) ((pLaw P p).restrict (s.sel p))

structure IsMeasurable (s : Sample P G) : Prop where
  measurable_h (p : Nat.Primes) : Measurable (s.h p)
  measurable_sel (p : Nat.Primes) : MeasurableSet (s.sel p)

theorem IsMeasurable.law_eq_smul_map {s : Sample P G} (h : s.IsMeasurable)
    (scale : ℝ) (p : Nat.Primes) :
    s.law scale p =
      ENNReal.ofReal scale • ((pLaw P p).restrict (s.sel p)).map (s.h p) := by
  rw [law, mapOrZero_eq_map (h.measurable_h p).aemeasurable]

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

/-- Horizon law (measure part only; no arithmetic place requirements). -/
structure IsHorizon (s : Sample P G) (scale : ℝ) : Prop extends s.IsMeasurable where
  pos : 0 < scale
  horizon : HorizonLaw (s.law scale)

end Sample

namespace ReturnGerm

def Selected (γ : ReturnGerm P) (s : Sample P G) : Prop :=
  ∀ᶠ i in γ.filter, i.2 ∈ s.event

def theta (γ : ReturnGerm P) [TopologicalSpace G] [Nonempty G] (s : Sample P G) :
    TimeGroup G :=
  (Multiplicative.ofAdd γ.time, γ.lim fun i => s.h i.2.1 i.2.2)

end ReturnGerm

end OAI.NumberTheory.Langlands.ArithmeticIntersections
