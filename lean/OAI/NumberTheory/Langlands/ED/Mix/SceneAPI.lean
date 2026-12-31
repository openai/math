module

public import OAI.NumberTheory.Langlands.ED.Mix.Scene.SceneEdge
public import OAI.NumberTheory.Langlands.ED.Mix.Income
public import OAI.NumberTheory.Langlands.SlotsSetup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup

/-! # Estimates to prove on the jet edge model -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix
open ArithmeticIntersections FundamentalCurve Arith

namespace Scene

variable {R : Arith}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {s : Sample P G}
  {w : ℝ} {g : Profile G}

variable (D : Scene s)

def full (z) (u d : ℝ) :=
  R.rank (D.high z).obj = u ∧ D.deck.d (D.high z) ≤ d

def budget (z) :=
  IntervalBudget D.deck (D.low z) (D.high z)

variable (l w g)

def fits := D.jetLow l w g ≤ D.jetHigh l w g

def rank := R.rank (D.jetHigh l w g).obj

def d := (D.deck.tensor (l.slots.slot w g)).d (D.jetHigh l w g)

variable (s) in
def Exact : Prop :=
  ∀ D : Scene s, D.fits l w g →
    ∀ {u : ℝ} {f : TimeGroup G → ℝ}, 0 ≤ u → Continuous f →
      (∀ z ∈ tsupport g, D.full z u (f z)) →
      D.rank l w g = t.mult * g.mass * u →
      D.d l w g ≤ ↑(u * (l.slots.slot w g).deg + t.mult * income g f)

variable (s) in
def Cost (k : TimeGroup G → ℝ) (p : ℝ) : Prop :=
  ∀ D : Scene s, D.fits l w g →
    ∀ {u : ℝ} {f : TimeGroup G → ℝ}, 0 ≤ u → Continuous f →
      (∀ z ∈ tsupport g, D.budget z (k z) u (f z)) →
      D.rank l w g ≤ t.mult * g.mass * u ∧
        D.d l w g ≤ ↑(u * (l.slots.slot w g).deg + t.mult * income g f +
          p * (t.mult*g.mass*u - D.rank l w g))

end Scene

class SceneAPI : Prop where
  exact_bound
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Ambient R]
      {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {s : Sample P G}
      (h : SlotSetup l s) (w : ℝ) {g : Profile G} (ok : l.SlotOK 0 g) :
    Scene.Exact l s w g
  cost_bound
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G]
      {R : Arith} [Ambient R]
      {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {m : PrimeMotion P G}
      (h : l.UnitPhase m) (w : ℝ) {g : Profile G} (ok : l.SlotOK 0 g) :
    ∃ C : ℝ, ∀ c n : ℝ, 0 ≤ n →
      Scene.Cost l m.sample (w + c) g (fun z => n + z.scale * c) (n+C)

end OAI.NumberTheory.Langlands.ED.Mix
