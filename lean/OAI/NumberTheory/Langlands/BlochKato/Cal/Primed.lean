module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.Defs
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Light
public import OAI.NumberTheory.Langlands.BlochKato.OpticsDefs
public import OAI.NumberTheory.Langlands.EN.Physical

/-!
# Good geometry and observation laws for calibration

Middle level of calibration input. Primed is purely at replica (consumer engine)
level. In addition one will need pressure power, units and arithmetic hypotheses.
For producers, see PrimedReplica.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open Lab EN _root_.Filter _root_.MeasureTheory TimeGroup

/-- Eye laws used. The flip invariance is also pointwise. -/
structure Sparkles {Ω : Type} [MeasurableSpace Ω]
    {X : Geo finiteKit} (e : Eye X Ω) (μ : Measure Ω) (J : Rotor X) : Prop
    extends e.Law μ where
  prism : e.Prismatic
  jitter {A B} (k) (x y : State X (prod A B)) (t : ℝ) (ω : Ω) :
    e.δ ((J A B).j k x) ((J A B).j k y) t ω = e.δ x y t ω

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {B : Surface G}

/-- Good geometry, degrees and eyes. -/
structure Primed (E : Engine B) : Prop where
  cone : IsCone E.X
  split : Split E.X
  physical : ∃ w, HasRate E.X w
  stock : StockLaw (E.free.mix 1 1)
  eyes : ∃ J, RotorLaw (E.free.mix 1 1) J ∧
    Sparkles E.rel (kappa G) J ∧
    (∀ i p, p ∈ B.good → Sparkles (E.axis i p) (phaseMeasure G p) J) ∧
    (∀ p, p ∈ B.good → ∀ s, 0 < s → Sparkles (E.ray p s) (legMeasure G p) J)


end OAI.NumberTheory.Langlands.BlochKato.Cal
