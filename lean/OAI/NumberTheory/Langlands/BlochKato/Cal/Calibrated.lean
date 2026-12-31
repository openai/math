module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Tapestry
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pattern
public import OAI.NumberTheory.Langlands.BlochKato.Engine.Defs
public import OAI.NumberTheory.Langlands.Reel.Phase
public import OAI.NumberTheory.Langlands.UFrame.Spot

/-!
# Calibration output

A calibration works on a sequence/net of engines at word widths tending to
infinity, for a chosen calibration pattern. On all marker stacks we get charts
`c`:

* Split, reindex, global sign, free slope and size bounds.
* Metric, total heating, longitude.
* Concrete word shear congruences realizing a base table.
* Isometry at solar windows above spots.
* At such windows, J saturation along primitive graph readings and canonical
  basepoints. These suffice — with the wiring calculus — for all our uses
  of the two-ended matrix calibration theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open EN Probability.Langlands.Cov Filter _root_.MeasureTheory TimeGroup
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {D : Hub} {I : Type} (P : Pattern C D)
  (U : UFrame I) (k : I → ℕ)

/-- Charts, for the single fixed pattern `P`. -/
abbrev Loom (X : I → Geo finiteKit) :=
  Tapestry P.shape (fun i => D.W (k i)) X

variable (r : ℝ)

/-! ## Evaluating at any index law -/

/-- Site shows all leg graphs for a masked limiting relative position
in the indicated pitch range.
`pos` picks the relative leg at that site. -/
def Shows {X : I → Geo finiteKit} {Ω : I → Type}
    (c : Loom P k X) (e : ∀ i, Eye (X i) (Ω i)) (w : ∀ i, Ω i)
    (pitch : Set ℝ) (pos : ∀ i, TimeGroup (C.G (k i))) : Prop :=
  ∀ ⦃z : TimeGroup C.base.G⦄,
    z.1.toAdd ∈ pitch → C.paint z.2 = 1 → Tendsto (fun i => C.blur (k i) (pos i)) U.f (𝓝 z) →
    LegTable P k (fun S T => RingsAt U.f r c e w S T)
      (fun i => C.record (k i) (pos i)) z

/-- Hit a spot, possibly with extra randomization. -/
def Hits {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) {H : Type} (V : UFrame H)
    (i : H → I) (w : ∀ s, Ω (i s)) : Prop :=
  Tendsto (fun s => (⟨i s, w s⟩ : Sigma Ω)) V.f (U.tail μ)

/-- A rounding output, part of calibration data. -/
abbrev Crayon (D : Hub) (k : I → ℕ) := (i : I) → ℂ → D.W (k i)

/-! ## Calibration -/

variable {B : ∀ i, Surface (C.G (k i))}
  (E : ∀ i, Engine (B i)) (pick : Crayon D k)

/-- Joint calibration for a fixed pattern.
Can be relative to a choice of pitches at which to show leg graphs; plain
`Calibrated` below requires all pitches. -/
structure TestsOn (pitch : Set ℝ) (c : Loom P k (fun i => (E i).X)) : Prop where
  wide : Tendsto k U.f atTop
  size {m : Type} [Fintype m] (S : Stack P.shape m) (Q : Point m) :
    ∀ᶠ i in U.f, dist (c i S Q) 0 ≤ (k i + 1 : ℝ)^2
  slope {m : Type} [Fintype m] (S : Stack P.shape m) (Q : Point m) (p : ℕ) :
    ∀ᶠ i in U.f, (((E i).free _).mix 1 1).SlopeLe (c i S Q) (((k i + 1 : ℝ)^p)⁻¹)
  weighs : Weighs U.f r c
  round_unit (i : I) (z) : IsUnit (pick i z)
  round_meas (i : I) (S : Set (D.W (k i))) : MeasurableSet (pick i ⁻¹' S)
  base {H : Type} (V : UFrame H) (i : H → I) (hi : Tendsto i V.f U.f) :
    BaseTable P (fun s => k (i s)) V.f (fun s => pick (i s))
      (fun S T => Binds V.f (fun s => c (i s)) S T)
  rel {H : Type} (V : UFrame H) (i : H → I) (w : ∀ s, TimeGroup (C.G (k (i s)))) :
    Hits U (fun i => kappa (C.G (k i))) V i w →
    (∃ L : ℝ, ∀ᶠ s in V.f, |(w s).1.toAdd| ≤ L) →
    WeighsAt V.f r (fun s => c (i s)) (fun s => (E (i s)).rel) w ∧
    Shows P V (fun s => k (i s)) r (fun s => c (i s)) (fun s => (E (i s)).rel) w pitch w
  axis (b : Bool) (p : Nat.Primes) (hp : p ∈ C.good)
      {H : Type} (V : UFrame H) (i : H → I) (w : ∀ s, Phase (C.G (k (i s))) p) :
    Hits U (fun i => phaseMeasure (C.G (k i)) p) V i w →
    WeighsAt V.f r (fun s => c (i s)) (fun s => (E (i s)).axis b p) w
  ray (p : Nat.Primes) (hp : p ∈ C.good) (t : ℝ) (ht : 0 < t)
      {H : Type} (V : UFrame H) (i : H → I) (w : ∀ s, PhasePair (C.G (k (i s))) p) :
    Hits U (fun i => legMeasure (C.G (k i)) p) V i w →
    WeighsAt V.f r (fun s => c (i s)) (fun s => (E (i s)).ray p t) w ∧
    ∀ l : ℤ,
      Shows P V (fun s => k (i s)) r (fun s => c (i s)) (fun s => (E (i s)).ray p t) w pitch
        (fun s => C.leg (k (i s)) l (w s))

abbrev Calibrated (c : Loom P k (fun i => (E i).X)) :=
  TestsOn P U k r E pick Set.univ c

/-- Acquisition along a sequence of engines (free to choose a reindexing).
`F k` must be defined for all k but nothing will need rate correctness at k=0. -/
def Acquired {B : ∀ k, Surface (C.G k)} (F : ∀ k, Engine (B k)) : Prop :=
  ∃ (I : Type) (U : UFrame I) (k : I → ℕ) (pick : Crayon D k)
    (c : Loom P k (fun i => (F (k i)).X)),
    Calibrated P U k r (fun i => F (k i)) pick c

variable {U}

/-- A spot with extra randomization still lies above the base law. -/
lemma Hits.tendsto {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} {H : Type} {V : UFrame H}
    {i : H → I} {w : ∀ s, Ω (i s)}
    (h : Hits U μ V i w) : Tendsto i V.f U.f := UFrame.tendsto_tail.comp h

end OAI.NumberTheory.Langlands.BlochKato.Cal
