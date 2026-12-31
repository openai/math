module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsTide

/-!
# Badges and aprons for activation on annular short chords

See ADS (coverage and paths). We have liftable scalar
badges and aprons without derivative conditions. They express the
following:

* coverage of new reach (with margin),
* ruling segments through apron patches staying entirely in reach,
* pairwise connections: paths in the overlap of two aprons from
  any double badge-point to waste.

Used for the *ordinary* actuators. Also width tolerances for reach.
Masks are in Cartesian spacetime; for these chords they can be
taken toric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc
open T.Glide

variable [Request] [Design] [Forecast] [Zoom]

/-- Stability at spacetime disc scale. A second stability bound
holds coming into the year, for footprints used away from very low depth. -/
structure Blur (a : Ann K) (s : Slip) (f : Sounding) : Prop where
  now {X X' : Vec K} {shell j t} :
    t ∈ Set.Icc (-10 : ℝ) 10 → X' ∈ disc (s.x * c 100) X →
      (Reached f shell j t X ↔ Reached f shell j t X')
  incoming : s.age ≠ 0 →
    ∀ {X X' : Vec K} {shell j t},
    t ∈ Set.Icc (-10 : ℝ) 10 → X' ∈ disc (s.old * c 100) X →
      1e-10 * s.dial.W ≤ a.level X →
      (Reached f shell j t X ↔ Reached f shell j t X')

namespace Crest

/-- Eligibility of a marker. -/
structure ToricMark (b : Vec K → K) : Prop where
  lifts : Lifts b
  time (t X) : b (AxK.shiftT t X) = b X
  rot (z X) : b (AxK.rot z X) = b X
  range (X) : b X ∈ Set.Icc 0 1

/-- Waste as far as a rank j coverage request is concerned. -/
def Past (a : Ann K) (f : Sounding) (j : ℤ) (X : Vec K) : Prop :=
  a.level X < 0 ∨ Reached f false (j-1) 10 X

/-- Every lit point on this whole ruling is in reach.
Here `l` is a launch label through the observation point `X`. -/
def Through (f : Sounding) (j : ℤ) (u : ℝ) (w : Wing K) (X : Vec K) : Prop :=
  ∃ l t, w.chart.pos (l,t) = X ∧ w.shine l = 1 ∧
    w.canvas (l,t) = 1 ∧ w.chart.light (l,t) = 1 ∧
    ∀ t', 0 < w.chart.light (l,t') →
      Reached f false j u (w.chart.pos (l,t'))

/-- Badge and apron for an ordinary wing. If the actuator data
vary, the markings here are to work simultaneously. -/
structure Seal (width : ℝ) (f : Sounding) (j : ℤ) (u : ℝ)
    (eligible : Wing K → Prop) (badge apron : Vec K → K) : Prop where
  toric_badge : ToricMark badge
  toric_apron : ToricMark apron
  on {X} : 0 < badge X → ∀ X' ∈ disc width X, apron X' = 1
  through {X w} : eligible w → 0 < apron X →
    Through f j u w X

/-- Cost of a path, in terms of its velocities. -/
structure Slow (fee : ℝ) (γ γ' : K → Vec K) : Prop where
  lifts : LiftsOn γ (Set.Icc 0 1)
  lifts_speed : LiftsOn γ' (Set.Icc 0 1)
  hasDif (t) : t ∈ Set.Icc 0 1 → HasDifZ γ t 1 (γ' t)
  speed (t) : t ∈ Set.Icc 0 1 → Price fee (γ' t)

/-- Transit supplied for an overlap of two badges. The overlap is an
arbitrary point (not necessarily reached by a particular mask). -/
def Transit (width fee : ℝ) (past : Vec K → Prop) (apron₁ apron₂ : Vec K → K)
    (X : Vec K) : Prop :=
  ∃ γ γ', Slow fee γ γ' ∧ γ 0 = X ∧
    (∀ t ∈ Set.Icc 0 1, ∀ X' ∈ disc width (γ t), apron₁ X' = 1 ∧ apron₂ X' = 1) ∧
    (∀ X' ∈ disc width (γ 1), past X')

/-- Badge and apron laws, thresholds `u < v`. -/
structure Seals (a : Ann K) (f : Sounding) (j : ℤ) (u v : ℝ)
    {ι : Type} (use : ι → Prop) (eligible : ι → Wing K → Prop)
    (width fee : ℝ) (badge apron : ι → Vec K → K) : Prop where
  each (i) : use i → Seal width f j u (eligible i) (badge i) (apron i)
  cover {X} : Reached f false j v X → 0 ≤ a.level X →
    ¬ Reached f false (j-1) v X →
    ∃ i, use i ∧ ∀ X' ∈ disc width X, badge i X' = 1
  transit {i k X} : use i → use k → 0 < badge i X → 0 < badge k X →
    Transit width fee (Past a f j) (apron i) (apron k) X

end Crest

/-- Annular short-chord coverage laws for ordinary actuators.
`eligible` should include the deployments in the current year
(not the cropped version of the high row). -/
structure Crest (a : Ann K) (s : Slip) (f : Sounding)
    (cells : Finset Year.Cell) (eligible : Year.Cell → Bool → Wing K → Prop) : Prop where
  seals {j : ℤ} {u v : ℝ} :
    0 ≤ j → j ≤ 2 → 0 < u → u < v → v ≤ 10 →
    ∃ badge apron, Crest.Seals a f j u v
      (fun i : Year.Cell × Bool => i.1 ∈ cells ∧ i.1.rank.val = j)
      (fun i => eligible i.1 i.2)
      (s.x * c 100) (s.dialPrices.W / 3)
      badge apron

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
