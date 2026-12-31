module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cases

/-!
# High visits at regular rooms

A horizontal pair era (X,Y) at a lagged plate. The lag is the high
part of the folding; it may tend off to infinity (the long plan), or
be a fixed absolute turn. This is one of the appointments: the turns
restore and the commitment is literally on the county's books.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open LatticeModifications Supply Filter Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type}

/-- High visit used in the Activation. -/
def Hosts (c : County g K I) (v : LongVisit g K I) : Prop :=
  match c with
  | .absolute p => ∃ k, v.k = (fun _ ↦ k) ∧ 0 ≤ k ∧ g.Fixes (v.d.frobs k) ∧
      Visit.high v.d k ∈ p.visits
  | .long p => v ∈ p.visits

/-- A palette with limiting colors and identical hub colors on the
two slots. Geographic condition only. -/
structure Tablet (g : Config F) where
  x : Col
  y : Col
  col : Col → g.clock.Color

namespace Tablet

abbrev hub (p : Tablet g) := p.col p.x

def shift (p : Tablet g) (d : g.d.Leg → ℝ) : Tablet g :=
  ⟨p.x,p.y,fun a => g.clock.shift d (p.col a)⟩

abbrev speed (p : Tablet g) := g.clock.speed p.hub

/-- Speakers prescribe limiting pigments. Equivalent first field:
`Paints U r x p.col`. -/
structure Tunes (p : Tablet g) (U : UFrame I) (r : I → g.d.Leg → ℝ)
    (x : Ramp g.clock I) : Prop where
  paints : ∀ a ∈ x.shape,
    Tendsto (fun i => g.clock.shift (-r i) (x.col a i)) U.f (𝓝 (p.col a))
  hubs : ∀ᶠ i in U.f, x.colors i p.x = x.colors i p.y
  xm : p.x ∈ x.shape
  ym : p.y ∈ x.shape

end Tablet

/-- In a shot of the regular horizontal eras, colors calibrated in the
county-relative gauge land at the Actual era displaced by `d`. -/
structure Shot (U : UFrame I) (c : County g K I) (x : Ramp g.clock I)
    (p : Tablet g) (v : LongVisit g K I) (d : g.d.Leg → ℝ) : Prop where
  eligible : c.Eligible U x
  tunes : p.Tunes U c.r x
  hosts : Hosts c v
  drift : Tendsto (c.r - v.lag) U.f (𝓝 d)
  rational : g.clock.RatLen (p.shift d).hub

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
