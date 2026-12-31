module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Arrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene
public import OAI.NumberTheory.Langlands.BlochKato.Surface.Divisor

/-!
# Inputs for square packet geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

open Filter
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S : Space}
variable {ι : Type}

/-- Spectral input: triangle edge-price limit at a fixed horizontal width
(strictly ample). -/
def Tallies (M : Age.Score G) (N : Profile G → ℝ → ℝ → ℝ) : Prop :=
  ∀ (f : Age G), 0 ≤ f → f.Compact → ∀ (d : ℝ), Age.H f < d →
    Tendsto (fun e => N f.toProfile e d - e * Age.H f) atTop
      (𝓝 ((d - Age.H f) * Age.V f + M.Q f))

/-- Payload for square packet geometry. In use, also assume
`[T2Space G] [SecondCountableTopology G] [Uncountable ι]`. -/
structure Payload (A : Slots G ι S) (M : Age.Score G) : Prop extends A.Scene where
  tallies : Tallies M A.number
  sound : M.Sound

/-- A cutter for a relative divisor (`f` effective null). -/
structure Cutter (A : Slots G ι S) (f : Age G) (P Q : Post G ι) (a : Cut S) : Prop
    extends Epic A P Q a where
  ker : a.ker = P.triAge A f
  width : Q.w = P.w - Surface.moment f
  pos : Q.Pos

end OAI.NumberTheory.Langlands.BlochKato.Square
