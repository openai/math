module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cell

/-!
# Epoch wires

Input for arithmetic-to-epoch construction (P1 stabilization, phase transfer,
active tape price; also P8, P9).

We work throughout in **emitter** arithmetic (opposite to orientation of
phase tapes). Here we define data and the motion-independent criteria.
Profiles use actual representatives; a.e. independence follows from the rank
and join criteria. Rank need not equal width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter Packet
open scoped Topology

/-- A single wire before adding epochs, in the emitter orientation. -/
structure EpochWire (R : Arith) (G : Type) [TopologicalSpace G] [MeasurableSpace G] where
  bundle : R.Bundle
  slot : Profile G → bundle.Cut

namespace EpochWire

variable {R : Arith}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

variable (Q : EpochWire R G)

/-- Slot at epoch positioned at time `t`. -/
def shift (t : ℝ) (f : Profile G) : Q.bundle.Cut :=
  Q.slot (f.right (Multiplicative.ofAdd t, 1))

/-- Uniform approximation with bounded rescaled cost.
Used to make fresh slots height zero and active slots approximable in finite cost.
No uniformity in the profile. -/
def Cheap : Prop :=
  ∀ f, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, ∃ Y : Q.bundle.Cut,
    R.rank (Y ⊔ Q.shift t f).obj - R.rank (Y ⊓ Q.shift t f).obj ≤ ε ∧
      -Q.bundle.d Y ≤ ((C * Real.exp t : ℝ) : EReal)

variable [CompactSpace G]

/-- Small-age proxy criterion, using **outer** proxies. -/
def Tiny (w : ℝ) : Prop :=
  Cell.Fine fun c : Cell G =>
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t : ℝ, ∃ Y : Q.bundle.Cut,
      Q.shift t (c.strip a) ≤ Y ∧
      w * R.rank Y.obj ≤ Q.bundle.rank * ((c.strip a).mass + a * ε) ∧
      -Q.bundle.d Y ≤ ((Q.bundle.rank * Real.exp t *
        ((c.strip a).moment + a * ε) : ℝ) : EReal)

/-- Criteria not involving a motion. -/
structure Ready (Q : EpochWire R G) (w : ℝ) : Prop where
  neutral : Q.bundle.Neutral
  rank_pos : 0 < Q.bundle.rank
  width_pos : 0 < w
  slot_rank (f : Profile G) : R.rank (Q.slot f).obj = Q.bundle.rank * min 1 (f.mass / w)
  slot_sup (f g) : Q.slot (f ⊔ g) = Q.slot f ⊔ Q.slot g
  cheap : Q.Cheap
  tiny : Q.Tiny w

end EpochWire
end OAI.NumberTheory.Langlands.ArithmeticIntersections
