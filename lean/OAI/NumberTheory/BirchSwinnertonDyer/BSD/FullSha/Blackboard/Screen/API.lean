module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen.Assembly

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen

/-!
# Screen theorem

`deliver` constructs a packet with a prescribed baseline from a grid of
points, chart estimates and height bounds. All menu points satisfy the
height bound `hi`. The baseline also satisfies `lo`. The conclusion
`Delivers` specifies when the packet gives an endpoint comparison, a
walk or a skip.
-/

open Geo Common P2
variable {k : Knob} {p : Stage k} {d : Grain}
variable {O : Type} [CommRing O] {g n s : ℕ} {X : Sketch O n} {P : X.Pins g}
variable {K : Level} {i : O →+* K} {I menu : Type} {H : Grid X i s I menu}
variable {Y : Type} [AddCommGroup Y]
variable {C δ lo hi J M : ℝ} {ht : X.G.pt i → ℝ}
variable [Finite menu]

theorem deliver (rates : Budget p d g s C δ lo hi J M) (b : BinGame p K Y)
    (sound : H.Sound P b.test) (prices : P.Estimates i ht C)
    (zero : ht 0 = 0) (all : ∀ u, ht (H.z u) ≤ hi)
    (label : I → Y) (base : menu) (low : ht (H.z base) ≤ lo) :
    ∃ q : Packet d b menu, Delivers sound δ lo J ht label base q := by
  exact deliver_impl rates b sound prices zero all label base low

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen
