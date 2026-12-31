module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream.Jolt

/-!
# Local version of Jolt

Keep a deep presentation and test transport along a single edge.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream
open Scale Studio Twist

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R]
variable {I : Batch} {F : Fabric R (HD I K)} {J : Type}
variable {S : Finset (Place ℚ)}

/-- A single vertex condition of Jolt. -/
def SinglePort (spin : F.Spin) (α : Head F J S) (x : ℕ) : Prop :=
  ∀ j : J, α x j ∈ spin.dot ∅ (basin S x) 1

def OpenSurf (S : Finset (Place ℚ)) (active : ℕ → Prop) (spin : F.Spin)
    (ζ : Surf F J S) : Prop :=
  ∃ α, spray S α = ζ ∧ ∀ x, active x → SinglePort spin α x

variable [Fintype J]

/-- The ride condition of Jolt for one edge. `x` receives from `y`. -/
def RideOne (M : Roll F J) (α : Head F J S) (x y : ℕ) (e : Seam K) : Prop :=
  ∀ (f : F.Op F (edge x y e) (fare S y - haul S x))
    (_ : f.Relay (fare S y)) (j : J),
    (F.res (Set.empty_subset (edge x y e)) _).H 1 (spray S α x j) =
      ∑ k, ((M.move x y (HS.const I e) (toll S x) j k).map (toll_due S x y)).H 1
        ((f.map (relay_due S x y)).H 1 ((F.res (Set.empty_subset _) _).H 1 (α y k)))

/-- To get a ticket edge witness for x (root), y (leaf),
require an input ride **toward y**. -/
def OpenEdge (S : Finset (Place ℚ)) (M : Roll F J) (spin : F.Spin)
    (x y : ℕ) (a : HS I K) (ζ : Surf F J S) : Prop :=
  ∃ (α : Head F J S) (e : Seam K),
    Postcard e ∧ a = HS.const I e ∧ spray S α = ζ ∧
    SinglePort spin α x ∧ RideOne M α y x (turn e)

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream
