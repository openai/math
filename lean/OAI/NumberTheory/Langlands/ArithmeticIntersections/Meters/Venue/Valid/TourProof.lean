module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tour
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PureState

/-!
# Existence of tours
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

open Node
variable [Full B.R] [HaveSun]
variable {E : Finset Nat.Primes} {d : Press B}

variable {b : Booth d E}

namespace Venue

variable (v : Venue b)

variable [VerticalSystem] [EvalExtreme] [LMS.DichotomyAPI.{0}]

lemma Valid.tour {S} (h : v.Valid S) : Nonempty v.Tour := by
  refine ⟨⟨fun p e => ?_⟩⟩
  exact (h.booth.world.browser p _ (v.sol.isometric p) (fun e => e.pure)
    (v.hall p).sections (v.hall p).allBounded e).some

end Venue
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
