module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.Own

/-!
# Identification of the node aggregate as a subsystem
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]


open Arith Measurements Reel Node

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]

namespace Gala
variable {E : Finset Nat.Primes} {g : Gala B E}
variable {T : PlaceTower} {s : Story.Schedule} {a : Archive B}

variable (full : g.FullHouse) (p : E)
include full

lemma FullHouse.reached {A} (x : g.b.W.T p A) :
    (g.v.sol.loc p).has x (g.v.sol.point p x) :=
  g.v.sol.has (full.all.covers p _ _)

/-- Regard the node aggregate as a subsystem on measured rows. -/
def FullHouse.stalls :
    (g.b.W.T p).Embedding ((g.A.prime p).system.pull g.v.sol.F) where
  toFun := g.v.sol.point p
  dist_map _ _ := (g.v.sol.isometric p (full.reached p _) (full.reached p _)).symm
  map_zero _ := g.v.sol.point_eq ((g.v.sol.loc p).zero _)
  map_shift _ _ := g.v.sol.point_eq ((g.v.sol.loc p).shift (full.reached p _) _)
  map_act _ _ := g.v.sol.point_eq ((g.v.sol.loc p).act (full.reached p _) _)
  map_sum _ _ _ := g.v.sol.point_eq ((g.v.sol.loc p).sum (full.reached p _) (full.reached p _) _)
  map_mul _ _ := g.v.sol.point_eq ((g.v.sol.loc p).mul (full.reached p _) (full.reached p _))

lemma Recall.stalls {s : Stock g.d.U} {x : Gleam p s} {y} (r : g.Recall p x y) :
    full.stalls p (g.b.take p x) = y :=
  g.v.sol.point_eq r.2

end Gala
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
