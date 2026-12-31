module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Vector
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonRate

/-!
# Long sums

Space rate for summing exponentially many numerical vectors is bounded by the
rate for entrywise evaluation plus a constant times the rate of the bit length
of the index.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology

universe u v

variable {α : Type u} {C : Ctx α} {m : Mode}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]

theorem RunsR.rate_sum_range {r v : ℝ} {n : α → ℕ}
    (hn : Runs (.rate r) C n)
    (bn : RateBound C.l C.n v (fun a => (n a).size))
    {x : α → ℕ → X} (hx : EachR (.rate r) C n x) (hr : 0 ≤ r) :
    RunsR (.rate (r + 16*v)) C (fun a => ∑ i ∈ Finset.range (n a), x a i) := by
  apply RunsR.of_coord
  intro i
  simp only [map_sum, Finset.sum_apply]
  refine RunsR.sum_range_of_int hn.small (fun _ hz => hn.rate_sum_int bn hz hr) ?_
  intro _ _ _ he _ hj hj'
  exact (hx he hj hj').coord i

end OAI.MathematicalPhysics.NewtonianGravity.NC
