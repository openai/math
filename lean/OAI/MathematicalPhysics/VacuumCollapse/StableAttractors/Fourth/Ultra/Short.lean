module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Mono
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Energy

-- internal

/-!
# One-step energy cost
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Slab
variable {ι : Type} [Fintype ι]

variable {k : Scale} {s : ℋ (Setup ι)} {n : ℕ} {times : ℋ (Set ℝ)}
    {G : ℋ (Medium ι)} {a t : ℋ ℝ}

/-- A short true step (even for an admissible perturbation). -/
theorem short_energy (hn : 1 ≤ n) (hs : Mild k 0.000001 s)
    (ha : Admissible k n 10 10 s.base times G)
    (ht : Ev (t-a ∈ Set.Icc 0 (10/k.val)))
    (hi : Ev (Set.Icc a t ⊆ times))
    (p : ℋ (Datum ι)) :
    k.g.Dom (Y n (U G a t p)) (k.val ^ (n+1 : ℝ) * Y n p) := /-impl-/ by
  have h := (hs.budget hn).perturb (ha.mono (by decide) le_rfl)
  refine h.short_energy hn ?_ p
  evt [ht, hi]
  exact ⟨sub_nonneg.mp ht.1, ht.2, hi⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra
