module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays.Seed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Flight

/-!
# Unary arithmetic cutters

On a spoke, at a grid of moderate negative log-mesh. See `Brood`
for the two nestedness properties. We charge at infinity, at two
and at finite primes where some spoke isn't short (`reefTwo`).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays

open Ribbon _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Time

variable {C : Context} {I : Type} {u v j : I → ℝ} {X : I → Ribbon}

theorem nesting (hx : Speed C u v X) (hj : ∀ i, j i ∈ (X i).leaves)
    {g : I → Ticks} (mg : Moderate u (fun i => (g i).loss)) :
    Nest hx j g (fun i => (X i).reefTwo) := by
  exact Rook.build hx hj mg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays
