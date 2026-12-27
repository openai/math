module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.HomogeneousRate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith

/-!
# Independence of factorial ultrafilter for the geometric case
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

theorem reference_independent (u v : Factorial)
    {ι : Type} [Finite ι] {P : ι → Pencil} {a : ι → ℚ}
    (hp : ∀ i, (P i).IsGeom) (ha : ∀ i, 0 < a i) :
    reference u P a = reference v P a := by
  have : ∀ i, (P i).IsArith := fun i ↦ (hp i).radical.isArith
  exact reference_independent_arith u v ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
