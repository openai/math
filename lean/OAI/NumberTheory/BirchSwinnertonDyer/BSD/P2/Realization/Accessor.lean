module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Heavy
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

public theorem isWorld_eq : IsWorld = HeavyWorld := by
  rfl

public theorem world_iff_heavy (R : Realization) : R.World ↔ R.HeavyWorld := by
  rw [← isWorld_eq]
  exact ⟨fun _ => World.property, World.mk⟩

public theorem world_heavy (R : Realization) [R.World] : R.HeavyWorld :=
  R.world_iff_heavy.mp inferInstance

public theorem linked_full (R : Realization) [R.World] :
    ∃ (u : Factorial) (J : Joint u), J.Full ∧
      R.jetFilter = u.u ∧ Nonempty (R.Link J.W J.j) :=
  R.world_heavy.linked

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
