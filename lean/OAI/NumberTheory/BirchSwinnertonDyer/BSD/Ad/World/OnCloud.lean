module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Read
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.CapsDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.CapsDefs

/-! # Accessor: realization of readings -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
variable (S : World) {X A : Type} [Finite X] [Nonempty X] (f : X → A)

theorem read_eq_blockRead (l u : ℝ) : S.read f l u = S.blockRead f l u := by
  rfl

theorem space_read {l u : ℝ} (h : l ≤ u) :
    (S.read f l u).space = S.bare (S.scan f l u) := by
  rw [read_eq_blockRead,S.space_blockRead _ h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
