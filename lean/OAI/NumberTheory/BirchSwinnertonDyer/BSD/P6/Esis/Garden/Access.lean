module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Concrete
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Germ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Germ

/-! Unseal the geometric construction. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden

public lemma seed_eq (D : ℕ) [Tall D] : seed D = Y.concrete D := by
  exact (Y.capsule D).property

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden
