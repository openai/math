module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Iso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AxBlock.Single
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Plate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Plate

/-! Access to definition of plate. -/
public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open P4 _root_.CategoryTheory CategoryTheory

abbrev booth (R : Realization) (x : ℝ) (p : Nat.Primes) (n : ℕ) : Sense R p Unit :=
  ⟨n, .single (phy x)⟩

lemma plate_booth (R : Realization) [R.World] (x w D s t p n) :
    R.plate x w D s t p n =
    Limits.imageSubobject ((R.booth x p n).roll w D s t) := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
