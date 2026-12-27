module
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.PrimImpl.PrimaryImpl

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff

theorem isPrimary_open {A : Coeff} : A.IsPrimary ↔ PrimImpl.IsPrimary A := by
  rfl

lemma primary_of_low_internal {A : Coeff} (h : A.IsLow) : A.IsPrimary :=
  isPrimary_open.mpr (.low h)

lemma primary_bound_internal (V : Primary) :
    ∃ n : ℕ, 1 ≤ n ∧ V.obj.DRWeights 0 n :=
  (isPrimary_open.mp V.property).sound.has_height

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
