module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.PrimOpen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.APIImpl


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter

namespace BSD.P4

namespace Coeff

variable {A B : Coeff}

theorem IsPrimary.of_iso (h : A.IsPrimary) (f : A ≅ B) : B.IsPrimary := by
  exact APIImpl.of_iso h f

theorem IsPrimary.sum (h : A.IsPrimary) (k : B.IsPrimary) : (A.sum B).IsPrimary := by
  exact APIImpl.sum h k

theorem isPrimary_triv (ι : Shape) : (triv ι).IsPrimary := by
  exact APIImpl.triv ι

theorem isPrimary_unit : unit.IsPrimary := isPrimary_triv _

theorem isPrimary_tate : tate.IsPrimary := by
  exact APIImpl.tate

end Coeff

namespace Primary

theorem countable : Countable Primary := by
  exact Coeff.APIImpl.countable

attribute [instance] countable

variable (A B : Primary)

theorem eventually_goodAt : ∀ᶠ p in cofinite, A.obj.GoodAt p := by
  exact (Coeff.isPrimary_open.mp A.property).sound.eventually_goodAt

theorem ramBounded (p : Nat.Primes) : A.obj.RamBounded p := by
  exact (Coeff.isPrimary_open.mp A.property).sound.ramBounded p

/-- Direct sum of primaries. -/
@[instance_reducible] def sum : Primary := ⟨A.obj.sum B.obj, A.property.sum B.property⟩

/-- Trivial system. -/
@[instance_reducible] def triv (ι : Shape) : Primary := ⟨_, Coeff.isPrimary_triv ι⟩

/-- Unit. -/
abbrev unit := triv .one

/-- Tate. -/
@[instance_reducible] def tate : Primary := ⟨_, Coeff.isPrimary_tate⟩

@[simp] theorem sum_obj : (A.sum B).obj = A.obj.sum B.obj := rfl

@[simp] theorem triv_obj (ι : Shape) : (triv ι).obj = Coeff.triv ι := rfl

@[simp] theorem tate_obj : tate.obj = Coeff.tate := rfl

end BSD.P4.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
