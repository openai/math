module

public import OAI.NumberTheory.Langlands.GeoTate
public import OAI.NumberTheory.Langlands.FRep.Res
import OAI.NumberTheory.Langlands.TateBasic

/-! Tate duals -/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {K L : Type} [Field K] [Field L]
variable (p : ℕ) [Fact p.Prime]
variable {E : Type} [Field E] [Algebra ℚ_[p] E]

/-- Tate dual. -/
@[instance_reducible]
def daggerOver (X : FRep E (AbsGal K)) :=
  X.dual.twist (cycloPowOver K p E 1)

@[simp] theorem dim_daggerOver (X : FRep E (AbsGal K)) :
    (X.daggerOver p).dim = X.dim := by simp [daggerOver]

theorem Iso.daggerOver {X Y : FRep E (AbsGal K)} (i : X.Iso Y) :
    (X.daggerOver p).Iso (Y.daggerOver p) := i.dual.twist _

theorem daggerOver_daggerOver (X : FRep E (AbsGal K)) :
    ((X.daggerOver p).daggerOver p).Iso X := by
  rw [daggerOver, daggerOver, dual_twist, twist_twist, mul_comm, invChar_mul, twist_one]
  exact X.dual_dual

theorem galRes_daggerOver [CharZero K] [CharZero L] (X : FRep E (AbsGal K))
    (f : ClosureHom K L) :
    (X.daggerOver p).galRes f = (X.galRes f).daggerOver p := by
  have : (cycloPowOver K p E 1).comp f.galMap.toMonoidHom = cycloPowOver L p E 1 :=
    MonoidHom.ext (cycloPowOver_galMap p _ 1 f)
  rw [daggerOver, galRes, comp_twist, this, comp_dual]
  rfl

variable {p}
variable (X : FRep (QpBar p) (AbsGal K))

/-- Tate dual over the algebraic closure. -/
abbrev dagger := X.dual.tate 1

@[simp] theorem dim_dagger : X.dagger.dim = X.dim :=
  dim_daggerOver p X

theorem Iso.dagger {X Y : FRep (QpBar p) (AbsGal K)} (i : X.Iso Y) :
    X.dagger.Iso Y.dagger := i.dual.tate _

theorem dagger_dagger : X.dagger.dagger.Iso X :=
  daggerOver_daggerOver p X

theorem galRes_dagger [CharZero K] [CharZero L] (f : ClosureHom K L) :
    X.dagger.galRes f = (X.galRes f).dagger :=
  galRes_daggerOver p X f

end OAI.NumberTheory.Langlands.FRep
