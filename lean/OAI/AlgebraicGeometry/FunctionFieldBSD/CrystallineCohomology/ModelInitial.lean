module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.SummandInitial
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.LiftInitial
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.ModelCoord
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.WeakUniversality
/-!
# The initial crystal attached to a model
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.Model

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

variable {p : ℕ} {R k : Type} [CommRing R] [CommRing k]
  {π : R →+* k} {A : AGp (Sp k)} {U : A.UVE} (m : Model p π U)

abbrev base : Base p where
  R := R
  K := k
  π := π
  surj := m.reduction.surjective
  lifts s z := ⟨_, (m.reduction.lift_comp s z).symm⟩
  A := A
  U := U
  coord := m.exists_coord.some

variable [WeakUniversality]

abbrev lifting : Lifting p where
  prime := m.prime
  R := R
  A := m.B
  U := m.UB
  coord := m.exists_coordB.some
  univ := WeakUniversality.universal m.dagFinite m.UB

def summand : Summand m.base m.lifting.base where
  H := m.lifting.initial
  test := m.test
  σ := .id R
  i := Arrow.lift m.reduction (a := .id k) (b := π) rfl rfl m.i
  r := Arrow.lift m.reduction (a := π) (b := .id k) rfl rfl m.r
  ri := by rw [← Arrow.lift_comp,m.retract,Arrow.lift_id]

@[no_expose] def initial : Initial m.base :=
  m.summand.initial

end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.Model
