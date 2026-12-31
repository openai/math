module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Shelf
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-! # Observing wires in a ranked ultralimit -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac
open Filter

universe u

variable {I : Type} (c : Clock I)

abbrev watchPlan (C : Ac) [Abel C] [Measured C] :=
  c.U.ranked (fun _ => C)

abbrev Watch (C : Ac.{u}) [Abel C] [Measured C] [Serre.Available.{u}] :=
  (watchPlan c C).cat

variable {C : Ac.{u}} [Tensor C] [Abel C] [Measured C]

/-- Length condition on the ribbons of the array coordinates. -/
def Tempered (J : Ribbon C) : Prop :=
  ∀ x, len C (J.obj x) = Real.exp (-x)

variable (J : Ribbon C) (hJ : Tempered J)

include hJ in
theorem length_shelf (X : PureWire c) (i : I) :
    len C (shelf J X i).obj = X.massAt i := by
  let := Fintype.ofFinite (X.idx i)
  change len C (bipro _) = _
  rw [Length.apply_bipro]
  simp [hJ _, PureWire.massAt, PureWire.size, Nat.card_eq_fintype_card]

variable [Serre.Available.{u}]

@[implicit_reducible]
def observe (hJ : Tempered J) (X : PureWire c) : Watch c C :=
  (watchPlan c C).obj (fun i => (shelf J X i).obj) (by
    obtain ⟨M,h⟩ := X.bounded_mass
    exact ⟨M,h.mono fun i hi => (length_shelf c J hJ X i).le.trans hi⟩)

variable [TensorMeasured C] [QLinear C]

/-- Standard frame of normalized arrays in the ranked ultralimit.
Objects represented literally by `shelf`, operations by `shelfMap`,
`shelfMul` and `shelfUnit`. -/
@[implicit_reducible] def Frame.obs (hJ : Tempered J) : Frame c (Watch c C) where
  obj := observe c J hJ
  map X Y m := (watchPlan c C).map _ _ fun i => shelfMap J X Y i (m i)
  mul X Y := (watchPlan c C).iso _ _ fun i => shelfMul J X Y i
  unit := (watchPlan c C).iso _ _ fun i => shelfUnit J c i

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
