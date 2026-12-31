module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat

/-! # Maps on bundles -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

/-- Bundle functor of an additive map. -/
@[instance_reducible]
def AddMap.bundleAF (m : AddMap R S) : AF R.B S.B where
  obj := m.bundle
  map f := m.c.map (R.obj.map f)
  map_aid A := m.c.map_aid (R.obj A)
  map_seq f g := m.c.map_seq (R.obj.map f) (R.obj.map g)
  map_add f g := m.c.map_add (R.obj.map f) (R.obj.map g)

/-- Bundle tensor functor of a tensor map. -/
@[instance_reducible]
def TMap.bundleT (m : TMap R S) : TFun R.B S.B where
  toAF := m.bundleAF
  mul X Y := isoObj (m.tc.mul (R.obj X) (R.obj Y))
  unit := isoObj m.tc.unit
  mul_nat f g := m.tc.mul_nat (R.obj.map f) (R.obj.map g)
  assoc X Y Z := m.tc.assoc (R.obj X) (R.obj Y) (R.obj Z)
  braid X Y := m.tc.braid (R.obj X) (R.obj Y)
  lunit X := m.tc.lunit (R.obj X)
  runit X := m.tc.runit (R.obj X)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
