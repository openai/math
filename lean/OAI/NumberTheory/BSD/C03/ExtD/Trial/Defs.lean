module
public import OAI.NumberTheory.BSD.C03.ExtD.Input
public import OAI.NumberTheory.BSD.Cat.Exact
public import OAI.NumberTheory.BSD.Cat.Cyl.Ambient
public import OAI.NumberTheory.BSD.C11.B.Bounded

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C03.ExtD
open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR

/-- Trial extension of the old degrees, with some uniformity and compatibility
conditions that will make it possible to construct new trials. -/
structure Trial (I : Input) where
  A : Cat.Ambient I.m
  vol_b : A.b.vol = 1
  cost : Costs A.model
  err : ℝ
  err_nonneg : 0 ≤ err
  err_le_one : err ≤ 1
  d_top (x) : (cost.d x).d ⊤ = (I.cost.d x).d ⊤
  good {x} : I.good x → (cost.d x).Bounded err
  var {x y e L} : I.cost.StableVar x y e L → cost.Var x y (A.act.mapIso e) L
  reg_weave {x y P Q U} (hP : (cost.d x).reg P) (hQ : (cost.d x).reg Q)
    (h : P ≤ Q) (hU : (I.cost.d y).reg U) :
    (cost.d (x ⊗ₚ y)).reg (A.weave P Q U)
  d_weave {x y P Q U} (hP : (cost.d x).reg P) (hQ : (cost.d x).reg Q)
    (h : P ≤ Q) (hU : (I.cost.d y).reg U) :
    (cost.d x).d P * (I.m.obj y).vol + len P * (I.cost.d y).d ⊤ +
      ((cost.d x).d Q - (cost.d x).d P) * len U + (len Q - len P) * (I.cost.d y).d U ≤
      (cost.d (x ⊗ₚ y)).d (A.weave P Q U)
  var_weave {x y y' e L P Q U} (he : I.cost.StableVar y y' e L)
    (hP : (cost.d x).reg P) (hQ : (cost.d x).reg Q) (h : P ≤ Q) (hU : (I.cost.d y).reg U) :
    (cost.d (x ⊗ₚ y')).d (A.weave P Q (e.hom.map U)) -
      (cost.d (x ⊗ₚ y)).d (A.weave P Q U) =
    len P * ((I.cost.d y').d ⊤ - (I.cost.d y).d ⊤) +
      (len Q - len P) * ((I.cost.d y').d (e.hom.map U) - (I.cost.d y).d U)

namespace Trial

variable {I : Input}

/-- The cut lattice of a trial column. -/
abbrev Cut (T : Trial I) (x : I.S.Obj) := (T.A.model.obj x).Cut

end Trial
end OAI.NumberTheory.BSD.C03.ExtD
