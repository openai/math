module

public import OAI.NumberTheory.BSD.C03.ExtD.CostTens
public import OAI.NumberTheory.BSD.C03.ExtD.Input
public import OAI.NumberTheory.BSD.Cat.Gen.TensorBasic
public import OAI.NumberTheory.BSD.Cat.Link

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C03.ExtD

open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed

structure Extension (I : Input) where
  H : Stage
  [full : H.Full]
  [bounded : H.Bounded]
  [tensor : H.Tensor]
  [flat : H.TensorFlat]
  [tvol : H.TensorVol]
  J : AddFun I.G H
  [exactJ : J.Exact]
  [volJ : J.Vol]
  [monoidalJ : J.Monoidal]
  cost : Costs (I.m.post J)
  grid : cost.Grid
  tilted : cost.Tilted
  gen : (I.m.post J).Generates
  dense (x : I.S.Obj) : Dense {U | (cost.d x).reg U}
  d_top (x : I.S.Obj) : (cost.d x).d ⊤ = (I.cost.d x).d ⊤
  good_d {x} : I.good x → ∀ U, (cost.d x).reg U → (cost.d x).d U ≤ 0
  reg_cut {x} {U} : (I.cost.d x).reg U → (cost.d x).reg (J.cut U)
  d_cut {x} {U} : (I.cost.d x).reg U →
    (I.cost.d x).d U ≤ (cost.d x).d (J.cut U)
  var {x y e L} : I.cost.StableVar x y e L → cost.StableVar x y (J.mapIso e) L
  diff_cut {x y e L} (v : I.cost.StableVar x y e L) {U} (hU : (I.cost.d x).reg U) :
    (cost.d y).d (J.cut (e.hom.map U)) - (cost.d x).d (J.cut U) =
      (I.cost.d y).d (e.hom.map U) - (I.cost.d x).d U

namespace Extension
attribute [instance] full bounded tensor flat tvol exactJ volJ monoidalJ

variable {I : Input} (B : Extension I)

/-- We still have the conditions of the input. -/
@[implicit_reducible] def asInput : Input where
  S := I.S
  G := B.H
  m := I.m.post B.J
  cost := B.cost
  gen := B.gen
  dense := B.dense
  top_tens x y := (B.grid x y).d_top
  good := I.good
  good_unit := I.good_unit
  good_tens := I.good_tens
  good_top h := (B.d_top _).trans (I.good_top h)
  good_d := B.good_d
  exists_var x := by
    obtain ⟨y, hy, e, L, he⟩ := I.exists_var x
    exact ⟨y, hy, B.J.mapIso e, L, B.var he⟩
  inv r hr := by
    obtain ⟨X,Y,hX,⟨e⟩⟩ := I.inv r hr
    exact ⟨B.J.obj X, B.J.obj Y, (B.J.vol_obj X).trans hX,
      ⟨(B.J.tensIso X Y).symm.trans ((B.J.mapIso e).trans B.J.unitIso)⟩⟩

end Extension

class ExtensionTheorem : Prop where
  extend (I : Input) : I.cost.Grid → Nonempty (Extension I)

end OAI.NumberTheory.BSD.C03.ExtD
