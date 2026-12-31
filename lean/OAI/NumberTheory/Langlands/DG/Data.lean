module

public import OAI.NumberTheory.Langlands.DG.Restrict

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-! Unbundled versions with fixed vertex collection / map. -/

structure PreShapeData (I : Type) where
  edge : I → I → Ch
  point (i) : edge i i
  eps {i j} : edge i j →ₗ[ℚ] ℚ
  delta {i j} : Chain (edge i j) (Ch.duo (fun k => edge k j) (edge i))

abbrev PreShapeData.out {I} (K : PreShapeData I) : PreShape :=
  { K with Obj := I }

structure ShapeData (I : Type) extends PreShapeData I where
  deg_point (i) : Deg 0 (point i)
  d_point (i) : (edge i i).d (point i) = 0
  eps_point (i) : eps (point i) = 1
  delta_point (i) : delta (point i) = toPreShapeData.out.join (point i) (point i)
  eps_off {i j} (h : i ≠ j) (x : edge i j) : eps x = 0
  eps_deg {i j n} (h : n ≠ 0) {x : edge i j} : Deg n x → eps x = 0
  eps_d {i j} (x : edge i j) : eps ((edge i j).d x) = 0
  coassoc : toPreShapeData.out.Coassoc
  conil : toPreShapeData.out.Conil
  marked {i j} (x : edge i j) : Prop
  arrow {i j} {x : edge i j} : marked x → toPreShapeData.out.Arrow x

abbrev ShapeData.out {I} (K : ShapeData I) : Shape :=
  { K with toPreShape := K.toPreShapeData.out }

abbrev Shape.asData (K : Shape) : ShapeData K.Obj :=
  { K with }

open CategoryTheory Shape

variable {K L : Shape} {D : DGCat}

structure MCData (K : Shape) (D : DGCat) (f : K.Obj → D.Obj) where
  tau : K.Co D f f
  deg : Deg 1 tau
  eqn : Equation tau
  point (i) : val tau (K.point i) = 0
  mark {i j} (x : K.edge i j) (hx : K.marked x) :
    ∃ a : D.Z (f i) (f j), a.1 = val tau x ∧ IsIso (D.π a)

abbrev MCData.out {f} (x : MCData K D f) : Diag K D :=
  { x with obj := f }

abbrev Diag.asData (x : Diag K D) : MCData K D x.ob :=
  { (show K.MC D from x) with eqn := x.equation }

structure RawMapData (K L : Shape) (f : K.Obj → L.Obj) where
  map {i j} : Chain (K.edge i j) (L.edge (f i) (f j))
  map_point (i) : map (K.point i) = L.point (f i)
  map_eps {i j} (x : K.edge i j) : L.eps (map x) = K.eps x
  map_delta {i j} (x : K.edge i j) :
    L.delta (map x) = (⟨f,map⟩ : K.HomData L.toPreShape).duoMap (K.delta x)

abbrev RawMapData.out {f} (x : RawMapData K L f) : K.RawHom L :=
  { x with obj := f }

structure MapData (K L : Shape) (f : K.Obj → L.Obj) extends RawMapData K L f where
  inv {i j} (a : K.edge i j) (h : K.marked a) {D : DGCat.{0}} (g : Diag L D) :
    IsIso (g.arm (toRawMapData.out.arrow (K.arrow h)))

abbrev MapData.out {f} (x : MapData K L f) : K.Hom L :=
  { x with toHom := x.toRawMapData.out }

abbrev Shape.Hom.asData (r : K.Hom L) : MapData K L r.obj :=
  { r with }

end OAI.NumberTheory.Langlands.DG
