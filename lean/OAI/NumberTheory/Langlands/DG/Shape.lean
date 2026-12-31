module

public import OAI.NumberTheory.Langlands.DG.Pair

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-- Raw data of a coaugmented DG cocategory. The ε entries off diagonal are to be zero. -/
structure PreShape where
  Obj : Type
  edge : Obj → Obj → Ch
  point (i) : edge i i
  eps {i j} : edge i j →ₗ[ℚ] ℚ
  delta {i j} : Chain (edge i j) (Ch.duo (fun k => edge k j) (edge i))

namespace PreShape

variable (K : PreShape)

/-- Tensor square over the vertex set. -/
abbrev duo (i k : K.Obj) : Ch := Ch.duo (fun j => K.edge j k) (K.edge i)

abbrev join {i j k} : K.edge j k →ₗ[ℚ] K.edge i j →ₗ[ℚ] K.duo i k :=
  Ch.joinDuo (fun j => K.edge j k) (K.edge i) j

/-- Coassociativity in continuation form: compare two readings u and v of the
comultiplication. The first must be a function g of Δ(output) and input; the second
a function h of output and Δ(input). Both must correspond to the same trilinear map. -/
def Coassoc : Prop :=
  ∀ {i l : K.Obj} {V : Type} [AddCommGroup V] [Module ℚ V]
    (u v : K.duo i l →ₗ[ℚ] V)
    (g : ∀ j, K.duo j l →ₗ[ℚ] K.edge i j →ₗ[ℚ] V)
    (h : ∀ k, K.edge k l →ₗ[ℚ] K.duo i k →ₗ[ℚ] V),
    (∀ j x y, u (K.join x y) = g j (K.delta x) y) →
    (∀ k x y, v (K.join x y) = h k x (K.delta y)) →
    (∀ j k x y z, g j (K.join x y) z = h k x (K.join y z)) →
    ∀ a : K.edge i l, u (K.delta a) = v (K.delta a)

def reduced {i j} : K.edge i j →ₗ[ℚ] K.duo i j :=
  K.delta.val - K.join (K.point j) - LinearMap.flip K.join (K.point i)

/-- Part of the reduced tensor square coming from the subspaces S. -/
def reducedSpan (S : ∀ i j, Submodule ℚ (K.edge i j)) (i k) :
    Submodule ℚ (K.duo i k) :=
  Submodule.span ℚ {z | ∃ j, ∃ x ∈ S j k, ∃ y ∈ S i j,
    ∃ n m, Deg n x ∧ Deg m y ∧ K.eps x = 0 ∧ K.eps y = 0 ∧ K.join x y = z}

/-- Generation from lower weights in the kernel of counit. In particular implies both
counit laws. -/
def Conil : Prop :=
  ∀ (S : ∀ i j, Submodule ℚ (K.edge i j)),
    (∀ i j n (x : K.edge i j), Deg n x → K.eps x = 0 →
      K.reduced x ∈ K.reducedSpan S i j → x ∈ S i j) →
    ∀ i j (x : K.edge i j), K.eps x = 0 → x ∈ S i j

/-- Primitive cycle in degree −1; maps to an arrow. -/
structure Arrow {i j} (x : K.edge i j) : Prop where
  deg : Deg (-1) x
  d : (K.edge i j).d x = 0
  eps : K.eps x = 0
  delta : K.delta x = K.join (K.point j) x + K.join x (K.point i)

end PreShape

/-- Shape: a small conilpotent DG cocategory with marked arrows.
For a DG category D, `K ⇨ D` is the DG category of K-shaped diagrams in D. -/
structure Shape extends PreShape where
  deg_point (i) : Deg 0 (point i)
  d_point (i) : (edge i i).d (point i) = 0
  eps_point (i) : eps (point i) = 1
  delta_point (i) : delta (point i) = toPreShape.join (point i) (point i)
  eps_off {i j} (h : i ≠ j) (x : edge i j) : eps x = 0
  eps_deg {i j n} (h : n ≠ 0) {x : edge i j} : Deg n x → eps x = 0
  eps_d {i j} (x : edge i j) : eps ((edge i j).d x) = 0
  coassoc : toPreShape.Coassoc
  conil : toPreShape.Conil
  marked {i j} (x : edge i j) : Prop
  arrow {i j} {x : edge i j} : marked x → toPreShape.Arrow x

attribute [simp] Shape.deg_point Shape.d_point Shape.eps_point Shape.delta_point Shape.eps_d

namespace PreShape

structure HomData (K L : PreShape) where
  obj : K.Obj → L.Obj
  map {i j} : Chain (K.edge i j) (L.edge (obj i) (obj j))

def HomData.duoMap {K L} (f : HomData K L) {i j} :
    K.duo i j →ₗ[ℚ] L.duo (f.obj i) (f.obj j) :=
  Gr.duoMap (C := fun k => L.edge k (f.obj j)) (D := fun k => L.edge (f.obj i) k)
    f.obj (fun k => (@f.map k j).val) (fun k => (@f.map i k).val)

@[simp] theorem HomData.duoMap_join {K L} (f : HomData K L) {i j k}
    (x : K.edge j k) (y : K.edge i j) :
    f.duoMap (K.join x y) = L.join (f.map x) (f.map y) :=
  Gr.duoMap_join (C := fun k' => L.edge k' (f.obj k)) (D := fun k => L.edge (f.obj i) k)
    f.obj (fun j' => (@f.map j' k).val) (fun j' => (@f.map i j').val) j x y

structure Hom (K L : PreShape) extends HomData K L where
  map_point (i) : map (K.point i) = L.point (obj i)
  map_eps {i j} (x : K.edge i j) : L.eps (map x) = K.eps x
  map_delta {i j} (x : K.edge i j) : L.delta (map x) = toHomData.duoMap (K.delta x)

attribute [simp] Hom.map_point Hom.map_eps Hom.map_delta

end PreShape

/-- Unmarked shape map (no condition on markings). -/
abbrev Shape.RawHom (K L : Shape) := PreShape.Hom K.toPreShape L.toPreShape

end OAI.NumberTheory.Langlands.DG
