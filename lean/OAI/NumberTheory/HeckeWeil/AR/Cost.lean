module

public import OAI.NumberTheory.HeckeWeil.AR.Solar
public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Algebra.Order.Ring.WithTop
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.WithTop

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open scoped unitInterval

/-- Geodesic convexity. -/
def GeoConvex {X : Type*} [Cat X] (g : X → WithTop ℝ) : Prop :=
  ∀ (x y : X) (t : I), g (chord x y t) ≤
    ↑(1 - (t : ℝ) : ℝ) * g x + ↑(t : ℝ) * g y

/-- Positive homogeneity, including value 0 at 0. -/
def ConeHomog {X : Type*} [Cone X] (g : X → WithTop ℝ) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x, g (dil t x) = ↑t * g x

/-- Submodularity. -/
def Submod {X : Type*} [Lattice X] (g : X → WithTop ℝ) : Prop :=
  ∀ x y : X, g (x ⊓ y) + g (x ⊔ y) ≤ g x + g y

/-- Cone cost. -/
structure ConeCost {X : Type*} [Cone X] (g : X → WithTop ℝ) : Prop where
  convex : GeoConvex g
  lsc : LowerSemicontinuous g
  homog : ConeHomog g

/-- Submodular cone cost with affine translation law. -/
structure BTCost {X : Type*} [BTCone X] (g : X → WithTop ℝ) : Prop extends ConeCost g where
  submod : Submod g
  shift : ∃ a : ℝ, ∀ x t, g (AR.shift x t) = g x + ↑(t * a : ℝ)

section
variable {X : Type*} [Cat X]

def objective (g : X → WithTop ℝ) (x : X) : WithTop ℝ :=
  g x + ↑(size x ^ 2 / 2 : ℝ)

/-- Harder--Narasimhan minimizer. -/
def IsHN (g : X → WithTop ℝ) (p : X) : Prop :=
  ∀ x, objective g p ≤ objective g x

/-- The minimizer (or zero if there isn't one). -/
def hn (g : X → WithTop ℝ) : X := by
  classical
  exact if h : ∃ p, IsHN g p then h.choose else 0

end

section
variable {ι : Type*} (ν : ι → ℝ)
  {X : Type*} [Cone X] {Y : ι → Type*} [∀ i, Cat (Y i)]
  (R : ∀ i, X → Y i) (h : X → WithTop ℝ)

def reward (s : Finset ι) (z : ∀ i, Y i) (f x : X) : ℝ :=
  pair x f + ∑ i ∈ s, ν i * charge (R i) x (z i)

/-- Augmented cost with generic reference f (can be zero). -/
def aug (s : Finset ι) (z : ∀ i, Y i) (f x : X) : WithTop ℝ :=
  h x + ↑(-reward ν R s z f x : ℝ)

end

/-- A height on an axial cone and its system of solar maps.
We allow places of weight zero for reuse with smaller weights.
One such package per register, including entropy registers. -/
structure GoodHeight {ι : Type*} (ν : ι → ℝ)
    {X : Type*} [AxialCone X] {Y : ι → Type*} [∀ i, Axial (Y i)]
    (R : ∀ i, X → Y i) (h : X → WithTop ℝ) : Prop where
  weights (i) : 0 ≤ ν i
  solar (i) : AxialSolar (R i)
  nonneg (x) : 0 ≤ h x
  anchor (t) : h (AR.anchor t) = 0
  homog : ConeHomog h
  lsc : LowerSemicontinuous h
  aug_convex (s z) : GeoConvex (aug ν R h s z 0)

/-- Adds submodularity and order preservation on rank registers. -/
structure Arithmetic {ι : Type*} (ν : ι → ℝ)
    {X : Type*} [BTCone X] {Y : ι → Type*} [∀ i, WBT (Y i)]
    (R : ∀ i, X → Y i) (h : X → WithTop ℝ) : Prop extends GoodHeight ν R h where
  mono (i) : Monotone (R i)
  aug_submod (s z) : Submod (aug ν R h s z 0)

end OAI.NumberTheory.HeckeWeil.AR
