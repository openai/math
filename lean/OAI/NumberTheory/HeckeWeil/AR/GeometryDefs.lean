module

public import OAI.NumberTheory.HeckeWeil.AR.LatticeDefs
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval
export OAI.NumberTheory.Transcendence.Schanuel.CAT (chord)

/-- Norm in a pointed metric space. -/
def size {X : Type*} [Dist X] [Zero X] (x : X) : ℝ := dist x 0

/-- Polarization. -/
def pair {X : Type*} [Dist X] [Zero X] (x y : X) : ℝ :=
  (size x ^ 2 + size y ^ 2 - dist x y ^ 2) / 2

/-- Complete pointed CAT(0) space. -/
class Cat (X : Type*) extends MetricSpace X, Zero X where
  comparison : Space X
  complete : CompleteSpace X

attribute [instance] Cat.comparison Cat.complete

def halfChord {X : Type*} [MetricSpace X] [Space X] (x y : X) : X :=
  chord x y ⟨1 / 2, by constructor <;> norm_num⟩

class Dil (X : Type*) where
  dil : ℝ → X → X
export Dil (dil)

/-- CAT(0) cone via dilations; convention always sending negative factors to 0. -/
class Cone (X : Type*) extends Cat X, Dil X where
  dil_nonpos {t} (ht : t ≤ 0) (x : X) : dil t x = 0
  dil_one (x : X) : dil 1 x = x
  dil_mul {t s} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : X) : dil (t * s) x = dil t (dil s x)
  dist_dil {t} (ht : 0 ≤ t) (x y : X) : dist (dil t x) (dil t y) = t * dist x y
  dist_dil_self {t s} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : X) :
    dist (dil t x) (dil s x) = |t - s| * size x

namespace Cone
export Dil (dil)
end Cone
export Cone (dil_nonpos dil_one dil_mul dist_dil dist_dil_self)

/-- Cone vector sum. Not generally associative! -/
def cadd {X : Type*} [Cone X] (x y : X) : X := dil 2 (halfChord x y)

/-- With a designated axis, possibly degenerate (zero rate). -/
class Axial (X : Type*) extends Cat X, Axis X where
  dist_sq_shift (x y : X) (s : ℝ) :
    dist (shift x s) y ^ 2 = dist x y ^ 2 + 2 * s * (len x - len y) + rate * s ^ 2
export Axial (dist_sq_shift)

class AxialCone (X : Type*) extends Cone X, Axial X

class WBT (X : Type*) extends Axial X, ShiftLat X where
  dist_sq_sort (x y z w : X) :
    dist (x ⊓ y) (z ⊓ w) ^ 2 + dist (x ⊔ y) (z ⊔ w) ^ 2 ≤
    dist x z ^ 2 + dist y w ^ 2
export WBT (dist_sq_sort)

/-- Tight part, closure of points lying between anchors. -/
def tightSet (X : Type*) [WBT X] : Set X := closure {x | Capped x}
def Tight {X : Type*} [WBT X] (x : X) : Prop := x ∈ tightSet X

/-- Complete BT lattice. -/
class BT (X : Type*) extends WBT X where
  tight : ∀ x : X, Tight x

/-- Weak BT with cone structure. -/
class WBTCone (X : Type*) extends WBT X, AxialCone X where
  dil_mono (t : ℝ) : Monotone (dil t : X → X)
export WBTCone (dil_mono)

class BTCone (X : Type*) extends BT X, WBTCone X

end OAI.NumberTheory.HeckeWeil.AR
