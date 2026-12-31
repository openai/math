module

public import OAI.Geometry.PlaneColoring.Sixfold.WheelWorld
public import OAI.Geometry.PlaneColoring.Sixfold.Wheel.Schema
public import OAI.Geometry.PlaneColoring.Fan.Palette

/-!
# Wheel completeness interface
-/

open OAI.Tactic

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold

open FiniteModel Fan Words

namespace Wheel

def stage (l : Lot) (i : Ix) : Stage where
  lot := l
  ix := i
  Slot := Unit
  has := inferInstance
  simple _ := inferInstance

structure Realizes (W : World) (θ : J → ℝ) (w : J → Bool → Word) {l : Lot} {i : Ix}
    (x : Atoms (stage l i)) : Prop where
  eligible (p) : x.eligible () p ↔ palette p ∈ W.letters
  res (p) : x.res () p ↔ palette p ∈ W.r
  ord {j} : j < h l → (x.ord () j ↔ W.ord (θ j))
  reg {j} : j < h l → (x.reg () j ↔ ∃ v, W.plot (θ j) v)
  pick {j} : j < h l → ∀ k t p,
    x.pick () (dir k j) t p ↔ w j t k.toNat = palette p
  here {j} : j < h l → ∀ k t c,
    x.here () (dir k j) t c ↔ color c ∈ w j t k.toNat
  may {j} : j < h l → ∀ k t p,
    x.may () (dir k j) t p ↔ ∃ v ∈ W.plot.cl (θ j) t, v k.toNat = palette p
  unanimous {j} : j < h l → ∀ k t c,
    x.unanimous () (dir k j) t c ↔ ∀ v ∈ W.plot.cl (θ j) t, color c ∈ v k.toNat

end Wheel

def World.Emits (W : World) : Prop :=
  ∀ (l : Lot) (i : Ix), (1 ≤ h l ∧ h l ≤ 5 ∧ cap l = 6 ∧ no3 l = false) →
  ∀ (θ : J → ℝ) (w : J → Bool → Word),
    (∀ j k, j < k → k < h l → θ j < θ k) →
    (∀ j, j < h l → θ j < θ 0 + 1) →
    (∀ j, j < h l → ∀ t, w j t ∈ W.plot.cl (θ j) t) →
    ∃ x : Wheel.Atoms (Wheel.stage l i), Wheel.Rules x ∧ Wheel.Realizes W θ w x
