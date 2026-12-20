module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.BoxBasic
public import OAI.NumberTheory.HeckeWeil.T.Generator

/-!
# Ordinary volume on comparison boxes

A fare consists of a price and a nonzero transverse position.
We charge by volume with all extra letters at this position.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil T
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Classical

namespace QBox

variable {A E : Type}

/-- Place extra letters at z. -/
@[instance_reducible] def plant (x : QBox A E) [Finite E] (z : Plane) : Gen ℚ A where
  X := x.C × E
  view := (OAI.NumberTheory.ExtendedRiemannHypothesis.View.atom 0 x.C).prod (OAI.NumberTheory.ExtendedRiemannHypothesis.View.atom z E)
  sep := fun _ _ h => Prod.ext ((h 0).1 rfl) ((h z).2 rfl)
  s p := x.s p.1
  hs := .site 0 fun _ _ h => congrArg x.s (h.1 rfl)
  T := Matrix.of fun a p => x.col p.1 a p.2

lemma Full.plant {x : QBox A E} [Finite E] (hx : x.Full) (z : Plane) : (x.plant z).Full := hx

lemma plant_rel (x : QBox A E) [Finite E] (z p : Plane) (u v : x.C × E) :
    (x.plant z).view.rel p u v ↔ (p = 0 → u.1 = v.1) ∧ (p = z → u.2 = v.2) := Iff.rfl

end QBox

namespace Sep

structure Fare where
  price : Price Site (Tariff.cold ℚ)
  z : Plane
  nz : z ≠ 0

namespace Fare

def h (f : Fare) : ℝ := ‖f.z‖

lemma pos (f : Fare) : 0 < f.h := norm_pos_iff.mpr f.nz

def w (f : Fare) {A E : Type} [Finite A] [Finite E] (x : QBox A E) : ℝ :=
  f.price.vol 1 (x.plant f.z)

end Fare
end Sep
end OAI.NumberTheory.BSD.RADCOM
