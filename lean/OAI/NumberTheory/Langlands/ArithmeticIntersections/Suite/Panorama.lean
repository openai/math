module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Raw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowZoom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Quotients
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Sound

/-!
# Panorama: joint markings with all zooms and quotients

Paper 1 simultaneous conclusions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite

open Arith Mixed Reel
set_option autoImplicit false

namespace Raw

variable [HaveSun] {B : Base} [Full B.R] {T : PlaceTower} {x y : Raw B T}

def zoom (x : Raw B T) (c : ℝ) (Z : B.R.Bundle) : Raw B T :=
  ⟨_,x.flow.zoom c Z,x.physical,x.archive⟩

/-- The family of zooms, allowing iteration. -/
inductive View (x : Raw B T) : Raw B T → Prop
  | here : View x x
  | zoom {y : Raw B T} (h : View x y) (c : ℝ) {Z : B.R.Bundle}
      (neutral : Z.Neutral) (rank : Z.rank = Real.exp c) : View x (y.zoom c Z)

/-- Joint provisions at all zooms, including blade quotients. -/
def wide (x : Raw B T) : Marking B :=
  ⨆ y, ⨆ (_ : x.View y), (y.marking ⊔ y.flow.quotients T)

theorem View.inside (h : x.View y) : y.marking ≤ x.wide :=
  le_iSup₂_of_le y h le_sup_left

theorem View.all_quotients (h : x.View y) : y.flow.quotients T ≤ x.wide :=
  le_iSup₂_of_le y h le_sup_right

/-- Full panorama valid, even to extend joint markings in larger contexts. -/
structure Panorama (x : Raw B T) : Prop where
  valid {y : Raw B T} (h : x.View y) : y.Valid
  quotient {y : Raw B T} (h : x.View y) (p : Nat.Primes) : y.flow.QuotLaw T p
  sound : x.wide.Sound
  extend {m : Marking B} : Marking.Joint (x.marking ⊔ m) → Marking.Joint (x.wide ⊔ m)

theorem Panorama.joint (h : x.Panorama) : x.wide.Joint := by
  simpa using h.extend (m := ⊥) (by simpa using (h.valid .here).joint)

end Raw

class PanoramaAPI : Prop where
  get [HaveSun] {B : Base} [Full B.R] [B.Regular] {T : PlaceTower} {x : Raw B T}
    (hx : x.Valid) : x.Panorama

theorem Raw.Valid.panorama [PanoramaAPI] [HaveSun] {B : Base} [Full B.R] [B.Regular]
    {T : PlaceTower} {x : Raw B T} (hx : x.Valid) : x.Panorama :=
  PanoramaAPI.get hx

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite
