module

public import OAI.NumberTheory.EllipticRank.Geo.Lights
public import OAI.NumberTheory.EllipticRank.Geo.Booth
public import OAI.NumberTheory.EllipticRank.Geo.Fraction

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open scoped Step

abbrev Pitch (f : Step p) := (Fin f.r.R × Fin f.r.C) × f.r.YID × DustID p

/-- Laser fuel label: batch, step, row and column in palette, y tile and subtile. -/
abbrev Flash (p : Stage) := Batch p × Σ f : Step p, Pitch f

/-- Fuel provision for links, indexed by endpoints and active tag. -/
abbrev Cable (p : Stage) := Slot p × Slot p × Tag

abbrev Label (p : Stage) := Cable p ⊕ Flash p

def flashBrick (y : Flash p) :=
  y.2.1.light y.1.1.1 y.2.2.2.1 y.2.2.2.2

namespace Cable

/-- Cable brick for these cells, if usable (otherwise dummy installed). -/
def plug (x z : Cell p.e.d) (a : Tag) : Brick p.e.d where
  active := a
  shift := z.tag - x.tag
  box := ⟨z.box.c - x.box.c, fun i => (z.z/x.z - 1) * x.box.w i⟩

def plugOf (y : Cable p) :=
  plug y.1.booth y.2.1.booth y.2.2

def dummy (p : Stage) : Brick p.e.d :=
  ⟨1,(fun i => if i = 1 then 1 else 0),⟨0,fun _ => p.e.dust⟩⟩

def box (y : Cable p) :=
  if GoodBrick p.e (plugOf y) then plugOf y else dummy p

theorem good (y : Cable p) : GoodBrick p.e (box y) := by
  unfold box
  split
  · assumption
  · refine ⟨by simp [dummy], fun i => ?_, fun i => ?_, fun i => ?_, fun i => le_rfl⟩
    · simp only [dummy]
      split <;> grows
    · change |(0:ℝ)| ≤ _; grows
    · change _ ≤ p.e.dust; grows

theorem zero (y : Cable p) : (box y).shift 0 = 0 := by
  unfold box
  split
  · simp [plugOf,plug,Slot.booth_zero]
  · simp [dummy]

end Cable

def labelBrick : Label p → Brick p.e.d := Sum.elim Cable.box flashBrick

/-- The finite stock. -/
abbrev Stage.stock (p : Stage) : Stock p.e.d where
  C := Set.range (@Slot.booth p)
  cell := Subtype.val
  Y := Label p
  brick := labelBrick
  slot := Slot p
  color x := ⟨x.booth,x,rfl⟩

@[simp] theorem stock_place (x : Slot p) : p.stock.place x = x.booth := rfl

theorem color_of {x z : Slot p} (e : z.booth = x.booth) : p.stock.color z = p.stock.color x :=
  Subtype.ext e

theorem cable_eq (x z : Slot p) (a) (h : GoodBrick p.e (Cable.plug x.booth z.booth a)) :
    p.stock.brick (.inl (x,z,a) : Label p) = Cable.plug x.booth z.booth a :=
  ite_eq_left h

@[simp] theorem flash_eq (y : Flash p) :
    p.stock.brick (.inr y : Label p) = flashBrick y := rfl

namespace Stage

@[scoped lcash_rule lhs] theorem card_pitch (f : Step p) :
    (Fintype.card (Pitch f) : ℝ) ≤ p.e.zmin^10 := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin]
  have y : (Fintype.card f.r.YID : ℝ) ≤ p.e.zmin := card_pad_le (by grows)
  have d : (Fintype.card (DustID p) : ℝ) ≤ p.e.zmin := card_pad_le (by grows)
  grows [y,d]

@[scoped lcash_rule lhs] theorem card_flash (p : Stage) :
    (Fintype.card (Flash p) : ℝ) ≤ p.e.zmin^500 := by
  rw [Fintype.card_prod]
  grows [card_sigma_le _ (@card_pitch p)]

theorem fits (p : Stage) : Fits p.e p.stock where
  cells
    | ⟨_,x,rfl⟩ => x.booth_good
  bricks
    | .inl y => Cable.good y
    | .inr y => Step.light_good ..
  tag_h
    | ⟨_,x,rfl⟩ => x.booth_zero
  shift_h
    | .inl y => Cable.zero y
    | .inr y => y.2.1.i.stripe_zero
  inhabited := inferInstanceAs (Nonempty (Slot p))
  count_cell := by
    have h : Nat.card p.stock.C ≤ Nat.card (Slot p) :=
      Nat.card_le_card_of_surjective p.stock.color (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
    apply (Nat.cast_le (α:=ℝ)).mpr h |>.trans
    rw [Nat.card_eq_fintype_card]
    grows
  count_brick := by
    change (Nat.card (Label p) : ℝ) ≤ _
    rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_fin]
    grows
  count_slot := by
    change (Nat.card (Slot p) : ℝ) ≤ _
    rw [Nat.card_eq_fintype_card]
    grows

end Stage
end OAI.NumberTheory.EllipticRank.Geo
