module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sym
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TagLift

/-!
# Zero-object strictification compatible with tags

Collapse zero objects together. Each object X receives a canonical
isomorphism π from its collapsed avatar, unchanged wherever not a
zero object. This gives the tensor splits; we check coherence and
swap of collapsed tags.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr

@[ext] structure Keep (D : Sheet) where
  obj : D.Ob
  zero : obj.full = ⊥ → obj = 0

namespace Keep
variable {D : Sheet} (X Y : D.Ob) (a : Keep D)

instance : Zero (Keep D) := ⟨⟨0, fun _ => rfl⟩⟩

open Classical in
def q : Keep D := if h : X.full = ⊥ then 0 else ⟨X, fun e => (h e).elim⟩

theorem q_zero (h : X.full = ⊥) : q X = 0 := dite_eq_left h
theorem q_ne (h : X.full ≠ ⊥) : (q X).obj = X := by rw [q, dite_eq_right h]

theorem q_obj : q a.obj = a := by
  by_cases h : a.obj.full = ⊥
  · rw [q_zero _ h]; exact ext (a.zero h).symm
  · exact ext (q_ne _ h)

open Classical in
def π : D.Arr :=
  if (q X).obj = X then X.id else (q X).obj.zero X

theorem π_id (h : (q X).obj = X) : π X = X.id := ite_eq_left h

theorem π_obj : π a.obj = a.obj.id := π_id _ (by rw [q_obj])

@[local wt] theorem src_π : (π X).src = (q X).obj := by rw [π]; split <;> wt
@[local wt] theorem tgt_π : (π X).tgt = X := by rw [π]; split <;> wt

@[local wt] theorem iso_π : (π X).Iso := by
  by_cases h : X.full = ⊥
  · constructor
    · exact le_bot_iff.mp ((π X).ker_le_full.trans
        (by rw [src_π, q_zero _ h]; exact full_zero.le))
    · exact le_antisymm (π X).im_le_full (by rw [tgt_π, h]; exact bot_le)
  · rw [π_id _ (q_ne _ h)]; wt

theorem eq_π {f : D.Arr} (h : X.full = ⊥) (t : f.Par (π X)) : f = π X := by
  apply Arr.ext t.src t.tgt
  intro x
  have hf := f.apply_mem x
  have hg := (π X).apply_mem x
  rw [t.tgt] at hf
  rw [tgt_π, h, Cut.mem_bot] at hf hg
  exact hf.trans hg.symm

variable [D.Tensor]

theorem q_left : q ((q X).obj * Y) = q (X * Y) := by
  by_cases h : X.full = ⊥
  · rw [q_zero _ h, q_zero _ (full_mul_of_bot_left h Y)]
    exact q_zero _ (full_mul_of_bot_left full_zero _)
  · rw [q_ne _ h]

theorem q_right : q (X * (q Y).obj) = q (X * Y) := by
  by_cases h : Y.full = ⊥
  · rw [q_zero _ h, q_zero _ (full_mul_of_bot_right X h)]
    exact q_zero _ (full_mul_of_bot_right _ full_zero)
  · rw [q_ne _ h]

instance : Monoid (Keep D) where
  one := q 1
  mul a b := q (a.obj * b.obj)
  one_mul a := (q_left 1 a.obj).trans (by rw [one_mul, q_obj])
  mul_one a := (q_right a.obj 1).trans (by rw [mul_one, q_obj])
  mul_assoc a b c := by
    refine (q_left (a.obj * b.obj) c.obj).trans ?_
    rw [mul_assoc, ← q_right]
    rfl

theorem q_mul : q (X * Y) = q X * q Y :=
  ((q_left ..).trans (q_right ..)).symm

theorem π_left : π X * Y.id ⊚ π ((q X).obj * Y) = π (X * Y) := by
  by_cases h : X.full = ⊥
  · have := congrArg obj (q_left X Y)
    exact eq_π _ (full_mul_of_bot_left h Y) (by wt)
  · rwₒ [π_id _ (q_ne _ h), q_ne _ h, ← id_mul, id_comp]

theorem π_right : X.id * π Y ⊚ π (X * (q Y).obj) = π (X * Y) := by
  by_cases h : Y.full = ⊥
  · have := congrArg obj (q_right X Y)
    exact eq_π _ (full_mul_of_bot_right X h) (by wt)
  · rwₒ [π_id _ (q_ne _ h), q_ne _ h, ← id_mul, id_comp]

theorem π_mul : π X * π Y ⊚ π ((q X).obj * (q Y).obj) = π (X * Y) := by
  rwₒ [← π_left X Y, ← π_right (q X).obj Y, ← comp_assoc,
    ← comp_mul_comp, comp_id, id_comp]

def splits : Map.Splits (fun _ => True) (obj (D := D)) where
  dom_one := trivial
  dom_mul _ _ := trivial
  unit := π 1
  split a b := π (a.obj * b.obj)
  unit_on := ⟨src_π _, tgt_π _⟩
  split_on _ _ := ⟨src_π _, tgt_π _⟩
  unit_iso := iso_π _
  split_iso _ _ _ _ := iso_π _
  split_one_mul a _ := (π_left 1 a.obj).trans (by rw [one_mul, π_obj])
  split_mul_one a _ := (π_right a.obj 1).trans (by rw [mul_one, π_obj])
  split_assoc a b c _ _ _ := by
    refine (π_left (a.obj * b.obj) c.obj).trans ?_
    rw [mul_assoc, ← π_right]
    rfl

theorem swap (h : X.Apart Y) :
    (q X).obj.swap (q Y).obj ⊚ splits.split (q X) (q Y) =
      splits.split (q Y) (q X) := by
  change _ ⊚ π ((q X).obj * (q Y).obj) = π ((q Y).obj * (q X).obj)
  have hi : (π Y * π X).Iso := by wt
  apply hi.mono.cancel (by wt) (by wt)
  have hX : π X :ₒ (q X).obj ⟶ X := by wt
  have hY : π Y :ₒ (q Y).obj ⟶ Y := by wt
  rwₒ [← comp_assoc, ← swap_nat_on hX hY, comp_assoc, π_mul, π_mul, h,
    id_comp, h.commute.eq]

def t [D.Tag] : TagData (obj (D := D)) splits.split where
  tag a r := q (a.obj.tag r)
  enter a r := (π (a.obj.tag r)).inv ⊚ a.obj.enter r
  enter_on _ _ := by wt
  enter_iso _ _ := by wt
  comm a b _ _ h := by
    rw [← q_mul, ← q_mul, (tag_apart a.obj b.obj h).commute.eq]
  swap _ _ _ _ h := swap _ _ (tag_apart _ _ h)

end Keep

open Keep in
public theorem exists_tagged_strictZero (D : Sheet) [D.Ab] [D.Tensor] [D.Tag] :
    ∃ (C : Sheet) (_ : C.Ab) (_ : C.Tensor) (_ : C.Tag) (_ : C.StrictZero)
      (F : C.Map D) (_ : F.Total) (_ : F.PP) (_ : F.Sym),
      F.IsEquiv := by
  obtain ⟨C,ca,ct,cg,F,ft,fp,fs,e,h⟩ := D.exists_tagged_of_labels
    obj splits t
    (fun X => ⟨q X, π X, ⟨src_π _, tgt_π _⟩, iso_π _⟩)
    0 full_zero
  exact ⟨C,ca,ct,cg,h (fun i hi => Keep.ext (i.zero hi)),F,ft,fp,fs,e⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet
