module

public import OAI.Geometry.Langlands.EF.Tile.Setup.Blocks
public import OAI.Geometry.Langlands.EF.Tile.Setup.MasksTV

/-!
# Trivalent realization: the local blocks
-/


@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

set_option synthInstance.maxSize 1024

@[tv_rule] lemma tc_slice : TC 0 c.slice := .rewire c.slice_rewire

@[tv_rule] lemma tc_endpoint (b : Bool) : TC 0 (fun x => c.endpoint x b) := by
  cases b <;> unfold endpoint payload <;> simp only [Bool.cond_false, Bool.cond_true] <;>
    tvolume <;> simp

@[tv_rule] lemma tc_incoming (f j) :
    TC (c.total 20) (fun x : c.Pins × c.Layers => c.incoming x.1 x.2 f j) := by
  unfold incoming
  cases j using Fin.cases with
  | zero =>
    simp only [Fin.cases_zero]
    tvolume
    exact Nat.zero_le _
  | succ i =>
    simp only [Fin.cases_succ]
    change TC _ (fun x : c.Pins × c.Layers => c.pull (x.2 f i) (c.endpoint x.1 true))
    tvolume
    tile_grade

@[tv_rule] lemma tc_outgoing (f j) :
    TC (c.total 40) (fun x : c.Pins × c.Tokens => c.outgoing x.1 x.2 f j) := by
  unfold outgoing
  cases j using Fin.lastCases with
  | last =>
    simp only [Fin.lastCases_last]
    tvolume
    exact Nat.zero_le _
  | cast i =>
    simp only [Fin.lastCases_castSucc]
    change TC _ (fun x : c.Pins × c.Tokens => c.pull (c.src x.2 f i) (c.endpoint x.1 false))
    tvolume
    tile_grade


@[tv_rule] lemma tc_columnPins :
    TC (c.total 50) (fun x : c.Pins × c.Tokens × c.Layers => c.columnPins x.1 x.2.1 x.2.2) := by
  change TC _ (fun x : c.Pins × c.Tokens × c.Layers => fun f j =>
    let a := c.incoming x.1 x.2.2 f j
    let b := c.outgoing x.1 x.2.1 f j
    fun r => (a r,b r))
  tvolume
  tile_grade

@[tv_rule] lemma tc_hubPins :
    TC (c.total 55) (fun x : c.Tokens × c.Jobs × c.Cargo × c.Stamps =>
      c.hubPins x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  change TC _ (fun x : c.Tokens × c.Jobs × c.Cargo × c.Stamps =>
    let L := c.alive x.1
    fun z : c.Key => (L z.1 z.2, (x.2.2.2 z.1 0 z.2).2.1, x.2.1 z, x.2.2.1 z))
  tvolume
  tile_grade

@[tv_rule] lemma tc_nodePins :
    TC (c.total 55) (fun x : c.Pins × c.Tokens × c.Aux => c.nodePins x.1 x.2.1 x.2.2) := by
  change TC _ (fun x : c.Pins × c.Tokens × c.Aux =>
    let L := c.alive x.2.1
    let P := c.columnPins x.1 x.2.1 x.2.2.1
    fun (z : c.Key) i =>
      let s := x.2.2.2.1 z.1 i z.2
      (L z.1 z.2, s.2.1, s.2.2, P z.1 i z.2, x.2.2.2.2 z i))
  tvolume
  tile_grade


private lemma tv_select {α : Type} [Bits α] {f g : α → ℤ} {n m : ℕ}
    (hf : TV n f) (hg : TV m g) :
    TV (272*n + 272*m) (fun x : Bool × α => if x.1 then f x.2 else g x.2) := by
  refine ((hf.guard true).mul (hg.guard false)).congr ?_
  rintro ⟨_|_,x⟩ <;> simp

@[tv_rule] lemma tv_hub (f) : TV (c.localTV 30) (c.hub f) := by
  have h : TV (c.row 20)
      (fun x : c.PathTok f × c.PathJob f × c.Parcels f => iv (x.2 = 0)) := by
    tvolume
    tile_grade
  exact (tv_select (c.path f).hub_tv h).mono (by tile_grade)

@[tv_rule] lemma tv_node (f i) : TV (c.localTV 30) (c.node f i) := by
  have h : TV (c.row 20)
      (fun x : c.PathTok f × c.PathJob f × (c.Port × c.Port) × c.Msg => iv (x.2.2.2 = 0)) := by
    tvolume
    tile_grade
  exact (tv_select ((c.path f).node_tv i) h).mono (by tile_grade)


abbrev BlockPins := c.Pins × c.Tokens × c.Jobs × c.Cargo × c.Aux

@[tv_rule] lemma tv_blocks :
    TV (c.fullTV 70) (fun x : c.BlockPins =>
      c.blocks x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  change TV _ (fun x : c.BlockPins =>
    let H := c.hubPins x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.1
    let N := c.nodePins x.1 x.2.1 x.2.2.2.2
    (∏ᶠ z : c.Key, c.hub z.1 (H z)) *
      ∏ᶠ z : c.Key, ∏ᶠ i, c.node z.1 i (N z i))
  tvolume
  tile_grade

end OAI.Geometry.Langlands.EF.Tile.Setup
