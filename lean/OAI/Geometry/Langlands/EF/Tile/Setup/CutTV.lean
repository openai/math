module

public import OAI.Geometry.Langlands.EF.Tile.Setup.Cut
public import OAI.Geometry.Langlands.EF.Tile.Setup.MailTV
public import OAI.Geometry.Langlands.EF.Tile.Setup.BlocksTV
public import OAI.Geometry.Langlands.EF.Tile.Setup.LabelTV

/-!
# Trivalent realization of the cut tensor
-/


@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

set_option synthInstance.maxSize 1024

@[tv_rule] lemma tc_target :
    TC (c.total 70) (fun x : c.Pins × c.Hidden => c.target x.1 x.2) := by
  change TC _ (fun x : c.Pins × c.Hidden =>
    c.mail (fun a => (x.1.2 a).1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
  tvolume
  tile_grade

@[tv_rule] lemma tv_value :
    TV (c.fullTV 80) (fun x : c.Lbl × c.Pins × c.Hidden => c.value x.1 x.2.1 x.2.2) := by
  change TV _ (fun x : c.Lbl × c.Pins × c.Hidden =>
    let d := x.2.2
    iv (c.label d.1 d.2.1 = x.1) * (iv (c.Audit d.1 d.2.1 d.2.2.2.2.1) *
      c.blocks x.2.1 d.1 d.2.1 d.2.2.1 d.2.2.2))
  unfold Audit
  tvolume
  tile_grade

local instance : c.Bound (Nat.card (Topic c.u c.slots)) ⟨1,0,0,0,1⟩ :=
  ⟨by rw [Nat.card_prod]; tile_grade⟩

lemma tv_entry : TV (c.fullTV 90) c.entry := by
  change TV _ (fun x : c.Input × c.Hidden =>
    iv (c.target x.1.2.1 x.2 = x.1.2.2) * c.value x.1.1 x.1.2.1 x.2)
  tvolume
  tile_grade

theorem tv_cut : TV (c.fullTV 100) c.cut :=
  c.tv_entry.trace.mono (by tile_grade)

end OAI.Geometry.Langlands.EF.Tile.Setup
