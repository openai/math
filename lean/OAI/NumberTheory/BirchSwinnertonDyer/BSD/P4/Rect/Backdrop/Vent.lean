module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Anchor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Primitives
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Furnace

/-!
# Reading a packet from its slot

`vent`: rational map from primary slot to residue value. For step packets
this is `stepMap`. It computes `see` from sections, by first restricting
to the slot.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory P3.Stars

namespace Backdrop

variable {C : Context} (D : Backdrop C) (Y : Primary)

theorem cuff_valid {p : Packet} (h : Here C p.face) (c a) :
    (D.cuff Y p c a).Valid := by
  exact D.valid_cuff Y h c a

theorem pocket_valid (n : ℕ) {p : Packet} (h : Here C p.face) (a) :
    (D.pocket n p 1 a).Valid := by
  exact D.valid_pocket n h a

/-- Projection from the leg slot at any pole and cutoff. -/
noncomputable def vent (p : Packet) (c : ℝ) (a : Caps) :
    (payQ C).obj (D.cuff Y p c a).raw ⟶ D.K Y p := by
  exact D.nozzle Y p c a

@[reassoc] theorem res_vent (p c) {a b} (h : a ≤ b) :
    (payQ C).map ((D.cuff Y p c a).res (D.cuff Y p c b)) ≫ D.vent Y p c b = D.vent Y p c a := by
  exact D.hoist_nozzle Y p c h


theorem legging_valid {s : Scene} (hs : Here C s.face) (I c a) :
    (D.legging Y s I c a).Valid := D.cuff_valid Y (p := .step s I) hs _ _

theorem legging_zero_valid (n : ℕ) {s : Scene} (hs : Here C s.face) (I) :
    (D.legging_zero n s I).Valid := D.pocket_valid n (p := .step s I) hs _


/-- Projection from the step leg slot. -/
abbrev stepMap (s I c a) :
    (payQ C).obj (D.legging Y s I c a).raw ⟶ D.step Y s I :=
  D.vent Y (.step s I) c a

/-- Pole increase between the slots on one step. -/
abbrev legInc (s I c a b) :
    (D.legging Y s I c a).raw ⟶ (D.legging Y s I c b).raw :=
  Dress.res ..

/-- Leg restriction on the section cell. -/
abbrev legRes (s I c a) :
    (D.wide Y s c).E a ⟶ (D.legging Y s I c a).raw :=
  (D.dressE Y s c a).res _

@[reassoc] theorem legInc_stepMap (s I c) {a b} (h : a ≤ b) :
    (payQ C).map (D.legInc Y s I c a b) ≫ D.stepMap Y s I c b =
      D.stepMap Y s I c a :=
  res_vent _ _ _ _ h

@[reassoc] theorem legRes_stepMap (s I c) {a} (ha : (D.wide Y s c).High a) :
    (payQ C).map (D.legRes Y s I c a) ≫ D.stepMap Y s I c a =
      D.see Y s I c ha := by
  exact D.baton_nozzle Y s I c ha


theorem dressE_refines (s c) {a b} (h : a ≤ b) :
    (D.dressE Y s c a).cell.Refines (D.dressE Y s c b).cell :=
  .of_subset rfl (add_le_add le_rfl
    ((Packet.step s ⟨0,0⟩).pole_mono h)) (fun _ k ↦ k)


variable {s : Scene} (hs : Here C s.face)
include hs

theorem dressE_valid (c) {a} (ha : (D.wide Y s c).High a) :
    (D.dressE Y s c a).Valid :=
  (D.deed_valid Y hs c).dressE ha

theorem legInc_self (I c a) : D.legInc Y s I c a a = 𝟙 _ :=
  (D.legging_valid Y hs I c a).res_id

@[reassoc] theorem legInc_legInc (I c) {a b e} (h : a ≤ b) (k : b ≤ e) :
    D.legInc Y s I c a b ≫ D.legInc Y s I c b e = D.legInc Y s I c a e :=
  (D.legging_valid Y hs I c a).res_comp
    (D.legging_valid Y hs I c b) (D.legging_valid Y hs I c e)
    (D.legging_refines Y s I c h) (D.legging_refines Y s I c k)


open Wide

theorem dressE_inc (c) {a b} (ha : (D.wide Y s c).High a) (h : a ≤ b) :
    (D.wide Y s c).inc ha h = (D.dressE Y s c a).res (D.dressE Y s c b) := by
  have v := (D.deed_valid Y hs c).wire
  erw [← v.res_onE v (.refl _) ha (ha.mono h) h, Hom.congr_onE v.res_id, Hom.onE_id (ab := h)]
  rfl

@[reassoc] theorem inc_legRes (I c) {a b} (ha : (D.wide Y s c).High a) (h : a ≤ b) :
    (D.wide Y s c).inc ha h ≫ D.legRes Y s I c b =
      D.legRes Y s I c a ≫ D.legInc Y s I c a b := by
  erw [D.dressE_inc Y hs]
  have v := D.dressE_valid Y hs c ha
  have w := D.legging_valid Y hs I c
  exact (v.res_comp (D.dressE_valid Y hs c (ha.mono h)) (w b)
      (D.dressE_refines Y s c h) (D.refines_legging Y s I c b)).trans
    (v.res_comp (w a) (w b) (D.refines_legging Y s I c a)
      (D.legging_refines Y s I c h)).symm

end Backdrop



end BSD.P4.Rect



namespace BSD.P4.Rect.Backdrop

open P2

theorem nominal_refines_legging_zero (C : Context) (n : ℕ) (s I) :
    (TCell.mk 1 0 (nominal C).rect).Refines ((nominal C).legging_zero n s I).cell := by
  rw [legging_zero_cell]
  exact .of_subset rfl le_rfl (Multiset.zero_subset _)

end BSD.P4.Rect.Backdrop

end OAI.NumberTheory.BirchSwinnertonDyer
