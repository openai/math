module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.UnderStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bracket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Spark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Delve

/-!
# Restricting pages to bead leg coordinates

* `readLegY` moves a primary section at cutoff ≥ hi onto the leg;
  arbitrary thickness.
* `bill` is the reading at cutoff hi. See `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Chord.Slip`.
* `readLegS` reads scalars onto the leg.

These project to the step reading of a primary section at the
appropriate thickness; `readLegS` gets the lamp section right.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory P2 Rect

variable {C : Context} (B : Bead C)

local notation "N" => Backdrop.nominal C
local notation "P" => Rect.Packet.step B.scene B.slab

/-! ## Comparing slots -/

@[expose] public section

abbrev spool (w) := ((N).ribbon B.scene).tag w
abbrev scrollWire (w) := (B.spool w).wire C
abbrev wideSlot (w : Wrd Unit) (τ : ℕ) (a : Rect.Caps) :=
  (N).pocket τ P (w.reaxis fun _ => (B.x : ℝ)) a

lemma slot_cut (w τ a) :
    (B.wideSlot w τ a).cell =
      ((B.scrollWire w).cellE a).cut (τ • B.slab.cut B.x) := rfl

lemma slot_zero (w τ) :
    (B.wideSlot w τ 0).cell = (B.dress w τ).cell := by
  rw [Backdrop.pocket_cell, Packet.pole_zero, add_zero, cuts_slab]
  simp only [dress_cell, cell, map_zero, add_zero]
  rfl

lemma slot_ref (w τ) {a} (ha : 0 ≤ a) :
    (B.dress w τ).cell.Refines (B.wideSlot w τ a).cell := by
  rw [← B.slot_zero]
  exact (N).pocket_refines _ _ _ ha

abbrev legFee (w τ a) := C.Q.map ((B.dress w τ).res (B.wideSlot w τ a))

abbrev deposit (w τ a) :=
  C.Q.map (((B.scrollWire w).dressE a).res (B.wideSlot w τ a))

end

private lemma legFee_eq {w τ a} (v : ∀ b, (B.wideSlot w τ b).Valid) (ha : 0 ≤ a) :
    B.legFee w τ a =
      B.legFee w τ 0 ≫ C.Q.map ((B.wideSlot w τ 0).res (B.wideSlot w τ a)) :=
  ((C.Q.map_comp ..).symm.trans (congrArg C.Q.map
    ((B.valid _ _).res_comp (v _) (v _) (B.slot_ref _ _ le_rfl)
      ((N).pocket_refines _ _ _ ha)))).symm

private lemma legFee_unpin {w τ a} (v : ∀ b, (B.wideSlot w τ b).Valid) (ha : 0 ≤ a)
    (k : IsIso (C.Q.map ((B.wideSlot w τ 0).res (B.wideSlot w τ a)))) :
    IsIso (B.legFee w τ a) := by
  have e := (B.valid _ _).res_isIso (v 0) (B.slot_ref _ _ le_rfl)
    (by rw [slot_zero]; exact .refl _)
  rw [legFee_eq _ v ha, legFee]
  infer_instance

section
variable {R : Type*} [Category* R] [Limits.HasZeroMorphisms R] {x y z : R}

open scoped Classical in
private def changeGauge (f : x ⟶ z) (g : y ⟶ z) : x ⟶ y :=
  if _ : IsIso g then f ≫ inv g else 0

private lemma paid (f : x ⟶ z) (g : y ⟶ z) (h : IsIso g) :
    changeGauge f g ≫ g = f := by
  rw [changeGauge,dite_eq_left h,Category.assoc,IsIso.inv_hom_id,Category.comp_id]

end

/-! ## Primary readings -/

variable (V : Primary)

public abbrev stageAt (τ : ℕ) (hτ : V.height = τ) :
    (B.D V τ).rational ⟶ (Backdrop.nominal C).step V B.scene B.slab :=
  hτ ▸ B.stage V

public abbrev tagAlong (c : ℝ) (τ : ℕ) (a : Rect.Caps) :=
  B.wideSlot (plus V c) τ a

public abbrev slip := B.tagAlong V B.hi

variable (τ : ℕ)

public lemma tagAlong_valid (c : ℝ) (a : Rect.Caps) : (B.tagAlong V c τ a).Valid :=
  (N).valid_cuff V (p := P) B.here c a τ

public lemma slip_valid (a : Rect.Caps) : (B.slip V τ a).Valid := B.tagAlong_valid V τ _ a

public lemma tagAlong_zero (c : ℝ) :
    (B.tagAlong V c τ 0).cell = (B.dress (plus V c) τ).cell :=
  B.slot_zero ..

public lemma tagAlong_res_isIso (c : ℝ) {a : Rect.Caps} (ha : 0 ≤ a) :
    IsIso (C.Q.map ((B.dress (plus V c) τ).res (B.tagAlong V c τ a))) :=
  B.legFee_unpin (B.tagAlong_valid V τ c) ha
    ((N).isoOver_cuff V (p := P) B.here c ha τ).iso

public abbrev toll (a : Rect.Caps) :
    (B.D V τ).rational ⟶ (B.slip V τ a).raw.rational :=
  ((B.dressD V τ).res _).rational

public lemma toll_iso {a : Rect.Caps} (ha : 0 ≤ a) : IsIso (B.toll V τ a) :=
  B.tagAlong_res_isIso V τ B.hi ha

section
variable {c : ℝ}

public abbrev legRise (e : B.hi ≤ c) (a) :
    (B.slip V τ a).raw.rational ⟶ (B.tagAlong V c τ a).raw.rational :=
  (N).ratchet V (p := P) B.here a e τ

private lemma legRise_iso (e : B.hi ≤ c) (a) : IsIso (B.legRise V τ e a) :=
  ((N).iso_ratchet V (p := P) B.here a le_rfl e τ).iso

public abbrev legCharge (e : B.hi ≤ c) (a) :
    (B.D V τ).rational ⟶ (B.tagAlong V c τ a).raw.rational :=
  B.toll V τ a ≫ B.legRise V τ e a

public lemma legCharge_iso (e : B.hi ≤ c) {a} (ha : 0 ≤ a) :
    IsIso (B.legCharge V τ e a) := by
  have := B.toll_iso V τ ha
  have := B.legRise_iso V τ e a
  unfold legCharge
  infer_instance

/-- Restriction from a page to the τ-fold leg, unpinning the
pole and lowering the cutoff to hi. -/
public def readLegY (e : B.hi ≤ c) (a) :
    (((N).wide V B.scene c).E a).rational ⟶ (B.D V τ).rational :=
  changeGauge (B.deposit (plus V c) τ a) (B.legCharge V τ e a)

public lemma readLegY_legCharge (e : B.hi ≤ c) {a} (ha : 0 ≤ a) :
    B.readLegY V τ e a ≫ B.legCharge V τ e a = B.deposit (plus V c) τ a :=
  paid _ _ (B.legCharge_iso V τ e ha)

private lemma legRise_step (e : B.hi ≤ c) (a) :
    B.legRise V V.height e a ≫ (N).stepMap V B.scene B.slab c a =
      (N).stepMap V B.scene B.slab B.hi a := by
  rw [Backdrop.stepMap,Backdrop.stepMap,(N).vent_eq,(N).vent_eq]
  exact (N).ratchet_nozzle V (p := P) B.here e a

private lemma legCharge_step (e : B.hi ≤ c) {a} (ha : 0 ≤ a) :
    B.legCharge V V.height e a ≫ (N).stepMap V B.scene B.slab c a = B.stage V := by
  have t : B.toll V V.height a =
      (B.enter V).rational ≫ ((N).legInc V B.scene B.slab B.hi 0 a).rational :=
    B.legFee_eq (B.slip_valid V V.height) ha
  rw [legCharge,Category.assoc,legRise_step,t]
  exact (Category.assoc _ _ _).trans
    (congrArg ((B.enter V).rational ≫ ·) ((N).legInc_stepMap V _ _ _ ha))

public lemma readLegY_stage (e : B.hi ≤ c) {a} (ha : 0 ≤ a)
    (h : ((N).wide V B.scene c).High a) :
    B.readLegY V V.height e a ≫ B.stage V = (N).see V B.scene B.slab c h := by
  rw [← B.legCharge_step V e ha, ← Category.assoc, B.readLegY_legCharge _ _ _ ha]
  exact (N).legRes_stepMap _ _ _ _ h

end

/-! ## Bill -/

local notation "E" => Backdrop.dressE N V B.scene B.hi
local notation "W" => Backdrop.wide N V B.scene B.hi

public abbrev bill (a : Rect.Caps) : ((W).E a).rational ⟶ (B.D V τ).rational :=
  B.readLegY V τ le_rfl a

public lemma bill_toll {a : Rect.Caps} (ha : 0 ≤ a) :
    B.bill V τ a ≫ B.toll V τ a = ((E a).res _).rational := by
  have := B.legRise_iso V τ le_rfl a
  have e : B.legRise V τ le_rfl a = 𝟙 _ := by
    rw [← cancel_epi (B.legRise V τ le_rfl a), Category.comp_id]
    exact (N).ratchet_ratchet V (p := P) B.here a le_rfl le_rfl τ
  have r := B.readLegY_legCharge V τ le_rfl ha
  rw [legCharge,e,Category.comp_id] at r
  exact r

private lemma toll_ref {a : Rect.Caps} (ha : 0 ≤ a) :
    (B.dressD V τ).cell.Refines (B.slip V τ a).cell := by
  rw [← B.tagAlong_zero V τ B.hi]
  exact (N).pocket_refines _ _ _ ha

public lemma bill_stageAt (e : V.height = τ) {a : Rect.Caps} (ha : 0 ≤ a) (h : (W).High a) :
    B.bill V τ a ≫ B.stageAt V τ e = (N).see V B.scene B.slab B.hi h := by
  subst τ
  exact B.readLegY_stage V le_rfl ha h

/-! ## Shortening in thickness -/

private lemma slip_cut (a) :
    (B.slip V τ a).cell = (E a).cell.cut (τ • B.slab.cut B.scene.root) := rfl

private lemma page_ref (a) : (E a).cell.Refines (B.slip V τ a).cell := by
  rw [slip_cut]
  exact (TCell.Refines.refl _).cut_right _

private lemma shrink (a) : (B.slip V 2 a).cell.Refines (B.slip V 1 a).cell := by
  rw [slip_cut, slip_cut, one_smul, two_nsmul]
  exact (TCell.Refines.refl _).cut_of
    (sub_le_sub le_rfl (le_add_of_nonneg_right (B.slab.cut _).prop))

public lemma bill_shrink {a : Rect.Caps} (ha : 0 ≤ a) (h : (W).High a) :
    B.bill V 2 a ≫ ((B.dressD V 2).res (B.dressD V 1)).rational = B.bill V 1 a := by
  let f := (B.slip V 2 a).res (B.slip V 1 a)
  have s : ((B.dressD V 2).res (B.dressD V 1)).rational ≫ B.toll V 1 a =
      B.toll V 2 a ≫ f.rational := by
    have k := B.shrink V 0
    rw [tagAlong_zero, tagAlong_zero] at k
    have u := (B.valid _ _).res_comp (B.valid _ _) (B.slip_valid V 1 a) k
      (B.toll_ref V 1 ha)
    have v := (B.valid _ _).res_comp (B.slip_valid V 2 a) (B.slip_valid V 1 a)
      (B.toll_ref V 2 ha) (B.shrink V a)
    exact (C.Q.map_comp ..).symm.trans
      ((congrArg C.Q.map (u.trans v.symm)).trans (C.Q.map_comp ..))
  have := B.toll_iso V 1 ha
  rw [← cancel_mono (B.toll V 1 a), Category.assoc, s,
    ← Category.assoc, B.bill_toll _ _ ha, B.bill_toll _ _ ha]
  exact (C.Q.map_comp ..).symm.trans (congrArg C.Q.map
    (((N).dressE_valid V B.here B.hi h).res_comp (B.slip_valid V 2 a) (B.slip_valid V 1 a)
      (B.page_ref V 2 a) (B.shrink V a)))

end BSD.P4.Bead

/-! ## Reading a scalar page -/

namespace BSD.P4.Bead
open _root_.CategoryTheory CategoryTheory P2 Rect
open P3.Raw (Sheet)

variable {C : Context} (B : Bead C) (τ : ℕ)

local notation "N" => Backdrop.nominal C
local notation "P" => Rect.Packet.step B.scene B.slab

public lemma scalarSlot_valid (a) : (B.wideSlot 1 τ a).Valid :=
  (N).valid_pocket τ (p := P) B.here a

public lemma scalarFee_iso {a} (ha : 0 ≤ a) : IsIso (B.legFee 1 τ a) :=
  B.legFee_unpin (B.scalarSlot_valid τ) ha ((N).isoOver_pocket τ (p := P) B.here ha).iso

public abbrev scalarWire := (B.scrollWire 1).wide

public def readLegS (a) : (B.scalarWire.E a).rational ⟶ (B.S τ).rational :=
  changeGauge (B.deposit 1 τ a) (B.legFee 1 τ a)

public lemma readLegS_legFee {a} (ha : 0 ≤ a) :
    B.readLegS τ a ≫ B.legFee 1 τ a = B.deposit 1 τ a :=
  paid _ _ (B.scalarFee_iso τ ha)

local notation "D" => Sheet.base C

public lemma grants : (D).Grants (B.spool 1) :=
  Sheet.grants_tag ((N).ribbon_valid B.here) rfl

public lemma lamp_readLegS {a} (ha : 0 ≤ a) (h : B.scalarWire.High a) :
    C.Q.map ((D).lampDress.res ((B.scrollWire 1).dressE a)) ≫ B.readLegS τ a =
      C.Q.map ((D).lampDress.res (B.dress 1 τ)) := by
  have := B.scalarFee_iso τ ha
  rw [← cancel_mono (B.legFee 1 τ a), Category.assoc,B.readLegS_legFee _ ha,
    legFee,deposit,← C.Q.map_comp,← C.Q.map_comp]
  let v := (D).valid_lampDress
  have p : ((B.scrollWire 1).dressE a).cell.Refines (B.wideSlot 1 τ a).cell := by
    rw [slot_cut]
    exact (TCell.Refines.refl _).cut_right _
  exact congrArg C.Q.map
    ((v.res_comp (B.grants.valid.wire.validE h) (B.scalarSlot_valid ..)
      (B.grants.refines_E ha) p).trans
      (v.res_comp (B.valid _ _) (B.scalarSlot_valid ..)
        (B.lamp_refines _) (B.slot_ref _ _ ha)).symm)

end BSD.P4.Bead

end OAI.NumberTheory.BirchSwinnertonDyer
