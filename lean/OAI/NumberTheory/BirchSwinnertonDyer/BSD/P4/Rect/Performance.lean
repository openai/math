module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.ArithRate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Primitives
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.View.Clip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns

/-!
# Arithmetic performance

For an admitted primary in the site, the raw quiver in AQ matrices.
Rates are from `ArithRate`.

* Use physical Wide at each star/cutoff, converting display→physical
  distances.
* Sections and bands are taken as zero for inaccessible axes,
  and sections below threshold are set to zero.
* Identify Laurent bands at all cutoffs (base gauge: display cutoff 0).
* Steps and plates are the primitives `K` in physical coordinates.

This file defines the quiver and its basic formulas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open Wide

namespace Lens
variable {p : Cfg} (l : Lens)

@[instance_reducible]
def item : Eye p → Packet
  | .step s I => .step (l.star s) (l.slab s.val.root I)
  | .cell A => .cell (l.plate A)

theorem item_face (i : Eye p) : (l.item i).face = i.face := by cases i <;> rfl

theorem contact {i j : Eye p} (e : i ⟶ j) : Contact p.height (l.item i) (l.item j) := by
  cases e with
  | turn h => exact .turn (l.pass h)
  | act h => exact .act (l.plate_le_plate.mpr h)
  | showCell h => exact .showCell (l.thick h)
  | skim h => exact .skim (l.gen h)

theorem contactY {s : Site} {Y : Primary} (y : s.Admits Y) {i j : Eye s.cfg} (e : i ⟶ j) :
    Contact Y.height (l.item i) (l.item j) :=
  (l.contact e).weaken y.height_le

end Lens


namespace Backdrop

variable {C : Context} (D : Backdrop C) (Y : Primary) {p : Site}

/-- Wide and wide-system maps used by the arithmetic performance.
Always at displayed geometry and displayed cutoff, i.e. having converted
them into physical measure using the backdrop. -/
abbrev w (s : Scene) (c) := (D.play Y s c).wide C

abbrev shift (s t : Scene) (c d) : D.w Y s c ⟶ D.w Y t d :=
  Ribbon.res C _ _


/-- Actual Wide sections, at displayed poles. -/
abbrev eZ (s : p.cfg.Plays) (c) (a : PVec p.cfg) :=
  (D.w Y s c).E (D.pole s.val.root a)

/-- Actual Wide Laurent band, at displayed depths. -/
abbrev bZ (s : p.cfg.Plays) (c) (v : p.cfg.V) (k l) :=
  ((D.w Y s c).band v.val).B (D.depth s.val.root k) (D.depth s.val.root l)

abbrev eQ (s : p.cfg.Plays) (c a) := (payQ C).obj (D.eZ Y s c a)
abbrev bQ (s : p.cfg.Plays) (c v k l) := (payQ C).obj (D.bZ Y s c v k l)

section
variable {s t : Scene} {c d : ℝ}

/-- Cutoff switch is affordable on Wides. -/
theorem shiftFits (st : s ≤ t) (can : s.CanSwitch t c d)
    (ht : Here C t.face) :
    (D.shift Y s t c d).Fits ((D.via s t).primaryFee Y) :=
  Ribbon.primary_fits (X := D.loom s) (Y := D.loom t)
    (D.ribbon_valid (fun _ m ↦ ht (st.1 m))) (D.ribbon_valid ht)
    ((Aster.uniform_le ..).mpr (D.toLens.star_le_star.mpr st)) le_rfl
    ((Aster.canSwitch_uniform ..).mpr (D.toLens.canSwitch st can)) Y

theorem shiftLink (st : s ≤ t) (can : s.CanSwitch t c d) (ht : Here C t.face) :
    Ribbon.Link C (D.play Y s c) (D.play Y t d) :=
  Ribbon.primary_link (X := D.loom s) (Y := D.loom t)
    (D.ribbon_valid (fun _ m ↦ ht (st.1 m))) (D.ribbon_valid ht)
    ((Aster.uniform_le ..).mpr (D.toLens.star_le_star.mpr st)) le_rfl
    ((Aster.canSwitch_uniform ..).mpr (D.toLens.canSwitch st can)) Y

end

variable {Y} (y : p.Admits Y)
variable {s t u : p.cfg.Plays} {a b : PVec p.cfg} {c d : ℝ} {v : p.cfg.V}
variable {k l k' l' : ℝ}

include y in
theorem wideHigh {s c a} (ha : (D.rate p).High s c a) :
    (D.w Y s c).High (D.pole s.val.root a) :=
  D.play_high y ha

include y in
theorem allowPole (j : (D.rate p).Trip s t c a d b) (ht : Here C t.val.face) :
    (D.shift Y s t c d).Allows (D.pole s.val.root a) (D.pole t.val.root b) :=
  (D.shiftFits Y j.le j.cut ht).allows (D.play_pay y j.le j.pay)


include y in
theorem allowBand (st : s ≤ t) (ht : Here C t.val.face)
    (can : s.val.CanSwitch t.val c d) (h : k' ≤ ((D.rate p).fee s t v).edge k) :
    ((D.shift Y s t c d).localMap v.val).Allows (D.depth s.val.root k) (D.depth t.val.root k') :=
  ((D.shiftFits Y st can ht) v.val).allows (D.play_edge y st v h)

/-- Integral section move. -/
abbrev eMap (j : (D.rate p).Trip s t c a d b) (ht : Here C t.val.face) :
    D.eZ Y s c a ⟶ D.eZ Y t d b :=
  (D.shift Y s t c d).onE (D.wideHigh y j.src) (D.wideHigh y j.dst) (D.allowPole y j ht)

/-- Integral band move. -/
abbrev bMap (j : (D.rate p).Cost s t v k l k' l') (ht : Here C t.val.face)
    (can : s.val.CanSwitch t.val c d) :
    D.bZ Y s c v k l ⟶ D.bZ Y t d v k' l' :=
  ((D.shift Y s t c d).localMap v.val).app (D.allowBand y j.le ht can j.left)
    (D.allowBand y j.le ht can j.right)

theorem under {a : PVec p.cfg} (h : k ≤ -a v) (i) :
    D.depth i k ≤ -(D.pole i a v.val) := by
  rw [Lens.pole_val, ← Lens.depth_neg, Lens.depth_le_depth]; exact h

/-- Integral expansion. -/
abbrev ebMap (ha : (D.rate p).High s c a) (h : k ≤ -a v) (l) :
    D.eZ Y s c a ⟶ D.bZ Y s c v k l :=
  (D.w Y s c).read _ _ (D.wideHigh y ha) (D.under h _)


variable {k'' l'' : ℝ} {e : ℝ}

/-- Composition, when all three band movements are available. -/
@[reassoc] theorem bMap_bMap (j : (D.rate p).Cost s t v k l k' l')
    (j' : (D.rate p).Cost t u v k' l' k'' l'') (j'' : (D.rate p).Cost s u v k l k'' l'')
    (ht : Here C t.val.face) (hu : Here C u.val.face)
    (f : s.val.CanSwitch t.val c d) (g : t.val.CanSwitch u.val d e)
    (r : s.val.CanSwitch u.val c e) :
    D.bMap y j ht f ≫ D.bMap y j' hu g = D.bMap y j'' hu r := by
  unfold bMap
  rw [Band.Hom.app_app]
  refine Band.Hom.congr_app ?_ _ _
  exact congrArg (fun m ↦ m.localMap v.val)
    ((D.shiftLink Y j.le f ht).comp (D.shiftLink Y j'.le g hu))

section

variable (hs : Here C s.val.face) (v : p.cfg.V) (k l : ℝ)

def tune {c d} (h : c ≤ d) : D.bQ Y s c v k l ⟶ D.bQ Y s d v k l :=
  (payQ C).map (D.bMap y (.self le_rfl le_rfl) hs (Aster.canSwitch_same rfl h))

@[reassoc] theorem tune_tune {c d e} (h : c ≤ d) (i : d ≤ e) :
    D.tune y hs v k l h ≫ D.tune y hs v k l i = D.tune y hs v k l (h.trans i) := by
  unfold tune
  rw [← Functor.map_comp]
  congr 1
  exact D.bMap_bMap ..



open Ribbon in
lemma shift_scaled_inverse (X : Ribbon) (hx : X.Valid C) (Y : Primary) {c d : ℝ} (le : c ≤ d)
    (v : Place ℚ) (k l : ℝ) :
    let hv := primary_le_fits hx le Y v
    let f := ((res C (X.prim Y c) (X.prim Y d)).localMap v).app (hv.refl k) (hv.refl l)
    ∃ n : ℕ, 0 < n ∧ ∃ g, f ≫ g = n • 𝟙 _ ∧ g ≫ f = n • 𝟙 _ ∧ g.over (C.inBlock (X.axes C)) := by
  cases v with
  | finite p =>
    exact ⟨_, pow_pos p.prop.pos _, primary_le_finite hx le Y p k l⟩
  | infinite v =>
    cases v
    have link := primary_le_link hx le Y
    have o := bettiOut_link hx Y d
    have i := bettiIn_link hx Y c
    have a := bettiOut_fits hx Y d
    have b := bettiIn_fits hx Y c
    dsimp only
    refine ⟨1, one_pos, _ ≫ _, ?_, ?_,
      ((bettiOut_over hx Y d).app (a.refl k) (a.refl l)).comp
        ((bettiIn_over hx Y c).app (b.refl k) (b.refl l))⟩
    · rw [one_smul, Band.Hom.app_app, Band.Hom.congr_app (o.comp i),
        Band.Hom.congr_app link.band_res, Band.Hom.app_app,
        Band.Hom.congr_app (link.band.cancel (o.trans i)), Band.Hom.app_id_self]
    · rw [one_smul, Band.Hom.app_app, Band.Hom.congr_app (o.comp i),
        Band.Hom.congr_app link.band_res, Band.Hom.app_app,
        Band.Hom.congr_app ((o.trans i).cancel link.band), Band.Hom.app_id_self]


lemma tune_scaled_inverse {c d} (h : c ≤ d) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : D.bZ Y s d v k l ⟶ D.bZ Y s c v k l,
    D.tune y hs v k l h ≫ (payQ C).map g = n • 𝟙 _ ∧
    (payQ C).map g ≫ D.tune y hs v k l h = n • 𝟙 _ ∧
    g.over (C.inBlock (D.foot s.val.face)) := by
  unfold tune
  have claim :
      let f := D.bMap y (.self (le_refl k) (le_refl l) (v := v)) hs
        (Aster.canSwitch_same rfl h)
      ∃ n : ℕ, 0 < n ∧ ∃ g, f ≫ g = n • 𝟙 _ ∧ g ≫ f = n • 𝟙 _ ∧ g.over (C.inBlock (D.foot s.val.face)) :=
    shift_scaled_inverse (D.loom s) (D.ribbon_valid hs) Y ((D.cut_le_cut _).mpr h) v.val
      (D.depth _ k) (D.depth _ l)
  obtain ⟨n,pos,g,fg,gf,hg⟩ := claim
  refine ⟨n,pos,g, ?_, ?_, hg⟩
  · rw [← Functor.map_comp,fg,Functor.map_nsmul,(payQ C).map_id]
  · rw [← Functor.map_comp,gf,Functor.map_nsmul,(payQ C).map_id]

instance tune_iso {c d} (h : c ≤ d) : IsIso (D.tune y hs v k l h) := by
  -- divide the scaled inverse, as in [viaRat](../Ribbon/Coast.lean)
  obtain ⟨n,hn,g,fg,gf,_⟩ := D.tune_scaled_inverse y hs v k l h
  have p : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨(n : ℚ)⁻¹ • (payQ C).map g, ?_, ?_⟩
  · rw [Linear.comp_smul,fg,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ p]
  · rw [Linear.smul_comp,gf,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ p]

theorem tune_id (c) : D.tune y hs v k l (le_refl c) = 𝟙 _ :=
  (cancel_epi _).mp ((D.tune_tune y hs v k l (le_refl c) (le_refl c)).trans
    (Category.comp_id _).symm)

/-- Tune a band to the reference cutoff 0. -/
def tuneOut (c) : D.bQ Y s c v k l ⟶ D.bQ Y s 0 v k l :=
  D.tune y hs v k l (le_max_left c 0) ≫ inv (D.tune y hs v k l (le_max_right c 0))

instance tuneOut_iso (c) : IsIso (D.tuneOut y hs v k l c) := by
  unfold tuneOut; infer_instance

@[reassoc] theorem tuneOut_tune {c d} (a : 0 ≤ d) (h : c ≤ d) :
    D.tuneOut y hs v k l c ≫ D.tune y hs v k l a = D.tune y hs v k l h := by
  rw [tuneOut, Category.assoc,
    ← D.tune_tune y hs v k l (le_max_right c 0) (max_le h a),
    IsIso.inv_hom_id_assoc, tune_tune]

theorem tuneOut_zero : D.tuneOut y hs v k l 0 = 𝟙 _ :=
  IsIso.hom_inv_id _


@[reassoc] theorem tune_tuneOut {c d} (h : c ≤ d) :
    D.tune y hs v k l h ≫ D.tuneOut y hs v k l d = D.tuneOut y hs v k l c := by
  rw [← cancel_mono (D.tune y hs v k l (le_max_right d 0)), Category.assoc,
    D.tuneOut_tune _ _ _ _ _ _ (le_max_left ..),
    D.tuneOut_tune _ _ _ _ _ _ (h.trans (le_max_left ..)), tune_tune]
end

section
variable (j : (D.rate p).Cost s t v k l k' l') (ht : Here C t.val.face)

/-- Band move followed by retuning to 0. -/
def recordFrom (c) : D.bQ Y s c v k l ⟶ D.bQ Y t 0 v k' l' :=
  (payQ C).map (D.bMap y j ht (eventually_switch s t c).exists.choose_spec) ≫
    D.tuneOut y ht v k' l' _

private theorem record_tune {d e} (h : d ≤ e)
    (g : s.val.CanSwitch t.val c d) (r : s.val.CanSwitch t.val c e) :
    (payQ C).map (D.bMap y j ht g) ≫ D.tuneOut y ht v k' l' d =
    (payQ C).map (D.bMap y j ht r) ≫ D.tuneOut y ht v k' l' e := by
  rw [← D.tune_tuneOut y ht v k' l' h, tune, ← Category.assoc, ← Functor.map_comp,
    D.bMap_bMap y j _ j ht ht g _ r]


theorem record_eq (h : s.val.CanSwitch t.val c d) :
    D.recordFrom y j ht c =
    (payQ C).map (D.bMap y j ht h) ≫ D.tuneOut y ht v k' l' d := by
  let a := (eventually_switch s t c).exists
  obtain r | r := le_total a.choose d
  · exact D.record_tune y j ht r a.choose_spec h
  · exact (D.record_tune y j ht r h a.choose_spec).symm

@[reassoc] theorem tune_record (hs : Here C s.val.face) (h : c ≤ d) :
    D.tune y hs v k l h ≫ D.recordFrom y j ht d = D.recordFrom y j ht c := by
  obtain ⟨_,g,r⟩ := ((eventually_switch s t d).and (eventually_switch s t c)).exists
  rw [D.record_eq y j ht g, D.record_eq y j ht r, tune, ← Category.assoc,
    ← Functor.map_comp, D.bMap_bMap y _ j j hs ht _ g r]

@[reassoc]
theorem tuneOut_record (hs : Here C s.val.face) (c : ℝ) :
    D.tuneOut y hs v k l c ≫ D.recordFrom y j ht 0 = D.recordFrom y j ht c := by
  rw [← D.tune_record y j ht hs (le_max_right c 0), ← Category.assoc,
    D.tuneOut_tune _ _ _ _ _ _ (le_max_left ..), tune_record]
end



open View

def gate {P : Prop} (h : P) (X : QA C) : X ≅ shutter P X where
  hom := shut P X
  inv := ajar P X
  hom_inv_id := shut_ajar P X h
  inv_hom_id := ajar_shut P X

@[instance_reducible]
def stage (p : Site) (Y : Primary) : Frame p.cfg → QA C
  | .eye i => D.K Y (D.item i)
  | .high s c a =>
    shutter (Here C s.val.face ∧ (D.rate p).High s c a) (D.eQ Y s c a)
  | .band s v k l => shutter (Here C s.val.face) (D.bQ Y s 0 v k l)

/-- Enter a section vertex at its actual gauge. -/
def enterE (Y : Primary) (hs : Here C s.val.face)
    (ha : (D.rate p).High s c a) :
    D.eQ Y s c a ≅ D.stage p Y (.high s c a) :=
  gate ⟨hs,ha⟩ _

/-- Enter any Laurent band at any cutoff. -/
def enterB (hs : Here C s.val.face) (c v k l) :
    D.bQ Y s c v k l ≅ D.stage p Y (.band s v k l) :=
  asIso (D.tuneOut y hs v k l c) ≪≫ gate hs _

open Classical

@[instance_reducible]
def perform : Raw p.cfg (QA C) where
  obj := D.stage p Y
  map
    | Frame.Edge.eyeEdge f => D.go Y (D.contactY y f)
    | Frame.Edge.carry (s := s) (t := t) st c a d b =>
      if h : Here C t.val.face ∧ (D.rate p).Trip s t c a d b then
        (D.enterE Y (fun _ m ↦ h.1 (st.1 m)) h.2.src).inv ≫
        (payQ C).map (D.eMap y h.2 h.1) ≫ (D.enterE Y h.1 h.2.dst).hom
      else 0
    | Frame.Edge.scroll (s := s) (t := t) st v k l k' l' =>
      if h : Here C t.val.face ∧ (D.rate p).Cost s t v k l k' l' then
        (gate (P := Here C s.val.face) (fun _ m ↦ h.1 (st.1 m)) _).inv ≫
        D.recordFrom y h.2 h.1 0 ≫ (gate h.1 _).hom
      else 0
    | Frame.Edge.expand s c a v k l le =>
      if h : Here C s.val.face ∧ (D.rate p).High s c a then
        (D.enterE Y h.1 h.2).inv ≫ (payQ C).map (D.ebMap y h.2 le l) ≫
          (D.enterB y h.1 c v k l).hom
      else 0
    | Frame.Edge.see s c a I =>
      if h : Here C s.val.face ∧ (D.rate p).High s c a then
        (D.enterE Y h.1 h.2).inv ≫
          D.see Y (D.star s) (D.slab s.val.root I) (D.cut s.val.root c) (D.wideHigh y h.2)
      else 0


@[simp] theorem perform_eye (i : Eye p.cfg) :
    (D.perform y).sight.obj i = D.K Y (D.item i) := rfl

theorem perform_eye_map {i j : Eye p.cfg} (f : i ⟶ j) :
    (D.perform y).sight.map f = D.go Y (D.contactY y f) := rfl

theorem perform_high_zero (h : ¬(Here C s.val.face ∧ (D.rate p).High s c a)) :
    IsZero ((D.perform y).high s c a) := shutter_closed _ _ h

theorem perform_band_zero (h : ¬Here C s.val.face) (v k l) :
    IsZero ((D.perform y).band s v k l) := shutter_closed _ _ h

/-- High vertex gauged as actual Wide sections. -/
abbrev hatch (hs : Here C s.val.face) (ha : (D.rate p).High s c a) :
    D.eQ Y s c a ≅ (D.perform y).high s c a := D.enterE Y hs ha

/-- Band vertex gauged at any displayed cutoff. -/
abbrev porch (hs : Here C s.val.face) (c v k l) :
    D.bQ Y s c v k l ≅ (D.perform y).band s v k l := D.enterB y hs c v k l

theorem porch_zero (hs : Here C s.val.face) (v k l) :
    (D.porch y hs 0 v k l).hom = shut _ _ := by
  change D.tuneOut y hs v k l 0 ≫ _ = _
  rw [tuneOut_zero, Category.id_comp]
  rfl

@[reassoc] theorem carry_perform (j : (D.rate p).Trip s t c a d b)
    (hs : Here C s.val.face) (ht : Here C t.val.face) :
    (D.hatch y hs j.src).hom ≫ (D.perform y).carry j.le c a d b =

      (payQ C).map (D.eMap y j ht) ≫ (D.hatch y ht j.dst).hom := by
  dsimp only [carry, perform, hatch]
  rw [dite_eq_left (And.intro ht j), Iso.hom_inv_id_assoc]

@[reassoc] theorem expand_perform (hs : Here C s.val.face) (high : (D.rate p).High s c a)
    (h : k ≤ -a v) (l) :
    (D.hatch y hs high).hom ≫ (D.perform y).expand s c a v k l h =
      (payQ C).map (D.ebMap y high h l) ≫ (D.porch y hs c v k l).hom := by
  dsimp only [expand, perform, hatch, porch]
  rw [dite_eq_left (And.intro hs high), Iso.hom_inv_id_assoc]

@[reassoc] theorem see_perform (hs : Here C s.val.face) (high : (D.rate p).High s c a) (I) :
    (D.hatch y hs high).hom ≫ (D.perform y).see s c a I =
      D.see Y (D.star s) (D.slab s.val.root I) (D.cut s.val.root c) (D.wideHigh y high) := by
  dsimp only [View.see, perform, hatch]
  rw [dite_eq_left (And.intro hs high), Iso.hom_inv_id_assoc]


@[reassoc] theorem scroll_perform (j : (D.rate p).Cost s t v k l k' l')
    (hs : Here C s.val.face) (ht : Here C t.val.face) (can : s.val.CanSwitch t.val c d) :
    (D.porch y hs c v k l).hom ≫ (D.perform y).scroll j.le v k l k' l' =
      (payQ C).map (D.bMap y j ht can) ≫ (D.porch y ht d v k' l').hom := by
  dsimp only [scroll, perform, porch, enterB]
  erw [Iso.trans_hom, asIso_hom, dite_eq_left (And.intro ht j), Category.assoc, Iso.hom_inv_id_assoc,
    tuneOut_record_assoc, D.record_eq y j ht can, Category.assoc]
  rfl

theorem carry_zero (st : s ≤ t) (h : ¬(D.rate p).Trip s t c a d b) :
    (D.perform y).carry st c a d b = 0 := by
  dsimp only [carry,perform]; rw [dite_eq_right (fun e ↦ h e.2)]

theorem scroll_zero (st : s ≤ t) (h : ¬(D.rate p).Cost s t v k l k' l') :
    (D.perform y).scroll st v k l k' l' = 0 := by
  dsimp only [scroll,perform]; rw [dite_eq_right (fun e ↦ h e.2)]

end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
