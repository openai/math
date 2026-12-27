module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Dial

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Rect Shore Log
variable {R : P2.Realization} {r : Radii} {X : ℤ → Shore R}

@[expose] public section
/-- A depth-zero gauge for given slots. -/
structure Jacket (A : Slots (Hall R)) where
  core : Slots (Raw R.W.Λ)
  laneIso (n : ℤ) : (small R).obj (core.lane n) ≅ A.lane n

namespace Jacket
variable {A : Slots (Hall R)} (J : Jacket A)

abbrev coat := J.core.image (small R)

def termIso (i) : J.coat.term i ≅ A.term i where
  hom := J.coat.dia A (fun n => (J.laneIso n).hom) i
  inv := A.dia J.coat (fun n => (J.laneIso n).inv) i
  hom_inv_id := by rw [Slots.dia_dia]; simp [Slots.dia_id]
  inv_hom_id := by rw [Slots.dia_dia]; simp [Slots.dia_id]

structure Good : Prop where
  core : J.core.CoreLaw R.W.tameΛ
  lane : ChargedLo 0 (fun n => (J.laneIso n).hom)
  lane_inv : ChargedLo 0 (fun n => (J.laneIso n).inv)

lemma termIso_hom (i) :
    (J.termIso i).hom = J.coat.dia A (fun n => (J.laneIso n).hom) i := rfl

lemma termIso_inv (i) :
    (J.termIso i).inv = A.dia J.coat (fun n => (J.laneIso n).inv) i := rfl

variable {J}

lemma Good.easy (h : J.Good) : EasySlots J.coat := h.core.easy _
lemma Good.int (h : J.Good) : IntSlots J.coat := h.core.int _
lemma Good.term (h : J.Good) (ha : EasySlots A) : ChargedLo 0 (fun i => (J.termIso i).hom) :=
  (h.easy.dia ha h.lane).congr (fun i => (J.termIso_hom i).symm)
lemma Good.term_inv (h : J.Good) (ha : EasySlots A) : ChargedLo 0 (fun i => (J.termIso i).inv) :=
  (ha.dia h.easy h.lane_inv).congr (fun i => (J.termIso_inv i).symm)

end Jacket

/-- Change rightmost leg only. -/
@[simps -isSimp]
def restage {C : Type*} [Category C] [Preadditive C] {A B D E : C}
    (s : SumFrame A B D) (j : E ≅ B) : SumFrame A E D where
  fst := s.fst
  inl := s.inl
  snd := s.snd ≫ j.inv
  inr := j.hom ≫ s.inr
  inl_fst := s.inl_fst
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := by simp
  total := by simp

structure Envelope (L : Loom r X) (p : Profile) where
  step {s t : ℝ} (h : s ≤ t) : Jacket (strips X s t)
  trim {t : ℝ} (h : r.ν ≤ t) : Jacket (L.stack.slot t)

namespace Envelope

variable {L : Loom r X} {p : Profile} (E : Envelope L p)
  {s t : ℝ}

/-- The same Γ-stage with the step gauge. -/
def rig (h : s ≤ t) : Layers (waves X s p) (E.step h).coat (waves X t p) where
  lane n := restage ((L.rig h p).lane n) ((E.step h).laneIso n)

/-- The same hem with the step and trim gauges. -/
def hem (h : r.ν ≤ t) (n) :
    SumFrame (L.cuff.lamp n) ((E.step h).coat.lane n) ((E.trim h).coat.lane n) :=
  (restage (L.cuff.hem t n) ((E.step h).laneIso n)).changePt
    ((E.trim h).laneIso n).symm

structure Good : Prop where
  step {s t : ℝ} (h : s ≤ t) : (E.step h).Good
  trim {t : ℝ} (h : r.ν ≤ t) : (E.trim h).Good
  int_rig {s t : ℝ} (h : s ≤ t) (n) : IntFrame ((E.rig h).lane n)
  int_hem {t : ℝ} (h : r.ν ≤ t) (n) : IntFrame (E.hem h n)

end Envelope

/-! ## Arithmetic compact stages -/

section
variable {x y z w : ℤ → Hall R} {s : ∀ n, SumFrame (x n) (y n) (z n)}

lemma EasyFrameAt.restage' (h : EasyFrame s) {j : ∀ n, w n ≅ y n}
    (f : ChargedLo 0 (fun n => (j n).hom)) (g : ChargedLo 0 (fun n => (j n).inv)) :
    EasyFrame (fun n => restage (s n) (j n)) :=
  ⟨h.fst,h.snd.then0 g,h.inl,f.then0 h.inr⟩

lemma EasyFrameAt.revisePt (h : EasyFrame s) {j : ∀ n, w n ≅ z n}
    (f : ChargedLo 0 (fun n => (j n).hom)) (g : ChargedLo 0 (fun n => (j n).inv)) :
    EasyFrame (fun n => (s n).changePt (j n).symm) :=
  ⟨f.then0 h.fst,f.then0 h.snd,h.inl.then0 g,h.inr.then0 g⟩
end

section
variable {x y z : ℤ → Raw R.W.Λ} {s : ∀ n, SumFrame (x n) (y n) (z n)}

lemma GoodFrame.easy (h : GoodFrame R.W.tameΛ.integral intParam s) :
    EasyFrame (fun n => (s n).image (small R)) :=
  ⟨.core_i h.pt h.left h.fst,
    .core_i h.pt h.right h.snd,
    .core_i h.left h.pt h.inl,
    .core_i h.right h.pt h.inr⟩

lemma GoodFrame.int (h : GoodFrame R.W.tameΛ.integral intParam s) (n) :
    IntFrame ((s n).image (small R)) :=
  .mk'
    (.core _ (h.pt.2 n) (h.left.2 n) (h.fst.2 n))
    (.core _ (h.pt.2 n) (h.right.2 n) (h.snd.2 n))
    (.core _ (h.left.2 n) (h.pt.2 n) (h.inl.2 n))
    (.core _ (h.right.2 n) (h.pt.2 n) (h.inr.2 n))
end

lemma Loom.easy_hem (L : Loom r X) (t) : EasyFrame (L.cuff.hem t) :=
  (L.core.hem t).easy

namespace Envelope

variable {L : Loom r X} {p : Profile} (E : Envelope L p) {s t : ℝ}

section
variable (h : s ≤ t)

lemma rig_inl (n) : ((E.rig h).lane n).inl = ((L.rig h p).lane n).inl := rfl

lemma rig_snd (n) :
    ((E.rig h).lane n).snd =
      ((L.rig h p).lane n).snd ≫ ((E.step h).laneIso n).inv :=
  rfl

lemma rig_seat_inl (i) :
    ((E.rig h).seat i).inl = accrue X h (.refl p) i := rfl

lemma rig_seat_snd (i) :
    ((E.rig h).seat i).snd = L.see s t t p i ≫ ((E.step h).termIso i).inv := by
  rw [← L.rig_seat_snd h, Jacket.termIso_inv, Layers.seat_snd, Layers.seat_snd, Slots.dia_dia]
  rfl
end

section
variable (h : r.ν ≤ t)

lemma hem_fst (n) :
    (E.hem h n).fst = ((E.trim h).laneIso n).hom ≫ (L.cuff.hem t n).fst :=
  rfl

lemma hem_snd (n) :
    (E.hem h n).snd = ((E.trim h).laneIso n).hom ≫
      (L.cuff.hem t n).snd ≫ ((E.step h).laneIso n).inv :=
  rfl

lemma hem_inl (n) :
    (E.hem h n).inl = (L.cuff.hem t n).inl ≫ ((E.trim h).laneIso n).inv :=
  rfl

lemma hem_inr (n) :
    (E.hem h n).inr = ((E.step h).laneIso n).hom ≫
      (L.cuff.hem t n).inr ≫ ((E.trim h).laneIso n).inv :=
  assoc ..
end

namespace Good

variable {E} (c : E.Good)
include c

lemma easy_hem (h : r.ν ≤ t) : EasyFrame (E.hem h) :=
  ((L.easy_hem t).restage' (c.step h).lane (c.step h).lane_inv).revisePt
    (c.trim h).lane (c.trim h).lane_inv

lemma whole_lie (h : r.ν ≤ t) :
    Whole ((L.stack.lie t).hom ≫ ((E.trim h).laneIso 0).inv) :=
  (c.int_hem h 0).winl

lemma whole_lie_inv (h : r.ν ≤ t) :
    Whole (((E.trim h).laneIso 0).hom ≫ (L.stack.lie t).inv) :=
  (c.int_hem h 0).wfst

lemma int_rig_seat (h : s ≤ t) (i) : IntFrame ((E.rig h).seat i) :=
  (int_waves X s p).seat (c.step h).int (int_waves X t p) _ (c.int_rig h) i

variable (hx : Weather X) (hp : Profile.Tidy p)
include hx hp

lemma easy_rig (h : s ≤ t) : EasyFrame (E.rig h).lane :=
  (L.easy_rig hx h hp).restage' (c.step h).lane (c.step h).lane_inv

lemma easy_rig_seat (h : s ≤ t) : EasyFrame (E.rig h).seat :=
  (hx.waves s hp).easy.seat (c.step h).easy (hx.waves t hp).easy _ (c.easy_rig hx hp h)

end Good
end Envelope
end

/-! ## Concentrate a projector on a core -/

/-- A factorization of the second projector via a core object. We will use
it in the case where both factors are whole (though we do *not* need this
for the two legs to and from the second summand). -/
structure Foldout {x y z : Hall R} (s : SumFrame x y z) where
  pad : Raw R.W.Λ
  project : z ⟶ (small R).obj pad
  includePad : (small R).obj pad ⟶ z
  factor : project ≫ includePad = s.snd ≫ s.inr

namespace Foldout
variable {x y z : Hall R} {s : SumFrame x y z} (F : Foldout s)

def up : y ⟶ (small R).obj F.pad := s.inr ≫ F.project
def down : (small R).obj F.pad ⟶ y := F.includePad ≫ s.snd

@[reassoc] lemma up_down : F.up ≫ F.down = 𝟙 _ := by
  rw [up, down, assoc, ← assoc F.project, factor]
  simp

def idem : F.pad ⟶ F.pad :=
  (small R).preimage (F.down ≫ F.up)

lemma map_idem : (small R).map F.idem = F.down ≫ F.up :=
  (small R).map_preimage _

lemma idem_idem : F.idem ≫ F.idem = F.idem := by
  apply (small R).map_injective
  rw [Functor.map_comp,map_idem,assoc,up_down_assoc]

abbrev folded := (Raw.pack _).im F.idem F.idem_idem
abbrev incl := (small R).map ((Raw.pack _).incl F.idem F.idem_idem)
abbrev proj := (small R).map ((Raw.pack _).proj F.idem F.idem_idem)

@[reassoc] lemma incl_proj : F.incl ≫ F.proj = 𝟙 _ := by
  rw [incl,proj,← Functor.map_comp,Pack.incl_proj,CategoryTheory.Functor.map_id]

@[reassoc] lemma proj_incl : F.proj ≫ F.incl = F.down ≫ F.up := by
  rw [proj,incl,← Functor.map_comp,Pack.proj_incl,map_idem]

def iso : (small R).obj F.folded ≅ y where
  hom := F.incl ≫ F.down
  inv := F.up ≫ F.proj
  hom_inv_id := by rw [assoc, ← proj_incl_assoc, incl_proj, comp_id, incl_proj]
  inv_hom_id := by rw [assoc, proj_incl_assoc, up_down, comp_id, up_down]

lemma snd_inv : s.snd ≫ F.iso.inv = (F.project ≫ F.includePad) ≫ F.project ≫ F.proj := by
  rw [F.factor,assoc, ← assoc s.inr]
  rfl

lemma hom_inr : F.iso.hom ≫ s.inr = F.incl ≫ F.includePad ≫ F.project ≫ F.includePad := by
  rw [F.factor,← assoc,← assoc]
  change (_ ≫ _ ≫ _) ≫ _ = _
  rw [← assoc F.incl]

end Foldout

section
variable {x y z : ℤ → Hall R} {s : ∀ n, SumFrame (x n) (y n) (z n)}
  {F : ∀ n, Foldout (s n)}

structure Foldout.Good (F : ∀ n, Foldout (s n)) : Prop where
  easy : EasyFrame s
  project : ChargedLo 0 (fun n => (F n).project)
  includePad : ChargedLo 0 (fun n => (F n).includePad)
  wholeProject (n) : Whole (F n).project
  wholeIncludePad (n) : Whole (F n).includePad

namespace Foldout.Good

variable (h : Foldout.Good F)
include h

lemma pad : R.W.tameΛ.integral.GoodObj intParam (fun n => (F n).pad) :=
  h.project.target.reflect_core

lemma up : ChargedLo 0 (fun n => (F n).up) :=
  h.easy.inr.then0 h.project
lemma down : ChargedLo 0 (fun n => (F n).down) :=
  h.includePad.then0 h.easy.snd

lemma idem : R.W.tameΛ.integral.GoodMap intParam (fun n => (F n).idem) := by
  have c : ChargedLo 0 (fun n => (small R).map (F n).idem) :=
    (h.down.then0 h.up).congr fun _ => (map_idem _).symm
  refine ⟨c.reflect_core.1,fun n => ?_⟩
  have p : Whole ((small R).map (F n).idem) := by
    rw [map_idem,Foldout.down,Foldout.up,assoc,← assoc (s n).snd,← (F n).factor]
    exact (h.wholeIncludePad n).comp
      (((h.wholeProject n).comp (h.wholeIncludePad n)).comp (h.wholeProject n))
  exact p.integral () ()

open TameSys
lemma folded : R.W.tameΛ.integral.GoodObj intParam (fun n => (F n).folded) :=
  Packs.im _ h.pad h.idem

lemma int_incl :
    R.W.tameΛ.integral.GoodMap intParam (fun n => (Raw.pack _).incl _ (F n).idem_idem) :=
  Packs.incl _ h.pad h.idem

lemma int_proj :
    R.W.tameΛ.integral.GoodMap intParam (fun n => (Raw.pack _).proj _ (F n).idem_idem) :=
  Packs.proj _ h.pad h.idem

lemma incl : ChargedLo 0 (fun n => (F n).incl) :=
  .core_i h.folded h.pad h.int_incl

lemma proj : ChargedLo 0 (fun n => (F n).proj) :=
  .core_i h.pad h.folded h.int_proj

lemma iso_hom : ChargedLo 0 (fun n => (F n).iso.hom) :=
  h.incl.then0 h.down
lemma iso_inv : ChargedLo 0 (fun n => (F n).iso.inv) :=
  h.up.then0 h.proj

lemma whole_incl (n) : Whole (F n).incl :=
  Whole.core _ (h.folded.2 n) (h.pad.2 n) (h.int_incl.2 n)
lemma whole_proj (n) : Whole (F n).proj :=
  Whole.core _ (h.pad.2 n) (h.folded.2 n) (h.int_proj.2 n)

lemma int_restage (n)
    (hf : Whole (s n).fst) (hi : Whole (s n).inl) :
    IntFrame (restage (s n) (F n).iso) := by
  refine .mk' hf ?_ hi ?_
  · rw [restage_snd,(F n).snd_inv]
    exact ((h.wholeProject n).comp (h.wholeIncludePad n)).comp
      ((h.wholeProject n).comp (h.whole_proj n))
  · rw [restage_inr,(F n).hom_inr]
    exact (h.whole_incl n).comp <| (h.wholeIncludePad n).comp <|
      (h.wholeProject n).comp (h.wholeIncludePad n)

end Foldout.Good
end

/-! ## Factor via a padded chamber -/

namespace Chamber

abbrev widen (R : P2.Realization) := RCat.up R.W.tameA (Regime.L_le .H)
abbrev cabinA (R : P2.Realization) := RCat.core R.W.tameA .H

variable (Y : Shore R) (s t : ℝ) (a : Caps)

abbrev pad : Raw R.A := (Y.X t).E (Y.pad s t a)

def toPad :
    (widen R).obj (Y.Γ t a) ⟶ (cabinA R).obj (pad Y s t a) :=
  (Y.single.fleet.toPad (Raw.pack _) s t (.const _ a)).isRMap.toHom

def ofPad :
    (cabinA R).obj (pad Y s t a) ⟶ (widen R).obj (Y.Γ t a) :=
  (Y.single.fleet.padded (Raw.pack _) s t (.const _ a)).up.isRMap.toHom

variable {s t}

lemma factor (h : s ≤ t) :
    toPad Y s t a ≫ ofPad Y s t a =
    𝟙 _ - ((Y.pierBasis t a).inl ≫ (Y.pierBasis s a).fst) ≫
      (widen R).map (Y.raise h (.refl a)) := by
  have e := Y.toPad_padded (Raw.pack _) s t a
  rw [XTide.brake, Y.kick_eq (Raw.pack _) a h] at e
  rw [Y.raise_eq]
  exact byLiteral e

variable {Y}

def chart (A : Y.Chart) (h : s ≤ t) : Foldout (A.stage h a) where
  pad := R.W.extend.obj (pad Y s t a)
  project := (fogBase R).map (toPad Y s t a)
  includePad := (fogBase R).map (ofPad Y s t a)
  factor := by
    rw [← (fogBase R).map_comp, factor Y a h, (fogBase R).map_sub, (fogBase R).map_id,
      (fogBase R).map_comp]
    change 𝟙 _ - (A.stage h a).fst ≫ (A.stage h a).inl = _
    rw [sub_eq_iff_eq_add',SumFrame.total]
    rfl

end Chamber

namespace Loom

variable (L : Loom r X) {s t : ℝ} (h : s ≤ t) (p : Profile)

def foldout (n : ℤ) : Foldout ((L.rig h p).lane n) :=
  Chamber.chart (p n) (L.pilot n).chart h

lemma whole_rig_inl (n) : Whole ((L.rig h p).lane n).inl :=
  whole_fog ((X n).raise h (.refl _))
lemma whole_rig_fst (n) : Whole ((L.rig h p).lane n).fst :=
  whole_fogAt le_rfl (((X n).pierBasis t (p n)).inl ≫ ((X n).pierBasis s (p n)).fst)

variable {p}

lemma good_foldout (hx : Weather X) (hp : Profile.Tidy p) : Foldout.Good (L.foldout h p) where
  easy := L.easy_rig hx h hp
  project := .dry (R.W.extend_rembed.toRTransport.rwt (hx.fleet.toPad (Raw.pack _) s t hp))
  includePad := .dry (R.W.extend_rembed.toRTransport.rwt (hx.fleet.padded (Raw.pack _) s t hp).up)
  wholeProject n := whole_fogAt le_rfl (Chamber.toPad (X n) s t (p n))
  wholeIncludePad n := whole_fogAt le_rfl (Chamber.ofPad (X n) s t (p n))

end Loom

/-! ## Fitting the gauges -/

namespace Loom

def packed (x : ℤ → Raw R.W.Λ) : Slots (Raw R.W.Λ) where
  lane := x
  sum _ := Clamp.bin (Raw.pack _) _ _

lemma core_packed {x : ℤ → Raw R.W.Λ} (h : R.W.tameΛ.integral.GoodObj intParam x) :
    (packed x).CoreLaw R.W.tameΛ := by
  have g := Clamp.good (Raw.pack _) ((h.reindex _).mono (poly_minus 1)) h
  exact ⟨h,g.pt,g.fst,g.snd,g.inl,g.inr⟩

variable (L : Loom r X) (p : Profile) {s t : ℝ}

def fitStep (h : s ≤ t) : Jacket (strips X s t) where
  core := packed (fun n => (L.foldout h p n).folded)
  laneIso n := (L.foldout h p n).iso

variable {p}
lemma good_fitStep (hx : Weather X) (hp : Profile.Tidy p) (h : s ≤ t) : (L.fitStep p h).Good :=
  let c := L.good_foldout h hx hp
  ⟨core_packed c.folded,c.iso_hom,c.iso_inv⟩
end Loom

namespace Fit

section
variable {C : Type*} [Category C] [Preadditive C] {a b x y : C}

def tie (s : SumFrame a b x) (t : SumFrame a b y) : x ≅ y :=
  s.bin.iso t.bin

lemma changePt (s : SumFrame a b x) (t : SumFrame a b y) :
    t.changePt (tie s t).symm = s :=
  SumFrame.ext
    ((t.map_fst s.bin (𝟙 _) (𝟙 _)).trans (comp_id _))
    ((t.map_snd s.bin (𝟙 _) (𝟙 _)).trans (comp_id _))
end

lemma tie_price {a b x y : ℤ → Hall R}
    (s : ∀ n, SumFrame (a n) (b n) (x n)) (t : ∀ n, SumFrame (a n) (b n) (y n))
    (hs : EasyFrame s) (ht : EasyFrame t) :
    ChargedLo 0 (fun n => (tie (s n) (t n)).hom) ∧
    ChargedLo 0 (fun n => (tie (s n) (t n)).inv) :=
  ⟨hs.map ht (.id hs.left) (.id hs.right), ht.map hs (.id hs.left) (.id hs.right)⟩

variable (L : Loom r X) {t : ℝ} (K : Jacket (strips X r.ν t))

def old (n) :=
  restage (L.cuff.hem t n) (K.laneIso n)

abbrev tray (n) :=
  Clamp.bin (Raw.pack _) (L.socket n) (K.core.lane n)

def trim : Jacket (L.stack.slot t) where
  core := Loom.packed (fun n => (tray L K n).pt)
  laneIso n := tie ((tray L K n).fixed.image (small R)) (old L K n)

variable {K} (h : K.Good)
include h

lemma goodTray :
    GoodFrame R.W.tameΛ.integral intParam (fun n => (tray L K n).fixed) :=
  Clamp.good _ L.good_socket h.core.lane

lemma goodTrim : (trim L K).Good := by
  obtain ⟨g,g'⟩ := tie_price _ (old L K)
    (goodTray L h).easy ((L.easy_hem t).restage' h.lane h.lane_inv)
  exact ⟨Loom.core_packed (goodTray L h).pt,g,g'⟩

lemma int_change (n) :
    IntFrame ((old L K n).changePt ((trim L K).laneIso n).symm) := by
  rw [show ((old L K n).changePt ((trim L K).laneIso n).symm) =
      (tray L K n).fixed.image (small R) from changePt _ _]
  exact (goodTray L h).int n

end Fit

namespace Loom

variable (L : Loom r X)

def fitted (p : Profile) : Envelope L p where
  step := L.fitStep p
  trim h := Fit.trim L (L.fitStep p h)

lemma good_fitted {p} (hx : Weather X) (hp : Profile.Tidy p) : (L.fitted p).Good where
  step := L.good_fitStep hx hp
  trim h := Fit.goodTrim L (L.good_fitStep hx hp h)
  int_rig h n :=
    (L.good_foldout h hx hp).int_restage n (L.whole_rig_fst h p n) (L.whole_rig_inl h p n)
  int_hem h n := Fit.int_change L (L.good_fitStep hx hp h) n

end Loom

public section
namespace Loom

variable (L : Loom r X)

private opaque auxEnv (p : Profile) : {E : Envelope L p // Weather X → Profile.Tidy p → E.Good} :=
  ⟨L.fitted p,L.good_fitted⟩

/-- Our compact integral gauges for this profile. -/
def envelope (p : Profile) : Envelope L p := (L.auxEnv p).val

lemma good_envelope {p} (hx : Weather X) (hp : Profile.Tidy p) :
    (L.envelope p).Good :=
  (L.auxEnv p).property hx hp

end Loom
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec
