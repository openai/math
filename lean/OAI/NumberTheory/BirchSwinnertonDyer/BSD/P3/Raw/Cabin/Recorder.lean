module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Decoder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Aperture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Retune
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Radiate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Restriction

/-!
# Implementing the decoder

The camera matches captions when high, including the rectangle
with the wiring. Here we transfer these formulas to the decoder level,
producing also the decoder itself.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw.Cabin
open P2 P4

variable {C : Context} {b : Cabin C} {D E : Sheet C} {a : Spokes}

/-! Rectangle. -/

namespace Room
variable (h : b.Room D) (M : FAb)

/-- Camera recording of the rectangular caption. -/
def recordW : b.val M (b.cover D) ≅ (C.R.eval.obj M.obj).obj D.lamp :=
  b.camera.iso h.caption _

def imageW : b.val M (b.cover D) ≅ D.W.obj M.obj :=
  h.recordW M ≪≫ (D.litAt _).symm

@[reassoc]
lemma imageW_lit :
    (h.imageW M).hom ≫ (D.litAt M.obj).hom =
      (h.recordW M).hom := by
  rw [imageW, Iso.trans_hom, Iso.symm_hom, Category.assoc,Iso.inv_hom_id,Category.comp_id]

@[reassoc]
lemma imageW_coeff {M N : FAb} (f : M ⟶ N) :
    (h.imageW M).hom ≫ D.W.map f.hom =
      (b.cover D).map (b.change f) ≫ (h.imageW N).hom := by
  rw [← cancel_mono (D.litAt N.obj).hom, Category.assoc, Sheet.lit_natural,
    imageW_lit_assoc, Category.assoc,imageW_lit]
  exact (b.camera.coeff _ _).symm

@[reassoc]
lemma imageW_increase (h' : b.Room E) (d : D ≤ E) :
    (h.imageW M).hom ≫ (Sheet.inc d).app _ =
      b.res M (b.cover_mono d) ≫ (h'.imageW M).hom := by
  rw [← cancel_mono (E.litAt M.obj).hom, Category.assoc, Sheet.inc_litAt,
    imageW_lit_assoc, Category.assoc,imageW_lit, Sheet.spread_res]
  exact (b.camera.res h.caption h'.caption (b.cover_mono d) _).symm

end Room

namespace Covers
variable (h : b.Covers D a) (M : FAb)

/-! Captions of bands and high poles. -/

def recordB (v k l) : b.val M (b.slice D a v k l) ≅
    (C.R.eval.obj M.obj).obj (((D.source a).band v).B k l) :=
  b.camera.iso (h.shot.captionB ..) _

def imageB (v k l) : b.val M (b.slice D a v k l) ≅ ((D.wide a M).band v).B k l :=
  h.recordB M v k l ≪≫ (D.evalB a M v k l).symm

@[reassoc]
lemma imageB_eval (v k l) :
    (h.imageB M v k l).hom ≫ (D.evalB a M v k l).hom = (h.recordB M v k l).hom := by
  rw [imageB, Iso.trans_hom, Iso.symm_hom, Category.assoc,Iso.inv_hom_id,Category.comp_id]

@[reassoc]
lemma imageB_coeff {M N : FAb} (f : M ⟶ N) (v k l) :
    (h.imageB M v k l).hom ≫ ((D.coeff a f).localMap v).app
        ((D.coeff_fits a f v).refl k) ((D.coeff_fits a f v).refl l) =
      (b.slice D a v k l).map (b.change f) ≫ (h.imageB N v k l).hom := by
  rw [← cancel_mono (D.evalB a N v k l).hom, Category.assoc, Sheet.coeff_evalB,
    imageB_eval_assoc,Category.assoc,imageB_eval]
  exact (b.camera.coeff (h.shot.captionB ..) f.hom).symm

variable {p q : Ceiling}

def recordE (hp : (D.source a).High p) : b.val M (b.upper D a p) ≅
    (C.R.eval.obj M.obj).obj ((D.source a).E p) :=
  b.camera.iso (h.shot.captionE hp) _

/-- Identifying slot sections at a high top. -/
def imageE (hp : (D.wide a M).High p) :
    b.val M (b.upper D a p) ≅ (D.wide a M).E p :=
  h.recordE M ((D.high_iff _ _ _).mp hp) ≪≫ (D.evalE a M p).symm

@[reassoc]
lemma imageE_eval (hp : (D.wide a M).High p) :
    (h.imageE M hp).hom ≫ (D.evalE a M p).hom =
      (h.recordE M ((D.high_iff _ _ _).mp hp)).hom := by
  rw [imageE, Iso.trans_hom, Iso.symm_hom, Category.assoc,Iso.inv_hom_id,Category.comp_id]

@[reassoc]
lemma imageE_coeff {M N : FAb} (f : M ⟶ N) (hp : (D.source a).High p) :
    (h.imageE M ((D.high_iff _ _ _).mpr hp)).hom ≫
      (D.coeff a f).onE ((D.high_iff _ _ _).mpr hp) ((D.high_iff _ _ _).mpr hp)
        ((D.coeff_fits a f).refl p) =
      (b.upper D a p).map (b.change f) ≫ (h.imageE N ((D.high_iff _ _ _).mpr hp)).hom := by
  rw [← cancel_mono (D.evalE a N p).hom, Category.assoc, Sheet.coeff_evalE _ _ _ hp,
    imageE_eval_assoc,Category.assoc,imageE_eval]
  exact (b.camera.coeff (h.shot.captionE hp) f.hom).symm

include h in
private lemma incSource (hp : (D.source a).High p) (l : p ≤ q) :
    (D.source a).inc hp l = (h.shot.wire.dressE p).res (h.shot.wire.dressE q) := by
  have v := h.shot.valid.wire
  have e := v.res_onE v (.refl _) hp (hp.mono l) l
  rw [Wide.Hom.congr_onE v.res_id, Wide.Hom.onE_id] at e
  exact e

@[reassoc]
lemma imageE_inc (hp : (D.wide a M).High p) (l : p ≤ q) :
    (h.imageE M hp).hom ≫ (D.wide a M).inc hp l =
      b.res M (b.upper_mono _ _ l) ≫ (h.imageE M (hp.mono l)).hom := by
  rw [← cancel_mono (D.evalE a M q).hom,Category.assoc,Sheet.inc_evalE,imageE_eval_assoc,
    Category.assoc,imageE_eval, h.incSource]
  exact (b.camera.res _ _ _ _).symm

/-! Transmission at all poles. -/

lemma exists_transmit (p) :
    ∃ f : b.val M (b.upper D a p) ⟶ (D.wide a M).total,
      ∀ (q) (hq : (D.wide a M).High q) (l : p ≤ q),
        f = b.res M (b.upper_mono _ _ l) ≫
          (h.imageE M hq).hom ≫ (D.wide a M).intoTotal hq := by
  obtain ⟨r,hr,l⟩ := (D.wide a M).exists_high_ge p
  refine ⟨b.res M (b.upper_mono _ _ l) ≫
    (h.imageE M hr).hom ≫ (D.wide a M).intoTotal hr, fun q hq _ => ?_⟩
  rw [← Wide.inc_intoTotal _ hr (le_sup_left (b := q)),imageE_inc_assoc,
      ← Wide.inc_intoTotal _ hq (le_sup_right (a := r)),imageE_inc_assoc,
      Folio.Sends.res_comp_assoc,Folio.Sends.res_comp_assoc]

def transmitTo (p) : b.val M (b.upper D a p) ⟶ (D.wide a M).total :=
  (h.exists_transmit M p).choose

end Covers

variable (b)

/-- Explicit decoder. -/
def recorder : b.Decoder where
  rectangle h := h.imageW
  transmit h := h.transmitTo
  window h := h.imageB

end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
