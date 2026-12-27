module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Capacity

/-!
# Finite cyclic tests (length in bits)

A fixed normalization across moduli. The rectangle sheet and its
privacy cuts.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Box P3 CoeffMod Log SharedCat Probe Probe.Stone

variable (R : Realization) (m : ℕ) [NeZero m]

/-- Use base 2 independent of modulus. -/
@[expose, instance_reducible]
def bitTest : Raw R.A ⥤ R.TestCat 2 :=
  R.toTest 2 (R.eval.obj (cyc m)) (R.eval_finite _)

instance : (R.bitTest m).Additive := by unfold bitTest; infer_instance

theorem bitTest_eq : R.bitTest m = R.test m ⋙ R.testChange m 2 := rfl

theorem bitTest_in : R.bitTest m ⋙ R.testIn 2 = R.eval.obj (cyc m) := rfl

theorem bitTest_obj (X : Raw R.A) :
    ((R.bitTest m).obj X).obj = (R.eval.obj (cyc m)).obj X := rfl

theorem bitTest_map {X Y : Raw R.A} (f : X ⟶ Y) :
    ((R.bitTest m).map f).hom = (R.eval.obj (cyc m)).map f := rfl

/-- Bits per cyclic scalar. -/
@[expose] def bits (m : ℕ) := Real.log m / testLog 2

theorem bits_nonneg : 0 ≤ bits m :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)))
    (testLog_pos _).le

omit [NeZero m] in
theorem bits_pos (h : 1 < m) : 0 < bits m :=
  div_pos (Real.log_pos (by exact_mod_cast h)) (testLog_pos _)

theorem len_bitTest_rect (D : R.Rect) :
    len ((R.bitTest m).obj (R.rectW.obj D)) = D.volume * bits m := by
  have h : 0 ≤ Real.log m :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))
  rw [R.test_len]
  change (elen ((R.Wire D).obj (cyc m))).toReal / _ = _
  rw [R.elen_wire,
    show Nat.card (cyc m) = m from Nat.card_zmod m,
    ENNReal.toReal_ofReal (mul_nonneg (volume_nonneg _) h), bits, mul_div_assoc]

variable {n : ℕ} [NeZero n]

/-- Coefficient change. -/
@[expose] def bitChange (f : cyc m ⟶ cyc n) : R.bitTest m ⟶ R.bitTest n where
  app X := ⟨(R.eval.map f).app X⟩
  naturality _ _ g := TestCat.hom_ext ((R.eval.map f).naturality g)

lemma bitChange_hom (f : cyc m ⟶ cyc n) (X) :
    ((R.bitChange m f).app X).hom = (R.eval.map f).app X := rfl

variable {D E : R.Rect}

/-- Evaluation into the ambient label classes. -/
@[expose]
def bitEmbed (D : R.Rect) :
    ((R.bitTest m).obj (R.rectW.obj D)).obj ⟶ R.q.up.W (cyc m) :=
  (R.evalRect (cyc m) D).hom ≫ R.embed D (cyc m)

instance (D) : Mono (R.bitEmbed m D) := by unfold bitEmbed; infer_instance

@[reassoc]
lemma inc_bitEmbed (h : D ≤ E) :
    ((R.bitTest m).map (inc R.rectW h)).hom ≫ R.bitEmbed m E = R.bitEmbed m D := by
  rw [bitEmbed, bitTest_map, R.evalRect_inc_assoc, Box.inc, R.labelDiagram_embed]; rfl

@[reassoc]
lemma bitChange_bitEmbed (D) (f : cyc m ⟶ cyc n) :
    ((R.bitChange m f).app (R.rectW.obj D)).hom ≫ R.bitEmbed n D =
    R.bitEmbed m D ≫ R.q.up.push f.hom.toAddMonoidHom := by
  rw [bitChange_hom, bitEmbed, R.evalRect_natural_assoc, R.label_embed, bitEmbed, Category.assoc]

open Subobject

theorem image_bitEmbed (D) :
    imageSubobject (R.bitEmbed m D) = R.labels D (cyc m) := by
  rw [bitEmbed, ← push_top, push_comp, push_top, image_eq_top_iff.mpr (by infer_instance),
    push_top, imageSubobject_mono]
  exact mk_arrow _

/-- A cut as an ambient label group. -/
@[expose]
def bitPut (X : Subobject ((R.bitTest m).obj (R.rectW.obj D))) :=
  (R.ambient X).push (R.bitEmbed m D)

lemma bitPut_injective (D) : Function.Injective (R.bitPut m (D := D)) :=
  (push_injective _).comp R.ambient.injective

lemma bitPut_le_iff {X Y : Subobject ((R.bitTest m).obj (R.rectW.obj D))} :
    R.bitPut m X ≤ R.bitPut m Y ↔ X ≤ Y := by simp [bitPut, push_le_push_iff]

lemma bitPut_inf (X Y : Subobject ((R.bitTest m).obj (R.rectW.obj D))) :
    R.bitPut m (X ⊓ Y) = R.bitPut m X ⊓ R.bitPut m Y := by rw [bitPut, map_inf, push_inf]; rfl

lemma bitPut_sup (X Y : Subobject ((R.bitTest m).obj (R.rectW.obj D))) :
    R.bitPut m (X ⊔ Y) = R.bitPut m X ⊔ R.bitPut m Y := by rw [bitPut, map_sup, push_sup]; rfl

lemma bitPut_top (D) : R.bitPut m (D := D) ⊤ = R.labels D (cyc m) := by
  rw [bitPut, TopHomClass.map_top, push_top, image_bitEmbed]

lemma bitPut_bot (D) : R.bitPut m (D := D) ⊥ = ⊥ := by simp [bitPut]

lemma size_bitPut (X : Subobject ((R.bitTest m).obj (R.rectW.obj D))) :
    size X = (esize (R.bitPut m X)).toReal / testLog 2 := by
  rw [bitPut, esize_push_of_mono, R.test_size X]

lemma bitPut_push (h : D ≤ E) (X : Subobject ((R.bitTest m).obj (R.rectW.obj D))) :
    R.bitPut m (X.push ((R.bitTest m).map (inc R.rectW h))) = R.bitPut m X := by
  rw [bitPut, ambient_push, ← push_comp, inc_bitEmbed]; rfl

lemma bitPut_image (h : D ≤ E) :
    R.bitPut m (imageSubobject ((R.bitTest m).map (inc R.rectW h))) = R.labels D (cyc m) := by
  rw [← push_top, bitPut_push, bitPut_top]

/-- Cut obtained from a field. -/
@[expose]
def bitField (D) (a : R.B.Privacy) :
    Subobject ((R.bitTest m).obj (R.rectW.obj D)) :=
  R.ambient.symm ((a.up.group R.q.up (cyc m)).pull (R.bitEmbed m D))

lemma bitPut_field {a : R.B.Privacy} (h : a ≤ R.rect D) :
    R.bitPut m (R.bitField m D a) = a.up.group R.q.up (cyc m) := by
  rw [bitPut, bitField, OrderIso.apply_symm_apply, push_pull, image_bitEmbed]
  exact inf_eq_right.mpr (Privacy.group_mono (Privacy.up_mono h))

lemma bitField_rect (D) : R.bitField m D (R.rect D) = ⊤ := by
  apply R.bitPut_injective
  rw [bitPut_field _ _ le_rfl, bitPut_top]

lemma bitField_mono (D) : Monotone (R.bitField m D) :=
  fun _ _ h => R.ambient.symm.monotone (pull_mono _ (Privacy.group_mono (Privacy.up_mono h)))

lemma size_bitField {a : R.B.Privacy} (h : a ≤ R.rect D) {w} (hw : a.Width R.q w) :
    size (R.bitField m D a) = w * bits m := by
  have hm : 0 ≤ Real.log m :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))
  rw [size_bitPut, R.bitPut_field m h, hw.up.esize_group,
    show Nat.card (cyc m) = m from Nat.card_zmod m,
    ENNReal.toReal_ofReal (mul_nonneg hw.nonneg hm), bits, mul_div_assoc]

lemma bitField_inf (D) (a : R.B.Privacy) {b : R.B.Privacy} (h : R.q ≤ b) :
    R.bitField m D (a ⊓ b) = R.bitField m D a ⊓ R.bitField m D b := by
  rw [bitField, Privacy.up_inf, Privacy.group_inf (Privacy.up_mono h), pull_inf, map_inf]; rfl

lemma bitField_crop (D) (a : R.B.Privacy) :
    R.bitField m D (R.rect D ⊓ a) = R.bitField m D a := by
  rw [inf_comm, bitField_inf _ _ _ _ (R.q_le_rect D), bitField_rect, inf_top_eq]

lemma pull_bitField (h : D ≤ E) (a : R.B.Privacy) :
    (R.bitField m E a).pull ((R.bitTest m).map (inc R.rectW h)) = R.bitField m D a := by
  apply R.ambient.injective
  rw [ambient_pull, bitField, bitField, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply,
    ← Subobject.pull_comp, inc_bitEmbed]

lemma push_bitField (h : D ≤ E) {a : R.B.Privacy} (ha : a ≤ R.rect D) :
    (R.bitField m D a).push ((R.bitTest m).map (inc R.rectW h)) = R.bitField m E a := by
  apply R.bitPut_injective
  rw [bitPut_push, R.bitPut_field m ha, R.bitPut_field m (ha.trans (R.rect_mono h))]

lemma bitField_inc (h : D ≤ E) :
    R.bitField m E (R.rect D) = imageSubobject ((R.bitTest m).map (inc R.rectW h)) := by
  rw [← R.push_bitField m h le_rfl, bitField_rect, push_top]

/-- The sheet of tested rectangles. -/
@[expose, instance_reducible]
def bitSheet : Sheet R.Rect (R.TestCat 2) where
  toFunctor := R.rectW ⋙ R.bitTest m
  mono f := by
    have := mono_of_mono_fac (R.inc_bitEmbed m f.le)
    exact (TestCat.mono_hom _).mp this
  inf_cut {D E _} h h' := by
    simp only [Functor.comp_map]
    change imageSubobject ((R.bitTest m).map (inc R.rectW h)) ⊓
      imageSubobject ((R.bitTest m).map (inc R.rectW h')) =
      imageSubobject ((R.bitTest m).map (inc R.rectW (inf_le_of_left_le h (b := E))))
    rw [← bitField_inc, ← bitField_inc, ← bitField_inc, rect_inf, bitField_inf _ _ _ _ (R.q_le_rect E)]

lemma bitSheet_cut (h : D ≤ E) : (R.bitSheet m).cut h = R.bitField m E (R.rect D) :=
  (R.bitField_inc m h).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
