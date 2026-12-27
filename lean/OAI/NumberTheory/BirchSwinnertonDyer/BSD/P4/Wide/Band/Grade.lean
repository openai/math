module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Grade

/-!
# The band as depth gradation

Realization identifies the local band in arbitrary depth interval with the
corresponding depth-grade of the Laurent object, compatibly with band
morphisms. Conversely a map on Laurent objects compatible with the depth
filtration up to some toll comes from a band morphism.
-/

public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
namespace BSD.P4.Wide.Band

variable {C : Type u} [Category.{v} C] [Abelian C]
open Subobject

private lemma epi_iso {A B D : C} (f : A ⟶ B) (g : A ⟶ D) [Epi f] [Epi g]
    (h : kernelSubobject f = kernelSubobject g) :
    ∃ e : B ≅ D, f ≫ e.hom = g := by
  have fg : kernel.ι f ≫ g = 0 := by
    rw [← cancel_epi (kernelSubobjectIso f).hom,
      kernelSubobject_arrow_assoc, comp_zero, ← le_kernel_iff, h]
  have gf : kernel.ι g ≫ f = 0 := by
    rw [← cancel_epi (kernelSubobjectIso g).hom,
      kernelSubobject_arrow_assoc, comp_zero, ← le_kernel_iff, h]
  exact ⟨{
    hom := Abelian.epiDesc f g fg
    inv := Abelian.epiDesc g f gf
    hom_inv_id := by rw [← cancel_epi f]; simp
    inv_hom_id := by rw [← cancel_epi g]; simp
  }, Abelian.comp_epiDesc _ _ _⟩

variable [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
    (X : Band C)

def toDepth (d : ℝ) : X.J d ⟶ (X.depth d : C) :=
  factorThruImageSubobject (X.jetι d)

@[reassoc (attr := simp)] lemma toDepth_arrow (d : ℝ) :
    X.toDepth d ≫ (X.depth d).arrow = X.jetι d :=
  imageSubobject_arrow_comp _

instance (d : ℝ) : Epi (X.toDepth d) := by
  unfold toDepth depth; infer_instance

instance [AB5OfSize.{0,0} C] (d : ℝ) : IsIso (X.toDepth d) := by
  have : Mono (X.toDepth d ≫ (X.depth d).arrow) := by rw [toDepth_arrow]; infer_instance
  have := mono_of_mono (X.toDepth d) (X.depth d).arrow
  exact isIso_of_mono_of_epi _

/-- Jets surject onto the depth grade. -/
def toGrade (d e : ℝ) : X.J d ⟶ grade (X.depth e) (X.depth d) :=
  X.toDepth d ≫ gradeπ (X.depth e) (X.depth d)

instance (d e : ℝ) : Epi (X.toGrade d e) := by
  unfold toGrade; infer_instance

@[reassoc (attr := simp)] lemma toGrade_gradeι (d e : ℝ) :
    X.toGrade d e ≫ gradeι (X.depth e) (X.depth d) =
      X.jetι d ≫ (X.depth e).proj := by
  unfold toGrade
  rw [Category.assoc, gradeπ_gradeι, toDepth_arrow_assoc]

variable [AB5OfSize.{0,0} C] [Replete C]

private lemma grade_eq (d e : ℝ) :
    ∃ i : grade (X.depth e) (X.depth d) ≅ X.B d e,
      X.toGrade d e ≫ i.hom = X.jetπ d e := by
  apply epi_iso
  rw [toGrade, kernel_comp, kernel_gradeπ, ← pull_comp, ← pull_depth, toDepth_arrow]

def gradeIso (d e : ℝ) :
    grade (X.depth e) (X.depth d) ≅ X.B d e :=
  (X.grade_eq d e).choose

@[reassoc (attr := simp)] lemma toGrade_iso (d e : ℝ) :
    X.toGrade d e ≫ (X.gradeIso d e).hom = X.jetπ d e :=
  (X.grade_eq d e).choose_spec

/-- Canonical inclusion of the band into the depth quotient. -/
def toCut (d e : ℝ) : X.B d e ⟶ (X.depth e).quot :=
  (X.gradeIso d e).inv ≫ gradeι _ _

instance (d e : ℝ) : Mono (X.toCut d e) := by
  unfold toCut; infer_instance

@[reassoc (attr := simp)] lemma jetπ_toCut (d e : ℝ) :
    X.jetπ d e ≫ X.toCut d e = X.jetι d ≫ (X.depth e).proj := by
  rw [toCut, ← toGrade_iso, Category.assoc, Iso.hom_inv_id_assoc, toGrade_gradeι]

namespace Hom
variable {X Y : Band C} (m : X ⟶ Y)
variable {k k' l l' : ℝ}

section
omit [AB5OfSize.{0,0} C] [Replete C]

lemma push_depth (hk : m.Allows k k') :
    (X.depth k).push m.mapL ≤ Y.depth k' :=
  push_le_iff_le_pull.mpr (m.mapL_depth hk)

@[reassoc] lemma mapJ_toDepth (hk : m.Allows k k') :
    m.mapJ hk ≫ Y.toDepth k' =
      X.toDepth k ≫ subRestrict m.mapL (m.push_depth hk) := by
  rw [← cancel_mono (Y.depth k').arrow]
  simp [m.jetι_mapL hk]

@[reassoc] lemma mapJ_toGrade (hk : m.Allows k k') (hl : m.Allows l l') :
    m.mapJ hk ≫ Y.toGrade k' l' =
      X.toGrade k l ≫ gradeMap m.mapL (m.push_depth hl) (m.push_depth hk) := by
  rw [toGrade, mapJ_toDepth_assoc, toGrade, Category.assoc, gradeπ_gradeMap]

end

@[reassoc] lemma gradeIso_app (hk : m.Allows k k') (hl : m.Allows l l') :
    (X.gradeIso k l).hom ≫ m.app hk hl =
      gradeMap m.mapL (m.push_depth hl) (m.push_depth hk) ≫ (Y.gradeIso k' l').hom := by
  rw [← cancel_epi (X.toGrade k l),
    toGrade_iso_assoc, ← mapJ_π, ← Category.assoc (X.toGrade k l),
    ← mapJ_toGrade _ hk hl, Category.assoc, toGrade_iso]

@[reassoc] lemma app_toCut (hk : m.Allows k k') (hl : m.Allows l l') :
    m.app hk hl ≫ Y.toCut k' l' =
      X.toCut k l ≫ quotMap m.mapL (m.push_depth hl) := by
  rw [← cancel_epi (X.jetπ k l),
    jetπ_toCut_assoc, proj_quotMap, jetι_mapL_assoc _ hk,
    ← Category.assoc, ← mapJ_π, Category.assoc, jetπ_toCut]

end Hom

omit [Replete C] in
lemma cut_ext [SubobjectComplete C] {D : C} {f g : D ⟶ X.L}
    (h : ∀ e, f ≫ (X.depth e).proj = g ≫ (X.depth e).proj) :
    f = g := by
  rw [← sub_eq_zero, ← image_eq_bot_iff, ← le_bot_iff, ← iInf_depth]
  refine le_iInf fun e => ?_
  exact (image_le_kernel_iff.mpr
    (show (f - g) ≫ (X.depth e).proj = 0 from by rw [Preadditive.sub_comp, h, sub_self])).trans_eq
      (kernel_proj _)

variable {X Y Z : Band C} {k k' k'' l l' l'' : ℝ}

@[expose] def Sends (f : X.L ⟶ Y.L) (k k' : ℝ) : Prop :=
  (X.depth k).push f ≤ Y.depth k'

section
omit [AB5OfSize.{0,0} C] [Replete C]

lemma Sends.mono {f : X.L ⟶ Y.L} (h : Sends f k k') (a : k ≤ l) (b : l' ≤ k') :
    Sends f l l' :=
  (push_mono f (X.depth_anti a)).trans (LE.le.trans h (Y.depth_anti b))

lemma Sends.id (X : Band C) (h : k' ≤ k) :
    Sends (𝟙 X.L) k k' :=
  push_id_le (X.depth_anti h)

end

variable {f : X.L ⟶ Y.L}

def onBand (f : X.L ⟶ Y.L) (hk : Sends f k k') (hl : Sends f l l') :
    X.B k l ⟶ Y.B k' l' :=
  (X.gradeIso k l).inv ≫ gradeMap f hl hk ≫ (Y.gradeIso k' l').hom

@[reassoc] lemma onBand_toCut (hk : Sends f k k') (hl : Sends f l l') :
    onBand f hk hl ≫ Y.toCut k' l' =
      X.toCut k l ≫ quotMap f hl := by simp [onBand, toCut]

lemma onBand_comp {g : Y.L ⟶ Z.L}
    (hk : Sends f k k') (hl : Sends f l l')
    (hk' : Sends g k' k'') (hl' : Sends g l' l'') :
    onBand (f ≫ g) (push_comp_le hk hk') (push_comp_le hl hl') =
      onBand f hk hl ≫ onBand g hk' hl' := by
  unfold onBand
  rw [gradeMap_comp f hl hk g hl' hk']
  simp

lemma onBand_mapL (m : X ⟶ Y) (hk : m.Allows k k') (hl : m.Allows l l') :
    onBand m.mapL (m.push_depth hk) (m.push_depth hl) = m.app hk hl := by
  rw [onBand, ← m.gradeIso_app hk hl, Iso.inv_hom_id_assoc]

lemma onBand_id (X : Band C) (hk : k' ≤ k) (hl : l' ≤ l) :
    onBand (𝟙 X.L) (Sends.id X hk) (Sends.id X hl) = X.tr hk hl := by
  simpa only [Hom.mapL_id, Hom.app_id X hk hl] using
    onBand_mapL (𝟙 X) (Hom.Allows.id X hk) (Hom.Allows.id X hl)

private def laurRep (f : X.L ⟶ Y.L) (h : ∃ t : Toll, ∀ k, Sends f k (t.edge k)) :
    Rep X Y where
  Allows := Sends f
  mono := Sends.mono
  exists_toll := h
  app := onBand f
  tr_app ak al hk hl := by
    rw [← onBand_id, ← onBand_comp]; simp only [Category.id_comp]
  app_tr hk hl ak al := by
    rw [← onBand_id, ← onBand_comp]; simp only [Category.comp_id]

/-- Reconstruction of a band morphism from a Laurent map. -/
def ofLaur (f : X.L ⟶ Y.L) (h : ∃ t : Toll, ∀ k, Sends f k (t.edge k)) :
    X ⟶ Y :=
  (laurRep f h).hom

lemma Sends.allows (hk : Sends f k k')
    (h : ∃ t : Toll, ∀ k, Sends f k (t.edge k)) :
    (ofLaur f h).Allows k k' :=
  (laurRep f h).allows hk

@[reassoc] lemma ofLaur_app (hk : Sends f k k') (hl : Sends f l l')
    (h : ∃ t : Toll, ∀ k, Sends f k (t.edge k)) :
    (ofLaur f h).app (hk.allows h) (hl.allows h) = onBand f hk hl :=
  (laurRep f h).hom_app hk hl

@[simp] lemma ofLaur_mapL [SubobjectComplete C]
    (h : ∃ t : Toll, ∀ k, Sends f k (t.edge k)) :
    (ofLaur f h).mapL = f := by
  let t := h.choose
  have ht : ∀ k, Sends f k (t.edge k) := h.choose_spec
  apply X.laur_ext; intro k
  apply Y.cut_ext; intro l'
  obtain ⟨l,hl⟩ := t.edge_high l'
  have hl' := (ht l).mono le_rfl hl
  rw [Hom.jetι_mapL _ ((ht k).allows h), Category.assoc,
    ← jetπ_toCut, Hom.mapJ_π_assoc _ _ (hl'.allows h), ofLaur_app (ht k) hl',
    onBand_toCut, jetπ_toCut_assoc, proj_quotMap, Category.assoc]

end BSD.P4.Wide.Band

end OAI.NumberTheory.BirchSwinnertonDyer
