module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Category

/-!
# Static wide diagrams

When all arrows of a diagram fit fee 1, we may specialize the
diagram either to high sections (at any jointly high pole) or
to bands (at any place/endpoints). Transformations of diagrams
with uniform fees similarly specialize. As usual all of this is
preadditive, and the valid endpoint ranges are not assumed maximal.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4


open CategoryTheory

namespace Wide

variable {C : Type*} [Category* C] [Preadditive C] {V : Type}
variable {J : Type*} [Category* J]

structure Static (X : J ⥤ Wide V C) : Prop where
  fits : ∀ ⦃i j⦄ (e : i ⟶ j), (X.map e).Fits 1

def HighAt (X : J ⥤ Wide V C) (a : Pole V) : Prop :=
  ∀ i, (X.obj i).High a
lemma HighAt.mono {X : J ⥤ Wide V C} {a b} (h : HighAt X a) (e : a ≤ b) : HighAt X b :=
  fun i => (h i).mono e

namespace Static

variable {X Y Z : J ⥤ Wide V C} (h : Static X) (g : Static Y) (j : Static Z)

lemma pre (h : Static X) {K : Type*} [Category* K] (f : K ⥤ J) :
    Static (f ⋙ X) := ⟨fun _ _ e => h.fits (f.map e)⟩

open Band.Hom Hom

@[instance_reducible] def B (v : V) (k l : ℝ) : J ⥤ C where
  obj i := ((X.obj i).band v).B k l
  map e := ((X.map e).localMap v).app ((h.fits e v).refl k) ((h.fits e v).refl l)
  map_id i := by
    rw [congr_app (show (X.map (𝟙 i)).localMap v = 𝟙 _ by simp),app_id_self]
  map_comp e f := (app_app ..).trans (congr_app (by simp) ..) |>.symm


lemma B_obj (v k l i) : (h.B v k l).obj i = ((X.obj i).band v).B k l := rfl

lemma B_map (v k l) {i j} (e : i ⟶ j) :
    (h.B v k l).map e =
    ((X.map e).localMap v).app ((h.fits e v).refl k) ((h.fits e v).refl l) := rfl

section B
variable {k l k' l' k'' l'' : ℝ}

def tr (v) (hk : k' ≤ k) (hl : l' ≤ l) : h.B v k l ⟶ h.B v k' l' where
  app i := ((X.obj i).band v).tr hk hl
  naturality _ _ e := by rw [B_map,B_map,app_tr,tr_app]

lemma tr_app (v) (hk : k' ≤ k) (hl : l' ≤ l) (i) :
    (h.tr v hk hl).app i = ((X.obj i).band v).tr hk hl := rfl

lemma tr_refl (v k l) : h.tr v (le_refl k) (le_refl l) = 𝟙 _ := by
  ext i; exact ((X.obj i).band v).tr_refl _ _

@[reassoc] lemma tr_tr (v) (hk : k' ≤ k) (hl : l' ≤ l)
    (hk' : k'' ≤ k') (hl' : l'' ≤ l') :
    h.tr v hk hl ≫ h.tr v hk' hl' = h.tr v (hk'.trans hk) (hl'.trans hl) := by
  ext; simp [tr_app]

variable {v : V}

def band (f : X ⟶ Y)
    (hk : ∀ i, ((f.app i).localMap v).Allows k k')
    (hl : ∀ i, ((f.app i).localMap v).Allows l l') :
    h.B v k l ⟶ g.B v k' l' where
  app i := ((f.app i).localMap v).app (hk i) (hl i)
  naturality _ _ e := by
    rw [B_map,B_map,app_app,app_app]
    exact congr_app (by rw [← localMap_comp,← localMap_comp,f.naturality]) _ _

lemma band_app (f : X ⟶ Y)
    (hk : ∀ i, ((f.app i).localMap v).Allows k k')
    (hl : ∀ i, ((f.app i).localMap v).Allows l l') (i) :
    (h.band g f hk hl).app i = ((f.app i).localMap v).app (hk i) (hl i) := rfl

@[reassoc] lemma band_band (f : X ⟶ Y) (g' : Y ⟶ Z)
    (hk : ∀ i, ((f.app i).localMap v).Allows k k')
    (hl : ∀ i, ((f.app i).localMap v).Allows l l')
    (hk' : ∀ i, ((g'.app i).localMap v).Allows k' k'')
    (hl' : ∀ i, ((g'.app i).localMap v).Allows l' l'') :
    h.band g f hk hl ≫ g.band j g' hk' hl' =
      h.band j (f ≫ g') (fun i => (hk i).comp (hk' i)) (fun i => (hl i).comp (hl' i)) := by
  ext; rw [NatTrans.comp_app, band_app, band_app, band_app, app_app]; rfl

end B

variable [Nonempty V]

@[instance_reducible] def E (a) (ha : HighAt X a) : J ⥤ C where
  obj i := (X.obj i).E a
  map {i j} e := (X.map e).onE (ha i) (ha j) ((h.fits e).refl a)
  map_id i := by rw [congr_onE (X.map_id i),onE_id_self]
  map_comp e f := by rw [onE_onE]; exact congr_onE (X.map_comp ..) _ _ _

lemma E_obj (a ha i) : (h.E a ha).obj i = (X.obj i).E a := rfl

lemma E_map (a ha) {i j} (e : i ⟶ j) :
    (h.E a ha).map e = (X.map e).onE (ha i) (ha j) ((h.fits e).refl a) := rfl

variable {a b c : Pole V}

def inc (ha : HighAt X a) (ab : a ≤ b) : h.E a ha ⟶ h.E b (ha.mono ab) where
  app i := (X.obj i).inc (ha i) ab
  naturality _ _ e := by rw [E_map,E_map,inc_onE,onE_inc]

lemma inc_app (ha : HighAt X a) (ab : a ≤ b) (i) :
    (h.inc ha ab).app i = (X.obj i).inc (ha i) ab := rfl

lemma inc_refl (ha : HighAt X a) : h.inc ha le_rfl = 𝟙 _ := by
  ext i; exact (X.obj i).inc_refl _

@[reassoc] lemma inc_inc (ha : HighAt X a) (ab : a ≤ b) (bc : b ≤ c) :
    h.inc ha ab ≫ h.inc (ha.mono ab) bc = h.inc ha (ab.trans bc) := by
  ext i; exact (X.obj i).inc_inc ..

def read (v) {k} (l) (ha : HighAt X a) (hk : k ≤ -a v) :
    h.E a ha ⟶ h.B v k l where
  app i := (X.obj i).read v l (ha i) hk
  naturality _ _ e := ((X.map e).read_app' _ _ ((h.fits e).refl _) ..).symm

lemma read_app (v) {k} (l) (ha : HighAt X a) (hk : k ≤ -a v) (i) :
    (h.read v l ha hk).app i = (X.obj i).read v l (ha i) hk := rfl

@[reassoc] lemma inc_read (ha : HighAt X a) (ab : a ≤ b)
    (v) {k} (l) (hk : k ≤ -b v) :
    h.inc ha ab ≫ h.read v l (ha.mono ab) hk =
      h.read v l ha (hk.trans (neg_le_neg (ab v))) := by
  ext i; exact (X.obj i).inc_read ..

@[reassoc] lemma read_tr (v) {k l k' l'} (ha : HighAt X a) (hk : k ≤ -a v)
    (hk' : k' ≤ k) (hl : l' ≤ l) :
    h.read v l ha hk ≫ h.tr v hk' hl = h.read v l' ha (hk'.trans hk) := by
  ext i; exact (X.obj i).read_tr ..

def sections (f : X ⟶ Y) (ha : HighAt X a) (hb : HighAt Y b)
    (ab : ∀ i, (f.app i).Allows a b) :
    h.E a ha ⟶ g.E b hb where
  app i := (f.app i).onE (ha i) (hb i) (ab i)
  naturality _ _ e := by
    rw [E_map,E_map,onE_onE,onE_onE]
    exact congr_onE (f.naturality e) _ _ _

lemma sections_app (f : X ⟶ Y) (ha : HighAt X a) (hb : HighAt Y b)
    (ab : ∀ i, (f.app i).Allows a b) (i) :
    (h.sections g f ha hb ab).app i = (f.app i).onE (ha i) (hb i) (ab i) := rfl

@[reassoc] lemma sections_sections (f : X ⟶ Y) (g' : Y ⟶ Z)
    (ha : HighAt X a) (hb : HighAt Y b) (hc : HighAt Z c)
    (ab : ∀ i, (f.app i).Allows a b) (bc : ∀ i, (g'.app i).Allows b c) :
    h.sections g f ha hb ab ≫ g.sections j g' hb hc bc =
      h.sections j (f ≫ g') ha hc (fun i => (ab i).comp (bc i)) := by
  ext i; exact onE_onE (ha i) (hb i) (hc i) (ab i) (bc i)

@[reassoc] lemma read_band (f : X ⟶ Y) (ha : HighAt X a) (hb : HighAt Y b)
    (ab : ∀ i, (f.app i).Allows a b)
    {v k l k' l'} (ak : k ≤ -a v) (bk : k' ≤ -b v)
    (hk : ∀ i, ((f.app i).localMap v).Allows k k')
    (hl : ∀ i, ((f.app i).localMap v).Allows l l') :
    h.read v l ha ak ≫ h.band g f hk hl =
      h.sections g f ha hb ab ≫ g.read v l' hb bk := by
  ext i; exact (f.app i).read_app' _ _ (ab i) v ak bk (hk i) (hl i)

end Static
end Wide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
