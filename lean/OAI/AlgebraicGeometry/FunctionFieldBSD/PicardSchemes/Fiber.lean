module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Lines

/-!
# Families of lines and field extension
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open Limits
attribute [local implicit_reducible] SFT.prod SFT.baseChange

variable {k K : Type} [Field k] [Field K] {X Y : SchFT k} {X' : SchFT K}
  {T U V : Over (Sp k)} {Z : Scheme.{0}}
  {x : star k ⟶ X}
  {Y' : SchFT K} {T' U' : Over (Sp K)} {i : Sp K ⟶ Sp k}

def viaIso {W : Scheme.{0}} (e : Z ≅ W) : W.Pic ≃+ Z.Pic where
  __ := e.hom.picMap
  invFun := e.inv.picMap
  left_inv L := by simp
  right_inv L := by simp

/-- Identify lines on X_K. -/
def fiberEquiv (c : SFT.Cart i X' X) : Lines X (Over.mk i) ≃+ X'.X.Pic :=
  viaIso c.pb.isoPullback

/-- Slice to a fibre. -/
def fiberObj (c : SFT.Cart i X' X) (t : Over.mk i ⟶ T) :
    X'.X ⟶ pullback X.π T.hom :=
  pullback.lift c.hom (X'.π ≫ t.left) (by rw [c.over, Category.assoc, Over.w]; rfl)

@[reassoc (attr := simp)] lemma fiberObj_fst (c : SFT.Cart i X' X) (t : Over.mk i ⟶ T) :
    fiberObj c t ≫ pullback.fst .. = c.hom := pullback.lift_fst ..

@[reassoc (attr := simp)] lemma fiberObj_snd (c : SFT.Cart i X' X) (t : Over.mk i ⟶ T) :
    fiberObj c t ≫ pullback.snd .. = X'.π ≫ t.left := pullback.lift_snd ..

def fiber (c : SFT.Cart i X' X) (t : Over.mk i ⟶ T) : Lines X T →+ X'.X.Pic :=
  (fiberObj c t).picMap

lemma fiber_id (c : SFT.Cart i X' X) (L : Lines X (Over.mk i)) :
    fiber c (𝟙 _) L = fiberEquiv c L := by
  rfl

@[simp] lemma fiber_specialize (c : SFT.Cart i X' X) (t : Over.mk i ⟶ T)
    (g : T ⟶ U) (L : Lines X U) :
    fiber c t (specializeLine X g L) = fiber c (t ≫ g) L := by
  simp only [fiber, specializeLine, Scheme.Hom.picMap_picMap]
  congr 2
  exact pullback.hom_ext (by simp) (by simp)

lemma fiber_restrict {c : SFT.Cart i X' X} {d : SFT.Cart i Y' Y}
    {f : Y ⟶ X} {f' : Y' ⟶ X'} (hf : d.Comm c f' f)
    (t : Over.mk i ⟶ T) (L : Lines X T) :
    fiber d t (restrictLine f L) = f'.hom.picMap (fiber c t L) := by
  simp only [fiber, restrictLine, Scheme.Hom.picMap_picMap]
  congr 2
  exact pullback.hom_ext (by simp [hf.eq]) (by simp)

lemma fiber_cart (t : Over.mk i ⟶ T) (L : Lines X T) :
    fiber (X.cart i) t L = specializeLine X t L := by
  rfl

lemma fiberEquiv_specialize (c : SFT.Cart i X' X) (t : Over.mk i ⟶ T) (L : Lines X T) :
    fiberEquiv c (specializeLine X t L) = fiber c t L := by
  rw [← fiber_id, fiber_specialize, Category.id_comp]

@[simp] lemma fiber_normalize (c : SFT.Cart i X' X) (x : star k ⟶ X)
    (t : Over.mk i ⟶ T) (L : Lines X T) :
    fiber c t (normalize x L) = fiber c t L := by
  have : Unique (Over.mk i).left := inferInstanceAs (Unique (Sp K))
  rw [← fiberEquiv_specialize, ← fiberEquiv_specialize, specialize_normalize,
    (based_of_unique (x := x) _).normalize_eq]

lemma fiber_slice {S : SchFT k} (s : star k ⟶ S) (L : Lines X (over S)) :
    fiber (.id X) (toOver s) L = (slice X s).hom.picMap L := by
  unfold fiber
  congr 2
  apply pullback.hom_ext
  · refine (fiberObj_fst ..).trans ?_
    exact (congrArg SFT.Hom.hom (SFT.pair_fst (𝟙 X) (X.toBase ≫ s))).symm
  · refine (fiberObj_snd ..).trans ?_
    exact (congrArg SFT.Hom.hom (SFT.pair_snd (𝟙 X) (X.toBase ≫ s))).symm

/-- Parameter scheme, regarded over the smaller field. -/
abbrev down (i : Sp K ⟶ Sp k) (T' : Over (Sp K)) : Over (Sp k) :=
  Over.mk (T'.hom ≫ i)

abbrev downMap (i : Sp K ⟶ Sp k) (f : T' ⟶ U') : down i T' ⟶ down i U' :=
  Over.homMk f.left (Over.w_assoc f _)

def promoteIso (c : SFT.Cart i X' X) (T' : Over (Sp K)) :
    pullback X'.π T'.hom ≅ pullback X.π (down i T').hom :=
  ((IsPullback.of_hasPullback X'.π T'.hom).paste_horiz c.pb).isoPullback

@[reassoc (attr := simp)] lemma promoteIso_fst (c : SFT.Cart i X' X) (T' : Over (Sp K)) :
    (promoteIso c T').hom ≫ pullback.fst .. = pullback.fst .. ≫ c.hom :=
  IsPullback.isoPullback_hom_fst _

@[reassoc (attr := simp)] lemma promoteIso_snd (c : SFT.Cart i X' X) (T' : Over (Sp K)) :
    (promoteIso c T').hom ≫ pullback.snd .. = pullback.snd .. :=
  IsPullback.isoPullback_hom_snd _

/-- Interpret a family over the larger field. -/
def promote (c : SFT.Cart i X' X) (T' : Over (Sp K)) :
    Lines X (down i T') ≃+ Lines X' T' :=
  viaIso (promoteIso c T')

lemma promote_apply (c : SFT.Cart i X' X) (L : Lines X (down i T')) :
    promote c T' L = (promoteIso c T').hom.picMap L := rfl

lemma specialize_promote (c : SFT.Cart i X' X) (g : T' ⟶ U') (L : Lines X (down i U')) :
    specializeLine X' g (promote c U' L) = promote c T' (specializeLine X (downMap i g) L) := by
  simp only [promote_apply, specializeLine, Scheme.Hom.picMap_picMap]
  congr 2
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, changeParam_fst, promoteIso_fst,
      changeParam_fst_assoc, promoteIso_fst]
  · rw [Category.assoc, Category.assoc, changeParam_snd, promoteIso_snd,
      changeParam_snd, promoteIso_snd_assoc]
    rfl

lemma fiber_promote {F : Type} [Field F] {j : Sp F ⟶ Sp K} {X'' : SchFT F}
    (c : SFT.Cart i X' X) (d : SFT.Cart j X'' X') (t : Over.mk j ⟶ T')
    (L : Lines X (down i T')) :
    fiber d t (promote c T' L) = fiber (d.comp c) (downMap i t) L := by
  simp only [promote_apply, fiber, Scheme.Hom.picMap_picMap]
  congr 2
  apply pullback.hom_ext
  · rw [Category.assoc, promoteIso_fst, fiberObj_fst_assoc, fiberObj_fst]
    rfl
  · rw [Category.assoc, promoteIso_snd, fiberObj_snd, fiberObj_snd]
    rfl

lemma atBase_promote {c : SFT.Cart i X' X} {x' : star K ⟶ X'}
    (hx : x'.hom ≫ c.hom = i ≫ x.hom) (L : Lines X (down i T')) :
    atBase x' (promote c T' L) = atBase x L := by
  simp only [promote_apply, atBase, Scheme.Hom.picMap_picMap]
  congr 2
  apply pullback.hom_ext
  · rw [Category.assoc, promoteIso_fst, sliceLeft_fst_assoc, hx, sliceLeft_fst,
      ← Category.assoc]
    rfl
  · rw [Category.assoc, promoteIso_snd, sliceLeft_snd, sliceLeft_snd]
    rfl

lemma based_promote {c : SFT.Cart i X' X} {x' : star K ⟶ X'}
    (hx : x'.hom ≫ c.hom = i ≫ x.hom) (L : Lines X (down i T')) :
    Based X' x' (promote c T' L) ↔ Based X x L := by
  rw [based_iff, based_iff, atBase_promote hx]

lemma picMap_fiber {F : Type} [Field F] {j : Sp F ⟶ Sp k}
    {X'' : SchFT F}
    (c : SFT.Cart i X' X) (d : SFT.Cart j X'' X)
    {a : X''.X ⟶ X'.X} (ha : a ≫ c.hom = d.hom)
    (t : Over.mk i ⟶ T) (t' : Over.mk j ⟶ T)
    (ht : a ≫ X'.π ≫ t.left = X''.π ≫ t'.left)
    (L : Lines X T) :
    a.picMap (fiber c t L) = fiber d t' L := by
  simp only [fiber, Scheme.Hom.picMap_picMap]
  congr 2
  exact pullback.hom_ext (by simp [ha]) (by simp [ht])

abbrev cartParam (d : SFT.Cart i Y' Y) : down i (over Y') ⟶ over Y :=
  Over.homMk d.hom d.over

/-- Base change of a family along Cartesian arrows. -/
def baseLine (c : SFT.Cart i X' X) (d : SFT.Cart i Y' Y) :
    Lines X (over Y) →+ Lines X' (over Y') :=
  (c.prod d).hom.picMap

lemma baseLine_eq (c : SFT.Cart i X' X) (d : SFT.Cart i Y' Y)
    (L : Lines X (over Y)) :
    baseLine c d L = promote c _ (specializeLine X (cartParam d) L) := by
  rw [baseLine, promote_apply, specializeLine, Scheme.Hom.picMap_picMap]
  congr 2
  apply pullback.hom_ext (g := (over Y).hom)
  · rw [Category.assoc, changeParam_fst, promoteIso_fst]
    exact c.prod_fst d
  · rw [Category.assoc, changeParam_snd, promoteIso_snd_assoc]
    exact c.prod_snd d

lemma specialize_baseLine (c : SFT.Cart i X' X) (d : SFT.Cart i Y' Y)
    (g : T' ⟶ over Y') (L : Lines X (over Y)) :
    specializeLine X' g (baseLine c d L) =
      promote c _ (specializeLine X (downMap i g ≫ cartParam d) L) := by
  rw [baseLine_eq, specialize_promote, specializeLine_specializeLine]

/-- Restriction to a rational slice. -/
abbrev atRat (y : star k ⟶ Y) : Lines X (over Y) →+ X.X.Pic :=
  fiber (.id X) (toOver y)

lemma atRat_baseLine (c : SFT.Cart i X' X) (d : SFT.Cart i Y' Y)
    (y' : star K ⟶ Y') (t : Over.mk i ⟶ over Y) (ht : y'.hom ≫ d.hom = t.left)
    (L : Lines X (over Y)) :
    atRat y' (baseLine c d L) = fiber c t L := by
  simp only [atRat, fiber, baseLine, Scheme.Hom.picMap_picMap]
  congr 2
  apply pullback.hom_ext (g := (over Y).hom)
  · rw [Category.assoc]
    have e : (c.prod d).hom ≫ pullback.fst X.π (over Y).hom =
        pullback.fst X'.π (over Y').hom ≫ c.hom := c.prod_fst d
    rw [e, fiberObj_fst_assoc, fiberObj_fst, SFT.Cart.id_hom, Category.id_comp]
  · rw [Category.assoc]
    have e : (c.prod d).hom ≫ pullback.snd X.π (over Y).hom =
        pullback.snd X'.π (over Y').hom ≫ d.hom := c.prod_snd d
    rw [e, fiberObj_snd_assoc, fiberObj_snd, ← ht]
    rfl

lemma exists_atRat_baseLine (c : SFT.Cart i X' X) (d : SFT.Cart i Y' Y)
    (t : Over.mk i ⟶ over Y) (L : Lines X (over Y)) :
    ∃ y', atRat y' (baseLine c d L) = fiber c t L := by
  let hw : t.left ≫ Y.π = (𝟙 (Sp K)) ≫ i :=
    (Over.w t).trans (Category.id_comp i).symm
  exact ⟨⟨d.pb.lift _ _ hw, d.pb.lift_snd ..⟩, atRat_baseLine c d _ t (d.pb.lift_fst ..) L⟩

lemma exists_atRat_baseLine_rat (c : SFT.Cart i X' X) (d : SFT.Cart i Y' Y)
    (y : star k ⟶ Y) (L : Lines X (over Y)) :
    ∃ y', atRat y' (baseLine c d L) = c.hom.picMap (atRat y L) := by
  let f : Over.mk i ⟶ over (star k) := Over.homMk i (Category.comp_id _)
  obtain ⟨y', hy⟩ := exists_atRat_baseLine c d (f ≫ toOver y) L
  refine ⟨_, hy.trans ?_⟩
  exact (picMap_fiber (.id X) c (Category.comp_id _) _ _
    (c.over_assoc _) _).symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
