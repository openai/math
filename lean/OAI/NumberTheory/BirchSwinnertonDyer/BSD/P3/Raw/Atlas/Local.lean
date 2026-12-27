module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.PartsMore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SPlace

/-!
# Localization

For any atlas, geometric complexes at global and Laurent stations, and
the localization chain map. Variation in coefficients, sheet, and block.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits SharedCat Common

namespace Atlas

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (A : Atlas K S)
    {C : P4.Context} (D : Sheet C) {E F : Sheet C}
    (J : Finset ℝ)
    {N N' N'' : FRep (GalS K S)}

abbrev coeffM (f : N ⟶ N') : Route (A.M N) (A.M N') :=
  A.glob.coeff (globDial K S) f

abbrev coeffL (w : Place K) (f : N ⟶ N') : Route (A.L N w) (A.L N' w) :=
  (A.laur w).coeff (A.locDial w) f

lemma coeff_loc (f : N ⟶ N') (w : Place K) :
    (A.coeffM f).trans (A.locRoute N' w) =
      (A.locRoute N w).trans (A.coeffL w f) := rfl

@[reassoc] lemma coeffM_loc_system (f : N ⟶ N') (w : Place K) :
    (A.coeffM f).systemMap D ≫ (A.locRoute N' w).systemMap D =
      (A.locRoute N w).systemMap D ≫
        (narrow (Node.toLaur S (A.down w))).map ((A.coeffL w f).systemMap D) := by
  exact ((A.coeffM f).trans_systemMap (A.locRoute N' w) D).symm.trans
    ((A.locRoute N w).trans_systemMap (A.coeffL w f) D)

@[reassoc] lemma coeffM_loc_face (f : N ⟶ N') (w : Place K) :
    (A.coeffM f).faceMap D ≫ (A.locRoute N' w).faceMap D =
      (A.locRoute N w).faceMap D ≫ (A.coeffL w f).faceMap D := by
  rw [← Route.trans_faceMap, coeff_loc, Route.trans_faceMap]

abbrev mero (N : FRep (GalS K S)) : CochainComplex (Book C) ℤ :=
  (A.M N).complex D J

abbrev meroFunctor :
    FRep (GalS K S) ⥤ CochainComplex (Book C) ℤ where
  obj N := A.mero D J N
  map f := (A.coeffM f).complexMap D J
  map_id := (A.glob.complex D (globDial K S) J).map_id
  map_comp := (A.glob.complex D (globDial K S) J).map_comp

instance : (A.meroFunctor D J).Additive :=
  inferInstanceAs (A.glob.complex D (globDial K S) J).Additive

lemma meroFunctor_obj (N : FRep (GalS K S)) :
    (A.meroFunctor D J).obj N = A.mero D J N := rfl

lemma meroFunctor_map (f : N ⟶ N') :
    (A.meroFunctor D J).map f = (A.coeffM f).complexMap D J := rfl

lemma mero_isSES {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) :
    IsSES ((A.meroFunctor D J).map f) ((A.meroFunctor D J).map g) :=
  A.glob.complex_isSES D (globDial K S) J h

abbrev laurent (N : FRep (GalS K S)) (w : Place K) : CochainComplex (Book C) ℤ :=
  (A.L N w).complex D J

abbrev laurentFunctor (w : Place K) :
    FRep (GalS K S) ⥤ CochainComplex (Book C) ℤ where
  obj N := A.laurent D J N w
  map f := (A.coeffL w f).complexMap D J
  map_id := ((A.laur w).complex D (A.locDial w) J).map_id
  map_comp := ((A.laur w).complex D (A.locDial w) J).map_comp

instance (w : Place K) : (A.laurentFunctor D J w).Additive :=
  inferInstanceAs ((A.laur w).complex D (A.locDial w) J).Additive

lemma laurentFunctor_obj (N : FRep (GalS K S)) (w : Place K) :
    (A.laurentFunctor D J w).obj N = A.laurent D J N w := rfl

lemma laurentFunctor_map (w : Place K) (f : N ⟶ N') :
    (A.laurentFunctor D J w).map f = (A.coeffL w f).complexMap D J := rfl

lemma laurent_isSES (w : Place K) {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) :
    IsSES ((A.laurentFunctor D J w).map f) ((A.laurentFunctor D J w).map g) :=
  (A.laur w).complex_isSES D (A.locDial w) J h

variable (N)

abbrev locAt (w : Place K) : A.mero D J N ⟶ A.laurent D J N w :=
  (A.locRoute N w).complexMap D J

@[reassoc] lemma locAt_naturality {N} (f : N ⟶ N') (w : Place K) :
    (A.meroFunctor D J).map f ≫ A.locAt D J N' w =
      A.locAt D J N w ≫ (A.laurentFunctor D J w).map f := by
  rw [meroFunctor_map, laurentFunctor_map]
  unfold locAt
  rw [← Route.trans_complexMap, coeff_loc, Route.trans_complexMap]

abbrev places : CochainComplex (Book C) ℤ :=
  ∏ᶜ fun w : SPlace K S => A.laurent D J N w.val

abbrev placesParts : Parts (fun w : SPlace K S => A.laurent D J N w.val) (A.places D J N) :=
  Parts.pi _

abbrev loc : A.mero D J N ⟶ A.places D J N :=
  (A.placesParts D J N).lift fun w => A.locAt D J N w.val

@[reassoc] lemma loc_π (w) :
    A.loc D J N ≫ (A.placesParts D J N).π w = A.locAt D J N w.val :=
  (A.placesParts D J N).lift_π _ _

variable {N}

abbrev placesFunctor : FRep (GalS K S) ⥤ CochainComplex (Book C) ℤ where
  obj N := A.places D J N
  map f := (A.placesParts D J _).diag (A.placesParts D J _) fun w =>
             (A.laurentFunctor D J w.val).map f
  map_id N := (A.placesParts D J N).π_ext fun w => by
    rw [Parts.diag_π, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  map_comp _ _ := (A.placesParts D J _).π_ext fun w => by
    rw [Category.assoc, Parts.diag_π, Parts.diag_π, Parts.diag_π_assoc, Functor.map_comp]

lemma placesFunctor_obj (N) : (A.placesFunctor D J).obj N = A.places D J N := rfl

@[reassoc] lemma placesMap_π (f : N ⟶ N') (w) :
    (A.placesFunctor D J).map f ≫ (A.placesParts D J N').π w =
      (A.placesParts D J N).π w ≫ (A.laurentFunctor D J w.val).map f :=
  Parts.diag_π ..

@[reassoc] lemma ι_placesMap (f : N ⟶ N') (w) :
    (A.placesParts D J N).ι w ≫ (A.placesFunctor D J).map f =
      (A.laurentFunctor D J w.val).map f ≫ (A.placesParts D J N').ι w :=
  Parts.ι_diag ..

instance : (A.placesFunctor D J).Additive where
  map_add := (A.placesParts D J _).π_ext fun w => by
    rw [placesMap_π, Preadditive.add_comp, placesMap_π, placesMap_π, Functor.map_add, Preadditive.comp_add]

lemma places_isSES {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) :
    IsSES ((A.placesFunctor D J).map f) ((A.placesFunctor D J).map g) :=
  Parts.isSES_of_π (A.placesParts D J N) (A.placesParts D J N') (A.placesParts D J N'')
    _ _ _ _ (A.placesMap_π D J f) (A.placesMap_π D J g) fun w => A.laurent_isSES D J w.val h

@[reassoc] lemma loc_naturality (f : N ⟶ N') :
    (A.meroFunctor D J).map f ≫ A.loc D J N' =
      A.loc D J N ≫ (A.placesFunctor D J).map f :=
  (A.placesParts D J N').π_ext fun w => by
    rw [Category.assoc, Category.assoc, loc_π, locAt_naturality, placesMap_π, loc_π_assoc]

abbrev locNat : A.meroFunctor D J ⟶ A.placesFunctor D J where
  app := A.loc D J
  naturality _ _ := A.loc_naturality D J

section

variable {D}

@[reassoc] lemma inc_locAt (d : D ≤ E) (J N w) :
    (A.M N).complexInc d J ≫ A.locAt E J N w =
      A.locAt D J N w ≫ (A.L N w).complexInc d J :=
  (A.locRoute N w).complexInc d J

abbrev placesInc (d : D ≤ E) (J N) : A.places D J N ⟶ A.places E J N :=
  (A.placesParts D J N).diag (A.placesParts E J N) fun w => (A.L N w.val).complexInc d J

@[reassoc] lemma placesInc_π (d : D ≤ E) (J N w) :
    A.placesInc d J N ≫ (A.placesParts E J N).π w =
      (A.placesParts D J N).π w ≫ (A.L N w.val).complexInc d J :=
  Parts.diag_π ..

@[reassoc] lemma ι_placesInc (d : D ≤ E) (J N w) :
    (A.placesParts D J N).ι w ≫ A.placesInc d J N =
      (A.L N w.val).complexInc d J ≫ (A.placesParts E J N).ι w :=
  Parts.ι_diag ..

@[reassoc] lemma placesInc_naturality (d : D ≤ E) (J) (f : N ⟶ N') :
    A.placesInc d J N ≫ (A.placesFunctor E J).map f =
      (A.placesFunctor D J).map f ≫ A.placesInc d J N' :=
  (A.placesParts E J N').π_ext fun w => by
    rw [Category.assoc, Category.assoc, placesMap_π, placesInc_π_assoc, placesInc_π, placesMap_π_assoc,
      laurentFunctor_map, Route.complexInc]

@[reassoc] lemma inc_loc (d : D ≤ E) (J N) :
    (A.M N).complexInc d J ≫ A.loc E J N =
      A.loc D J N ≫ A.placesInc d J N :=
  (A.placesParts E J N).π_ext fun w => by
    rw [Category.assoc, Category.assoc, loc_π, inc_locAt, placesInc_π, loc_π_assoc]

end

section

variable {I J : Finset ℝ}

@[reassoc] lemma omit_locAt (d : I ⊆ J) (N w) :
    (A.M N).omit D d ≫ A.locAt D I N w =
      A.locAt D J N w ≫ (A.L N w).omit D d :=
  ((A.locRoute N w).complexMap_omit D d).symm

abbrev placesOmit (d : I ⊆ J) (N) : A.places D J N ⟶ A.places D I N :=
  (A.placesParts D J N).diag (A.placesParts D I N) fun w => (A.L N w.val).omit D d

@[reassoc] lemma placesOmit_π (d : I ⊆ J) (N w) :
    A.placesOmit D d N ≫ (A.placesParts D I N).π w =
      (A.placesParts D J N).π w ≫ (A.L N w.val).omit D d :=
  Parts.diag_π ..

@[reassoc] lemma ι_placesOmit (d : I ⊆ J) (N w) :
    (A.placesParts D J N).ι w ≫ A.placesOmit D d N =
      (A.L N w.val).omit D d ≫ (A.placesParts D I N).ι w :=
  Parts.ι_diag ..

@[reassoc] lemma placesOmit_naturality (d : I ⊆ J) (f : N ⟶ N') :
    A.placesOmit D d N ≫ (A.placesFunctor D I).map f =
      (A.placesFunctor D J).map f ≫ A.placesOmit D d N' :=
  (A.placesParts D I N').π_ext fun w => by
    rw [Category.assoc, Category.assoc, placesMap_π, placesOmit_π_assoc, placesOmit_π, placesMap_π_assoc,
      laurentFunctor_map, Route.complexMap_omit]

@[reassoc] lemma omit_loc (d : I ⊆ J) (N) :
    (A.M N).omit D d ≫ A.loc D I N =
      A.loc D J N ≫ A.placesOmit D d N :=
  (A.placesParts D I N).π_ext fun w => by
    rw [Category.assoc, Category.assoc, loc_π, omit_locAt, placesOmit_π, loc_π_assoc]

end

lemma placesInc_refl (N) : A.placesInc (le_refl D) J N = 𝟙 _ :=
  (A.placesParts D J N).π_ext fun w => by
    rw [placesInc_π, Station.complexInc_refl, Category.id_comp, Category.comp_id]

lemma placesOmit_refl (N) : A.placesOmit D (Finset.Subset.refl J) N = 𝟙 _ :=
  (A.placesParts D J N).π_ext fun w => by
    rw [placesOmit_π, Station.omit_refl, Category.id_comp, Category.comp_id]

lemma placesOmit_trans {I J H : Finset ℝ} (h : I ⊆ J) (i : J ⊆ H) (N) :
    A.placesOmit D (h.trans i) N = A.placesOmit D i N ≫ A.placesOmit D h N :=
  (A.placesParts D I N).π_ext fun w => by
    rw [Category.assoc, placesOmit_π, placesOmit_π, placesOmit_π_assoc, Station.omit_trans _ _ h i]

variable {D}

lemma placesInc_trans (d : D ≤ E) (e : E ≤ F) (J N) :
    A.placesInc (d.trans e) J N = A.placesInc d J N ≫ A.placesInc e J N :=
  (A.placesParts F J N).π_ext fun w => by
    rw [Category.assoc, placesInc_π, placesInc_π, placesInc_π_assoc, Station.complexInc_trans _ d e]

@[reassoc] lemma placesInc_omit (d : D ≤ E) {I J : Finset ℝ} (h : I ⊆ J) (N) :
    A.placesInc d J N ≫ A.placesOmit E h N = A.placesOmit D h N ≫ A.placesInc d I N :=
  (A.placesParts E I N).π_ext fun w => by
    rw [Category.assoc, Category.assoc, placesOmit_π, placesInc_π_assoc, placesInc_π, placesOmit_π_assoc,
      Station.complexInc_omit]

end Atlas

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
