module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.SystemsEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Alpha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.Local

/-!
# Station alpha and atlas localization

Child versions (including formal) of the corresponding operations in
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Alpha` and
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.Local`.
The specializations are deliberately repeated closely here
for a tight crosswalk. Extra child argument before D.

The suffix `C` marks the child version, as in `Station.alphaC`.
Choose `.f` for formal interiors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits Formal SharedCat Common _root_.HomologicalComplex HomologicalComplex

variable {n m : Node}
  {C : P4.Context}

open TopologicalSpace

section

variable (X : Station n)
  [IsTopologicalGroup X.H] [CompactSpace X.H]
  [IsTopologicalGroup X.Q] [CompactSpace X.Q] [T2Space X.Q]
  [TotallyDisconnectedSpace X.Q] [SecondCountableTopology X.Q]
  (hx : Function.Injective X.ι)
  (Y : Station m)
  [IsTopologicalGroup Y.H] [CompactSpace Y.H]
  [IsTopologicalGroup Y.Q] [CompactSpace Y.Q] [T2Space Y.Q]
  [TotallyDisconnectedSpace Y.Q] [SecondCountableTopology Y.Q]
  (hy : Function.Injective Y.ι)
  (c : Child) (D : Sheet C) (J : Finset ℝ) (i : ℤ)

namespace Station

include hx

/-- Evaluation on ordinary cohomology (for a station with ambient embedding). -/
def alphaC :
    (D.PWC c).obj (X.M.obj.H i) ⟶ (X.complexC c D J).homology i :=
  have := X.quasiIso_res hx
  transfer (D.PWC c) (X.evalC c D J) X.res i

@[reassoc]
lemma alpha_facC :
    (D.PWC c).map (homologyMap X.res i) ≫ X.alphaC hx c D J i =
      (X.ambient.mapHomologyIso (D.PWC c) i).inv ≫ homologyMap (X.evalC c D J) i :=
  have := X.quasiIso_res hx
  transfer_fac (D.PWC c) (X.evalC c D J) X.res i

lemma mono_alpha_iffC :
    Mono (X.alphaC hx c D J i) ↔ Mono (homologyMap (X.evalC c D J) i) :=
  have := X.quasiIso_res hx
  mono_transfer_iff (D.PWC c) (X.evalC c D J) X.res i

lemma epi_alpha_iffC :
    Epi (X.alphaC hx c D J i) ↔ Epi (homologyMap (X.evalC c D J) i) :=
  have := X.quasiIso_res hx
  epi_transfer_iff (D.PWC c) (X.evalC c D J) X.res i

lemma isIso_alpha_iffC :
    IsIso (X.alphaC hx c D J i) ↔ IsIso (homologyMap (X.evalC c D J) i) :=
  have := X.quasiIso_res hx
  isIso_transfer_iff (D.PWC c) (X.evalC c D J) X.res i

@[reassoc]
lemma alpha_omitC {I J : Finset ℝ} (h : I ⊆ J) (i : ℤ) :
    X.alphaC hx c D J i ≫ homologyMap (X.omitC c D h) i = X.alphaC hx c D I i :=
  have := X.quasiIso_res hx
  transfer_post (D.PWC c) _ X.res _ _ _ (X.eval_omitC c D h)

end Station

variable {X Y}

@[reassoc]
lemma Route.alpha_naturalC (r : Route X Y) :
    X.alphaC hx c D J i ≫ homologyMap (r.complexMapC c D J) i =
      (D.PWC c).map (r.mapH i) ≫ Y.alphaC hy c D J i :=
  have := X.quasiIso_res hx
  have := Y.quasiIso_res hy
  (transfer_op (D.PWC c) _ X.res _ Y.res i i _ _ _ _
    (homologyMap_square (r.eval_naturalC c D J).symm i)
    (mapHomologyIso_inv_naturality ..)
    (r.ambient_res i)).symm

end

namespace Seat

variable {H Q T : Type} [Group H] [TopologicalSpace H]
  [Group Q] [TopologicalSpace Q] [Group T] [TopologicalSpace T] {ι : H →ₜ* Q}
  (s : Seat n ι) (hi : Function.Injective ι) (c : Child) (D : Sheet C) (r : Dial ι T) (J : Finset ℝ)
  {L M N : FRep T}

lemma coeffComplexMap_isSESC {f : L ⟶ M} {g : M ⟶ N} (h : FRep.SES f g) :
    IsSES ((s.coeff r f).complexMapC c D J) ((s.coeff r g).complexMapC c D J) :=
  s.complex_isSESC c D r J h

variable
  [IsTopologicalGroup H] [CompactSpace H]
  [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [TotallyDisconnectedSpace Q] [SecondCountableTopology Q]

abbrev alphaC (N : FRep T) (i : ℤ) :
    (D.PWC c).obj ((N.obj.res r.hom).H i) ⟶ ((s.station r N).complexC c D J).homology i :=
  (s.station r N).alphaC hi c D J i

@[reassoc]
lemma alpha_naturalityC (f : M ⟶ N) (i : ℤ) :
    s.alphaC hi c D r J M i ≫ homologyMap ((s.coeff r f).complexMapC c D J) i =
      (D.PWC c).map ((f.hom.res r.hom).H i) ≫ s.alphaC hi c D r J N i :=
  (s.coeff r f).alpha_naturalC hi hi c D J i

@[reassoc]
lemma alpha_δC {f : L ⟶ M} {g : M ⟶ N} (h : FRep.SES f g) (i : ℤ) :
    s.alphaC hi c D r J N i ≫ (s.coeffComplexMap_isSESC c D r J h).δ i =
      (D.PWC c).map ((h.strict.res r.hom).δ i) ≫ s.alphaC hi c D r J L (i+1) :=
  have _q (N : FRep T) : QuasiIso ((N.obj.res r.hom).ambientRes ι) :=
    (s.station r N).quasiIso_res hi
  have e := h.strict.res r.hom
  (transfer_δ' (D.PWC c) (e.ambient _ hi) e.cochains (s.coeffComplexMap_isSESC c D r J h)
    ((s.station r L).evalC c D J) ((s.station r M).evalC c D J) ((s.station r N).evalC c D J)
    (CRep.ambientRes _ ι) (CRep.ambientRes _ ι) (CRep.ambientRes _ ι)
    ((s.coeff r f).eval_naturalC c D J).symm ((s.coeff r g).eval_naturalC c D J).symm
    (CRep.ambientRes_naturality _) (CRep.ambientRes_naturality _) i _ rfl).symm

end Seat

end BSD.P3.Raw


namespace BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits Formal SharedCat Common

namespace Atlas

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (A : Atlas K S)
    {C : P4.Context} (c : Child) (D : Sheet C)
    (J : Finset ℝ)
    {N N' N'' : FRep (GalS K S)}

abbrev meroC (N : FRep (GalS K S)) : CochainComplex (PIP C) ℤ :=
  (A.M N).complexC c D J

abbrev meroFunctorC :
    FRep (GalS K S) ⥤ CochainComplex (PIP C) ℤ where
  obj N := A.meroC c D J N
  map f := (A.coeffM f).complexMapC c D J
  map_id := (A.glob.complexC c D (globDial K S) J).map_id
  map_comp := (A.glob.complexC c D (globDial K S) J).map_comp

instance : (A.meroFunctorC c D J).Additive :=
  inferInstanceAs (A.glob.complexC c D (globDial K S) J).Additive

lemma meroFunctor_objC (N : FRep (GalS K S)) :
    (A.meroFunctorC c D J).obj N = A.meroC c D J N := rfl

lemma meroFunctor_mapC (f : N ⟶ N') :
    (A.meroFunctorC c D J).map f = (A.coeffM f).complexMapC c D J := rfl

lemma mero_isSESC {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) :
    IsSES ((A.meroFunctorC c D J).map f) ((A.meroFunctorC c D J).map g) :=
  A.glob.complex_isSESC c D (globDial K S) J h

abbrev laurentC (N : FRep (GalS K S)) (w : Place K) : CochainComplex (PIP C) ℤ :=
  (A.L N w).complexC c D J

abbrev laurentFunctorC (w : Place K) :
    FRep (GalS K S) ⥤ CochainComplex (PIP C) ℤ where
  obj N := A.laurentC c D J N w
  map f := (A.coeffL w f).complexMapC c D J
  map_id := ((A.laur w).complexC c D (A.locDial w) J).map_id
  map_comp := ((A.laur w).complexC c D (A.locDial w) J).map_comp

instance (w : Place K) : (A.laurentFunctorC c D J w).Additive :=
  inferInstanceAs ((A.laur w).complexC c D (A.locDial w) J).Additive

lemma laurentFunctor_objC (N : FRep (GalS K S)) (w : Place K) :
    (A.laurentFunctorC c D J w).obj N = A.laurentC c D J N w := rfl

lemma laurentFunctor_mapC (w : Place K) (f : N ⟶ N') :
    (A.laurentFunctorC c D J w).map f = (A.coeffL w f).complexMapC c D J := rfl

lemma laurent_isSESC (w : Place K) {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) :
    IsSES ((A.laurentFunctorC c D J w).map f) ((A.laurentFunctorC c D J w).map g) :=
  (A.laur w).complex_isSESC c D (A.locDial w) J h

variable (N)

abbrev locAtC (w : Place K) : A.meroC c D J N ⟶ A.laurentC c D J N w :=
  (A.locRoute N w).complexMapC c D J

@[reassoc] lemma locAt_naturalityC {N} (f : N ⟶ N') (w : Place K) :
    (A.meroFunctorC c D J).map f ≫ A.locAtC c D J N' w =
      A.locAtC c D J N w ≫ (A.laurentFunctorC c D J w).map f := by
  rw [meroFunctor_mapC, laurentFunctor_mapC]
  unfold locAtC
  rw [← Route.trans_complexMapC, coeff_loc, Route.trans_complexMapC]

abbrev placesC : CochainComplex (PIP C) ℤ :=
  ∏ᶜ fun w : SPlace K S => A.laurentC c D J N w.val

abbrev placesPartsC : Parts (fun w : SPlace K S => A.laurentC c D J N w.val) (A.placesC c D J N) :=
  Parts.pi _

abbrev locC : A.meroC c D J N ⟶ A.placesC c D J N :=
  (A.placesPartsC c D J N).lift fun w => A.locAtC c D J N w.val

@[reassoc] lemma loc_πC (w) :
    A.locC c D J N ≫ (A.placesPartsC c D J N).π w = A.locAtC c D J N w.val :=
  (A.placesPartsC c D J N).lift_π _ _

variable {N}

abbrev placesFunctorC : FRep (GalS K S) ⥤ CochainComplex (PIP C) ℤ where
  obj N := A.placesC c D J N
  map f := (A.placesPartsC c D J _).diag (A.placesPartsC c D J _) fun w =>
             (A.laurentFunctorC c D J w.val).map f
  map_id N := (A.placesPartsC c D J N).π_ext fun w => by
    rw [Parts.diag_π, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  map_comp _ _ := (A.placesPartsC c D J _).π_ext fun w => by
    rw [Category.assoc, Parts.diag_π, Parts.diag_π, Parts.diag_π_assoc, Functor.map_comp]

lemma placesFunctor_objC (N) : (A.placesFunctorC c D J).obj N = A.placesC c D J N := rfl

@[reassoc] lemma placesMap_πC (f : N ⟶ N') (w) :
    (A.placesFunctorC c D J).map f ≫ (A.placesPartsC c D J N').π w =
      (A.placesPartsC c D J N).π w ≫ (A.laurentFunctorC c D J w.val).map f :=
  Parts.diag_π ..

@[reassoc] lemma ι_placesMapC (f : N ⟶ N') (w) :
    (A.placesPartsC c D J N).ι w ≫ (A.placesFunctorC c D J).map f =
      (A.laurentFunctorC c D J w.val).map f ≫ (A.placesPartsC c D J N').ι w :=
  Parts.ι_diag ..

instance : (A.placesFunctorC c D J).Additive where
  map_add := (A.placesPartsC c D J _).π_ext fun w => by
    rw [placesMap_πC, Preadditive.add_comp, placesMap_πC, placesMap_πC, Functor.map_add, Preadditive.comp_add]

lemma places_isSESC {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) :
    IsSES ((A.placesFunctorC c D J).map f) ((A.placesFunctorC c D J).map g) :=
  Parts.isSES_of_π (A.placesPartsC c D J N) (A.placesPartsC c D J N') (A.placesPartsC c D J N'')
    _ _ _ _ (A.placesMap_πC c D J f) (A.placesMap_πC c D J g) fun w => A.laurent_isSESC c D J w.val h

@[reassoc] lemma loc_naturalityC (f : N ⟶ N') :
    (A.meroFunctorC c D J).map f ≫ A.locC c D J N' =
      A.locC c D J N ≫ (A.placesFunctorC c D J).map f :=
  (A.placesPartsC c D J N').π_ext fun w => by
    rw [Category.assoc, Category.assoc, loc_πC, locAt_naturalityC, placesMap_πC, loc_πC_assoc]

abbrev locNatC : A.meroFunctorC c D J ⟶ A.placesFunctorC c D J where
  app := A.locC c D J
  naturality _ _ := A.loc_naturalityC c D J

section

variable {I J : Finset ℝ}

@[reassoc] lemma omit_locAtC (d : I ⊆ J) (N w) :
    (A.M N).omitC c D d ≫ A.locAtC c D I N w =
      A.locAtC c D J N w ≫ (A.L N w).omitC c D d :=
  ((A.locRoute N w).complexMap_omitC c D d).symm

abbrev placesOmitC (d : I ⊆ J) (N) : A.placesC c D J N ⟶ A.placesC c D I N :=
  (A.placesPartsC c D J N).diag (A.placesPartsC c D I N) fun w => (A.L N w.val).omitC c D d

@[reassoc] lemma placesOmit_πC (d : I ⊆ J) (N w) :
    A.placesOmitC c D d N ≫ (A.placesPartsC c D I N).π w =
      (A.placesPartsC c D J N).π w ≫ (A.L N w.val).omitC c D d :=
  Parts.diag_π ..

@[reassoc] lemma ι_placesOmitC (d : I ⊆ J) (N w) :
    (A.placesPartsC c D J N).ι w ≫ A.placesOmitC c D d N =
      (A.L N w.val).omitC c D d ≫ (A.placesPartsC c D I N).ι w :=
  Parts.ι_diag ..

@[reassoc] lemma placesOmit_naturalityC (d : I ⊆ J) (f : N ⟶ N') :
    A.placesOmitC c D d N ≫ (A.placesFunctorC c D I).map f =
      (A.placesFunctorC c D J).map f ≫ A.placesOmitC c D d N' :=
  (A.placesPartsC c D I N').π_ext fun w => by
    rw [Category.assoc, Category.assoc, placesMap_πC, placesOmit_πC_assoc, placesOmit_πC, placesMap_πC_assoc,
      laurentFunctor_mapC, Route.complexMap_omitC]

@[reassoc] lemma omit_locC (d : I ⊆ J) (N) :
    (A.M N).omitC c D d ≫ A.locC c D I N =
      A.locC c D J N ≫ A.placesOmitC c D d N :=
  (A.placesPartsC c D I N).π_ext fun w => by
    rw [Category.assoc, Category.assoc, loc_πC, omit_locAtC, placesOmit_πC, loc_πC_assoc]

end

lemma placesOmit_reflC (N) : A.placesOmitC c D (Finset.Subset.refl J) N = 𝟙 _ :=
  (A.placesPartsC c D J N).π_ext fun w => by
    rw [placesOmit_πC, Station.omit_reflC, Category.id_comp, Category.comp_id]

lemma placesOmit_transC {I J H : Finset ℝ} (h : I ⊆ J) (i : J ⊆ H) (N) :
    A.placesOmitC c D (h.trans i) N = A.placesOmitC c D i N ≫ A.placesOmitC c D h N :=
  (A.placesPartsC c D I N).π_ext fun w => by
    rw [Category.assoc, placesOmit_πC, placesOmit_πC, placesOmit_πC_assoc, Station.omit_transC _ _ _ h i]

end Atlas

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
