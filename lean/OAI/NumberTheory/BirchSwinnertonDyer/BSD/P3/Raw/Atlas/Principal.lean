module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Station.Stable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Principal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.CompactPrincipal

/-!
# Principal sequence and omission

Child versions (including formal) of the corresponding operations in
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Principal` and
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.CompactPrincipal`.
The specializations are deliberately repeated closely here
for a tight crosswalk. Extra child argument before D.

The suffix `C` marks the child version, as in `Atlas.principalC`.
Choose `.f` for formal interiors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits Formal SharedCat Common

namespace Atlas

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (A : Atlas K S)
    {p : A.Partitions}
    {C : P4.Context} (c : Child) (D : Sheet C)
    (J : Finset ℝ)
    {N N' N'' : FRep (GalS K S)}


abbrev principalC (N : FRep (GalS K S)) : CochainComplex (PIP C) ℤ :=
  (A.M N).complexYC c D J

abbrev principalFunctorC :
    FRep (GalS K S) ⥤ CochainComplex (PIP C) ℤ where
  obj N := A.principalC c D J N
  map f := (A.coeffM f).complexMapYC c D J
  map_id := (A.glob.complexYC c D (globDial K S) J).map_id
  map_comp := (A.glob.complexYC c D (globDial K S) J).map_comp

instance : (A.principalFunctorC c D J).Additive :=
  inferInstanceAs (A.glob.complexYC c D (globDial K S) J).Additive

lemma principalFunctor_objC (N : FRep (GalS K S)) :
    (A.principalFunctorC c D J).obj N = A.principalC c D J N := rfl

lemma principalFunctor_mapC (f : N ⟶ N') :
    (A.principalFunctorC c D J).map f = (A.coeffM f).complexMapYC c D J := rfl

lemma principal_isSESC {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) :
    IsSES ((A.principalFunctorC c D J).map f) ((A.principalFunctorC c D J).map g) :=
  A.glob.complexY_isSESC c D (globDial K S) J h

variable (N)

namespace Partitions

variable {A} (p)

/-- Laurent to principal. -/
abbrev quotAtC (w : SPlace K S) : A.laurentC c D J N w.val ⟶ A.principalC c D J N :=
  p.quotAtWeak c D J N w

abbrev quotC : A.placesC c D J N ⟶ A.principalC c D J N :=
  (A.placesPartsC c D J N).desc (p.quotAtC c D J N)

@[reassoc] lemma ι_quotC (w : SPlace K S) :
    (A.placesPartsC c D J N).ι w ≫ p.quotC c D J N = p.quotAtC c D J N w :=
  (A.placesPartsC c D J N).ι_desc _ _

lemma principalRowSESC :
    RowSES (W := fun w : SPlace K S => A.laurentC c D J N w.val)
      (fun w => A.locAtC c D J N w.val) (p.quotAtC c D J N) :=
  p.principalRowSESWeak c D J N

lemma principalSESC : IsSES (A.locC c D J N) (p.quotC c D J N) :=
  p.principalRowSESC c D J N (A.placesPartsC c D J N)

@[reassoc] lemma quotAt_naturalityC {N} (f : N ⟶ N') (w : SPlace K S) :
    p.quotAtC c D J N w ≫ (A.principalFunctorC c D J).map f =
      (A.laurentFunctorC c D J w.val).map f ≫ p.quotAtC c D J N' w := by
  exact p.quotAtWeak_naturality c D J f w

@[reassoc] lemma quot_naturalityC {N} (f : N ⟶ N') :
    p.quotC c D J N ≫ (A.principalFunctorC c D J).map f =
      (A.placesFunctorC c D J).map f ≫ p.quotC c D J N' :=
  (A.placesPartsC c D J N).ι_ext fun w => by
    rw [ι_quotC_assoc, ι_placesMapC_assoc, ι_quotC, quotAt_naturalityC]

@[reassoc] lemma quotAt_omitC {I J : Finset ℝ} (h : I ⊆ J) (N) (w : SPlace K S) :
    p.quotAtC c D J N w ≫ (A.M N).omitYC c D h =
      (A.L N w.val).omitC c D h ≫ p.quotAtC c D I N w :=
  p.quotAtWeak_omit c D h N w

@[reassoc] lemma quot_omitC {I J : Finset ℝ} (h : I ⊆ J) (N) :
    p.quotC c D J N ≫ (A.M N).omitYC c D h =
      A.placesOmitC c D h N ≫ p.quotC c D I N :=
  (A.placesPartsC c D J N).ι_ext fun w => by
    rw [ι_quotC_assoc, ι_placesOmitC_assoc, ι_quotC, quotAt_omitC]

end Partitions
end Atlas

end BSD.P3.Raw


namespace BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits Formal _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex mappingFiber

open CategoryTheory Limits Formal SharedCat Common

namespace Atlas

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    {A : Atlas K S} (p : A.Partitions)
    {C : P4.Context} (c : Child) (D : Sheet C)
    (J : Finset ℝ)
    {N N' N'' : FRep (GalS K S)}


namespace Partitions

/-- Compact cohomology identified with principal cohomology one degree lower. -/
abbrev toPrincipalC (N) (i j) (hij : i+1=j) :
    (A.compactC c D J N).homology j ⟶ (A.principalC c D J N).homology i :=
  principalArrow (p.principalSESC c D J N) i j hij

@[reassoc] lemma toCompact_toPrincipalC (N i) :
    A.toCompactC c D J N i ≫ p.toPrincipalC c D J N i (i+1) rfl =
      homologyMap (p.quotC c D J N) i :=
  δ_principalArrow _ _ _ _

@[reassoc] lemma toCompactAt_toPrincipalC (N w i) :
    A.toCompactAtC c D J N w i ≫ p.toPrincipalC c D J N i (i+1) rfl =
      homologyMap (p.quotAtC c D J N w) i := by
  rw [toCompactAtC, Category.assoc, toCompact_toPrincipalC, ← homologyMap_comp, ι_quotC]

@[reassoc] lemma toPrincipal_naturalityC (f : N ⟶ N') (i j) (hij : i+1=j) :
    homologyMap ((A.compactFunctorC c D J).map f) j ≫ p.toPrincipalC c D J N' i j hij =
      p.toPrincipalC c D J N i j hij ≫ homologyMap ((A.principalFunctorC c D J).map f) i :=
  principalArrow_natural _ _ _ _ _
    (A.loc_naturalityC c D J f) (p.quot_naturalityC c D J f).symm i j hij

@[reassoc] lemma toPrincipal_omitC {I J : Finset ℝ} (h : I ⊆ J) (N) (i j) (hij : i+1=j) :
    homologyMap (A.compactOmitC c D h N) j ≫ p.toPrincipalC c D I N i j hij =
      p.toPrincipalC c D J N i j hij ≫ homologyMap ((A.M N).omitYC c D h) i :=
  principalArrow_natural _ _ _ _ _
    (A.omit_locC c D h N) (p.quot_omitC c D h N).symm i j hij

include p in
lemma isIso_compactOmitC {I J : Finset ℝ} (h : I ⊆ J) (hJ : ↑J ⊆ C.model.axes)
    (N j) (hj : j < (I.card : ℤ)) :
    IsIso (homologyMap (A.compactOmitC c D h N) j) := by
  rw [← isIso_comp_right_iff _ (p.toPrincipalC c D I N (j-1) j (by omega)),
    toPrincipal_omitC, isIso_comp_left_iff]
  exact (A.M N).isIso_omitYC c D h hJ _ (by omega)

include p in
lemma mono_compactOmitC {I J : Finset ℝ} (h : I ⊆ J) (hJ : ↑J ⊆ C.model.axes)
    (N j) (hj : j ≤ (I.card : ℤ)) :
    Mono (homologyMap (A.compactOmitC c D h N) j) := by
  rw [← mono_comp_iff_of_mono _ (p.toPrincipalC c D I N (j-1) j (by omega)),
    toPrincipal_omitC, mono_comp_iff_of_isIso]
  exact (A.M N).mono_omitYC c D h hJ _ (by omega)

@[reassoc] lemma laurentAlpha_quotAtC (N) (w : SPlace K S) (i) :
    A.laurentAlphaC c D J N w.val i ≫ homologyMap (p.quotAtC c D J N w) i =
      (D.PWC c).map (N.obj.toCompactAt A.ref w i) ≫ A.alphaC c D J N (i+1) ≫
        p.toPrincipalC c D J N i (i+1) rfl := by
  rw [← p.toCompactAt_toPrincipalC, ← Category.assoc, laurentAlpha_toCompactAtC, Category.assoc]

end Partitions
end Atlas

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
