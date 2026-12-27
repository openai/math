module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.CompareLocalAlpha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Compact

/-!
# Places and compact comparisons

Child versions (including formal) of the corresponding operations in
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.Places` and
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Compact`.
The specializations are deliberately repeated closely here
for a tight crosswalk. Extra child argument before D.

The suffix `C` marks the child version, as in `Atlas.placesEvalC`.
Choose `.f` for formal interiors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits Formal SharedCat Common

namespace Atlas

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (A : Atlas K S)
    {C : P4.Context} (c : Child) (D : Sheet C)
    (J : Finset ℝ)
    {N N' N'' : FRep (GalS K S)}

open _root_.HomologicalComplex HomologicalComplex

variable (N)

def placesEvalC : (D.CWC c).obj (N.obj.ambientLocal A.ref) ⟶ A.placesC c D J N :=
  ((A.ambientParts N).map (D.CWC c)).diag (A.placesPartsC c D J N)
    fun w => A.laurentEvalC c D J N w.val

@[reassoc] lemma placesEval_πC (w) :
    A.placesEvalC c D J N ≫ (A.placesPartsC c D J N).π w =
      (D.CWC c).map ((A.ambientParts N).π w) ≫ A.laurentEvalC c D J N w.val :=
  ((A.ambientParts N).map (D.CWC c)).diag_π _ _ _

@[reassoc] lemma ι_placesEvalC (w) :
    (D.CWC c).map ((A.ambientParts N).ι w) ≫ A.placesEvalC c D J N =
      A.laurentEvalC c D J N w.val ≫ (A.placesPartsC c D J N).ι w :=
  ((A.ambientParts N).map (D.CWC c)).ι_diag _ _ _

@[reassoc] lemma meroEval_locC :
    A.meroEvalC c D J N ≫ A.locC c D J N =
      (D.CWC c).map (N.obj.ambientLocMap A.ref) ≫ A.placesEvalC c D J N :=
  (A.placesPartsC c D J N).π_ext fun w => by
    have h : N.obj.ambientLocMap A.ref ≫ (A.ambientParts N).π w =
        N.obj.ambientLocAt A.ref w.val :=
      piComplex.lift_π ..
    rw [Category.assoc, loc_πC, meroEval_locAtC, Category.assoc, placesEval_πC]
    rw [← h, Functor.map_comp_assoc]

variable {N}

@[reassoc] lemma placesEval_naturalityC (f : N ⟶ N') :
    A.placesEvalC c D J N ≫ (A.placesFunctorC c D J).map f =
      (D.CWC c).map (f.hom.ambientLocal A.ref) ≫ A.placesEvalC c D J N' :=
  (A.placesPartsC c D J N').π_ext fun w => by
    have h : f.hom.ambientLocal A.ref ≫ (A.ambientParts N').π w =
        (A.ambientParts N).π w ≫ (f.hom.loc A.ref w.val).ambient (A.ref.loc w.val) :=
      piComplex.map_π ..
    rw [Category.assoc, Category.assoc, placesMap_πC, placesEval_πC_assoc, placesEval_πC, laurentEval_naturalityC,
      ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, h]

@[reassoc] lemma placesEval_omitC {I J : Finset ℝ} (h : I ⊆ J) (N) :
    A.placesEvalC c D J N ≫ A.placesOmitC c D h N = A.placesEvalC c D I N :=
  (A.placesPartsC c D I N).π_ext fun w => by
    rw [Category.assoc, placesOmit_πC, placesEval_πC_assoc, laurentEval_omitC, placesEval_πC]

attribute [local instance] CRep.quasiIso_ambientLocalRes loc_quasiIso

def placesAlphaC (N : FRep (GalS K S)) (i : ℤ) :
    (D.PWC c).obj (N.obj.localH A.ref i) ⟶ (A.placesC c D J N).homology i :=
  transfer (D.PWC c) (A.placesEvalC c D J N) (N.obj.ambientLocalRes A.ref) i

@[reassoc]
lemma placesAlpha_facC (N : FRep (GalS K S)) (i : ℤ) :
    (D.PWC c).map (homologyMap (N.obj.ambientLocalRes A.ref) i) ≫ A.placesAlphaC c D J N i =
      ((N.obj.ambientLocal A.ref).mapHomologyIso (D.PWC c) i).inv ≫
        homologyMap (A.placesEvalC c D J N) i :=
  transfer_fac (D.PWC c) (A.placesEvalC c D J N) _ i

lemma mono_placesAlpha_iffC (N : FRep (GalS K S)) (i : ℤ) :
    Mono (A.placesAlphaC c D J N i) ↔ Mono (homologyMap (A.placesEvalC c D J N) i) :=
  mono_transfer_iff (D.PWC c) (A.placesEvalC c D J N) _ i

lemma epi_placesAlpha_iffC (N : FRep (GalS K S)) (i : ℤ) :
    Epi (A.placesAlphaC c D J N i) ↔ Epi (homologyMap (A.placesEvalC c D J N) i) :=
  epi_transfer_iff (D.PWC c) (A.placesEvalC c D J N) _ i

lemma isIso_placesAlpha_iffC (N : FRep (GalS K S)) (i : ℤ) :
    IsIso (A.placesAlphaC c D J N i) ↔ IsIso (homologyMap (A.placesEvalC c D J N) i) :=
  isIso_transfer_iff (D.PWC c) (A.placesEvalC c D J N) _ i

@[reassoc]
lemma placesAlpha_naturalityC (f : N ⟶ N') (i : ℤ) :
    A.placesAlphaC c D J N i ≫ homologyMap ((A.placesFunctorC c D J).map f) i =
      (D.PWC c).map (f.hom.localH A.ref i) ≫ A.placesAlphaC c D J N' i :=
  (transfer_naturality (D.PWC c) (A.placesEvalC c D J N) (N.obj.ambientLocalRes A.ref)
    (A.placesEvalC c D J N') (N'.obj.ambientLocalRes A.ref) _ (f.hom.localCochains A.ref) _
    (A.placesEval_naturalityC c D J f).symm (CRep.ambientLocalRes_naturality _ _) i).symm

@[reassoc]
lemma placesAlpha_δC
    {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) (i : ℤ) :
    A.placesAlphaC c D J N'' i ≫ (A.places_isSESC c D J h).δ i =
      (D.PWC c).map ((h.strict.localCochains A.ref).δ i) ≫ A.placesAlphaC c D J N (i+1) :=
  (transfer_δ' (D.PWC c) (h.strict.ambientLocal A.ref) (h.strict.localCochains A.ref)
    (A.places_isSESC c D J h)
    (A.placesEvalC c D J N) (A.placesEvalC c D J N') (A.placesEvalC c D J N'')
    (N.obj.ambientLocalRes A.ref)
    (N'.obj.ambientLocalRes A.ref)
    (N''.obj.ambientLocalRes A.ref)
    (A.placesEval_naturalityC c D J f).symm (A.placesEval_naturalityC c D J g).symm
    (CRep.ambientLocalRes_naturality _ _) (CRep.ambientLocalRes_naturality _ _)
    i _ rfl).symm

@[reassoc]
lemma placesAlpha_omitC {I J : Finset ℝ} (h : I ⊆ J) (N : FRep (GalS K S)) (i : ℤ) :
    A.placesAlphaC c D J N i ≫ homologyMap (A.placesOmitC c D h N) i =
      A.placesAlphaC c D I N i :=
  transfer_post (D.PWC c) _ (N.obj.ambientLocalRes A.ref) _ _ _ (A.placesEval_omitC c D h N)

variable (N)

@[reassoc] lemma meroAlpha_locC (i) :
    A.meroAlphaC c D J N i ≫ homologyMap (A.locC c D J N) i =
      (D.PWC c).map (N.obj.locH A.ref i) ≫ A.placesAlphaC c D J N i :=
  (transfer_naturality (D.PWC c) (A.meroEvalC c D J N)
    (N.obj.ambientRes (ContinuousMonoidHom.id _))
    (A.placesEvalC c D J N) (N.obj.ambientLocalRes A.ref) _ (N.obj.locMap A.ref) _
    (A.meroEval_locC c D J N).symm (CRep.ambientRes_locMap A.ref).symm i).symm

@[reassoc] lemma placesAlpha_πC (i w) :
    A.placesAlphaC c D J N i ≫ homologyMap ((A.placesPartsC c D J N).π w) i =
      (D.PWC c).map (N.obj.localProj A.ref w i) ≫ A.laurentAlphaC c D J N w.val i :=
  (transfer_naturality (D.PWC c) (A.placesEvalC c D J N) (N.obj.ambientLocalRes A.ref)
    (A.laurentEvalC c D J N w.val)
    ((N.obj.loc A.ref w.val).ambientRes (A.ref.loc w.val))
    _ (piComplex.π _ w) _ (A.placesEval_πC c D J N w).symm
    (piComplex.map_π (fun w : SPlace K S =>
      (N.obj.loc A.ref w.val).ambientRes (A.ref.loc w.val)) w).symm i).symm

@[reassoc] lemma ι_placesAlphaC (i w) :
    (D.PWC c).map (N.obj.localIncl A.ref w i) ≫ A.placesAlphaC c D J N i =
      A.laurentAlphaC c D J N w.val i ≫ homologyMap ((A.placesPartsC c D J N).ι w) i :=
  (((A.arithmeticParts N i).map (D.PWC c)).comm_ι_iff_comm_π
    ((A.placesPartsC c D J N).homology i)
    (A.placesAlphaC c D J N i) (fun w => A.laurentAlphaC c D J N w.val i)).mpr
    (A.placesAlpha_πC c D J N i) w

lemma mono_placesAlpha_iff_laurentC (i) :
    Mono (A.placesAlphaC c D J N i) ↔
      ∀ w : SPlace K S, Mono (A.laurentAlphaC c D J N w.val i) :=
  ((A.arithmeticParts N i).map (D.PWC c)).mono_iff_of_π
    ((A.placesPartsC c D J N).homology i)
    (A.placesAlphaC c D J N i) (fun w => A.laurentAlphaC c D J N w.val i)
    (A.placesAlpha_πC c D J N i)

lemma epi_placesAlpha_iff_laurentC (i) :
    Epi (A.placesAlphaC c D J N i) ↔
      ∀ w : SPlace K S, Epi (A.laurentAlphaC c D J N w.val i) :=
  ((A.arithmeticParts N i).map (D.PWC c)).epi_iff_of_π
    ((A.placesPartsC c D J N).homology i)
    (A.placesAlphaC c D J N i) (fun w => A.laurentAlphaC c D J N w.val i)
    (A.placesAlpha_πC c D J N i)

lemma isIso_placesAlpha_iff_laurentC (i) :
    IsIso (A.placesAlphaC c D J N i) ↔
      ∀ w : SPlace K S, IsIso (A.laurentAlphaC c D J N w.val i) :=
  ((A.arithmeticParts N i).map (D.PWC c)).isIso_iff_of_π
    ((A.placesPartsC c D J N).homology i)
    (A.placesAlphaC c D J N i) (fun w => A.laurentAlphaC c D J N w.val i)
    (A.placesAlpha_πC c D J N i)

end Atlas

end BSD.P3.Raw


namespace BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits Formal _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

open CategoryTheory Limits Formal SharedCat Common

namespace Atlas

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (A : Atlas K S)
    {C : P4.Context} (c : Child) (D : Sheet C)
    (J : Finset ℝ)
    {N N' N'' : FRep (GalS K S)}

/-- Compact-support cochain complex. -/
abbrev compactC (N : FRep (GalS K S)) : CochainComplex (PIP C) ℤ :=
  mappingFiber (A.locC c D J N)

abbrev compactFunctorC : FRep (GalS K S) ⥤ CochainComplex (PIP C) ℤ :=
  fiberComplexFunctor (A.locNatC c D J)

lemma compactFunctor_objC (N) : (A.compactFunctorC c D J).obj N = A.compactC c D J N := rfl

lemma compactFunctor_mapC (f : N ⟶ N') :
    (A.compactFunctorC c D J).map f =
      mappingFiber.map _ _ _ _ (A.loc_naturalityC c D J f) := rfl

lemma compact_isSESC {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) :
    IsSES ((A.compactFunctorC c D J).map f) ((A.compactFunctorC c D J).map g) :=
  mappingFiber.isSES_map (A.mero_isSESC c D J h) (A.places_isSESC c D J h)
    (h := A.loc_naturalityC c D J f) (h' := A.loc_naturalityC c D J g)

abbrev compactOmitC {I J : Finset ℝ} (h : I ⊆ J) (N) :
    A.compactC c D J N ⟶ A.compactC c D I N :=
  mappingFiber.map _ _ _ _ (A.omit_locC c D h N)

@[reassoc] lemma compactOmit_naturalityC {I J : Finset ℝ} (h : I ⊆ J) (f : N ⟶ N') :
    A.compactOmitC c D h N ≫ (A.compactFunctorC c D I).map f =
      (A.compactFunctorC c D J).map f ≫ A.compactOmitC c D h N' := by
  unfold compactOmitC
  rw [compactFunctor_mapC, ← mappingFiber.map_comp, ← mappingFiber.map_comp]
  exact agreeFiber ((A.coeffM f).complexMap_omitC c D h).symm (A.placesOmit_naturalityC c D h f)

lemma compactOmit_reflC (N) : A.compactOmitC c D (Finset.Subset.refl J) N = 𝟙 _ := by
  simp only [compactOmitC, Station.omit_reflC, placesOmit_reflC, mappingFiber.map_id]

lemma compactOmit_transC {I J H : Finset ℝ} (h : I ⊆ J) (i : J ⊆ H) (N) :
    A.compactOmitC c D (h.trans i) N = A.compactOmitC c D i N ≫ A.compactOmitC c D h N := by
  unfold compactOmitC
  rw [← mappingFiber.map_comp]
  exact agreeFiber ((A.M N).omit_transC c D h i) (A.placesOmit_transC c D h i N)

/-- Comparison chain map. -/
def evalC (N : FRep (GalS K S)) :
    (D.CWC c).obj (N.obj.ambientCompact A.ref) ⟶ A.compactC c D J N :=
  mappingFiber.mapOver (D.PWC c) _ _ _ _ (A.meroEval_locC c D J N)

@[reassoc] lemma eval_naturalityC (f : N ⟶ N') :
    A.evalC c D J N ≫ (A.compactFunctorC c D J).map f =
      (D.CWC c).map (f.hom.ambientCompact A.ref) ≫ A.evalC c D J N' := by
  unfold evalC CRep.Hom.ambientCompact
  rw [compactFunctor_mapC, mappingFiber.mapOver_map, mappingFiber.map_mapOver]
  exact agreeOver (D.PWC c) (A.meroEval_naturalityC c D J f) (A.placesEval_naturalityC c D J f)

@[reassoc] lemma eval_omitC {I J : Finset ℝ} (h : I ⊆ J) (N) :
    A.evalC c D J N ≫ A.compactOmitC c D h N = A.evalC c D I N := by
  unfold evalC compactOmitC
  rw [mappingFiber.mapOver_map]
  exact agreeOver (D.PWC c) (A.meroEval_omitC c D h N) (A.placesEval_omitC c D h N)

attribute [local instance] CRep.quasiIso_ambientCompactRes CRep.quasiIso_ambientLocalRes

/-- Ordinary comparison map for compact supports. -/
def alphaC (N : FRep (GalS K S)) (i : ℤ) :
    (D.PWC c).obj (N.obj.Hc A.ref i) ⟶ (A.compactC c D J N).homology i :=
  transfer (D.PWC c) (A.evalC c D J N) (N.obj.ambientCompactRes A.ref) i

@[reassoc]
lemma alpha_facC (N : FRep (GalS K S)) (i : ℤ) :
    (D.PWC c).map (homologyMap (N.obj.ambientCompactRes A.ref) i) ≫ A.alphaC c D J N i =
      ((N.obj.ambientCompact A.ref).mapHomologyIso (D.PWC c) i).inv ≫
        homologyMap (A.evalC c D J N) i :=
  transfer_fac (D.PWC c) (A.evalC c D J N) _ i

lemma mono_alpha_iffC (N : FRep (GalS K S)) (i : ℤ) :
    Mono (A.alphaC c D J N i) ↔ Mono (homologyMap (A.evalC c D J N) i) :=
  mono_transfer_iff (D.PWC c) (A.evalC c D J N) _ i

lemma epi_alpha_iffC (N : FRep (GalS K S)) (i : ℤ) :
    Epi (A.alphaC c D J N i) ↔ Epi (homologyMap (A.evalC c D J N) i) :=
  epi_transfer_iff (D.PWC c) (A.evalC c D J N) _ i

lemma isIso_alpha_iffC (N : FRep (GalS K S)) (i : ℤ) :
    IsIso (A.alphaC c D J N i) ↔ IsIso (homologyMap (A.evalC c D J N) i) :=
  isIso_transfer_iff (D.PWC c) (A.evalC c D J N) _ i

@[reassoc]
lemma alpha_naturalityC (f : N ⟶ N') (i : ℤ) :
    A.alphaC c D J N i ≫ homologyMap ((A.compactFunctorC c D J).map f) i =
      (D.PWC c).map (f.hom.Hc A.ref i) ≫ A.alphaC c D J N' i :=
  (transfer_naturality (D.PWC c) (A.evalC c D J N) (N.obj.ambientCompactRes A.ref)
    (A.evalC c D J N') (N'.obj.ambientCompactRes A.ref) _ (f.hom.compact A.ref) _
    (A.eval_naturalityC c D J f).symm (CRep.ambientCompactRes_naturality _ _) i).symm

@[reassoc]
lemma alpha_δC
    {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) (i : ℤ) :
    A.alphaC c D J N'' i ≫ (A.compact_isSESC c D J h).δ i =
      (D.PWC c).map (h.strict.δc A.ref i) ≫ A.alphaC c D J N (i+1) :=
  (transfer_δ' (D.PWC c) (h.strict.ambientCompact A.ref) (h.strict.compact A.ref)
    (A.compact_isSESC c D J h)
    (A.evalC c D J N) (A.evalC c D J N') (A.evalC c D J N'')
    (N.obj.ambientCompactRes A.ref)
    (N'.obj.ambientCompactRes A.ref)
    (N''.obj.ambientCompactRes A.ref)
    (A.eval_naturalityC c D J f).symm (A.eval_naturalityC c D J g).symm
    (CRep.ambientCompactRes_naturality _ _) (CRep.ambientCompactRes_naturality _ _)
    i _ rfl).symm

@[reassoc]
lemma alpha_omitC {I J : Finset ℝ} (h : I ⊆ J) (N : FRep (GalS K S)) (i : ℤ) :
    A.alphaC c D J N i ≫ homologyMap (A.compactOmitC c D h N) i =
      A.alphaC c D I N i :=
  transfer_post (D.PWC c) _ (N.obj.ambientCompactRes A.ref) _ _ _ (A.eval_omitC c D h N)

variable (N)

abbrev fromCompactC (i : ℤ) :
    (A.compactC c D J N).homology i ⟶ (A.meroC c D J N).homology i :=
  homologyMap (mappingFiber.π (A.locC c D J N)) i

abbrev toCompactC (i : ℤ) :
    (A.placesC c D J N).homology i ⟶ (A.compactC c D J N).homology (i+1) :=
  mappingFiber.δ (A.locC c D J N) i

abbrev toCompactAtC (w : SPlace K S) (i : ℤ) :
    (A.laurentC c D J N w.val).homology i ⟶ (A.compactC c D J N).homology (i+1) :=
  homologyMap ((A.placesPartsC c D J N).ι w) i ≫ A.toCompactC c D J N i

lemma loc_exact₁C (i) :
    ExactPair (A.toCompactC c D J N i) (A.fromCompactC c D J N (i+1)) :=
  mappingFiber.exact₁ ..

lemma loc_exact₂C (i) :
    ExactPair (A.fromCompactC c D J N i) (homologyMap (A.locC c D J N) i) :=
  mappingFiber.exact₂ ..

lemma loc_exact₃C (i) :
    ExactPair (homologyMap (A.locC c D J N) i) (A.toCompactC c D J N i) :=
  mappingFiber.exact₃ ..

@[reassoc] lemma alpha_fromCompactC (i) :
    A.alphaC c D J N i ≫ A.fromCompactC c D J N i =
      (D.PWC c).map (N.obj.fromCompact A.ref i) ≫ A.meroAlphaC c D J N i :=
  (transfer_naturality (D.PWC c) (A.evalC c D J N) (N.obj.ambientCompactRes A.ref)
    (A.meroEvalC c D J N) (N.obj.ambientRes (ContinuousMonoidHom.id _))
    (mappingFiber.π _) (mappingFiber.π _) (mappingFiber.π _)
    (mappingFiber.mapOver_π ..).symm (mappingFiber.map_π ..).symm i).symm

@[reassoc] lemma placesAlpha_toCompactC (i) :
    A.placesAlphaC c D J N i ≫ A.toCompactC c D J N i =
      (D.PWC c).map (N.obj.toCompact A.ref i) ≫ A.alphaC c D J N (i+1) :=
  (transfer_over (D.PWC c) (A.placesEvalC c D J N) (N.obj.ambientLocalRes A.ref)
    (A.evalC c D J N) (N.obj.ambientCompactRes A.ref) i (i+1)
    _ (N.obj.toCompact A.ref i) (A.toCompactC c D J N i)
    (mappingFiber.overH_δ' (D.PWC c) _ _ _ _ (A.meroEval_locC c D J N) i _ rfl)
    (mappingFiber.δ_natural ..).symm).symm

@[reassoc] lemma laurentAlpha_toCompactAtC (w : SPlace K S) (i) :
    A.laurentAlphaC c D J N w.val i ≫ A.toCompactAtC c D J N w i =
      (D.PWC c).map (N.obj.toCompactAt A.ref w i) ≫ A.alphaC c D J N (i+1) := by
  rw [toCompactAtC, CRep.toCompactAt, Functor.map_comp_assoc,
    ← placesAlpha_toCompactC, ← Category.assoc, ← ι_placesAlphaC, Category.assoc]

variable {N}

@[reassoc] lemma fromCompact_naturalityC (f : N ⟶ N') (i) :
    homologyMap ((A.compactFunctorC c D J).map f) i ≫ A.fromCompactC c D J N' i =
      A.fromCompactC c D J N i ≫ homologyMap ((A.meroFunctorC c D J).map f) i :=
  mappingFiber.π_natural _ _ _ _ (A.loc_naturalityC c D J f) i

@[reassoc] lemma toCompact_naturalityC (f : N ⟶ N') (i) :
    homologyMap ((A.placesFunctorC c D J).map f) i ≫ A.toCompactC c D J N' i =
      A.toCompactC c D J N i ≫ homologyMap ((A.compactFunctorC c D J).map f) (i+1) :=
  mappingFiber.δ_natural _ _ _ _ (A.loc_naturalityC c D J f) i

@[reassoc] lemma toCompactAt_naturalityC (f : N ⟶ N') (w : SPlace K S) (i) :
    homologyMap ((A.laurentFunctorC c D J w.val).map f) i ≫ A.toCompactAtC c D J N' w i =
      A.toCompactAtC c D J N w i ≫ homologyMap ((A.compactFunctorC c D J).map f) (i+1) := by
  unfold toCompactAtC
  rw [← Category.assoc, ← homologyMap_comp, ← ι_placesMapC, homologyMap_comp,
    Category.assoc, toCompact_naturalityC, Category.assoc]

@[reassoc] lemma fromCompact_omitC {I J : Finset ℝ} (h : I ⊆ J) (N) (i) :
    homologyMap (A.compactOmitC c D h N) i ≫ A.fromCompactC c D I N i =
      A.fromCompactC c D J N i ≫ homologyMap ((A.M N).omitC c D h) i :=
  mappingFiber.π_natural _ _ _ _ (A.omit_locC c D h N) i

@[reassoc] lemma toCompact_omitC {I J : Finset ℝ} (h : I ⊆ J) (N) (i) :
    homologyMap (A.placesOmitC c D h N) i ≫ A.toCompactC c D I N i =
      A.toCompactC c D J N i ≫ homologyMap (A.compactOmitC c D h N) (i+1) :=
  mappingFiber.δ_natural _ _ _ _ (A.omit_locC c D h N) i

@[reassoc] lemma toCompactAt_omitC {I J : Finset ℝ} (h : I ⊆ J) (N) (w : SPlace K S) (i) :
    homologyMap ((A.L N w.val).omitC c D h) i ≫ A.toCompactAtC c D I N w i =
      A.toCompactAtC c D J N w i ≫ homologyMap (A.compactOmitC c D h N) (i+1) := by
  unfold toCompactAtC
  rw [← Category.assoc, ← homologyMap_comp, ← ι_placesOmitC, homologyMap_comp,
    Category.assoc, toCompact_omitC, Category.assoc]

end Atlas

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
