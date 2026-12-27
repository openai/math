module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.CompactLocalAlpha

/-!
# Meromorphic and local comparisons

Child versions (including formal) of the corresponding operations in
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.CompactLocalAlpha`.
The specializations are deliberately repeated closely here
for a tight crosswalk. Extra child argument before D.

The suffix `C` marks the child version, as in `Atlas.meroEvalC`.
Choose `.f` for formal interiors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Formal SharedCat Common

namespace Atlas

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (A : Atlas K S)
    {C : P4.Context} (c : Child) (D : Sheet C)
    (J : Finset ℝ)
    {N N' N'' : FRep (GalS K S)}

open _root_.HomologicalComplex HomologicalComplex

attribute [local instance] loc_quasiIso

def meroEvalC (N : FRep (GalS K S)) :
    (D.CWC c).obj (N.obj.homogeneous) ⟶ A.meroC c D J N :=
  (A.M N).evalC c D J

@[reassoc]
lemma meroEval_naturalityC (f : N ⟶ N') :
    A.meroEvalC c D J N ≫ (A.meroFunctorC c D J).map f =
      (D.CWC c).map (f.hom.homogeneous) ≫ A.meroEvalC c D J N' :=
  (A.coeffM f).eval_naturalC c D J

@[reassoc]
lemma meroEval_omitC {I J : Finset ℝ} (h : I ⊆ J) (N : FRep (GalS K S)) :
    A.meroEvalC c D J N ≫ (A.M N).omitC c D h = A.meroEvalC c D I N :=
  (A.M N).eval_omitC c D h

def meroAlphaC (N : FRep (GalS K S)) (i : ℤ) :
    (D.PWC c).obj (N.obj.H i) ⟶ (A.meroC c D J N).homology i :=
  transfer (D.PWC c) (A.meroEvalC c D J N) (N.obj.ambientRes (ContinuousMonoidHom.id _)) i

@[reassoc]
lemma meroAlpha_facC (N : FRep (GalS K S)) (i : ℤ) :
    (D.PWC c).map (homologyMap (N.obj.ambientRes (ContinuousMonoidHom.id _)) i) ≫ A.meroAlphaC c D J N i =
      ((N.obj.homogeneous).mapHomologyIso (D.PWC c) i).inv ≫
        homologyMap (A.meroEvalC c D J N) i :=
  transfer_fac (D.PWC c) (A.meroEvalC c D J N) _ i

lemma mono_meroAlpha_iffC (N : FRep (GalS K S)) (i : ℤ) :
    Mono (A.meroAlphaC c D J N i) ↔ Mono (homologyMap (A.meroEvalC c D J N) i) :=
  mono_transfer_iff (D.PWC c) (A.meroEvalC c D J N) _ i

lemma epi_meroAlpha_iffC (N : FRep (GalS K S)) (i : ℤ) :
    Epi (A.meroAlphaC c D J N i) ↔ Epi (homologyMap (A.meroEvalC c D J N) i) :=
  epi_transfer_iff (D.PWC c) (A.meroEvalC c D J N) _ i

lemma isIso_meroAlpha_iffC (N : FRep (GalS K S)) (i : ℤ) :
    IsIso (A.meroAlphaC c D J N i) ↔ IsIso (homologyMap (A.meroEvalC c D J N) i) :=
  isIso_transfer_iff (D.PWC c) (A.meroEvalC c D J N) _ i

@[reassoc]
lemma meroAlpha_naturalityC (f : N ⟶ N') (i : ℤ) :
    A.meroAlphaC c D J N i ≫ homologyMap ((A.meroFunctorC c D J).map f) i =
      (D.PWC c).map (f.hom.H i) ≫ A.meroAlphaC c D J N' i :=
  (transfer_naturality (D.PWC c) (A.meroEvalC c D J N) (N.obj.ambientRes (ContinuousMonoidHom.id _))
    (A.meroEvalC c D J N') (N'.obj.ambientRes (ContinuousMonoidHom.id _)) _ (f.hom.cochains) _
    (A.meroEval_naturalityC c D J f).symm (CRep.ambientRes_naturality _) i).symm

@[reassoc]
lemma meroAlpha_δC
    {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) (i : ℤ) :
    A.meroAlphaC c D J N'' i ≫ (A.mero_isSESC c D J h).δ i =
      (D.PWC c).map (h.strict.δ i) ≫ A.meroAlphaC c D J N (i+1) :=
  (transfer_δ' (D.PWC c) (h.strict.homogeneous) (h.strict.cochains)
    (A.mero_isSESC c D J h)
    (A.meroEvalC c D J N) (A.meroEvalC c D J N') (A.meroEvalC c D J N'')
    (N.obj.ambientRes (ContinuousMonoidHom.id _))
    (N'.obj.ambientRes (ContinuousMonoidHom.id _))
    (N''.obj.ambientRes (ContinuousMonoidHom.id _))
    (A.meroEval_naturalityC c D J f).symm (A.meroEval_naturalityC c D J g).symm
    (CRep.ambientRes_naturality _) (CRep.ambientRes_naturality _)
    i _ rfl).symm

@[reassoc]
lemma meroAlpha_omitC {I J : Finset ℝ} (h : I ⊆ J) (N : FRep (GalS K S)) (i : ℤ) :
    A.meroAlphaC c D J N i ≫ homologyMap ((A.M N).omitC c D h) i =
      A.meroAlphaC c D I N i :=
  transfer_post (D.PWC c) _ (N.obj.ambientRes (ContinuousMonoidHom.id _)) _ _ _ (A.meroEval_omitC c D h N)

def laurentEvalC (N : FRep (GalS K S)) (w : Place K) :
    (D.CWC c).obj ((N.obj.loc A.ref w).ambient (A.ref.loc w)) ⟶ A.laurentC c D J N w :=
  (A.L N w).evalC c D J

@[reassoc]
lemma laurentEval_naturalityC (w : Place K) (f : N ⟶ N') :
    A.laurentEvalC c D J N w ≫ (A.laurentFunctorC c D J w).map f =
      (D.CWC c).map ((f.hom.loc A.ref w).ambient (A.ref.loc w)) ≫ A.laurentEvalC c D J N' w :=
  (A.coeffL w f).eval_naturalC c D J

@[reassoc]
lemma laurentEval_omitC {I J : Finset ℝ} (h : I ⊆ J) (N : FRep (GalS K S)) (w : Place K) :
    A.laurentEvalC c D J N w ≫ (A.L N w).omitC c D h = A.laurentEvalC c D I N w :=
  (A.L N w).eval_omitC c D h

def laurentAlphaC (N : FRep (GalS K S)) (w : Place K) (i : ℤ) :
    (D.PWC c).obj ((N.obj.loc A.ref w).H i) ⟶ (A.laurentC c D J N w).homology i :=
  transfer (D.PWC c) (A.laurentEvalC c D J N w) ((N.obj.loc A.ref w).ambientRes (A.ref.loc w)) i

@[reassoc]
lemma laurentAlpha_facC (N : FRep (GalS K S)) (w : Place K) (i : ℤ) :
    (D.PWC c).map (homologyMap ((N.obj.loc A.ref w).ambientRes (A.ref.loc w)) i) ≫ A.laurentAlphaC c D J N w i =
      (((N.obj.loc A.ref w).ambient (A.ref.loc w)).mapHomologyIso (D.PWC c) i).inv ≫
        homologyMap (A.laurentEvalC c D J N w) i :=
  transfer_fac (D.PWC c) (A.laurentEvalC c D J N w) _ i

lemma mono_laurentAlpha_iffC (N : FRep (GalS K S)) (w : Place K) (i : ℤ) :
    Mono (A.laurentAlphaC c D J N w i) ↔ Mono (homologyMap (A.laurentEvalC c D J N w) i) :=
  mono_transfer_iff (D.PWC c) (A.laurentEvalC c D J N w) _ i

lemma epi_laurentAlpha_iffC (N : FRep (GalS K S)) (w : Place K) (i : ℤ) :
    Epi (A.laurentAlphaC c D J N w i) ↔ Epi (homologyMap (A.laurentEvalC c D J N w) i) :=
  epi_transfer_iff (D.PWC c) (A.laurentEvalC c D J N w) _ i

lemma isIso_laurentAlpha_iffC (N : FRep (GalS K S)) (w : Place K) (i : ℤ) :
    IsIso (A.laurentAlphaC c D J N w i) ↔ IsIso (homologyMap (A.laurentEvalC c D J N w) i) :=
  isIso_transfer_iff (D.PWC c) (A.laurentEvalC c D J N w) _ i

@[reassoc]
lemma laurentAlpha_naturalityC (w : Place K) (f : N ⟶ N') (i : ℤ) :
    A.laurentAlphaC c D J N w i ≫ homologyMap ((A.laurentFunctorC c D J w).map f) i =
      (D.PWC c).map ((f.hom.loc A.ref w).H i) ≫ A.laurentAlphaC c D J N' w i :=
  (transfer_naturality (D.PWC c) (A.laurentEvalC c D J N w) ((N.obj.loc A.ref w).ambientRes (A.ref.loc w))
    (A.laurentEvalC c D J N' w) ((N'.obj.loc A.ref w).ambientRes (A.ref.loc w)) _ ((f.hom.loc A.ref w).cochains) _
    (A.laurentEval_naturalityC c D J w f).symm (CRep.ambientRes_naturality _) i).symm

@[reassoc]
lemma laurentAlpha_δC (w : Place K)
    {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) (i : ℤ) :
    A.laurentAlphaC c D J N'' w i ≫ (A.laurent_isSESC c D J w h).δ i =
      (D.PWC c).map ((h.strict.loc A.ref w).δ i) ≫ A.laurentAlphaC c D J N w (i+1) :=
  (transfer_δ' (D.PWC c) ((h.strict.loc A.ref w).ambient _ (A.ref.loc_injective w)) ((h.strict.loc A.ref w).cochains)
    (A.laurent_isSESC c D J w h)
    (A.laurentEvalC c D J N w) (A.laurentEvalC c D J N' w) (A.laurentEvalC c D J N'' w)
    ((N.obj.loc A.ref w).ambientRes (A.ref.loc w))
    ((N'.obj.loc A.ref w).ambientRes (A.ref.loc w))
    ((N''.obj.loc A.ref w).ambientRes (A.ref.loc w))
    (A.laurentEval_naturalityC c D J w f).symm (A.laurentEval_naturalityC c D J w g).symm
    (CRep.ambientRes_naturality _) (CRep.ambientRes_naturality _)
    i _ rfl).symm

@[reassoc]
lemma laurentAlpha_omitC {I J : Finset ℝ} (h : I ⊆ J) (N : FRep (GalS K S)) (w : Place K) (i : ℤ) :
    A.laurentAlphaC c D J N w i ≫ homologyMap ((A.L N w).omitC c D h) i =
      A.laurentAlphaC c D I N w i :=
  transfer_post (D.PWC c) _ ((N.obj.loc A.ref w).ambientRes (A.ref.loc w)) _ _ _ (A.laurentEval_omitC c D h N w)

@[reassoc] lemma meroEval_locAtC (N w) :
    A.meroEvalC c D J N ≫ A.locAtC c D J N w =
      (D.CWC c).map (N.obj.ambientLocAt A.ref w) ≫ A.laurentEvalC c D J N w :=
  (A.locRoute N w).eval_naturalC c D J

@[reassoc] lemma meroAlpha_locAtC (N w i) :
    A.meroAlphaC c D J N i ≫ homologyMap (A.locAtC c D J N w) i =
      (D.PWC c).map (N.obj.locAtH A.ref w i) ≫ A.laurentAlphaC c D J N w i :=
  (transfer_naturality (D.PWC c) (A.meroEvalC c D J N)
    (N.obj.ambientRes (ContinuousMonoidHom.id _))
    (A.laurentEvalC c D J N w)
    ((N.obj.loc A.ref w).ambientRes (A.ref.loc w))
    _ (N.obj.locAt A.ref w) _
    (A.meroEval_locAtC c D J N w).symm (CRep.ambientRes_locAt A.ref w).symm i).symm

/-! ### Arbitrary local coefficient -/

abbrev anyC (w : Place K) (N : FRep (GalAbs w.Completion)) : CochainComplex (PIP C) ℤ :=
  (A.anyL w N).complexC c D J

abbrev anyFunctorC (w : Place K) :
    FRep (GalAbs w.Completion) ⥤ CochainComplex (PIP C) ℤ where
  obj N := A.anyC c D J w N
  map f := (A.coeffAny w f).complexMapC c D J
  map_id := ((A.laur w).complexC c D (A.anyDial w) J).map_id
  map_comp := ((A.laur w).complexC c D (A.anyDial w) J).map_comp

instance (w : Place K) : (A.anyFunctorC c D J w).Additive :=
  inferInstanceAs ((A.laur w).complexC c D (A.anyDial w) J).Additive

lemma anyFunctor_objC (w : Place K) (N : FRep (GalAbs w.Completion)) :
    (A.anyFunctorC c D J w).obj N = A.anyC c D J w N := rfl

lemma anyFunctor_mapC (w : Place K) {N N' : FRep (GalAbs w.Completion)} (f : N ⟶ N') :
    (A.anyFunctorC c D J w).map f = (A.coeffAny w f).complexMapC c D J := rfl

lemma any_isSESC (w : Place K) {N N' N'' : FRep (GalAbs w.Completion)} {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) :
    IsSES ((A.anyFunctorC c D J w).map f) ((A.anyFunctorC c D J w).map g) :=
  (A.laur w).complex_isSESC c D (A.anyDial w) J h

def anyEvalC (w : Place K) (N : FRep (GalAbs w.Completion)) :
    (D.CWC c).obj (N.obj.ambient (A.ref.loc w)) ⟶ A.anyC c D J w N :=
  (A.anyL w N).evalC c D J

@[reassoc]
lemma anyEval_naturalityC (w : Place K) {N N' : FRep (GalAbs w.Completion)} (f : N ⟶ N') :
    A.anyEvalC c D J w N ≫ (A.anyFunctorC c D J w).map f =
      (D.CWC c).map (f.hom.ambient (A.ref.loc w)) ≫ A.anyEvalC c D J w N' :=
  (A.coeffAny w f).eval_naturalC c D J

@[reassoc]
lemma anyEval_omitC {I J : Finset ℝ} (h : I ⊆ J) (w : Place K) (N : FRep (GalAbs w.Completion)) :
    A.anyEvalC c D J w N ≫ (A.anyL w N).omitC c D h = A.anyEvalC c D I w N :=
  (A.anyL w N).eval_omitC c D h

def anyAlphaC (w : Place K) (N : FRep (GalAbs w.Completion)) (i : ℤ) :
    (D.PWC c).obj (N.obj.H i) ⟶ (A.anyC c D J w N).homology i :=
  transfer (D.PWC c) (A.anyEvalC c D J w N) (N.obj.ambientRes (A.ref.loc w)) i

@[reassoc]
lemma anyAlpha_facC (w : Place K) (N : FRep (GalAbs w.Completion)) (i : ℤ) :
    (D.PWC c).map (homologyMap (N.obj.ambientRes (A.ref.loc w)) i) ≫ A.anyAlphaC c D J w N i =
      ((N.obj.ambient (A.ref.loc w)).mapHomologyIso (D.PWC c) i).inv ≫
        homologyMap (A.anyEvalC c D J w N) i :=
  transfer_fac (D.PWC c) (A.anyEvalC c D J w N) _ i

lemma mono_anyAlpha_iffC (w : Place K) (N : FRep (GalAbs w.Completion)) (i : ℤ) :
    Mono (A.anyAlphaC c D J w N i) ↔ Mono (homologyMap (A.anyEvalC c D J w N) i) :=
  mono_transfer_iff (D.PWC c) (A.anyEvalC c D J w N) _ i

lemma epi_anyAlpha_iffC (w : Place K) (N : FRep (GalAbs w.Completion)) (i : ℤ) :
    Epi (A.anyAlphaC c D J w N i) ↔ Epi (homologyMap (A.anyEvalC c D J w N) i) :=
  epi_transfer_iff (D.PWC c) (A.anyEvalC c D J w N) _ i

lemma isIso_anyAlpha_iffC (w : Place K) (N : FRep (GalAbs w.Completion)) (i : ℤ) :
    IsIso (A.anyAlphaC c D J w N i) ↔ IsIso (homologyMap (A.anyEvalC c D J w N) i) :=
  isIso_transfer_iff (D.PWC c) (A.anyEvalC c D J w N) _ i

@[reassoc]
lemma anyAlpha_naturalityC (w : Place K) {N N' : FRep (GalAbs w.Completion)} (f : N ⟶ N') (i : ℤ) :
    A.anyAlphaC c D J w N i ≫ homologyMap ((A.anyFunctorC c D J w).map f) i =
      (D.PWC c).map (f.hom.H i) ≫ A.anyAlphaC c D J w N' i :=
  (transfer_naturality (D.PWC c) (A.anyEvalC c D J w N) (N.obj.ambientRes (A.ref.loc w))
    (A.anyEvalC c D J w N') (N'.obj.ambientRes (A.ref.loc w)) _ (f.hom.cochains) _
    (A.anyEval_naturalityC c D J w f).symm (CRep.ambientRes_naturality _) i).symm

@[reassoc]
lemma anyAlpha_δC (w : Place K) {N N' N'' : FRep (GalAbs w.Completion)}
    {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) (i : ℤ) :
    A.anyAlphaC c D J w N'' i ≫ (A.any_isSESC c D J w h).δ i =
      (D.PWC c).map (h.strict.δ i) ≫ A.anyAlphaC c D J w N (i+1) :=
  (transfer_δ' (D.PWC c) (h.strict.ambient _ (A.ref.loc_injective w)) (h.strict.cochains)
    (A.any_isSESC c D J w h)
    (A.anyEvalC c D J w N) (A.anyEvalC c D J w N') (A.anyEvalC c D J w N'')
    (N.obj.ambientRes (A.ref.loc w))
    (N'.obj.ambientRes (A.ref.loc w))
    (N''.obj.ambientRes (A.ref.loc w))
    (A.anyEval_naturalityC c D J w f).symm (A.anyEval_naturalityC c D J w g).symm
    (CRep.ambientRes_naturality _) (CRep.ambientRes_naturality _)
    i _ rfl).symm

@[reassoc]
lemma anyAlpha_omitC {I J : Finset ℝ} (h : I ⊆ J) (w : Place K) (N : FRep (GalAbs w.Completion)) (i : ℤ) :
    A.anyAlphaC c D J w N i ≫ homologyMap ((A.anyL w N).omitC c D h) i =
      A.anyAlphaC c D I w N i :=
  transfer_post (D.PWC c) _ (N.obj.ambientRes (A.ref.loc w)) _ _ _ (A.anyEval_omitC c D h w N)

variable (N)

/-- Dial compatibility. -/
def toAnyC (w) :
    A.laurentC c D J N w ≅ A.anyC c D J w (N.res (GalS.loc S A.ref w)) where
  hom := (A.toAnyRoute N w).complexMapC c D J
  inv := (A.ofAnyRoute N w).complexMapC c D J
  hom_inv_id := by rw [← Route.trans_complexMapC, toAnyRoute_of, Route.refl_complexMapC]
  inv_hom_id := by rw [← Route.trans_complexMapC, ofAnyRoute_to, Route.refl_complexMapC]

@[reassoc] lemma laurentEval_toAnyC (w) :
    A.laurentEvalC c D J N w ≫ (A.toAnyC c D J N w).hom =
      A.anyEvalC c D J w (N.res (GalS.loc S A.ref w)) := by
  refine ((A.toAnyRoute N w).eval_naturalC c D J).trans ?_
  have e : (A.toAnyRoute N w).ambient = 𝟙 ((A.L N w).ambient) :=
    Route.refl_ambient (X := A.L N w)
  erw [e, (D.CWC c).map_id, Category.id_comp]
  rfl

@[reassoc] lemma laurentAlpha_toAnyC (w i) :
    A.laurentAlphaC c D J N w i ≫ homologyMap (A.toAnyC c D J N w).hom i =
      A.anyAlphaC c D J w (N.res (GalS.loc S A.ref w)) i :=
  transfer_post (D.PWC c) (A.laurentEvalC c D J N w)
    ((N.obj.loc A.ref w).ambientRes (A.ref.loc w)) i _ _ (A.laurentEval_toAnyC c D J N w)

@[reassoc] lemma toAny_naturalityC (w) {N} (f : N ⟶ N') :
    (A.laurentFunctorC c D J w).map f ≫ (A.toAnyC c D J N' w).hom =
      (A.toAnyC c D J N w).hom ≫
        (A.anyFunctorC c D J w).map ((FRep.resFunctor (GalS.loc S A.ref w)).map f) :=
  ((A.coeffL w f).trans_complexMapC (A.toAnyRoute N' w) c D J).symm.trans
    ((A.toAnyRoute N w).trans_complexMapC (A.coeffAny w _) c D J)

end Atlas

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
