module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Alpha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Prism

/-!
# Atlas local comparisons

Evaluation and alpha at the stations of an atlas, including Laurent for
arbitrary local coefficient. These are definitionally the station operations;
we here specialize their API to have arithmetic sources independent of
station choices, and record the compatibility with localization at any place.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat Common

namespace Atlas

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (A : Atlas K S)
    {C : P4.Context} (D : Sheet C) {E F : Sheet C}
    (J : Finset ℝ)
    {N N' N'' : FRep (GalS K S)}

open _root_.HomologicalComplex HomologicalComplex

lemma loc_quasiIso (r : Ref K) (w : Place K) (M : CRep ℤ (GalAbs w.Completion)) :
    QuasiIso (M.ambientRes (r.loc w)) :=
  CRep.ambientRes_quasiIso _ _ (r.loc_injective w)

attribute [local instance] loc_quasiIso

def meroEval (N : FRep (GalS K S)) :
    D.CW.obj (N.obj.homogeneous) ⟶ A.mero D J N :=
  (A.M N).eval D J

@[reassoc]
lemma meroEval_naturality (f : N ⟶ N') :
    A.meroEval D J N ≫ (A.meroFunctor D J).map f =
      D.CW.map (f.hom.homogeneous) ≫ A.meroEval D J N' :=
  (A.coeffM f).eval_natural D J

@[reassoc]
lemma meroEval_omit {I J : Finset ℝ} (h : I ⊆ J) (N : FRep (GalS K S)) :
    A.meroEval D J N ≫ (A.M N).omit D h = A.meroEval D I N :=
  (A.M N).eval_omit D h

@[reassoc]
lemma meroEval_inc {D} (d : D ≤ E) (J) (N : FRep (GalS K S)) :
    A.meroEval D J N ≫ (A.M N).complexInc d J =
      (Sheet.cinc d).app _ ≫ A.meroEval E J N :=
  (A.M N).eval_inc d J

def meroAlpha (N : FRep (GalS K S)) (i : ℤ) :
    D.PW.obj (N.obj.H i) ⟶ (A.mero D J N).homology i :=
  transfer D.PW (A.meroEval D J N) (N.obj.ambientRes (ContinuousMonoidHom.id _)) i

@[reassoc]
lemma meroAlpha_fac (N : FRep (GalS K S)) (i : ℤ) :
    D.PW.map (homologyMap (N.obj.ambientRes (ContinuousMonoidHom.id _)) i) ≫ A.meroAlpha D J N i =
      ((N.obj.homogeneous).mapHomologyIso D.PW i).inv ≫
        homologyMap (A.meroEval D J N) i :=
  transfer_fac D.PW (A.meroEval D J N) _ i

lemma mono_meroAlpha_iff (N : FRep (GalS K S)) (i : ℤ) :
    Mono (A.meroAlpha D J N i) ↔ Mono (homologyMap (A.meroEval D J N) i) :=
  mono_transfer_iff D.PW (A.meroEval D J N) _ i

lemma epi_meroAlpha_iff (N : FRep (GalS K S)) (i : ℤ) :
    Epi (A.meroAlpha D J N i) ↔ Epi (homologyMap (A.meroEval D J N) i) :=
  epi_transfer_iff D.PW (A.meroEval D J N) _ i

lemma isIso_meroAlpha_iff (N : FRep (GalS K S)) (i : ℤ) :
    IsIso (A.meroAlpha D J N i) ↔ IsIso (homologyMap (A.meroEval D J N) i) :=
  isIso_transfer_iff D.PW (A.meroEval D J N) _ i

@[reassoc]
lemma meroAlpha_naturality (f : N ⟶ N') (i : ℤ) :
    A.meroAlpha D J N i ≫ homologyMap ((A.meroFunctor D J).map f) i =
      D.PW.map (f.hom.H i) ≫ A.meroAlpha D J N' i :=
  (transfer_naturality D.PW (A.meroEval D J N) (N.obj.ambientRes (ContinuousMonoidHom.id _))
    (A.meroEval D J N') (N'.obj.ambientRes (ContinuousMonoidHom.id _)) _ (f.hom.cochains) _
    (A.meroEval_naturality D J f).symm (CRep.ambientRes_naturality _) i).symm

@[reassoc]
lemma meroAlpha_δ
    {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) (i : ℤ) :
    A.meroAlpha D J N'' i ≫ (A.mero_isSES D J h).δ i =
      D.PW.map (h.strict.δ i) ≫ A.meroAlpha D J N (i+1) :=
  (transfer_δ' D.PW (h.strict.homogeneous) (h.strict.cochains)
    (A.mero_isSES D J h)
    (A.meroEval D J N) (A.meroEval D J N') (A.meroEval D J N'')
    (N.obj.ambientRes (ContinuousMonoidHom.id _))
    (N'.obj.ambientRes (ContinuousMonoidHom.id _))
    (N''.obj.ambientRes (ContinuousMonoidHom.id _))
    (A.meroEval_naturality D J f).symm (A.meroEval_naturality D J g).symm
    (CRep.ambientRes_naturality _) (CRep.ambientRes_naturality _)
    i _ rfl).symm

@[reassoc]
lemma meroAlpha_omit {I J : Finset ℝ} (h : I ⊆ J) (N : FRep (GalS K S)) (i : ℤ) :
    A.meroAlpha D J N i ≫ homologyMap ((A.M N).omit D h) i =
      A.meroAlpha D I N i :=
  transfer_post D.PW _ (N.obj.ambientRes (ContinuousMonoidHom.id _)) _ _ _ (A.meroEval_omit D h N)

@[reassoc]
lemma meroAlpha_inc {D} (d : D ≤ E) (J) (N : FRep (GalS K S)) (i : ℤ) :
    A.meroAlpha D J N i ≫ homologyMap ((A.M N).complexInc d J) i =
      (Sheet.pinc d).app _ ≫ A.meroAlpha E J N i :=
  (transfer_natTrans D.PW _ (N.obj.ambientRes (ContinuousMonoidHom.id _)) E.PW _ _ _
    (A.meroEval_inc d J N).symm i).symm

def laurentEval (N : FRep (GalS K S)) (w : Place K) :
    D.CW.obj ((N.obj.loc A.ref w).ambient (A.ref.loc w)) ⟶ A.laurent D J N w :=
  (A.L N w).eval D J

@[reassoc]
lemma laurentEval_naturality (w : Place K) (f : N ⟶ N') :
    A.laurentEval D J N w ≫ (A.laurentFunctor D J w).map f =
      D.CW.map ((f.hom.loc A.ref w).ambient (A.ref.loc w)) ≫ A.laurentEval D J N' w :=
  (A.coeffL w f).eval_natural D J

@[reassoc]
lemma laurentEval_omit {I J : Finset ℝ} (h : I ⊆ J) (N : FRep (GalS K S)) (w : Place K) :
    A.laurentEval D J N w ≫ (A.L N w).omit D h = A.laurentEval D I N w :=
  (A.L N w).eval_omit D h

@[reassoc]
lemma laurentEval_inc {D} (d : D ≤ E) (J) (N : FRep (GalS K S)) (w : Place K) :
    A.laurentEval D J N w ≫ (A.L N w).complexInc d J =
      (Sheet.cinc d).app _ ≫ A.laurentEval E J N w :=
  (A.L N w).eval_inc d J

def laurentAlpha (N : FRep (GalS K S)) (w : Place K) (i : ℤ) :
    D.PW.obj ((N.obj.loc A.ref w).H i) ⟶ (A.laurent D J N w).homology i :=
  transfer D.PW (A.laurentEval D J N w) ((N.obj.loc A.ref w).ambientRes (A.ref.loc w)) i

@[reassoc]
lemma laurentAlpha_fac (N : FRep (GalS K S)) (w : Place K) (i : ℤ) :
    D.PW.map (homologyMap ((N.obj.loc A.ref w).ambientRes (A.ref.loc w)) i) ≫ A.laurentAlpha D J N w i =
      (((N.obj.loc A.ref w).ambient (A.ref.loc w)).mapHomologyIso D.PW i).inv ≫
        homologyMap (A.laurentEval D J N w) i :=
  transfer_fac D.PW (A.laurentEval D J N w) _ i

lemma mono_laurentAlpha_iff (N : FRep (GalS K S)) (w : Place K) (i : ℤ) :
    Mono (A.laurentAlpha D J N w i) ↔ Mono (homologyMap (A.laurentEval D J N w) i) :=
  mono_transfer_iff D.PW (A.laurentEval D J N w) _ i

lemma epi_laurentAlpha_iff (N : FRep (GalS K S)) (w : Place K) (i : ℤ) :
    Epi (A.laurentAlpha D J N w i) ↔ Epi (homologyMap (A.laurentEval D J N w) i) :=
  epi_transfer_iff D.PW (A.laurentEval D J N w) _ i

lemma isIso_laurentAlpha_iff (N : FRep (GalS K S)) (w : Place K) (i : ℤ) :
    IsIso (A.laurentAlpha D J N w i) ↔ IsIso (homologyMap (A.laurentEval D J N w) i) :=
  isIso_transfer_iff D.PW (A.laurentEval D J N w) _ i

@[reassoc]
lemma laurentAlpha_naturality (w : Place K) (f : N ⟶ N') (i : ℤ) :
    A.laurentAlpha D J N w i ≫ homologyMap ((A.laurentFunctor D J w).map f) i =
      D.PW.map ((f.hom.loc A.ref w).H i) ≫ A.laurentAlpha D J N' w i :=
  (transfer_naturality D.PW (A.laurentEval D J N w) ((N.obj.loc A.ref w).ambientRes (A.ref.loc w))
    (A.laurentEval D J N' w) ((N'.obj.loc A.ref w).ambientRes (A.ref.loc w)) _ ((f.hom.loc A.ref w).cochains) _
    (A.laurentEval_naturality D J w f).symm (CRep.ambientRes_naturality _) i).symm

@[reassoc]
lemma laurentAlpha_δ (w : Place K)
    {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) (i : ℤ) :
    A.laurentAlpha D J N'' w i ≫ (A.laurent_isSES D J w h).δ i =
      D.PW.map ((h.strict.loc A.ref w).δ i) ≫ A.laurentAlpha D J N w (i+1) :=
  (transfer_δ' D.PW ((h.strict.loc A.ref w).ambient _ (A.ref.loc_injective w)) ((h.strict.loc A.ref w).cochains)
    (A.laurent_isSES D J w h)
    (A.laurentEval D J N w) (A.laurentEval D J N' w) (A.laurentEval D J N'' w)
    ((N.obj.loc A.ref w).ambientRes (A.ref.loc w))
    ((N'.obj.loc A.ref w).ambientRes (A.ref.loc w))
    ((N''.obj.loc A.ref w).ambientRes (A.ref.loc w))
    (A.laurentEval_naturality D J w f).symm (A.laurentEval_naturality D J w g).symm
    (CRep.ambientRes_naturality _) (CRep.ambientRes_naturality _)
    i _ rfl).symm

@[reassoc]
lemma laurentAlpha_omit {I J : Finset ℝ} (h : I ⊆ J) (N : FRep (GalS K S)) (w : Place K) (i : ℤ) :
    A.laurentAlpha D J N w i ≫ homologyMap ((A.L N w).omit D h) i =
      A.laurentAlpha D I N w i :=
  transfer_post D.PW _ ((N.obj.loc A.ref w).ambientRes (A.ref.loc w)) _ _ _ (A.laurentEval_omit D h N w)

@[reassoc]
lemma laurentAlpha_inc {D} (d : D ≤ E) (J) (N : FRep (GalS K S)) (w : Place K) (i : ℤ) :
    A.laurentAlpha D J N w i ≫ homologyMap ((A.L N w).complexInc d J) i =
      (Sheet.pinc d).app _ ≫ A.laurentAlpha E J N w i :=
  (transfer_natTrans D.PW _ ((N.obj.loc A.ref w).ambientRes (A.ref.loc w)) E.PW _ _ _
    (A.laurentEval_inc d J N w).symm i).symm

@[reassoc] lemma meroEval_locAt (N w) :
    A.meroEval D J N ≫ A.locAt D J N w =
      D.CW.map (N.obj.ambientLocAt A.ref w) ≫ A.laurentEval D J N w :=
  (A.locRoute N w).eval_natural D J

@[reassoc] lemma meroAlpha_locAt (N w i) :
    A.meroAlpha D J N i ≫ homologyMap (A.locAt D J N w) i =
      D.PW.map (N.obj.locAtH A.ref w i) ≫ A.laurentAlpha D J N w i :=
  (transfer_naturality D.PW (A.meroEval D J N)
    (N.obj.ambientRes (ContinuousMonoidHom.id _))
    (A.laurentEval D J N w)
    ((N.obj.loc A.ref w).ambientRes (A.ref.loc w))
    _ (N.obj.locAt A.ref w) _
    (A.meroEval_locAt D J N w).symm (CRep.ambientRes_locAt A.ref w).symm i).symm

/-! ### Arbitrary local coefficient -/

abbrev anyDial (w : Place K) := Dial.std _ (A.ref.loc_injective w)

abbrev anyL (w : Place K) (N : FRep (GalAbs w.Completion)) :=
  (A.laur w).station (A.anyDial w) N

abbrev coeffAny (w : Place K) {N N' : FRep (GalAbs w.Completion)} (f : N ⟶ N') :
    Route (A.anyL w N) (A.anyL w N') :=
  (A.laur w).coeff (A.anyDial w) f

abbrev any (w : Place K) (N : FRep (GalAbs w.Completion)) : CochainComplex (Book C) ℤ :=
  (A.anyL w N).complex D J

abbrev anyFunctor (w : Place K) :
    FRep (GalAbs w.Completion) ⥤ CochainComplex (Book C) ℤ where
  obj N := A.any D J w N
  map f := (A.coeffAny w f).complexMap D J
  map_id := ((A.laur w).complex D (A.anyDial w) J).map_id
  map_comp := ((A.laur w).complex D (A.anyDial w) J).map_comp

instance (w : Place K) : (A.anyFunctor D J w).Additive :=
  inferInstanceAs ((A.laur w).complex D (A.anyDial w) J).Additive

lemma anyFunctor_obj (w : Place K) (N : FRep (GalAbs w.Completion)) :
    (A.anyFunctor D J w).obj N = A.any D J w N := rfl

lemma anyFunctor_map (w : Place K) {N N' : FRep (GalAbs w.Completion)} (f : N ⟶ N') :
    (A.anyFunctor D J w).map f = (A.coeffAny w f).complexMap D J := rfl

lemma any_isSES (w : Place K) {N N' N'' : FRep (GalAbs w.Completion)} {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) :
    IsSES ((A.anyFunctor D J w).map f) ((A.anyFunctor D J w).map g) :=
  (A.laur w).complex_isSES D (A.anyDial w) J h

def anyEval (w : Place K) (N : FRep (GalAbs w.Completion)) :
    D.CW.obj (N.obj.ambient (A.ref.loc w)) ⟶ A.any D J w N :=
  (A.anyL w N).eval D J

@[reassoc]
lemma anyEval_naturality (w : Place K) {N N' : FRep (GalAbs w.Completion)} (f : N ⟶ N') :
    A.anyEval D J w N ≫ (A.anyFunctor D J w).map f =
      D.CW.map (f.hom.ambient (A.ref.loc w)) ≫ A.anyEval D J w N' :=
  (A.coeffAny w f).eval_natural D J

@[reassoc]
lemma anyEval_omit {I J : Finset ℝ} (h : I ⊆ J) (w : Place K) (N : FRep (GalAbs w.Completion)) :
    A.anyEval D J w N ≫ (A.anyL w N).omit D h = A.anyEval D I w N :=
  (A.anyL w N).eval_omit D h

@[reassoc]
lemma anyEval_inc {D} (d : D ≤ E) (J) (w : Place K) (N : FRep (GalAbs w.Completion)) :
    A.anyEval D J w N ≫ (A.anyL w N).complexInc d J =
      (Sheet.cinc d).app _ ≫ A.anyEval E J w N :=
  (A.anyL w N).eval_inc d J

def anyAlpha (w : Place K) (N : FRep (GalAbs w.Completion)) (i : ℤ) :
    D.PW.obj (N.obj.H i) ⟶ (A.any D J w N).homology i :=
  transfer D.PW (A.anyEval D J w N) (N.obj.ambientRes (A.ref.loc w)) i

@[reassoc]
lemma anyAlpha_fac (w : Place K) (N : FRep (GalAbs w.Completion)) (i : ℤ) :
    D.PW.map (homologyMap (N.obj.ambientRes (A.ref.loc w)) i) ≫ A.anyAlpha D J w N i =
      ((N.obj.ambient (A.ref.loc w)).mapHomologyIso D.PW i).inv ≫
        homologyMap (A.anyEval D J w N) i :=
  transfer_fac D.PW (A.anyEval D J w N) _ i

lemma mono_anyAlpha_iff (w : Place K) (N : FRep (GalAbs w.Completion)) (i : ℤ) :
    Mono (A.anyAlpha D J w N i) ↔ Mono (homologyMap (A.anyEval D J w N) i) :=
  mono_transfer_iff D.PW (A.anyEval D J w N) _ i

lemma epi_anyAlpha_iff (w : Place K) (N : FRep (GalAbs w.Completion)) (i : ℤ) :
    Epi (A.anyAlpha D J w N i) ↔ Epi (homologyMap (A.anyEval D J w N) i) :=
  epi_transfer_iff D.PW (A.anyEval D J w N) _ i

lemma isIso_anyAlpha_iff (w : Place K) (N : FRep (GalAbs w.Completion)) (i : ℤ) :
    IsIso (A.anyAlpha D J w N i) ↔ IsIso (homologyMap (A.anyEval D J w N) i) :=
  isIso_transfer_iff D.PW (A.anyEval D J w N) _ i

@[reassoc]
lemma anyAlpha_naturality (w : Place K) {N N' : FRep (GalAbs w.Completion)} (f : N ⟶ N') (i : ℤ) :
    A.anyAlpha D J w N i ≫ homologyMap ((A.anyFunctor D J w).map f) i =
      D.PW.map (f.hom.H i) ≫ A.anyAlpha D J w N' i :=
  (transfer_naturality D.PW (A.anyEval D J w N) (N.obj.ambientRes (A.ref.loc w))
    (A.anyEval D J w N') (N'.obj.ambientRes (A.ref.loc w)) _ (f.hom.cochains) _
    (A.anyEval_naturality D J w f).symm (CRep.ambientRes_naturality _) i).symm

@[reassoc]
lemma anyAlpha_δ (w : Place K) {N N' N'' : FRep (GalAbs w.Completion)}
    {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) (i : ℤ) :
    A.anyAlpha D J w N'' i ≫ (A.any_isSES D J w h).δ i =
      D.PW.map (h.strict.δ i) ≫ A.anyAlpha D J w N (i+1) :=
  (transfer_δ' D.PW (h.strict.ambient _ (A.ref.loc_injective w)) (h.strict.cochains)
    (A.any_isSES D J w h)
    (A.anyEval D J w N) (A.anyEval D J w N') (A.anyEval D J w N'')
    (N.obj.ambientRes (A.ref.loc w))
    (N'.obj.ambientRes (A.ref.loc w))
    (N''.obj.ambientRes (A.ref.loc w))
    (A.anyEval_naturality D J w f).symm (A.anyEval_naturality D J w g).symm
    (CRep.ambientRes_naturality _) (CRep.ambientRes_naturality _)
    i _ rfl).symm

@[reassoc]
lemma anyAlpha_omit {I J : Finset ℝ} (h : I ⊆ J) (w : Place K) (N : FRep (GalAbs w.Completion)) (i : ℤ) :
    A.anyAlpha D J w N i ≫ homologyMap ((A.anyL w N).omit D h) i =
      A.anyAlpha D I w N i :=
  transfer_post D.PW _ (N.obj.ambientRes (A.ref.loc w)) _ _ _ (A.anyEval_omit D h w N)

@[reassoc]
lemma anyAlpha_inc {D} (d : D ≤ E) (J) (w : Place K) (N : FRep (GalAbs w.Completion)) (i : ℤ) :
    A.anyAlpha D J w N i ≫ homologyMap ((A.anyL w N).complexInc d J) i =
      (Sheet.pinc d).app _ ≫ A.anyAlpha E J w N i :=
  (transfer_natTrans D.PW _ (N.obj.ambientRes (A.ref.loc w)) E.PW _ _ _
    (A.anyEval_inc d J w N).symm i).symm

variable (N)

abbrev toAnyRoute (w) :
    Route (A.L N w) (A.anyL w (N.res (GalS.loc S A.ref w))) :=
  (A.laur w).toStd (A.locDial w) (A.ref.loc_injective w) N

abbrev ofAnyRoute (w) :
    Route (A.anyL w (N.res (GalS.loc S A.ref w))) (A.L N w) :=
  (A.laur w).ofStd (A.locDial w) (A.ref.loc_injective w) N

lemma toAnyRoute_of (w) : (A.toAnyRoute N w).trans (A.ofAnyRoute N w) = .refl _ := rfl
lemma ofAnyRoute_to (w) : (A.ofAnyRoute N w).trans (A.toAnyRoute N w) = .refl _ := rfl

/-- Dial compatibility. -/
def toAny (w) :
    A.laurent D J N w ≅ A.any D J w (N.res (GalS.loc S A.ref w)) where
  hom := (A.toAnyRoute N w).complexMap D J
  inv := (A.ofAnyRoute N w).complexMap D J
  hom_inv_id := by rw [← Route.trans_complexMap, toAnyRoute_of, Route.refl_complexMap]
  inv_hom_id := by rw [← Route.trans_complexMap, ofAnyRoute_to, Route.refl_complexMap]

@[reassoc] lemma laurentEval_toAny (w) :
    A.laurentEval D J N w ≫ (A.toAny D J N w).hom =
      A.anyEval D J w (N.res (GalS.loc S A.ref w)) := by
  refine ((A.toAnyRoute N w).eval_natural D J).trans ?_
  have e : (A.toAnyRoute N w).ambient = 𝟙 ((A.L N w).ambient) :=
    Route.refl_ambient (X := A.L N w)
  erw [e, D.CW.map_id, Category.id_comp]
  rfl

@[reassoc] lemma laurentAlpha_toAny (w i) :
    A.laurentAlpha D J N w i ≫ homologyMap (A.toAny D J N w).hom i =
      A.anyAlpha D J w (N.res (GalS.loc S A.ref w)) i :=
  transfer_post D.PW (A.laurentEval D J N w)
    ((N.obj.loc A.ref w).ambientRes (A.ref.loc w)) i _ _ (A.laurentEval_toAny D J N w)

@[reassoc] lemma toAny_naturality (w) {N} (f : N ⟶ N') :
    (A.laurentFunctor D J w).map f ≫ (A.toAny D J N' w).hom =
      (A.toAny D J N w).hom ≫
        (A.anyFunctor D J w).map ((FRep.resFunctor (GalS.loc S A.ref w)).map f) :=
  ((A.coeffL w f).trans_complexMap (A.toAnyRoute N' w) D J).symm.trans
    ((A.toAnyRoute N w).trans_complexMap (A.coeffAny w _) D J)

end Atlas

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
