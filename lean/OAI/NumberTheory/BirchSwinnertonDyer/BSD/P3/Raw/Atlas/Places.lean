module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.CompactLocalAlpha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.piComplex.PiParts

/-!
# Places comparison

Product over S-places and localization.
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

variable (N)

abbrev arithmeticParts (i : ℤ) :
    Parts (fun w : SPlace K S => (N.obj.loc A.ref w.val).H i)
      (N.obj.localH A.ref i) :=
  (piComplex.parts (fun w : SPlace K S => (N.obj.loc A.ref w.val).cochains)).homology i

lemma arithmeticParts_ι (i w) :
    (A.arithmeticParts N i).ι w = N.obj.localIncl A.ref w i := rfl

lemma arithmeticParts_π (i w) :
    (A.arithmeticParts N i).π w = N.obj.localProj A.ref w i := rfl

abbrev ambientParts :
    Parts (fun w : SPlace K S => (N.obj.loc A.ref w.val).ambient (A.ref.loc w.val))
      (N.obj.ambientLocal A.ref) :=
  piComplex.parts _

def placesEval : D.CW.obj (N.obj.ambientLocal A.ref) ⟶ A.places D J N :=
  ((A.ambientParts N).map D.CW).diag (A.placesParts D J N)
    fun w => A.laurentEval D J N w.val

@[reassoc] lemma placesEval_π (w) :
    A.placesEval D J N ≫ (A.placesParts D J N).π w =
      D.CW.map ((A.ambientParts N).π w) ≫ A.laurentEval D J N w.val :=
  ((A.ambientParts N).map D.CW).diag_π _ _ _

@[reassoc] lemma ι_placesEval (w) :
    D.CW.map ((A.ambientParts N).ι w) ≫ A.placesEval D J N =
      A.laurentEval D J N w.val ≫ (A.placesParts D J N).ι w :=
  ((A.ambientParts N).map D.CW).ι_diag _ _ _

@[reassoc] lemma meroEval_loc :
    A.meroEval D J N ≫ A.loc D J N =
      D.CW.map (N.obj.ambientLocMap A.ref) ≫ A.placesEval D J N :=
  (A.placesParts D J N).π_ext fun w => by
    have h : N.obj.ambientLocMap A.ref ≫ (A.ambientParts N).π w =
        N.obj.ambientLocAt A.ref w.val :=
      piComplex.lift_π ..
    rw [Category.assoc, loc_π, meroEval_locAt, Category.assoc, placesEval_π]
    rw [← h, Functor.map_comp_assoc]

variable {N}

@[reassoc] lemma placesEval_naturality (f : N ⟶ N') :
    A.placesEval D J N ≫ (A.placesFunctor D J).map f =
      D.CW.map (f.hom.ambientLocal A.ref) ≫ A.placesEval D J N' :=
  (A.placesParts D J N').π_ext fun w => by
    have h : f.hom.ambientLocal A.ref ≫ (A.ambientParts N').π w =
        (A.ambientParts N).π w ≫ (f.hom.loc A.ref w.val).ambient (A.ref.loc w.val) :=
      piComplex.map_π ..
    rw [Category.assoc, Category.assoc, placesMap_π, placesEval_π_assoc, placesEval_π, laurentEval_naturality,
      ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, h]

@[reassoc] lemma placesEval_omit {I J : Finset ℝ} (h : I ⊆ J) (N) :
    A.placesEval D J N ≫ A.placesOmit D h N = A.placesEval D I N :=
  (A.placesParts D I N).π_ext fun w => by
    rw [Category.assoc, placesOmit_π, placesEval_π_assoc, laurentEval_omit, placesEval_π]

@[reassoc] lemma placesEval_inc {D} (d : D ≤ E) (J N) :
    A.placesEval D J N ≫ A.placesInc d J N =
      (Sheet.cinc d).app _ ≫ A.placesEval E J N :=
  (A.placesParts E J N).π_ext fun w => by
    rw [Category.assoc, Category.assoc, placesInc_π, placesEval_π_assoc,
      placesEval_π, laurentEval_inc, NatTrans.naturality_assoc]

attribute [local instance] CRep.quasiIso_ambientLocalRes loc_quasiIso

def placesAlpha (N : FRep (GalS K S)) (i : ℤ) :
    D.PW.obj (N.obj.localH A.ref i) ⟶ (A.places D J N).homology i :=
  transfer D.PW (A.placesEval D J N) (N.obj.ambientLocalRes A.ref) i

@[reassoc]
lemma placesAlpha_fac (N : FRep (GalS K S)) (i : ℤ) :
    D.PW.map (homologyMap (N.obj.ambientLocalRes A.ref) i) ≫ A.placesAlpha D J N i =
      ((N.obj.ambientLocal A.ref).mapHomologyIso D.PW i).inv ≫
        homologyMap (A.placesEval D J N) i :=
  transfer_fac D.PW (A.placesEval D J N) _ i

lemma mono_placesAlpha_iff (N : FRep (GalS K S)) (i : ℤ) :
    Mono (A.placesAlpha D J N i) ↔ Mono (homologyMap (A.placesEval D J N) i) :=
  mono_transfer_iff D.PW (A.placesEval D J N) _ i

lemma epi_placesAlpha_iff (N : FRep (GalS K S)) (i : ℤ) :
    Epi (A.placesAlpha D J N i) ↔ Epi (homologyMap (A.placesEval D J N) i) :=
  epi_transfer_iff D.PW (A.placesEval D J N) _ i

lemma isIso_placesAlpha_iff (N : FRep (GalS K S)) (i : ℤ) :
    IsIso (A.placesAlpha D J N i) ↔ IsIso (homologyMap (A.placesEval D J N) i) :=
  isIso_transfer_iff D.PW (A.placesEval D J N) _ i

@[reassoc]
lemma placesAlpha_naturality (f : N ⟶ N') (i : ℤ) :
    A.placesAlpha D J N i ≫ homologyMap ((A.placesFunctor D J).map f) i =
      D.PW.map (f.hom.localH A.ref i) ≫ A.placesAlpha D J N' i :=
  (transfer_naturality D.PW (A.placesEval D J N) (N.obj.ambientLocalRes A.ref)
    (A.placesEval D J N') (N'.obj.ambientLocalRes A.ref) _ (f.hom.localCochains A.ref) _
    (A.placesEval_naturality D J f).symm (CRep.ambientLocalRes_naturality _ _) i).symm

@[reassoc]
lemma placesAlpha_δ
    {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) (i : ℤ) :
    A.placesAlpha D J N'' i ≫ (A.places_isSES D J h).δ i =
      D.PW.map ((h.strict.localCochains A.ref).δ i) ≫ A.placesAlpha D J N (i+1) :=
  (transfer_δ' D.PW (h.strict.ambientLocal A.ref) (h.strict.localCochains A.ref)
    (A.places_isSES D J h)
    (A.placesEval D J N) (A.placesEval D J N') (A.placesEval D J N'')
    (N.obj.ambientLocalRes A.ref)
    (N'.obj.ambientLocalRes A.ref)
    (N''.obj.ambientLocalRes A.ref)
    (A.placesEval_naturality D J f).symm (A.placesEval_naturality D J g).symm
    (CRep.ambientLocalRes_naturality _ _) (CRep.ambientLocalRes_naturality _ _)
    i _ rfl).symm

@[reassoc]
lemma placesAlpha_omit {I J : Finset ℝ} (h : I ⊆ J) (N : FRep (GalS K S)) (i : ℤ) :
    A.placesAlpha D J N i ≫ homologyMap (A.placesOmit D h N) i =
      A.placesAlpha D I N i :=
  transfer_post D.PW _ (N.obj.ambientLocalRes A.ref) _ _ _ (A.placesEval_omit D h N)

@[reassoc]
lemma placesAlpha_inc {D} (d : D ≤ E) (J) (N : FRep (GalS K S)) (i : ℤ) :
    A.placesAlpha D J N i ≫ homologyMap (A.placesInc d J N) i =
      (Sheet.pinc d).app _ ≫ A.placesAlpha E J N i :=
  (transfer_natTrans D.PW _ (N.obj.ambientLocalRes A.ref) E.PW _ _ _
    (A.placesEval_inc d J N).symm i).symm

variable (N)

@[reassoc] lemma meroAlpha_loc (i) :
    A.meroAlpha D J N i ≫ homologyMap (A.loc D J N) i =
      D.PW.map (N.obj.locH A.ref i) ≫ A.placesAlpha D J N i :=
  (transfer_naturality D.PW (A.meroEval D J N)
    (N.obj.ambientRes (ContinuousMonoidHom.id _))
    (A.placesEval D J N) (N.obj.ambientLocalRes A.ref) _ (N.obj.locMap A.ref) _
    (A.meroEval_loc D J N).symm (CRep.ambientRes_locMap A.ref).symm i).symm

@[reassoc] lemma placesAlpha_π (i w) :
    A.placesAlpha D J N i ≫ homologyMap ((A.placesParts D J N).π w) i =
      D.PW.map (N.obj.localProj A.ref w i) ≫ A.laurentAlpha D J N w.val i :=
  (transfer_naturality D.PW (A.placesEval D J N) (N.obj.ambientLocalRes A.ref)
    (A.laurentEval D J N w.val)
    ((N.obj.loc A.ref w.val).ambientRes (A.ref.loc w.val))
    _ (piComplex.π _ w) _ (A.placesEval_π D J N w).symm
    (piComplex.map_π (fun w : SPlace K S =>
      (N.obj.loc A.ref w.val).ambientRes (A.ref.loc w.val)) w).symm i).symm

@[reassoc] lemma ι_placesAlpha (i w) :
    D.PW.map (N.obj.localIncl A.ref w i) ≫ A.placesAlpha D J N i =
      A.laurentAlpha D J N w.val i ≫ homologyMap ((A.placesParts D J N).ι w) i :=
  (((A.arithmeticParts N i).map D.PW).comm_ι_iff_comm_π
    ((A.placesParts D J N).homology i)
    (A.placesAlpha D J N i) (fun w => A.laurentAlpha D J N w.val i)).mpr
    (A.placesAlpha_π D J N i) w

lemma mono_placesAlpha_iff_laurent (i) :
    Mono (A.placesAlpha D J N i) ↔
      ∀ w : SPlace K S, Mono (A.laurentAlpha D J N w.val i) :=
  ((A.arithmeticParts N i).map D.PW).mono_iff_of_π
    ((A.placesParts D J N).homology i)
    (A.placesAlpha D J N i) (fun w => A.laurentAlpha D J N w.val i)
    (A.placesAlpha_π D J N i)

lemma epi_placesAlpha_iff_laurent (i) :
    Epi (A.placesAlpha D J N i) ↔
      ∀ w : SPlace K S, Epi (A.laurentAlpha D J N w.val i) :=
  ((A.arithmeticParts N i).map D.PW).epi_iff_of_π
    ((A.placesParts D J N).homology i)
    (A.placesAlpha D J N i) (fun w => A.laurentAlpha D J N w.val i)
    (A.placesAlpha_π D J N i)

lemma isIso_placesAlpha_iff_laurent (i) :
    IsIso (A.placesAlpha D J N i) ↔
      ∀ w : SPlace K S, IsIso (A.laurentAlpha D J N w.val i) :=
  ((A.arithmeticParts N i).map D.PW).isIso_iff_of_π
    ((A.placesParts D J N).homology i)
    (A.placesAlpha D J N i) (fun w => A.laurentAlpha D J N w.val i)
    (A.placesAlpha_π D J N i)

end Atlas

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
