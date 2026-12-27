module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.Places
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.FunctorLES

/-!
# Compact comparison

Geometric compact-support cochains and the comparison chain map applied
to the ambient compact model, and ordinary comparison alpha.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

section

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
  {X Y : CochainComplex C ℤ} {φ : X ⟶ Y}

lemma agreeFiber {X' Y' : CochainComplex C ℤ} {ψ : X' ⟶ Y'}
    {a a' b b' h k} (e : a = a') (u : b = b') :
    mappingFiber.map φ ψ a b h = mappingFiber.map φ ψ a' b' k := by
  subst_vars; rfl

lemma agreeOver (F : C ⥤ D) [F.Additive] {X' Y' : CochainComplex D ℤ} {ψ : X' ⟶ Y'}
    {a a' b b' h k} (e : a = a') (u : b = b') :
    mappingFiber.mapOver F φ ψ a b h = mappingFiber.mapOver F φ ψ a' b' k := by
  subst_vars; rfl

end

@[reassoc] lemma transfer_over
    {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (W : C ⥤ D) [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    {X X₀ X' X'₀ : CochainComplex C ℤ} {Y Y' : CochainComplex D ℤ}
    (e : (W.mapHomologicalComplex _).obj X ⟶ Y) (r : X ⟶ X₀) [QuasiIso r]
    (e' : (W.mapHomologicalComplex _).obj X' ⟶ Y') (r' : X' ⟶ X'₀) [QuasiIso r']
    (i j : ℤ)
    (x : X.homology i ⟶ X'.homology j)
    (x₀ : X₀.homology i ⟶ X'₀.homology j)
    (y : Y.homology i ⟶ Y'.homology j)
    (h : W.map x ≫ overH W e' j = overH W e i ≫ y)
    (k : x ≫ homologyMap r' j = homologyMap r i ≫ x₀) :
    W.map x₀ ≫ transfer W e' r' j = transfer W e r i ≫ y := by
  rw [← cancel_epi (W.map (homologyMap r i)), transfer_fac_assoc, ← Category.assoc,
    ← W.map_comp, ← k, W.map_comp, Category.assoc, transfer_fac, ← Category.assoc _ _ y]
  exact h

open CategoryTheory Limits SharedCat Common

namespace Atlas

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (A : Atlas K S)
    {C : P4.Context} (D : Sheet C) {E F : Sheet C}
    (J : Finset ℝ)
    {N N' N'' : FRep (GalS K S)}

/-- Compact-support cochain complex. -/
abbrev compact (N : FRep (GalS K S)) : CochainComplex (Book C) ℤ :=
  mappingFiber (A.loc D J N)

abbrev compactFunctor : FRep (GalS K S) ⥤ CochainComplex (Book C) ℤ :=
  fiberComplexFunctor (A.locNat D J)

lemma compactFunctor_obj (N) : (A.compactFunctor D J).obj N = A.compact D J N := rfl

lemma compactFunctor_map (f : N ⟶ N') :
    (A.compactFunctor D J).map f =
      mappingFiber.map _ _ _ _ (A.loc_naturality D J f) := rfl

lemma compact_isSES {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) :
    IsSES ((A.compactFunctor D J).map f) ((A.compactFunctor D J).map g) :=
  mappingFiber.isSES_map (A.mero_isSES D J h) (A.places_isSES D J h)
    (h := A.loc_naturality D J f) (h' := A.loc_naturality D J g)

abbrev compactOmit {I J : Finset ℝ} (h : I ⊆ J) (N) :
    A.compact D J N ⟶ A.compact D I N :=
  mappingFiber.map _ _ _ _ (A.omit_loc D h N)

@[reassoc] lemma compactOmit_naturality {I J : Finset ℝ} (h : I ⊆ J) (f : N ⟶ N') :
    A.compactOmit D h N ≫ (A.compactFunctor D I).map f =
      (A.compactFunctor D J).map f ≫ A.compactOmit D h N' := by
  unfold compactOmit
  rw [compactFunctor_map, ← mappingFiber.map_comp, ← mappingFiber.map_comp]
  exact agreeFiber ((A.coeffM f).complexMap_omit D h).symm (A.placesOmit_naturality D h f)

lemma compactOmit_refl (N) : A.compactOmit D (Finset.Subset.refl J) N = 𝟙 _ := by
  simp only [compactOmit, Station.omit_refl, placesOmit_refl, mappingFiber.map_id]

lemma compactOmit_trans {I J H : Finset ℝ} (h : I ⊆ J) (i : J ⊆ H) (N) :
    A.compactOmit D (h.trans i) N = A.compactOmit D i N ≫ A.compactOmit D h N := by
  unfold compactOmit
  rw [← mappingFiber.map_comp]
  exact agreeFiber ((A.M N).omit_trans D h i) (A.placesOmit_trans D h i N)

abbrev compactInc {D} (d : D ≤ E) (J N) :
    A.compact D J N ⟶ A.compact E J N :=
  mappingFiber.map _ _ _ _ (A.inc_loc d J N)

@[reassoc] lemma compactInc_naturality {D} (d : D ≤ E) (J) (f : N ⟶ N') :
    A.compactInc d J N ≫ (A.compactFunctor E J).map f =
      (A.compactFunctor D J).map f ≫ A.compactInc d J N' := by
  unfold compactInc
  rw [compactFunctor_map, ← mappingFiber.map_comp, ← mappingFiber.map_comp]
  exact agreeFiber ((A.coeffM f).complexInc d J) (A.placesInc_naturality d J f)

lemma compactInc_refl (N) : A.compactInc (le_refl D) J N = 𝟙 _ := by
  simp only [compactInc, Station.complexInc_refl, placesInc_refl, mappingFiber.map_id]

lemma compactInc_trans {D} (d : D ≤ E) (e : E ≤ F) (J N) :
    A.compactInc (d.trans e) J N = A.compactInc d J N ≫ A.compactInc e J N := by
  unfold compactInc
  rw [← mappingFiber.map_comp]
  exact agreeFiber ((A.M N).complexInc_trans d e J) (A.placesInc_trans d e J N)

@[reassoc] lemma compactInc_omit {D} (d : D ≤ E) {I J : Finset ℝ} (h : I ⊆ J) (N) :
    A.compactInc d J N ≫ A.compactOmit E h N =
      A.compactOmit D h N ≫ A.compactInc d I N := by
  unfold compactInc compactOmit
  rw [← mappingFiber.map_comp, ← mappingFiber.map_comp]
  exact agreeFiber ((A.M N).complexInc_omit d h) (A.placesInc_omit d h N)

/-- Comparison chain map. -/
def eval (N : FRep (GalS K S)) :
    D.CW.obj (N.obj.ambientCompact A.ref) ⟶ A.compact D J N :=
  mappingFiber.mapOver D.PW _ _ _ _ (A.meroEval_loc D J N)

@[reassoc] lemma eval_naturality (f : N ⟶ N') :
    A.eval D J N ≫ (A.compactFunctor D J).map f =
      D.CW.map (f.hom.ambientCompact A.ref) ≫ A.eval D J N' := by
  unfold eval CRep.Hom.ambientCompact
  rw [compactFunctor_map, mappingFiber.mapOver_map, mappingFiber.map_mapOver]
  exact agreeOver D.PW (A.meroEval_naturality D J f) (A.placesEval_naturality D J f)

@[reassoc] lemma eval_omit {I J : Finset ℝ} (h : I ⊆ J) (N) :
    A.eval D J N ≫ A.compactOmit D h N = A.eval D I N := by
  unfold eval compactOmit
  rw [mappingFiber.mapOver_map]
  exact agreeOver D.PW (A.meroEval_omit D h N) (A.placesEval_omit D h N)

@[reassoc] lemma eval_inc {D} (d : D ≤ E) (J N) :
    A.eval D J N ≫ A.compactInc d J N =
      (Sheet.cinc d).app _ ≫ A.eval E J N := by
  unfold eval compactInc Sheet.cinc
  rw [mappingFiber.mapOver_map, mappingFiber.nat_mapOver]
  exact agreeOver D.PW (A.meroEval_inc d J N) (A.placesEval_inc d J N)

attribute [local instance] CRep.quasiIso_ambientCompactRes CRep.quasiIso_ambientLocalRes

/-- Ordinary comparison map for compact supports. -/
def alpha (N : FRep (GalS K S)) (i : ℤ) :
    D.PW.obj (N.obj.Hc A.ref i) ⟶ (A.compact D J N).homology i :=
  transfer D.PW (A.eval D J N) (N.obj.ambientCompactRes A.ref) i

@[reassoc]
lemma alpha_fac (N : FRep (GalS K S)) (i : ℤ) :
    D.PW.map (homologyMap (N.obj.ambientCompactRes A.ref) i) ≫ A.alpha D J N i =
      ((N.obj.ambientCompact A.ref).mapHomologyIso D.PW i).inv ≫
        homologyMap (A.eval D J N) i :=
  transfer_fac D.PW (A.eval D J N) _ i

lemma mono_alpha_iff (N : FRep (GalS K S)) (i : ℤ) :
    Mono (A.alpha D J N i) ↔ Mono (homologyMap (A.eval D J N) i) :=
  mono_transfer_iff D.PW (A.eval D J N) _ i

lemma epi_alpha_iff (N : FRep (GalS K S)) (i : ℤ) :
    Epi (A.alpha D J N i) ↔ Epi (homologyMap (A.eval D J N) i) :=
  epi_transfer_iff D.PW (A.eval D J N) _ i

lemma isIso_alpha_iff (N : FRep (GalS K S)) (i : ℤ) :
    IsIso (A.alpha D J N i) ↔ IsIso (homologyMap (A.eval D J N) i) :=
  isIso_transfer_iff D.PW (A.eval D J N) _ i

@[reassoc]
lemma alpha_naturality (f : N ⟶ N') (i : ℤ) :
    A.alpha D J N i ≫ homologyMap ((A.compactFunctor D J).map f) i =
      D.PW.map (f.hom.Hc A.ref i) ≫ A.alpha D J N' i :=
  (transfer_naturality D.PW (A.eval D J N) (N.obj.ambientCompactRes A.ref)
    (A.eval D J N') (N'.obj.ambientCompactRes A.ref) _ (f.hom.compact A.ref) _
    (A.eval_naturality D J f).symm (CRep.ambientCompactRes_naturality _ _) i).symm

@[reassoc]
lemma alpha_δ
    {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) (i : ℤ) :
    A.alpha D J N'' i ≫ (A.compact_isSES D J h).δ i =
      D.PW.map (h.strict.δc A.ref i) ≫ A.alpha D J N (i+1) :=
  (transfer_δ' D.PW (h.strict.ambientCompact A.ref) (h.strict.compact A.ref)
    (A.compact_isSES D J h)
    (A.eval D J N) (A.eval D J N') (A.eval D J N'')
    (N.obj.ambientCompactRes A.ref)
    (N'.obj.ambientCompactRes A.ref)
    (N''.obj.ambientCompactRes A.ref)
    (A.eval_naturality D J f).symm (A.eval_naturality D J g).symm
    (CRep.ambientCompactRes_naturality _ _) (CRep.ambientCompactRes_naturality _ _)
    i _ rfl).symm

@[reassoc]
lemma alpha_omit {I J : Finset ℝ} (h : I ⊆ J) (N : FRep (GalS K S)) (i : ℤ) :
    A.alpha D J N i ≫ homologyMap (A.compactOmit D h N) i =
      A.alpha D I N i :=
  transfer_post D.PW _ (N.obj.ambientCompactRes A.ref) _ _ _ (A.eval_omit D h N)

@[reassoc]
lemma alpha_inc {D} (d : D ≤ E) (J) (N : FRep (GalS K S)) (i : ℤ) :
    A.alpha D J N i ≫ homologyMap (A.compactInc d J N) i =
      (Sheet.pinc d).app _ ≫ A.alpha E J N i :=
  (transfer_natTrans D.PW _ (N.obj.ambientCompactRes A.ref) E.PW _ _ _
    (A.eval_inc d J N).symm i).symm

variable (N)

abbrev fromCompact (i : ℤ) :
    (A.compact D J N).homology i ⟶ (A.mero D J N).homology i :=
  homologyMap (mappingFiber.π (A.loc D J N)) i

abbrev toCompact (i : ℤ) :
    (A.places D J N).homology i ⟶ (A.compact D J N).homology (i+1) :=
  mappingFiber.δ (A.loc D J N) i

abbrev toCompactAt (w : SPlace K S) (i : ℤ) :
    (A.laurent D J N w.val).homology i ⟶ (A.compact D J N).homology (i+1) :=
  homologyMap ((A.placesParts D J N).ι w) i ≫ A.toCompact D J N i

lemma loc_exact₁ (i) :
    ExactPair (A.toCompact D J N i) (A.fromCompact D J N (i+1)) :=
  mappingFiber.exact₁ ..

lemma loc_exact₂ (i) :
    ExactPair (A.fromCompact D J N i) (homologyMap (A.loc D J N) i) :=
  mappingFiber.exact₂ ..

lemma loc_exact₃ (i) :
    ExactPair (homologyMap (A.loc D J N) i) (A.toCompact D J N i) :=
  mappingFiber.exact₃ ..

@[reassoc] lemma alpha_fromCompact (i) :
    A.alpha D J N i ≫ A.fromCompact D J N i =
      D.PW.map (N.obj.fromCompact A.ref i) ≫ A.meroAlpha D J N i :=
  (transfer_naturality D.PW (A.eval D J N) (N.obj.ambientCompactRes A.ref)
    (A.meroEval D J N) (N.obj.ambientRes (ContinuousMonoidHom.id _))
    (mappingFiber.π _) (mappingFiber.π _) (mappingFiber.π _)
    (mappingFiber.mapOver_π ..).symm (mappingFiber.map_π ..).symm i).symm

@[reassoc] lemma placesAlpha_toCompact (i) :
    A.placesAlpha D J N i ≫ A.toCompact D J N i =
      D.PW.map (N.obj.toCompact A.ref i) ≫ A.alpha D J N (i+1) :=
  (transfer_over D.PW (A.placesEval D J N) (N.obj.ambientLocalRes A.ref)
    (A.eval D J N) (N.obj.ambientCompactRes A.ref) i (i+1)
    _ (N.obj.toCompact A.ref i) (A.toCompact D J N i)
    (mappingFiber.overH_δ' D.PW _ _ _ _ (A.meroEval_loc D J N) i _ rfl)
    (mappingFiber.δ_natural ..).symm).symm

@[reassoc] lemma laurentAlpha_toCompactAt (w : SPlace K S) (i) :
    A.laurentAlpha D J N w.val i ≫ A.toCompactAt D J N w i =
      D.PW.map (N.obj.toCompactAt A.ref w i) ≫ A.alpha D J N (i+1) := by
  rw [toCompactAt, CRep.toCompactAt, Functor.map_comp_assoc,
    ← placesAlpha_toCompact, ← Category.assoc, ← ι_placesAlpha, Category.assoc]

variable {N}

@[reassoc] lemma fromCompact_naturality (f : N ⟶ N') (i) :
    homologyMap ((A.compactFunctor D J).map f) i ≫ A.fromCompact D J N' i =
      A.fromCompact D J N i ≫ homologyMap ((A.meroFunctor D J).map f) i :=
  mappingFiber.π_natural _ _ _ _ (A.loc_naturality D J f) i

@[reassoc] lemma toCompact_naturality (f : N ⟶ N') (i) :
    homologyMap ((A.placesFunctor D J).map f) i ≫ A.toCompact D J N' i =
      A.toCompact D J N i ≫ homologyMap ((A.compactFunctor D J).map f) (i+1) :=
  mappingFiber.δ_natural _ _ _ _ (A.loc_naturality D J f) i

@[reassoc] lemma toCompactAt_naturality (f : N ⟶ N') (w : SPlace K S) (i) :
    homologyMap ((A.laurentFunctor D J w.val).map f) i ≫ A.toCompactAt D J N' w i =
      A.toCompactAt D J N w i ≫ homologyMap ((A.compactFunctor D J).map f) (i+1) := by
  unfold toCompactAt
  rw [← Category.assoc, ← homologyMap_comp, ← ι_placesMap, homologyMap_comp,
    Category.assoc, toCompact_naturality, Category.assoc]

@[reassoc] lemma fromCompact_inc {D} (d : D ≤ E) (J N) (i) :
    homologyMap (A.compactInc d J N) i ≫ A.fromCompact E J N i =
      A.fromCompact D J N i ≫ homologyMap ((A.M N).complexInc d J) i :=
  mappingFiber.π_natural _ _ _ _ (A.inc_loc d J N) i

@[reassoc] lemma toCompact_inc {D} (d : D ≤ E) (J N) (i) :
    homologyMap (A.placesInc d J N) i ≫ A.toCompact E J N i =
      A.toCompact D J N i ≫ homologyMap (A.compactInc d J N) (i+1) :=
  mappingFiber.δ_natural _ _ _ _ (A.inc_loc d J N) i

@[reassoc] lemma toCompactAt_inc {D} (d : D ≤ E) (J N) (w : SPlace K S) (i) :
    homologyMap ((A.L N w.val).complexInc d J) i ≫ A.toCompactAt E J N w i =
      A.toCompactAt D J N w i ≫ homologyMap (A.compactInc d J N) (i+1) := by
  unfold toCompactAt
  rw [← Category.assoc, ← homologyMap_comp, ← ι_placesInc, homologyMap_comp,
    Category.assoc, toCompact_inc, Category.assoc]

@[reassoc] lemma fromCompact_omit {I J : Finset ℝ} (h : I ⊆ J) (N) (i) :
    homologyMap (A.compactOmit D h N) i ≫ A.fromCompact D I N i =
      A.fromCompact D J N i ≫ homologyMap ((A.M N).omit D h) i :=
  mappingFiber.π_natural _ _ _ _ (A.omit_loc D h N) i

@[reassoc] lemma toCompact_omit {I J : Finset ℝ} (h : I ⊆ J) (N) (i) :
    homologyMap (A.placesOmit D h N) i ≫ A.toCompact D I N i =
      A.toCompact D J N i ≫ homologyMap (A.compactOmit D h N) (i+1) :=
  mappingFiber.δ_natural _ _ _ _ (A.omit_loc D h N) i

@[reassoc] lemma toCompactAt_omit {I J : Finset ℝ} (h : I ⊆ J) (N) (w : SPlace K S) (i) :
    homologyMap ((A.L N w.val).omit D h) i ≫ A.toCompactAt D I N w i =
      A.toCompactAt D J N w i ≫ homologyMap (A.compactOmit D h N) (i+1) := by
  unfold toCompactAt
  rw [← Category.assoc, ← homologyMap_comp, ← ι_placesOmit, homologyMap_comp,
    Category.assoc, toCompact_omit, Category.assoc]

end Atlas

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
