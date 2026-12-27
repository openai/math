module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude

/-!
# Concentrated comparison cone
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits Common SharedCat _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  {B : Type*} [Category* B] [Abelian B]

/-- The cokernel in degree r forms an exact functor (on admissible inputs).
Expressed by exhibiting one cokernel functor together with the natural
arrow, so no choice of object-level cokernel needed downstream. -/
def ExactDefect (Y : FRep (GalS K S) ⥤ CochainComplex B ℤ)
    (r : ℤ) {X : FRep (GalS K S) → B}
    (α : ∀ N, X N ⟶ (Y.obj N).homology r) : Prop :=
  ∃ (D : FRep (GalS K S) ⥤ B)
    (q : (Y ⋙ homologyFunctor _ _ r) ⟶ D),
    (∀ N, Admissible S N.obj → IsSES (α N) (q.app N)) ∧
    ∀ {L M N} {f : L ⟶ M} {g : M ⟶ N},
      FRep.SES f g → Admissible S L.obj → Admissible S N.obj → IsSES (D.map f) (D.map g)

namespace Tip
section

variable {U V : CochainComplex B ℤ} {f : U ⟶ V} {r : ℤ}

lemma concentrated (att : Attains r (fun i => homologyMap f i))
    (top : ∀ i, r < i → IsZero (U.homology i) ∧ IsZero (V.homology i)) (i : ℤ) (n : i ≠ r+1) :
    IsZero ((mappingFiber f).homology i) := by
  apply ExactAt.isZero_homology
  rw [mappingFiber.exactAt_iff _ (i-1) _ (by omega)]
  by_cases h : i ≤ r
  · refine ⟨?_,att.mono _ h⟩
    have := att.iso (i-1) (by omega)
    infer_instance
  exact ⟨(top _ (by omega)).2.epi _,(top _ (by omega)).1.mono _⟩

end

variable (R : Ref K) (W : ModuleCat.{0} ℤ ⥤ B)
  [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]

abbrev pre : FRep (GalS K S) ⥤ CochainComplex (ModuleCat ℤ) ℤ where
  obj N := N.obj.ambientCompact R
  map f := f.hom.ambientCompact R
  map_id N := (CRep.ambientCompactFunctor ℤ S R).map_id N.obj
  map_comp f g := (CRep.ambientCompactFunctor ℤ S R).map_comp f.hom g.hom

abbrev source : FRep (GalS K S) ⥤ CochainComplex B ℤ :=
  pre R ⋙ W.mapHomologicalComplex _

attribute [local instance] CRep.quasiIso_ambientCompactRes

variable {r : ℤ} (hr : 3 ≤ r)

include hr

lemma vanishes (N : FRep (GalS K S)) (h : Admissible S N.obj) (i) (hi : r < i) :
    IsZero (((source R W).obj N).homology i) :=
  (W.map_isZero (ModuleCat.isZero_iff_subsingleton.mpr
    (N.obj.subsingleton_Hc R h i (fun h => (not_lt_of_ge h.2) (hr.trans_lt hi))))).of_iso
    (sourceIso W (N.obj.ambientCompactRes R) i).symm

variable (Y : FRep (GalS K S) ⥤ CochainComplex B ℤ)

theorem defect (e : source R W ⟶ Y)
    (att : ∀ N, Admissible S N.obj → Attains r (fun i => homologyMap (e.app N) i))
    (top : ∀ N i, r < i → IsZero ((Y.obj N).homology i))
    (ses : ∀ {L M N} {f : L ⟶ M} {g : M ⟶ N},
      FRep.SES f g → IsSES (Y.map f) (Y.map g)) :
    ExactDefect Y r (fun N => (sourceIso W (N.obj.ambientCompactRes R) r).hom ≫
      homologyMap (e.app N) r) := by
  let Z := fiberComplexFunctor e
  have van N (h : Admissible S N.obj) i (n : i ≠ r+1) :
      IsZero ((Z.obj N).homology i) :=
    concentrated (att N h)
      (fun i hi => ⟨vanishes R W hr N h i hi, top N i hi⟩) i n
  refine ⟨Z ⋙ homologyFunctor _ _ (r+1),
    ⟨fun N => mappingFiber.δ (e.app N) r, fun _ _ f =>
      mappingFiber.δ_natural _ _ _ _ (e.naturality f) r⟩,
    fun N h => ?_, ?_⟩
  · let u : W.obj (N.obj.Hc R r) ≅ ((source R W).obj N).homology r :=
      sourceIso W (N.obj.ambientCompactRes R) r
    have z : IsSES (homologyMap (e.app N) r) (mappingFiber.δ (e.app N) r) :=
      ⟨mappingFiber.exact₃ _ _,(att N h).mono _ le_rfl,
        (mappingFiber.exact₁ _ _).epi_iff.mpr
          ((vanishes R W hr N h (r+1) (by omega)).eq_of_tgt _ _)⟩
    change IsSES (u.hom ≫ homologyMap (e.app N) r) (mappingFiber.δ (e.app N) r)
    exact z.of_iso u.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)
  · intro L M N f g fg hL hN
    have x : IsSES ((source R W).map f) ((source R W).map g) :=
      (fg.strict.ambientCompact R).map (W.mapHomologicalComplex _)
    have z : IsSES (Z.map f) (Z.map g) :=
      mappingFiber.isSES_map (h:=e.naturality f) (h':=e.naturality g) x (ses fg)
    exact ⟨z.exact₂ _,(z.exact₁ r).mono_iff.mpr ((van N hN _ (by omega)).eq_of_src _ _),
      (z.exact₃ _).epi_iff.mpr ((van L hL _ (by omega)).eq_of_tgt _ _)⟩

omit hr

attribute [local instance] Abelian.hasFiniteBiproducts

lemma high_face {J : Finset ℝ} (X : Finset ℝ ⥤ B) (i : ℤ) (hi : (J.card : ℤ) ≤ i) :
    IsZero (((faceCochain (-1) J).obj X).homology i) := by
  apply ExactAt.isZero_homology
  apply ExactAt.of_isZero
  rw [IsZero.iff_id_eq_zero]
  exact faceCochain.π_ext _ _ _ fun s e =>
    False.elim (by have := Finset.card_le_card s.property.1; omega)

lemma high_fiber {U V : CochainComplex B ℤ} {I : Type*}
    {L : I → CochainComplex B ℤ}
    (f : U ⟶ V) (p : Parts L V) (i : ℤ)
    (x : IsZero (U.homology i)) (y : ∀ j, IsZero ((L j).homology (i-1))) :
    IsZero ((mappingFiber f).homology i) := by
  have y' : IsZero (V.homology (i-1)) := by
    rw [IsZero.iff_id_eq_zero]
    exact (p.map (homologyFunctor _ _ (i-1))).π_ext fun j => (y j).eq_of_tgt _ _
  apply ExactAt.isZero_homology
  rw [mappingFiber.exactAt_iff _ (i-1) i (by omega)]
  exact ⟨y'.epi _,x.mono _⟩

end Tip

namespace Atlas

theorem exactDefect {C : P4.Context} {A : Atlas K S}
    {D : Sheet C} {J : Finset ℝ} (three : 3 ≤ J.card) (h : A.Comparison D J) :
    ExactDefect (A.compactFunctor D J) J.card (fun N => A.alpha D J N J.card) := by
  let e : Tip.source A.ref D.PW ⟶ A.compactFunctor D J :=
    ⟨A.eval D J,fun _ _ f => (A.eval_naturality D J f).symm⟩
  refine Tip.defect A.ref D.PW (by omega : 3 ≤ (J.card : ℤ))
    (A.compactFunctor D J) e h.compact_eval ?_ (fun fg => A.compact_isSES D J fg)
  intro N i hi
  exact Tip.high_fiber (A.loc D J N) (A.placesParts D J N) i
    (Tip.high_face ((A.M N).faces D) i hi.le)
    (fun w => Tip.high_face ((A.L N w.val).faces D) (i-1) (by omega))

end Atlas

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
