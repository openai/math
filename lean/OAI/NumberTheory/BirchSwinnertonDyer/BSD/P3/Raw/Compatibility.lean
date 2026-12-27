module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.Principal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.FTag.Operations

@[expose] public section

noncomputable section

/-!
# Compatibility of comparisons

Tags linking all five evaluation maps for actual to their child versions.
We use the parts and fiber operations on flags. In particular *every*
link to actual that we need for the comparison transfer is formulated
directly on evaluation, without needing to transport long exact sequences
of the actual version by boundary functors.

The second ingredient here is that by the principal sequences, ba on
compact cohomology is an iso already before any stable range.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

namespace BSD.P3.Raw

open Common Formal

/-- Compatibility lemma for principal sequences: for any two principal
sequences (SES of complexes with compatible maps), an iso on the
principal term induces a quasi-iso on compact. Applied here to ba. -/
theorem quasiIso_fiber_ba
    {D C : Type*} [Category* D] [Abelian D] [Category* C] [Abelian C]
    (E : D ⥤ C) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    {X Y Z : CochainComplex D ℤ} {f : X ⟶ Y} {g : Y ⟶ Z}
    {x : CTags E X} {y : CTags E Y} {z : CTags E Z}
    {f' : ∀ c, x.child c ⟶ y.child c}
    {g' : ∀ c, y.child c ⟶ z.child c}
    (rf : x.Relates y ((E.mapHomologicalComplex _).map f) f')
    (rg : y.Relates z ((E.mapHomologicalComplex _).map g) g')
    (e : IsSES f g)
    (e' : IsSES (f' .b) (g' .b)) (h : IsIso z.ba) :
    QuasiIso (rf.fiberOver E).ba := by
  constructor
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  rw [← isIso_comp_right_iff _ (homologyMap (mappingFiber.comm E f) j),
    ← homologyMap_comp, rf.fiberOver_ba E,
    ← isIso_comp_right_iff _ (principalArrow (e.mapComplex E) (j-1) j (by omega)),
    principalArrow_natural e' (e.mapComplex E) _ _ _ rf.ba.symm rg.ba.symm]
  infer_instance


namespace Atlas

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (A : Atlas K S) {p : A.Partitions}
    {C : P4.Context} (D : Sheet C)
    (J : Finset ℝ) (N : FRep (GalS K S))

/-! ## Evaluation -/

abbrev meroTag : CTags (castOut C) (A.mero D J N) := (A.M N).complexTag D J

abbrev laurentTag (w : Place K) : CTags (castOut C) (A.laurent D J N w) :=
  (A.L N w).complexTag D J

abbrev anyTag (w : Place K) (N : FRep (GalAbs w.Completion)) :
    CTags (castOut C) (A.any D J w N) :=
  (A.anyL w N).complexTag D J

lemma meroEval_relates :
    (D.cwTag N.obj.homogeneous).Relates (A.meroTag D J N)
      (((castOut C).mapHomologicalComplex _).map (A.meroEval D J N))
      (fun c => A.meroEvalC c D J N) :=
  (A.M N).eval_relates D J

lemma laurentEval_relates (w : Place K) :
    (D.cwTag ((N.obj.loc A.ref w).ambient (A.ref.loc w))).Relates (A.laurentTag D J N w)
      (((castOut C).mapHomologicalComplex _).map (A.laurentEval D J N w))
      (fun c => A.laurentEvalC c D J N w) :=
  (A.L N w).eval_relates D J

lemma anyEval_relates (w : Place K) (N : FRep (GalAbs w.Completion)) :
    (D.cwTag (N.obj.ambient (A.ref.loc w))).Relates (A.anyTag D J w N)
      (((castOut C).mapHomologicalComplex _).map (A.anyEval D J w N))
      (fun c => A.anyEvalC c D J w N) :=
  (A.anyL w N).eval_relates D J

lemma locAt_relates (w : Place K) :
    (A.meroTag D J N).Relates (A.laurentTag D J N w)
      (((castOut C).mapHomologicalComplex _).map (A.locAt D J N w))
      (fun c => A.locAtC c D J N w) :=
  (A.locRoute N w).complexMap_relates D J

abbrev placesTag : CTags (castOut C) (A.places D J N) :=
  FTag.ofParts (fun w : SPlace K S => A.laurentTag D J N w.val)
    ((A.placesParts D J N).map ((castOut C).mapHomologicalComplex _))
    (Z := fun c => A.placesC c D J N) (fun c => A.placesPartsC c D J N)

lemma placesTag_parts :
    (A.placesTag D J N).HasParts (fun w : SPlace K S => A.laurentTag D J N w.val)
      ((A.placesParts D J N).map ((castOut C).mapHomologicalComplex _))
      (fun c => A.placesPartsC c D J N) :=
  FTag.hasParts ..

lemma loc_relates :
    (A.meroTag D J N).Relates (A.placesTag D J N)
      (((castOut C).mapHomologicalComplex _).map (A.loc D J N))
      (fun c => A.locC c D J N) :=
  (A.placesTag_parts D J N).relates_of_π fun w =>
    (A.locAt_relates D J N w.val).congr
      ((Functor.congr_map _ (A.loc_π D J N w).symm).trans (Functor.map_comp ..))
      (fun c => (A.loc_πC c D J N w).symm)

lemma placesEval_relates :
    (D.cwTag (N.obj.ambientLocal A.ref)).Relates (A.placesTag D J N)
      (((castOut C).mapHomologicalComplex _).map (A.placesEval D J N))
      (fun c => A.placesEvalC c D J N) :=
  (A.placesTag_parts D J N).relates_of_π fun w =>
    ((D.cwTag_map ((A.ambientParts N).π w)).compMap (A.laurentEval_relates D J N w.val)).congr
      ((Functor.congr_map _ (A.placesEval_π D J N w).symm).trans (Functor.map_comp ..))
      (fun c => (A.placesEval_πC c D J N w).symm)

abbrev compactTag : CTags (castOut C) (A.compact D J N) :=
  (A.loc_relates D J N).fiberOver (castOut C)

lemma eval_relates :
    (D.cwTag (N.obj.ambientCompact A.ref)).Relates (A.compactTag D J N)
      (((castOut C).mapHomologicalComplex _).map (A.eval D J N))
      (fun c => A.evalC c D J N) :=
  (A.loc_relates D J N).fiberOver_mapOver (castOut C) (F := D.PW)
    D.pwTag (N.obj.ambientLocMap A.ref) (A.meroEval_relates D J N)
    (A.placesEval_relates D J N) (A.meroEval_loc D J N)

/-! ## Principal identification for ba -/

abbrev principalTag : CTags (castOut C) (A.principal D J N) :=
  (A.M N).complexYTag D J

lemma principalTag_ba : IsIso (A.principalTag D J N).ba :=
  (A.M N).isIso_complexYTag_ba D J

namespace Partitions

variable {A} (p)

lemma quotAt_relates (w : SPlace K S) :
    (A.laurentTag D J N w.val).Relates (A.principalTag D J N)
      (((castOut C).mapHomologicalComplex _).map (p.quotAt D J N w))
      (fun c => p.quotAtC c D J N w) :=
  p.quotAtWeak_relates D J N w

lemma quot_relates :
    (A.placesTag D J N).Relates (A.principalTag D J N)
      (((castOut C).mapHomologicalComplex _).map (p.quot D J N))
      (fun c => p.quotC c D J N) :=
  (A.placesTag_parts D J N).relates_of_ι fun w =>
    (p.quotAt_relates D J N w).congr
      ((Functor.congr_map _ (p.ι_quot D J N w).symm).trans (Functor.map_comp ..))
      (fun c => (p.ι_quotC c D J N w).symm)

include p in
lemma compactTag_ba : QuasiIso (A.compactTag D J N).ba :=
  quasiIso_fiber_ba (castOut C) (A.loc_relates D J N) (p.quot_relates D J N)
    (p.principalSES D J N) (p.principalSESC .b D J N)
    (A.principalTag_ba D J N)

end Partitions
end Atlas
end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
