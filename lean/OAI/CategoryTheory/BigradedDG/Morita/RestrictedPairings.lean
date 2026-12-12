import OAI.CategoryTheory.BigradedDG.Morita.BimoduleFractions
import OAI.CategoryTheory.BigradedDG.Morita.EnvelopingModules
import OAI.CategoryTheory.BigradedDG.Morita.ForgettingActions

/-!
Restriction to one factor of a tensor product retains the action of the other. Base change compares
these actions after localization.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Function PointedBimodule PointedZigzag

variable {A B C D N T : Morita.DGAlgebra}

namespace QuasiFunctor

-- `pointedBimodule` with exact indices.
def pointedKernel (F : AlgebraMorphism A B) : AlgebraBimodule.Marked A B := F.pointedBimodule

/-- Entrance with a mark. -/
def insertMark (F : AlgebraMorphism A B) (P : AlgebraBimodule.Marked B C) (x : P.cohomology) :
    (F.pointedKernel.comp P).cohomology :=
  F.pointedKernel.pairClasses P F.pointedKernel.distinguishedClass x

-- `h` with exact indices.
def algebraHomologyMap (F : AlgebraMorphism A B) :
    CohomologyMap (A.homComplex () ()) (B.homComplex () ()) :=
  F.mapCohomology

lemma algebraHomologyMap_then (F : AlgebraMorphism A B) (G : AlgebraMorphism B C) (a) :
    (F.compose G).algebraHomologyMap a = G.algebraHomologyMap (F.algebraHomologyMap a) :=
      F.compose_h ..

lemma insertMark_bij (F : AlgebraMorphism A B) (P : AlgebraBimodule.Marked B C) :
    Bijective (F.insertMark P) := F.barPairing_bij ..

lemma insertMark_sourceAction (F : AlgebraMorphism A B) (P : AlgebraBimodule.Marked B C) (a x) :
    F.insertMark P (P.leftAction (F.algebraHomologyMap a) x) =
      (F.pointedKernel.comp P).leftAction a (F.insertMark P x) := by
  change F.mark () ⋈ (F.mapCohomology a ▷ x) = a ▷ (F.mark () ⋈ x)
  rw [← barPairing_balance, F.lift_mark, barPairing_leftAction]

lemma composePointedBimodule (F : AlgebraMorphism A B) (G : AlgebraMorphism B C) :
    (F.compose G).pointedKernel = F.pointedKernel.comp G.pointedKernel := rfl

private lemma marked (P : AlgebraBimodule.Marked A B) (Q : AlgebraBimodule.Marked B C) :
    (P.comp Q).distinguishedClass = P.pairClasses Q P.distinguishedClass Q.distinguishedClass := rfl

lemma insertMark_fn (F : AlgebraMorphism A B) (P : AlgebraBimodule.Marked B C) :
    F.insertMark P = F.pointedKernel.pairClasses P F.pointedKernel.distinguishedClass := rfl

lemma insertMarkThen (F : AlgebraMorphism A B) (G : AlgebraMorphism B C)
    (P : AlgebraBimodule.Marked C D) :
    ∃ e : PointedEquivalence (F.pointedKernel.comp (G.pointedKernel.comp P))
      ((F.compose G).pointedKernel.comp P),
      ∀ x, e.MapsTo (F.insertMark _ (G.insertMark _ x)) ((F.compose G).insertMark P x) :=
  by
    rw [insertMark_fn, insertMark_fn, insertMark_fn, composePointedBimodule]
    refine ⟨associator .., fun x => ?_⟩
    rw [marked]
    exact mapsTo_assoc ..

end QuasiFunctor

namespace PointedBimodule

/-- Left action by turning the right action. -/
def oppositeAction (P : AlgebraBimodule.Marked A B.op) (b : B.cohomHom () ()) (x : P.cohomology) :
    P.cohomology :=
  P.oppositeClass.symm (P.op.leftAction (opposite B.op (opposite B b)) (P.oppositeClass x))

lemma oppositeAction_op (P : AlgebraBimodule.Marked A B) (a x) :
    P.op.oppositeAction a (P.oppositeClass x) = P.oppositeClass (P.leftAction a x) := by
  change (P.bimodule.pairLeft ..).braided.braided.H.e a x = _
  rw [Pairing.braided_braided]
  rfl

end PointedBimodule

lemma PointedZigzag.MapsTo.oppositeAction {P Q : AlgebraBimodule.Marked A B.op}
    {f : PointedEquivalence P Q} {x y}
    (h : f.MapsTo x y) (b) :
    f.MapsTo (P.oppositeAction b x) (Q.oppositeAction b y) :=
  (f.onCohomology_op _).symm.trans (h.op.leftAction (opposite B.op (opposite B b))).map_eq

lemma Bimodule.mark_transposeCompDerivedIso_barPairing (P : Morita.Bimodule A B)
    (Q : Morita.Bimodule B C)
    {x : P.cohomology () ()} (hx : Homogeneous 0 x) (y : Q.cohomology () ()) :
    (P.transposeCompDerivedIso Q).cohomMap ((P ⊚ Q).transposeH (x ⋈ y)) =
      Q.transposeH y ⋈ P.transposeH x := by
  induction y using Cohomology.homogeneous_induction with
  | add => simp [*]
  | gr hy => rw [P.transposeCompDerivedIso_barPairing _ hx hy, zero_koszulSign, one_smul]

lemma QuasiFunctor.insertMark_targetAction (F : AlgebraMorphism A B)
    (P : AlgebraBimodule.Marked B C.op) (c x) :
    F.insertMark P (P.oppositeAction c x) =
      (F.pointedKernel.comp P).oppositeAction c (F.insertMark P x) := by
  let s := opposite C.op (opposite C c)
  let d := F.bimodule.transposeCompDerivedIso P.bimodule
  apply (d.bijective () ()).injective
  refine (F.bimodule.mark_transposeCompDerivedIso_barPairing P.bimodule (F.degree_mark ())
      (P.oppositeAction c x)).trans ?_
  change (s ▷ P.bimodule.transposeH x) ⋈ _ =
    d.cohomMap (s ▷ (F.bimodule ⊚ P.bimodule).transposeH (F.mark () ⋈ x))
  rw [Zigzag.leftAction, F.bimodule.mark_transposeCompDerivedIso_barPairing P.bimodule
      (F.degree_mark ()) _, barPairing_leftAction]

private abbrev leftFactorFunctor (A B : Morita.DGAlgebra) : DGFunctor A (A ▪ B) where
  obj := id
  map _ _ := (A.leftFactor B ()).map () ()
  map_unit _ := (A.leftFactor B ()).map_unit ()
  map_comp _ _ := (A.leftFactor B ()).map_comp ..

private lemma leftFactor_asQuasiFunctor (A B : Morita.DGAlgebra) :
    toQuasiFunctor (leftFactorFunctor A B) = includeLeft A B := rfl

private abbrev rightFactorFunctor (A B : Morita.DGAlgebra) : DGFunctor B (A ▪ B) where
  obj := id
  map _ _ := (A.rightFactor B ()).map () ()
  map_unit _ := (A.rightFactor B ()).map_unit ()
  map_comp _ _ := (A.rightFactor B ()).map_comp ..

private lemma rightFactor_asQuasiFunctor (A B : Morita.DGAlgebra) :
    toQuasiFunctor (rightFactorFunctor A B) = includeRight A B := rfl

section
variable (P : PointedLeftModule (A ⊠ B) ((), ()))

private lemma oppositeAction_split (b : B.cohomHom () ()) (x : P.split.cohomology) :
    P.split.oppositeAction b x = (atEndLeft P).leftAction ((includeRight A B).algebraHomologyMap b)
      x := by
  rw [← rightFactor_asQuasiFunctor, QuasiFunctor.algebraHomologyMap, toQuasiFunctor_cohomology]
  change ((P.bimodule.resL (A.rightFactor B ())).pairLeft ..).braided.braided.H.e b x = _
  rw [Pairing.braided_braided]
  obtain ⟨_, _, rfl⟩ := (B.homComplex ..).surj b
  obtain ⟨_, _, rfl⟩ := (P.split.bimodule.c ..).surj x
  rfl

lemma PointedZigzag.of_cohomologyMap {X Y : AlgebraBimodule.Marked A B}
    (p : X.cohomology → Y.cohomology) (m : p X.distinguishedClass = Y.distinguishedClass)
    (d : DerivedEquivalence X.bimodule Y.bimodule) (h : ∀ x, d.cohomMap x = p x) :
    ∃ e : PointedEquivalence Y X, ∀ x, e.MapsTo (p x) x :=
  let f : PointedEquivalence X Y := ⟨d, (h X.distinguishedClass).trans m⟩
  ⟨f.symm, fun x => MapsTo.symm (h x)⟩

private lemma exists_equivalence_restrict (s : DGFunctor A B) (P : AlgebraBimodule.Marked B C) :
    ∃ e : PointedEquivalence ((toQuasiFunctor s : AlgebraMorphism A B).pointedKernel.comp P)
      (P.restrict s (.id _) () ()),
    ∀ x, e.MapsTo ((toQuasiFunctor s : AlgebraMorphism A B).insertMark P x) x := by
  exact of_cohomologyMap _ rfl (P.bimodule.asRestriction s) (P.bimodule.asRestriction_h s (i := ()))

private lemma split_restriction :
    ∃ e : PointedEquivalence ((includeLeft A B).pointedKernel.comp (atEndLeft P)) P.split.left,
    ∀ x, e.MapsTo ((includeLeft A B).insertMark (atEndLeft P) x) (P.split.leftVal x) := by
  rw [← leftFactor_asQuasiFunctor]
  obtain ⟨g, hg⟩ := exists_equivalence_restrict (leftFactorFunctor A B) (atEndLeft P)
  obtain ⟨e, he⟩ :=
    AlgebraBimodule.equiv_of_left_linear ((atEndLeft P).restrict (leftFactorFunctor A B) (.id _) ()
        ())
    P.split.left (CochainMap.id _) (CochainMap.quasiIso_id _) (fun _ _ => rfl)
    (AlgebraBimodule.mapH_id_apply _ _)
  refine ⟨g.trans e, fun x => ?_⟩
  exact MapsTo.trans (hg x) ((he _).trans (AlgebraBimodule.mapH_id_apply _ _))

end

/-- One-sided reading with control of the other action. -/
def AlgebraBimodule.RestrictionPair (V : AlgebraBimodule.Marked N T.op) (R : AlgebraMorphism N A)
    (G : PointedLeftModule A ()) (Z : AlgebraMorphism T A) : Prop :=
  ∃ f : PointedEquivalence (R.pointedKernel.comp G) V.left,
    ∀ t x y, f.MapsTo (R.insertMark G x) (V.leftVal y) →
    f.MapsTo (R.insertMark G (G.leftAction (Z.algebraHomologyMap t) x))
      (V.leftVal (V.oppositeAction t y))

section

attribute [local irreducible] MapsTo QuasiFunctor.insertMark leftAction oppositeAction leftVal
  pairClasses QuasiFunctor.compose

lemma PointedZigzag.mapsTo_leftVal {Q : AlgebraBimodule.Marked A scalarAlgebra}
    {P : AlgebraBimodule.Marked A B}
    (f : PointedEquivalence Q P.left) (x) : ∃ y, f.MapsTo x (P.leftVal y) := by
  obtain ⟨z, h⟩ := f.total x
  obtain ⟨y, rfl⟩ := P.leftVal.surjective z
  exact ⟨y, h⟩

lemma PointedZigzag.leftVal_unique {Q : AlgebraBimodule.Marked A scalarAlgebra}
    {P : AlgebraBimodule.Marked A B}
    {f : PointedEquivalence Q P.left} {x y z} (h : f.MapsTo x (P.leftVal y))
      (k : f.MapsTo x (P.leftVal z)) :
    y = z := P.leftVal.injective (h.unique k)

lemma PointedZigzag.MapsTo.insert_point {P Q : AlgebraBimodule.Marked A B}
    {f : PointedEquivalence P Q} {x y} (h : f.MapsTo x y) (F : AlgebraMorphism C A) :
    (f.prepend F.pointedKernel).MapsTo (F.insertMark P x) (F.insertMark Q y) := by
  unfold QuasiFunctor.insertMark
  exact h.prepend F.pointedKernel F.pointedKernel.distinguishedClass

namespace AlgebraBimodule.RestrictionPair

variable {G : PointedLeftModule A ()} {R : AlgebraMorphism N A} {Z : AlgebraMorphism T A}
  {V W : Marked N T.op}

lemma transfer (h : RestrictionPair V R G Z) (e : PointedEquivalence V W) :
    RestrictionPair W R G Z := by
  obtain ⟨f, h⟩ := h
  refine ⟨f.trans e.restrictLeft, fun t x y p => ?_⟩
  obtain ⟨z, q⟩ := f.mapsTo_leftVal (R.insertMark G x)
  obtain ⟨y', r⟩ := e.total z
  rw [leftVal_unique p (q.trans r.left)]
  exact (h t _ _ q).trans (r.oppositeAction t).left

lemma pre (h : RestrictionPair V R G Z) (K : AlgebraMorphism B N) :
    RestrictionPair (K.pointedKernel.comp V) (K.compose R) G Z := by
  obtain ⟨f, h⟩ := h
  obtain ⟨e₀, h₀⟩ := K.insertMarkThen R G
  obtain ⟨e₂, h₂⟩ := K.pointedKernel.leftComp V
  have late (y) :
      e₂.MapsTo (K.insertMark _ (V.leftVal y))
        ((K.pointedKernel.comp V).leftVal (K.insertMark V y)) := by
    rw [QuasiFunctor.insertMark_fn, QuasiFunctor.insertMark_fn]
    exact h₂ ..
  refine ⟨(e₀.symm.trans (f.prepend K.pointedKernel)).trans e₂, fun t x y p => ?_⟩
  obtain ⟨z, q⟩ := f.mapsTo_leftVal (R.insertMark G x)
  rw [leftVal_unique p (((h₀ x).symm.trans (q.insert_point K)).trans (late z)),
    ← K.insertMark_targetAction]
  exact ((h₀ _).symm.trans ((h t _ _ q).insert_point K)).trans (late _)

lemma split_read (a : AlgebraMorphism (N ▪ T) A) (P : PointedLeftModule (N ⊠ T) ((), ()))
    (e : PointedEquivalence (a.pointedKernel.comp G) (atEndLeft P)) :
    RestrictionPair P.split ((includeLeft N T).compose a) G ((includeRight N T).compose a) := by
  obtain ⟨f, hf⟩ := (includeLeft N T).insertMarkThen a G
  obtain ⟨g, hg⟩ := split_restriction P
  refine ⟨(f.symm.trans (e.prepend (includeLeft N T).pointedKernel)).trans g, fun t x y p => ?_⟩
  obtain ⟨z, h⟩ := e.total (a.insertMark G x)
  rw [leftVal_unique p (((hf x).symm.trans (h.insert_point (includeLeft N T))).trans (hg z)),
    oppositeAction_split, QuasiFunctor.algebraHomologyMap_then]
  have h' := h.leftAction ((includeRight N T).algebraHomologyMap t)
  rw [← QuasiFunctor.insertMark_sourceAction] at h'
  exact ((hf _).symm.trans (h'.insert_point (includeLeft N T))).trans (hg _)

lemma joined (a : AlgebraMorphism (N ▪ T) A)
    (e : PointedEquivalence (a.pointedKernel.comp G) (atEndLeft V.unsplit)) :
    RestrictionPair V ((includeLeft N T).compose a) G ((includeRight N T).compose a) :=
  (split_read a _ e).transfer V.equivSplitUnsplit.symm

end AlgebraBimodule.RestrictionPair
end

lemma PointedZigzag.exists_preimage {P Q : AlgebraBimodule.Marked A B}
    (f : PointedEquivalence P Q) (y) : ∃ x, f.MapsTo x y :=
  f.onCohomology_bijective.surjective y

lemma QuasiFunctor.pointedKernel_entry (F : AlgebraMorphism A B) (P : AlgebraBimodule.Marked B C)
    {Q : AlgebraBimodule.Marked A C}
    (e : PointedEquivalence (F.pointedBimodule.comp P) Q) :
    ∃ f : PointedEquivalence (F.pointedKernel.comp P) Q, ∀ x,
      f.MapsTo (F.insertMark P x) (e.map.cohomMap (F.mark () ⋈ x)) :=
  ⟨e, fun _ => rfl⟩

namespace PointedZigzag

variable {P : AlgebraBimodule.Marked A C} {Q : AlgebraBimodule.Marked B C}

/-- The value on right faces. -/
def rightMap (f : PointedEquivalence P.right Q.right) :
    CohomologyMap (P.bimodule.c () ()) (Q.bimodule.c () ()) :=
  f.onCohomology

lemma mapsTo_rightMap (f : PointedEquivalence P.right Q.right) (x) :
    f.MapsTo (P.rightVal x) (Q.rightVal (f.rightMap x)) := rfl

lemma unique_rightMap {f : PointedEquivalence P.right Q.right} {x y}
    (h : f.MapsTo (P.rightVal x) (Q.rightVal y)) :
    f.rightMap x = y := Q.rightVal.injective ((f.mapsTo_rightMap x).unique h)

lemma rightMap_bijective (f : PointedEquivalence P.right Q.right) :
    Bijective f.rightMap := f.onCohomology_bijective

lemma rightMap_rightAction (f : PointedEquivalence P.right Q.right) (x c) :
    f.rightMap (P.rightAction x c) = Q.rightAction (f.rightMap x) c :=
  f.onCohomology_rightAction x c

lemma rightMap_opLeft (f : PointedEquivalence P.op.left Q.op.left) :
    ∃ g : PointedEquivalence P.right Q.right, ∀ x,
    f.MapsTo (P.op.leftVal (P.oppositeClass x))
      (Q.op.leftVal (Q.oppositeClass (g.rightMap x))) := by
  obtain ⟨g, h⟩ := f.exists_rightMap_of_opLeft
  exact ⟨g, fun x => (h (P.rightVal x)).symm⟩

variable {X Y Z : AlgebraBimodule.Marked A B}

lemma mapsTo_of_comp {f : PointedEquivalence X Y} {g : PointedEquivalence Y Z} {x y z}
    (h : (f.trans g).MapsTo x z) (k : f.MapsTo x y) :
    g.MapsTo y z := by
  obtain ⟨w, l⟩ := g.total y
  rwa [h.unique (k.trans l)]

end PointedZigzag

/-- Transfer a paired result onto the right face. -/
lemma AlgebraBimodule.RestrictionPair.through {P : AlgebraBimodule.Marked T B}
    {Q : AlgebraBimodule.Marked C B}
    {R : AlgebraMorphism B.op A} {Z : AlgebraMorphism T A} {G : PointedLeftModule A ()}
    (h : AlgebraBimodule.RestrictionPair P.op R G Z) (e : PointedEquivalence
        (R.pointedKernel.comp G) Q.op.left) :
    ∃ g : PointedEquivalence P.right Q.right, ∀ t x, ∃ y,
      e.MapsTo (R.insertMark G y)
        (Q.op.leftVal (Q.oppositeClass (g.rightMap x))) ∧
      e.MapsTo (R.insertMark G (G.leftAction (Z.algebraHomologyMap t) y))
        (Q.op.leftVal (Q.oppositeClass (g.rightMap (P.leftAction t x)))) := by
  obtain ⟨f, h⟩ := h
  obtain ⟨g, hg⟩ := (f.symm.trans e).rightMap_opLeft
  refine ⟨g, fun t x => ?_⟩
  obtain ⟨z, k⟩ := f.exists_preimage (P.op.leftVal (P.oppositeClass x))
  obtain ⟨y, rfl⟩ := (R.insertMark_bij G).surjective z
  have k' := h t _ _ k
  rw [oppositeAction_op] at k'
  exact ⟨y, mapsTo_of_comp (hg _) k.symm, mapsTo_of_comp (hg _) k'.symm⟩

end

end OAI.CategoryTheory.BigradedDG.Morita

/-! ## Pointed kernels and comparison of actions -/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Function
  OAI.CategoryTheory.BigradedDG.Morita.PointedBimodule
  OAI.CategoryTheory.BigradedDG.Morita.PointedZigzag OAI.CategoryTheory.BigradedDG.Morita.Pointed

variable {A B C D T : Morita.DGAlgebra}

namespace CategoryTheory.BigradedDG.Morita.PointedBimodule

variable (P : AlgebraBimodule.Marked A B) (Q : AlgebraBimodule.Marked B C)

lemma distinguishedClass_comp :
    (P.comp Q).distinguishedClass = P.pairClasses Q P.distinguishedClass Q.distinguishedClass := rfl

lemma leftAction_rightAction (a x b) :
    P.leftAction a (P.rightAction x b) = P.rightAction (P.leftAction a x) b :=
  (actions_commute ..).symm

lemma addTo_leftAction (a x y) :
    P.pairClasses Q (P.leftAction a x) y = (P.comp Q).leftAction a (P.pairClasses Q x y) :=
  (barPairing_leftAction ..).symm

lemma addTo_rightAction (x y c) :
    P.pairClasses Q x (Q.rightAction y c) = (P.comp Q).rightAction (P.pairClasses Q x y) c :=
  (barPairing_rightAction ..).symm

lemma leftAction_mul (a a' x) :
    P.leftAction (a ⋄ a') x = P.leftAction a (P.leftAction a' x) :=
  leftAction_assoc ..

lemma rightAction_mul (x b b') :
    P.rightAction x (b ⋄ b') = P.rightAction (P.rightAction x b) b' :=
  (rightAction_assoc ..).symm

end CategoryTheory.BigradedDG.Morita.PointedBimodule

lemma CategoryTheory.BigradedDG.Morita.QuasiFunctor.pointedKernel_kernelClass
    (F : Morita.AlgebraMorphism A B) :
    F.pointedKernel.kernelClass = (F.pointed ()).kernel :=
  (PointedFunctor.kernel_pointedFunctor F ()).symm

lemma CategoryTheory.BigradedDG.Morita.RightAdjoint.pt_toPointedMorphism
    {F : Morita.AlgebraMorphism A B} (r : Morita.RightAdjoint F) :
    r.pointedBimodule.kernelClass = (F.pointed ()).rightAdjoint :=
  (PointedFunctor.rightAdjoint_pointedFunctor r ()).symm

lemma Geometry.ExoticSphere.Charge.ExteriorAction.kernelClass_leftScalar (A : Morita.DGAlgebra) :
    (Morita.AlgebraBimodule.leftScalar A).kernelClass = (alg A).basepointFunctor.kernel :=
  (A.unit () : Morita.AlgebraMorphism Morita.scalarAlgebra A).pointedKernel_kernelClass

lemma Geometry.ExoticSphere.Charge.ExteriorAction.kernelClass_rightScalar (A : Morita.DGAlgebra) :
    (Morita.AlgebraBimodule.rightScalar A).kernelClass = (alg A).basepointEvaluation :=
  (PointedFunctor.rightAdjoint_pointedFunctor (CategoryTheory.DG.MarkedDG.strictRight (A.scalar ()))
      ()).symm

section
attribute [local irreducible] MapsTo pairClasses distinguishedClass leftVal rightVal
  Morita.QuasiFunctor.pointedKernel

lemma CategoryTheory.BigradedDG.Morita.QuasiFunctor.forgetPointedKernel
    (F : Morita.AlgebraMorphism A B) (P : Morita.AlgebraBimodule.Marked B C) :
    ∃ f : Morita.PointedEquivalence (F.pointedKernel.comp P).right P.right, ∀ x,
    f.MapsTo ((F.pointedKernel.comp P).rightVal (F.insertMark P x)) (P.rightVal x) := by
  obtain ⟨g, hg⟩ := Morita.AlgebraBimodule.leftScalar_comp (F.pointedKernel.comp P)
  have :
      ((Morita.AlgebraBimodule.leftScalar A).comp F.pointedKernel).kernelClass =
        (Morita.AlgebraBimodule.leftScalar B).kernelClass := by
    rw [KernelClass.comp_eq, pointedKernel_kernelClass, Geometry.ExoticSphere.Charge.ExteriorAction.kernelClass_leftScalar, Geometry.ExoticSphere.Charge.ExteriorAction.kernelClass_leftScalar,
      ← PointedFunctor.kernel_compose, PointedFunctor.basepointFunctor_compose]
  obtain ⟨e⟩ := KernelClass.eq_iff.mp this
  have he := e.mapsTo_mark
  rw [distinguishedClass_comp] at he
  obtain ⟨h, hh⟩ := Morita.AlgebraBimodule.leftScalar_comp P
  rw [insertMark_fn]
  exact ⟨_, fun x =>
    (((hg _).trans (mapsTo_assoc ..)).trans (he.append P x)).trans (hh x).symm⟩

lemma CategoryTheory.BigradedDG.Morita.RightAdjoint.forgetPt {F : Morita.AlgebraMorphism A B}
    (r : Morita.RightAdjoint F) (P : Morita.AlgebraBimodule.Marked C B) :
    ∃ f : Morita.PointedEquivalence (P.comp r.pointedBimodule).left P.left, ∀ x,
    f.MapsTo ((P.comp r.pointedBimodule).leftVal (P.pairClasses r.pointedBimodule x
          r.pointedBimodule.distinguishedClass)) (P.leftVal x) := by
  obtain ⟨g, hg⟩ := Morita.AlgebraBimodule.comp_rightScalar (P.comp r.pointedBimodule)
  have :
      (r.pointedBimodule.comp (Morita.AlgebraBimodule.rightScalar A)).kernelClass =
        (Morita.AlgebraBimodule.rightScalar B).kernelClass := by
    rw [KernelClass.comp_eq, Morita.RightAdjoint.pt_toPointedMorphism, Geometry.ExoticSphere.Charge.ExteriorAction.kernelClass_rightScalar,
        Geometry.ExoticSphere.Charge.ExteriorAction.kernelClass_rightScalar,
      PointedFunctor.rightAdjoint_basepointEvaluation]
  obtain ⟨e⟩ := KernelClass.eq_iff.mp this
  have he := e.mapsTo_mark
  rw [distinguishedClass_comp] at he
  obtain ⟨h, hh⟩ := Morita.AlgebraBimodule.comp_rightScalar P
  exact ⟨_, fun x =>
    (((hg _).trans (mapsTo_assoc ..).symm).trans (he.prepend P x)).trans (hh x).symm⟩

end

namespace CategoryTheory.BigradedDG.Morita.RightAdjoint

variable {F : AlgebraMorphism A B} (r : RightAdjoint F)

/-- The output map. -/
def comparisonAtUnit : CohomologyMap (r.pointedBimodule.bimodule.c () ()) (B.homComplex () ()) :=
  r.evaluate

lemma comparisonAtUnit_bij : Bijective r.comparisonAtUnit := r.evaluate_bijective

lemma comparisonAtUnit_distinguishedClass :
    r.comparisonAtUnit r.pointedBimodule.distinguishedClass = B.one () :=
  r.generator_contract ()

lemma comparisonAtUnit_leftAction (b x) :
    r.comparisonAtUnit (r.pointedBimodule.leftAction b x) = b ⋄ r.comparisonAtUnit x := by
  change r.counit.cohomMap ((b ▷ x) ⋈ F.mark ()) = _
  rw [← barPairing_leftAction, Zigzag.leftAction]; rfl

lemma comparisonAtUnit_rightAction (x a) :
    r.comparisonAtUnit (r.pointedBimodule.rightAction x a) =
      r.comparisonAtUnit x ⋄ F.algebraHomologyMap a :=
  r.basePoint x a

lemma comparisonAtUnit_leftAction_distinguishedClass (b) :
    r.comparisonAtUnit (r.pointedBimodule.leftAction b r.pointedBimodule.distinguishedClass) =
      b := by
  rw [comparisonAtUnit_leftAction, comparisonAtUnit_distinguishedClass, cohomComp_id]

lemma leftAction_comparisonAtUnit (x) :
    r.pointedBimodule.leftAction (r.comparisonAtUnit x) r.pointedBimodule.distinguishedClass = x :=
  r.comparisonAtUnit_bij.injective (r.comparisonAtUnit_leftAction_distinguishedClass _)

variable {P : AlgebraBimodule.Marked T A}

def evalComparison (f : PointedEquivalence P.right r.pointedBimodule.right) :
    CohomologyMap (P.bimodule.c () ()) (B.homComplex () ()) :=
  r.comparisonAtUnit.comp f.rightMap

lemma evalComparison_bij (f : PointedEquivalence P.right r.pointedBimodule.right) :
    Bijective (r.evalComparison f) := r.comparisonAtUnit_bij.comp f.rightMap_bijective

lemma evalComparison_side (f : PointedEquivalence P.right r.pointedBimodule.right) (x) :
    r.evalComparison f x = r.comparisonAtUnit (f.rightMap x) := rfl

lemma evalComparison_rightAction (f : PointedEquivalence P.right r.pointedBimodule.right) (x a) :
    r.evalComparison f (P.rightAction x a) = r.evalComparison f x ⋄ F.algebraHomologyMap a := by
  rw [evalComparison_side, f.rightMap_rightAction, comparisonAtUnit_rightAction,
      evalComparison_side]

lemma evalComparison_side_of {f : PointedEquivalence P.right r.pointedBimodule.right} {x y}
    (h : f.MapsTo (P.rightVal x) (r.pointedBimodule.rightVal y)) :
    r.evalComparison f x = r.comparisonAtUnit y := by
  rw [evalComparison_side, unique_rightMap h]

end CategoryTheory.BigradedDG.Morita.RightAdjoint

section BC

variable {F : Morita.AlgebraMorphism A B} {G : Morita.AlgebraMorphism C D}

attribute [local irreducible] Morita.QuasiFunctor.pointedKernel Morita.QuasiFunctor.insertMark
  Morita.QuasiFunctor.algebraHomologyMap pairClasses distinguishedClass rightVal
  leftAction MapsTo

lemma CategoryTheory.BigradedDG.Morita.BimoduleFractions.baseChangeRight
    {S : Set (Morita.EndFamily A)} {T : Set (Morita.EndFamily B)}
    {u : Morita.AlgebraMorphism A C} {v : Morita.AlgebraMorphism B D}
    (a : Morita.BimoduleFractions S u) (b : Morita.BimoduleFractions T v)
      (w : F.MatchesDenominators S T)
    (h : (F.compose v).MarkedIso (u.compose G))
    (r : Morita.RightAdjoint F) (s : Morita.RightAdjoint G) :
    Nonempty (Morita.PointedEquivalence (r.pointedBimodule.comp u.pointedKernel)
        (v.pointedKernel.comp s.pointedBimodule)) := by
  apply KernelClass.eq_iff.mp
  rw [KernelClass.comp_eq, KernelClass.comp_eq, Morita.RightAdjoint.pt_toPointedMorphism,
      Morita.QuasiFunctor.pointedKernel_kernelClass,
    Morita.QuasiFunctor.pointedKernel_kernelClass, Morita.RightAdjoint.pt_toPointedMorphism]
  exact a.baseChangeR b w
    (((PointedFunctor.then_pointedFunctor F v ()).symm.trans (PointedFunctor.pointedFunctor_eq h ())).trans
      (PointedFunctor.then_pointedFunctor u G ()))

variable (r : Morita.RightAdjoint F) (s : Morita.RightAdjoint G) (u : Morita.AlgebraMorphism A C)
  (v : Morita.AlgebraMorphism B D)

lemma CategoryTheory.BigradedDG.Morita.RightAdjoint.reads_bc
    (e : Morita.PointedEquivalence (r.pointedBimodule.comp u.pointedKernel)
      (v.pointedKernel.comp s.pointedBimodule)) (x) :
    e.MapsTo (r.pointedBimodule.pairClasses _ x u.pointedKernel.distinguishedClass)
      (v.insertMark s.pointedBimodule (s.pointedBimodule.leftAction
            (v.algebraHomologyMap (r.comparisonAtUnit x))
            s.pointedBimodule.distinguishedClass)) := by
  have h :
      e.MapsTo (r.pointedBimodule.pairClasses _ r.pointedBimodule.distinguishedClass
          u.pointedKernel.distinguishedClass)
      (v.insertMark s.pointedBimodule s.pointedBimodule.distinguishedClass) := by
    rw [Morita.QuasiFunctor.insertMark_fn, ← distinguishedClass_comp, ← distinguishedClass_comp]; exact e.mapsTo_mark
  have k := h.leftAction (r.comparisonAtUnit x)
  rwa [← addTo_leftAction, r.leftAction_comparisonAtUnit,
      ← Morita.QuasiFunctor.insertMark_sourceAction] at k

variable {P : Morita.AlgebraBimodule.Marked T A}

lemma CategoryTheory.BigradedDG.Morita.RightAdjoint.evalComparisonBC
    (e : Morita.PointedEquivalence (r.pointedBimodule.comp u.pointedKernel)
      (v.pointedKernel.comp s.pointedBimodule))
    (f : Morita.PointedEquivalence P.right r.pointedBimodule.right) :
    ∃ g : Morita.PointedEquivalence (P.comp u.pointedKernel).right s.pointedBimodule.right, ∀ x,
    s.evalComparison g (P.pairClasses _ x u.pointedKernel.distinguishedClass) =
      v.algebraHomologyMap (r.evalComparison f x) := by
  obtain ⟨g, hg⟩ := v.forgetPointedKernel s.pointedBimodule
  obtain ⟨j, hj⟩ := P.rightComp u.pointedKernel
  obtain ⟨k, hk⟩ := r.pointedBimodule.rightComp u.pointedKernel
  refine ⟨(((j.symm.trans (f.append u.pointedKernel)).trans k).trans e.restrictRight).trans g,
    fun x => ?_⟩
  have h₁ :=
    (hj x u.pointedKernel.distinguishedClass).symm.trans
      ((f.mapsTo_rightMap x).append u.pointedKernel u.pointedKernel.distinguishedClass)
  have h₂ := (h₁.trans (hk _ _)).trans (r.reads_bc s u v e _).right
  rw [s.evalComparison_side_of (h₂.trans (hg _)),
      Morita.RightAdjoint.comparisonAtUnit_leftAction_distinguishedClass,
      Morita.RightAdjoint.evalComparison_side]

end BC

/-! ## Slot claim after localization -/

open scoped OAI.CategoryTheory.BigradedDG.Morita

lemma CategoryTheory.BigradedDG.Morita.PointedBimodule.advance_rightAction
    (P : Morita.AlgebraBimodule.Marked A B) (u : Morita.AlgebraMorphism B C) (x b) :
    P.pairClasses u.pointedKernel (P.rightAction x b) u.pointedKernel.distinguishedClass =
      (P.comp u.pointedKernel).rightAction (P.pairClasses _ x u.pointedKernel.distinguishedClass)
        (u.algebraHomologyMap b) := by
  change (x ◁ b) ⋈ u.mark () = (x ⋈ u.mark ()) ◁ u.mapCohomology b
  rw [Morita.barPairing_balance, Morita.barPairing_rightAction, u.lift_mark]

lemma CategoryTheory.BigradedDG.Morita.BimoduleFractions.cohomology {S : Set (Morita.EndFamily A)}
    {u : Morita.AlgebraMorphism A C}
    (a : Morita.BimoduleFractions S u) (P : Morita.AlgebraBimodule.Marked T A) :
    Morita.FractionCriterion S (fun d x => P.rightAction x (d ()).val)
      (fun d y => (P.comp u.pointedKernel).rightAction y (u.algebraHomologyMap (d ()).val))
      (fun x => P.pairClasses _ x u.pointedKernel.distinguishedClass) :=
  a.right P.bimodule () ()

lemma Geometry.ExoticSphere.Charge.ExteriorAction.opposite_mul_of_grade_left {x : B.cohomHom () ()}
    (hx : Morita.Homogeneous 0 x) (y : B.cohomHom () ()) :
    Morita.opposite B y ⋄ Morita.opposite B x = Morita.opposite B (x ⋄ y) := by
  induction y using Morita.Cohomology.homogeneous_induction with
  | add => simp [*]
  | gr hy => rw [Morita.opposite_mul hx hy, zero_koszulSign, one_smul]

lemma Geometry.ExoticSphere.Charge.ExteriorAction.opposite_mul_of_grade_right (x : B.cohomHom () ())
    {y : B.cohomHom () ()} (hy : Morita.Homogeneous 0 y) :
    Morita.opposite B y ⋄ Morita.opposite B x = Morita.opposite B (x ⋄ y) := by
  induction x using Morita.Cohomology.homogeneous_induction with
  | add => simp [*]
  | gr hx => rw [Morita.opposite_mul hx hy, koszulSign_zero, one_smul]

namespace Geometry.ExoticSphere.Charge.ExteriorAction

variable {F : Morita.AlgebraMorphism A B} (r : Morita.RightAdjoint F)
variable {P : Morita.AlgebraBimodule.Marked T A}

def ActionAgreesAt (f : Morita.PointedEquivalence P.right r.pointedBimodule.right)
    (t : T.cohomHom () ()) (b : B.cohomHom () ())
    (x : P.cohomology) : Prop :=
  Morita.opposite B (r.evalComparison f (P.leftAction t x)) =
    Morita.opposite B b ⋄ Morita.opposite B (r.evalComparison f x)

def ActionAgrees (f : Morita.PointedEquivalence P.right r.pointedBimodule.right)
    (t : T.cohomHom () ()) (b : B.cohomHom () ()) :
    Prop :=
  ∀ x, ActionAgreesAt r f t b x

def ActionAgreesVia (f : Morita.PointedEquivalence P.right r.pointedBimodule.right)
    (v : Morita.AlgebraMorphism B C) (t : T.cohomHom () ()) (b : C.cohomHom () ()) : Prop :=
  ∀ x, Morita.opposite C (v.algebraHomologyMap (r.evalComparison f (P.leftAction t x))) =
    Morita.opposite C b ⋄ Morita.opposite C (v.algebraHomologyMap (r.evalComparison f x))

def OppositeMultiplicative (b : B.cohomHom () ()) : Prop :=
  ∀ y : B.cohomHom () (), Morita.opposite B (y ⋄ b) = Morita.opposite B y ⋄ Morita.opposite B b

lemma oppositeMultiplicative {b : B.cohomHom () ()} (gr : Morita.Homogeneous 0 b)
    (comm : ∀ y, b ⋄ y = y ⋄ b) :
    OppositeMultiplicative b :=
  fun y => by rw [opposite_mul_of_grade_left gr, comm]

attribute [local irreducible] Morita.RightAdjoint.evalComparison
  Morita.QuasiFunctor.algebraHomologyMap Morita.QuasiFunctor.pointedKernel rightAction leftAction
  pairClasses

lemma ActionAgreesAt.claim {f : Morita.PointedEquivalence P.right r.pointedBimodule.right} {t b x}
    {a : A.cohomHom () ()}
    (ten : OppositeMultiplicative (F.algebraHomologyMap a))
    (bij : Bijective (fun y => P.rightAction y a))
    (h : ActionAgreesAt r f t b (P.rightAction x a)) :
    ActionAgreesAt r f t b x := by
  have e (y) : Morita.opposite B (r.evalComparison f (P.rightAction y a)) =
      Morita.opposite B (r.evalComparison f y) ⋄ Morita.opposite B (F.algebraHomologyMap a) := by
    rw [r.evalComparison_rightAction, ten]
  have m : Bijective (fun y => y ⋄ Morita.opposite B (F.algebraHomologyMap a)) :=
    Morita.bijective_of_conjugate bij ((Morita.opposite_bijective B).comp (r.evalComparison_bij f)) e
  apply m.injective
  dsimp only
  rwa [Morita.cohomComp_assoc, ← e, ← e, ← leftAction_rightAction]

variable {G : Morita.AlgebraMorphism C D} (s : Morita.RightAdjoint G)

/-- Action comparisons via the right-hand arrow hold after localization. -/
lemma exists_equiv_of_agreement {S : Set (Morita.EndFamily A)}
    {u : Morita.AlgebraMorphism A C} (v : Morita.AlgebraMorphism B D)
      (a : Morita.BimoduleFractions S u)
    (ten : ∀ d ∈ S, OppositeMultiplicative (G.algebraHomologyMap (u.algebraHomologyMap (d ()).val)))
    (e : Morita.PointedEquivalence (r.pointedBimodule.comp u.pointedKernel)
        (v.pointedKernel.comp s.pointedBimodule))
    (f : Morita.PointedEquivalence P.right r.pointedBimodule.right) :
    ∃ g : Morita.PointedEquivalence (P.comp u.pointedKernel).right s.pointedBimodule.right, ∀ t b,
      ActionAgreesVia r f v t b → ActionAgrees s g t b := by
  obtain ⟨g, hg⟩ := r.evalComparisonBC s u v e f
  refine ⟨g, fun t b h x => ?_⟩
  obtain ⟨d, hd, y, hx⟩ := (a.cohomology P).clearsDenominators x
  apply ActionAgreesAt.claim s (ten d hd) ((a.cohomology P).action_bijective d hd)
  rw [hx]
  unfold ActionAgreesAt
  rw [← addTo_leftAction, hg, hg]
  exact h y

end Geometry.ExoticSphere.Charge.ExteriorAction

end

end OAI
