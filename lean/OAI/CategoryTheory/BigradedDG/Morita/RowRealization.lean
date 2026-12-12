import OAI.CategoryTheory.BigradedDG.KernelAdjunctions
import OAI.CategoryTheory.BigradedDG.Morita.ThickGeneration

/-!
A fully faithful embedding into the category of rows allows realization of a differential bimodule
as a quasi-functor to a perfect hull.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

section
open OAI.Algebra.BigradedComplex BigradedDG Function

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J} {i i' : I} {j k : J}

namespace BundledCategory

def DetectsPost (D : BundledCategory) (v : J → D) : Prop :=
  ∀ {x y : D} {f : D.cohomology x y}, Homogeneous 0 f → (∀ j, Bijective (postH f (v j))) →
    ∃ p : D.Iso x y, p.val = f

end BundledCategory

structure Bimodule.Realization (P : Morita.Bimodule A B) where
  target : BundledCategory
  sourceInclusion : DGFunctor A target.underlying
  targetInclusion : DGFunctor B target.underlying
  comparison : DerivedEquivalence P (target.underlying.diagonal.res sourceInclusion targetInclusion)
  fullyFaithful : (toQuasiFunctor targetInclusion).FullyFaithful
  detects : target.DetectsPost targetInclusion.obj

namespace Bimodule.Realization

variable {P : Morita.Bimodule A B} (r : P.Realization)

abbrev mapCohomology :
    CohomologyMap (P.c i j) (r.target.homComplex (r.targetInclusion.obj j)
        (r.sourceInclusion.obj i)) :=
  r.comparison.cohomMap

lemma bij (i j) : Bijective (r.mapCohomology (i := i) (j := j)) := r.comparison.bijective i j

lemma leftAction (a : A.cohomHom i i') (x : P.cohomology i j) :
    r.mapCohomology (a ▷ x) = (toQuasiFunctor r.sourceInclusion).mapCohomology a ⋄ r.mapCohomology
      x := by
  rw [toQuasiFunctor_cohomology]
  refine (r.comparison.leftAction a x).trans ?_
  unfold mapCohomology
  obtain ⟨_, _, rfl⟩ := (A.homComplex ..).surj a
  obtain ⟨_, _, eq⟩ :=
    ((r.target.underlying.diagonal.res r.sourceInclusion r.targetInclusion).c ..).surj
      (r.comparison.cohomMap x)
  erw [←eq]; rfl

lemma rightAction (x : P.cohomology i j) (b : B.cohomHom k j) :
    r.mapCohomology (x ◁ b) = r.mapCohomology x ⋄ (toQuasiFunctor r.targetInclusion).mapCohomology
      b := by
  rw [toQuasiFunctor_cohomology]
  refine (r.comparison.rightAction x b).trans ?_
  unfold mapCohomology
  obtain ⟨_, _, rfl⟩ := (B.homComplex ..).surj b
  obtain ⟨_, _, eq⟩ :=
    ((r.target.underlying.diagonal.res r.sourceInclusion r.targetInclusion).c ..).surj
      (r.comparison.cohomMap x)
  erw [←eq]; rfl

lemma representsRow_iff (x : P.cohomology i j) :
    RepresentsRow x ↔ ∃ p : r.target.Iso (r.targetInclusion.obj j) (r.sourceInclusion.obj i),
      p.val = r.mapCohomology x := by
  have test (k) :
      Bijective (fun b : B.cohomHom k j => x ◁ b) ↔ Bijective (BundledCategory.postH (r.mapCohomology x) (r.targetInclusion.obj k)) := by
    rw [← Bijective.of_comp_iff' (r.bij i k), comp_def, funext (r.rightAction x)]
    exact Bijective.of_comp_iff _ (r.fullyFaithful k j)
  constructor
  · intro a
    exact r.detects (r.mapCohomology.map_degree a.gr) (fun k => (test k).mp (a.bij k))
  · rintro ⟨p, hp⟩
    refine ⟨?_, fun k => (test k).mpr (hp ▸ p.post_bijective _)⟩

    have hd := (r.mapCohomology.inv (r.bij i j)).map_degree p.degree
    rwa [hp, CohomologyMap.inv_apply] at hd

lemma repr_iff (i j) :
    (∃ x : P.cohomology i j, RepresentsRow x) ↔ r.target.Isomorphic (r.targetInclusion.obj j)
      (r.sourceInclusion.obj i) := by
  constructor
  · rintro ⟨x, a⟩
    obtain ⟨p, _⟩ := (r.representsRow_iff x).mp a
    exact ⟨p⟩
  · rintro ⟨p⟩
    obtain ⟨x, hx⟩ := (r.bij i j).surjective p.val
    exact ⟨x, (r.representsRow_iff x).mpr ⟨p, hx.symm⟩⟩

variable {g : I → J} {F : QuasiFunctor A B g} (r : F.bimodule.Realization)

def iso (i) : r.target.Iso (r.targetInclusion.obj (g i)) (r.sourceInclusion.obj i) :=
  ((r.representsRow_iff _).mp (F.mark_rep i)).choose

lemma iso_val (i) : (r.iso i).val = r.mapCohomology (F.mark i) :=
  ((r.representsRow_iff _).mp (F.mark_rep i)).choose_spec

lemma square (a : A.cohomHom i i') :
    (r.iso i').val ⋄ (toQuasiFunctor r.targetInclusion).mapCohomology (F.mapCohomology a) =
      (toQuasiFunctor r.sourceInclusion).mapCohomology a ⋄ (r.iso i).val := by
  rw [iso_val, iso_val, ←Realization.rightAction, F.lift_mark, Realization.leftAction]

end Bimodule.Realization
end

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function
open DGCat DGCat.RightModuleHom

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J}

namespace PerfectModules
variable (R : K → BigradedDG.RightModule B.semicategory)

def indexedCategory : IndexedCategory K := (RightModuleHom.moduleCategory _ R).bundled.underlying

abbrev category := (indexedCategory R).bundled

def transformationClass {x y : K} (m : (R x).Morphism (R y)) : (category R).cohomology x y :=
  (space (R x) (R y)).cl _ (natTransCycle_closed (A := B.toCategory) m)

lemma homogeneous_transformationClass {x y : K} (m : (R x).Morphism (R y)) :
    Homogeneous 0 (transformationClass R m) :=
  Cochain.cl_G _ _ (natTransCycle_degree (A := B.toCategory) m)

lemma transformationClass_surjective {x y : K} {f : (category R).cohomology x y}
    (g : Homogeneous 0 f) :
    ∃ m : (R x).Morphism (R y), transformationClass R m = f := by
  obtain ⟨m, h⟩ :=
    exists_natTransCycle (A := B.toCategory) (R := R x) (S := R y) ⟨_, g.representative.degree,
        g.representative.closed⟩
  refine ⟨m, Eq.trans ?_ g.representative.class_eq⟩
  exact Cochain.cl_congr _ h

lemma transformationClass_post {x y z : K} (m : (R x).Morphism (R y))
    (h : (category R).cohomology z x) :
    transformationClass R m ⋄ h = mapH (postcomp (A := B.toCategory) (R z) m) h := by

  obtain ⟨_, _, rfl⟩ := ((category R).homComplex ..).surj h
  rfl

lemma transformationClass_bijective_iff {x y : K} (m : (R x).Morphism (R y)) (z : K) :
    Bijective (BundledCategory.postH (transformationClass R m) z) ↔
      (postcomp (A := B.toCategory) (R z) m).QuasiIso := by
  rw [quasi_iff_total, ← funext (@transformationClass_post _ _ _ R x y z m)]
  rfl

lemma post_yoneda {X Y' : BigradedDG.RightModule B.semicategory}
    (ux : X.Unital B.units) (uy : Y'.Unital B.units)
    (m : X.Morphism Y') (j : J) :
    (postcomp (representable (A := B.toCategory) j) m).QuasiIso ↔ (m.hom j).QuasiIso := by
  let r := yonedaIso (A := B.toCategory) X j ux
  let s := yonedaIso (A := B.toCategory) Y' j uy

  have sq (h) :
      mapH s.hom (mapH (postcomp (representable (A := B.toCategory) j) m) h) = mapH (m.hom j) (mapH r.hom h) := by
    obtain ⟨x, _, rfl⟩ := Cochain.surj _ h
    exact Cochain.cl_congr _ (evalAt_postcomp (A := B.toCategory)
        (C := representable (A := B.toCategory) j) m x j (B.id j))
  rw [quasi_iff_total, quasi_iff_total, ← Bijective.of_comp_iff' (mapH_bijective _ s.quasiIso),
      comp_def,
    funext sq]
  exact Bijective.of_comp_iff _ (mapH_bijective _ r.quasiIso)

lemma postIso_exists {D : BundledCategory} {x y : D} {f : D.cohomology x y} (g : Homogeneous 0 f)
    (b : ∀ z, Bijective (BundledCategory.postH f z)) : ∃ p : D.Iso x y, p.val = f :=
  ⟨BundledCategory.postIso g (b x).1 (b y), rfl⟩

attribute [local irreducible] indexedCategory
lemma point_quasi {X Y' : BigradedDG.RightModule B.semicategory}
    (ux : X.Unital B.units) (uy : Y'.Unital B.units)
    (v : J → K) (hv : ∀ j, R (v j) = representable (A := B.toCategory) j)
    (m : X.Morphism Y') (q : ∀ j, (postcomp (A := B.toCategory) (R (v j)) m).QuasiIso) :
    m.ObjectwiseQuasi := by
  intro j
  exact (post_yoneda ux uy m j).mp (show (postcomp (representable (A := B.toCategory) j)
        m).QuasiIso from
    Eq.mp (congrArg (fun Z => (postcomp (A := B.toCategory) Z m).QuasiIso) (hv j)) (q j))

private lemma detects_bridge (D : IndexedCategory K) (v : J → K)
    (nt : K → K → Type) (c : ∀ x y, nt x y → D.cohomHom x y)
    (q : ∀ x y, nt x y → K → Prop)
    (s : ∀ x y f, Homogeneous 0 f → ∃ m, c x y m = f)
    (b : ∀ x y m z, Bijective (BundledCategory.postH (S := D.bundled) (c x y m) z) ↔ q x y m z)
    (d : ∀ x y m, (∀ j, q x y m (v j)) → ∀ z, q x y m z) :
    D.bundled.DetectsPost v := by
  intro x y f g h
  obtain ⟨m, rfl⟩ := s x y f g
  exact postIso_exists g fun z => (b x y m z).mpr (d x y m (fun j => (b ..).mp (h j)) z)

lemma detects (hp : ∀ x, HProjective (A := B.toCategory) (R x))
    (v : J → K) (hv : ∀ j, R (v j) = representable (A := B.toCategory) j) :
    (category R).DetectsPost v :=
  detects_bridge (indexedCategory R) v (fun x y => (R x).Morphism (R y))
    (fun _ _ => transformationClass R)
    (fun _ _ m z => (postcomp (A := B.toCategory) (R z) m).QuasiIso)
    (fun _ _ _ => transformationClass_surjective R)
    (fun _ _ => transformationClass_bijective_iff R)
    (fun x y m q z => quasi_postcomp_of_hProjective (A := B.toCategory) m (hp z) (hp x).1 (hp y).1
      (point_quasi R (hp x).1 (hp y).1 v hv m q))

end PerfectModules

namespace Bimodule

variable (P : Morita.Bimodule A B)

lemma yonRow_bij (i j) : Bijective (P.yonRow i j) := by
  let e := yonedaIso (A := B.toCategory) (P.underlying.right i) j (P.unital.a i)
  have h : Bijective e.hom :=
    bijective_iff_has_inverse.mpr ⟨e.inv, e.inv_hom_apply, e.hom_inv_apply⟩
  have eq : e.hom ∘ P.yonRow i j = id :=
    funext fun x => (P.yonRow_apply i j j x (B.id j)).trans (P.unital.a i j x)
  apply (Bijective.of_comp_iff' h _).mp
  rw [eq]; exact bijective_id

lemma yonMap_quasi : P.yonMap.QuasiIso :=
  fun i j => bijective_quasi _ (P.yonRow_bij i j)

lemma rowAct_id (i) : P.rowAct i i (A.id i) = RightModuleHom.unit _ := by
  apply Evaluation.ev_ext
  intro j x
  erw [rowAct_apply]
  exact (P.unital.b ..).trans (eval_unit (R := P.underlying.right i) j x).symm

def rowCategoryRows : I ⊕ J → BigradedDG.RightModule B.semicategory :=
  Sum.elim P.underlying.right B.diagonal.underlying.right

def rowCategory := PerfectModules.category P.rowCategoryRows

def sourceToRows : Morita.DGFunctor A P.rowCategory.underlying where
  obj := Sum.inl
  map := P.rowAct
  map_comp _ _ := P.rowAct_comp ..
  map_unit := P.rowAct_id

def targetToRows : Morita.DGFunctor B P.rowCategory.underlying where
  obj := Sum.inr
  map := B.diagonal.rowAct
  map_comp _ _ := B.diagonal.rowAct_comp ..
  map_unit := B.diagonal.rowAct_id

lemma targetToRows_fullyFaithful : (toQuasiFunctor P.targetToRows).FullyFaithful :=
  (toQuasiFunctor_fullyFaithful_iff _).mpr fun j k => B.diagonal.yonMap_quasi k j

def RowsHProjective : Prop :=
  ∀ i, RightModuleHom.HProjective (A := B.toCategory) (P.underlying.right i)

lemma rowCategory_hProjective (hp : P.RowsHProjective) :
    ∀ z, RightModuleHom.HProjective (A := B.toCategory) (P.rowCategoryRows z)
  | .inl i => hp i
  | .inr j => hProjective_representable (A:=B.toCategory) j

lemma rowRestriction :
    P.rowCategory.underlying.diagonal.res P.sourceToRows P.targetToRows = B.diagonal.rightHom P :=
      rfl

def realizeHProjective (hp : P.RowsHProjective) : P.Realization where
  target := P.rowCategory
  sourceInclusion := P.sourceToRows
  targetInclusion := P.targetToRows
  comparison := by rw [rowRestriction]; exact P.yonMap.toDerivedIso P.yonMap_quasi
  fullyFaithful := P.targetToRows_fullyFaithful
  detects := PerfectModules.detects P.rowCategoryRows (P.rowCategory_hProjective hp) Sum.inr (fun _ => rfl)

def Realization.transfer {P Q : Morita.Bimodule A B} (r : P.Realization)
    (d : DerivedEquivalence Q P) :
    Q.Realization :=
  ⟨r.target, r.sourceInclusion, r.targetInclusion, d.trans r.comparison, r.fullyFaithful, r.detects⟩

lemma barHProjective : (P ⊚ B.diagonal).RowsHProjective := P.row_hProjective

def realize : P.Realization :=
  (realizeHProjective _ P.barHProjective).transfer P.rightUnit.symm

end Bimodule

end

end

end OAI.CategoryTheory.BigradedDG.Morita
