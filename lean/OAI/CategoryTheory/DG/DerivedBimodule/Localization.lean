import OAI.CategoryTheory.BigradedDG.Morita.Saturation
import OAI.CategoryTheory.DG.DerivedBimodule.AdjointBaseChange
import OAI.CategoryTheory.DG.MarkedComparison
import OAI.Geometry.ExoticSphere.RestorationSquare.JointFractions

/-!
Compatible localizations of DG algebras yield base change squares.
-/

/-! Suppose the vertical maps in a strict square are localizations at compatible denominators. -/

namespace OAI.CategoryTheory.DG.DerivedBimodule

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex BigradedDG

lemma localization_image {I I' X Y : Type} [Zero X] [Zero Y]
    {d : I → X → X} {e : I → Y → Y} {f : X → Y}
    (S : Set I') (r : I' → I) (w : Morita.FractionCriterion (r '' S) d e f)
    {d' : I' → X → X} {e' : I' → Y → Y} {f' : X → Y}
    (hd : ∀ i x, d' i x = d (r i) x)
    (he : ∀ i y, e' i y = e (r i) y)
    (hf : ∀ x, f' x = f x) :
    Morita.FractionCriterion S d' e' f' where
  action_bijective i h := by
    rw [funext (he i)]
    exact w.action_bijective _ (Set.mem_image_of_mem _ h)
  kernel_torsion x k := by
    rw [hf] at k
    obtain ⟨_, ⟨i, h, rfl⟩, a⟩ := w.kernel_torsion x k
    exact ⟨i, h, (hd i x).trans a⟩
  clearsDenominators y := by
    obtain ⟨_, ⟨i, h, rfl⟩, x, a⟩ := w.clearsDenominators y
    exact ⟨i, h, x, by rw [he, hf, a]⟩

section General

variable {I J : Type} {A B : Morita.IndexedCategory I} {C : Morita.IndexedCategory J}
variable {S : Set (Morita.EndFamily A)} {F : Morita.QuasiFunctor A B id}

attribute [local irreducible] Morita.BalancedPairing.barMap Morita.Bimodule.comp

lemma pairing_coverage_left (cov : Morita.BimoduleFractions S F)
    (r : Morita.RightAdjoint F) {P : Morita.Bimodule A C} {U : Morita.Bimodule B C}
      (p : Morita.BalancedPairing r.bimodule P U)
    (h : ∀ i j, Morita.FractionCriterion S
      (fun s x => (s i).val ▷ x)
      (fun s x => F.mapCohomology (s i).val ▷ x)
      (fun x => (p.pairing i i j).H.e (r.generator i) x)) :
    p.barMap.QuasiIso := by
  intro i j
  rw [quasi_iff_total]
  change Function.Bijective (p.barMap.mapCohomology (i := i) (j := j))
  refine Morita.Saturation.localIso_of_triangle (cov.left P r i j) (h i j)
    ?_ ?_ ?_ ?_ (map_sub p.barMap.mapCohomology) (fun _ _ _ => p.barMap.leftAction ..)
    (fun _ => p.barPairing ..)
  · erw [map_zero]
  · intro s _ x
    rw [Morita.barPairing_leftAction, Morita.RightAdjoint.generator_turn, Morita.barPairing_balance]
  · intro s _; erw [map_zero]
  · intro s _; erw [map_zero]

lemma pairing_coverage_right (cov : Morita.BimoduleFractions S F)
    {P : Morita.Bimodule C A} {U : Morita.Bimodule C B} (p : Morita.BalancedPairing P F.bimodule U)
    (h : ∀ j i, Morita.FractionCriterion S
      (fun s x => x ◁ (s i).val)
      (fun s x => x ◁ F.mapCohomology (s i).val)
      (fun x => (p.pairing j i i).H.e x (F.mark i))) :
    p.barMap.QuasiIso := by
  intro j i
  rw [quasi_iff_total]
  change Function.Bijective (p.barMap.mapCohomology (i := j) (j := i))
  refine Morita.Saturation.localIso_of_triangle (cov.right P j i) (h j i)
    ?_ ?_ ?_ ?_ (map_sub p.barMap.mapCohomology) (fun _ _ _ => p.barMap.rightAction ..)
    (fun _ => p.barPairing ..)
  · erw [map_zero, LinearMap.zero_apply]
  · intro s _ x
    rw [Morita.barPairing_rightAction, F.lift_mark, Morita.barPairing_balance]
  · intro s _; erw [map_zero, LinearMap.zero_apply]
  · intro s _; erw [map_zero, LinearMap.zero_apply]

end General

variable {A B C D : Morita.DGAlgebra}
variable {s : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {t : C ⟶ D}

lemma homology_commute (e : s ≫ i = g ≫ t) (x : A.cohomHom () ()) :
    (Morita.toQuasiFunctor i).mapCohomology ((Morita.toQuasiFunctor s).mapCohomology x) =
      (Morita.toQuasiFunctor t).mapCohomology ((Morita.toQuasiFunctor g).mapCohomology x) := by
  obtain ⟨x, _, rfl⟩ := A.complex.surj x
  have h := congrArg (fun f => Morita.DGAlgebra.chainMap f x) e
  erw [Morita.toQuasiFunctor_cohomology, Morita.toQuasiFunctor_cohomology,
      Morita.toQuasiFunctor_cohomology, Morita.toQuasiFunctor_cohomology,
    mapH_cl, mapH_cl]
  exact Cochain.cl_congr _ h

lemma restrictedDiag_left (t : C ⟶ D) (i : B ⟶ D) (x : C.cohomHom () ()) (y : D.cohomHom () ()) :
    (restrictedDiag t i).leftAction (j := ()) x y = (Morita.toQuasiFunctor t).mapCohomology x ⋄
      y := by
  rw [Morita.toQuasiFunctor_cohomology]
  obtain ⟨_, _, rfl⟩ := C.complex.surj x
  obtain ⟨_, _, rfl⟩ := D.complex.surj y
  rfl

lemma restrictedDiag_right (t : C ⟶ D) (i : B ⟶ D) (x : D.cohomHom () ()) (y : B.cohomHom () ()) :
    (restrictedDiag t i).rightAction (i := ()) x y = x ⋄ (Morita.toQuasiFunctor i).mapCohomology
      y := by
  rw [Morita.toQuasiFunctor_cohomology]
  obtain ⟨_, _, rfl⟩ := D.complex.surj x
  obtain ⟨_, _, rfl⟩ := B.complex.surj y
  rfl

lemma bar_pairing_h (e : s ≫ i = g ≫ t) (x : C.cohomHom () ()) (y : B.cohomHom () ()) :
    ((barAugmentation e).pairing () () ()).H.e x y =
      (Morita.toQuasiFunctor t).mapCohomology x ⋄ (Morita.toQuasiFunctor i).mapCohomology y := by
  rw [Morita.toQuasiFunctor_cohomology, Morita.toQuasiFunctor_cohomology]
  obtain ⟨_, _, rfl⟩ := C.complex.surj x
  obtain ⟨_, _, rfl⟩ := B.complex.surj y
  rfl

def mapDenom (s : A ⟶ B) (d : Morita.EndFamily A) : Morita.EndFamily B :=
  fun _ => (Morita.toQuasiFunctor s).ring (d ())

open MarkedDG (strictRight strictRight_generator)

theorem TwoSidedBaseChange.localizes {S : Set (Morita.EndFamily A)} (e : s ≫ i = g ≫ t)
    (fr : Morita.FractionCalculus) (l : Morita.IsLocalization S (Morita.toQuasiFunctor g))
    (m : Morita.IsLocalization (mapDenom s '' S) (Morita.toQuasiFunctor i)) :
      TwoSidedBaseChange e := by
  constructor
  · refine pairing_coverage_left (fr.bimoduleFractions l) (strictRight g) (barAugmentation e) ?_
    rintro ⟨⟩ ⟨⟩
    refine localization_image S (mapDenom s) (m.post () ()) ?_ ?_ ?_
    · exact fun _ x => restrictedDiag_left s (𝟙 B) _ x
    · intro d y
      have h := restrictedDiag_left t i ((Morita.toQuasiFunctor g).mapCohomology (d ()).val) y
      rw [← homology_commute e] at h
      exact h
    · intro x
      rw [strictRight_generator]
      have h := bar_pairing_h e (C.one ()) x
      rw [Morita.QuasiFunctor.mapCohomology_one, Morita.id_cohomComp] at h
      exact h
  · refine pairing_coverage_right (fr.bimoduleFractions l) (barAugmentation e.symm) ?_
    rintro ⟨⟩ ⟨⟩
    refine localization_image S (mapDenom s) ((fr.bimoduleFractions m).pre () ()) ?_ ?_ ?_
    · exact fun _ x => restrictedDiag_right (𝟙 B) s x _
    · intro d y
      have h := restrictedDiag_right i t y ((Morita.toQuasiFunctor g).mapCohomology (d ()).val)
      rw [← homology_commute e] at h
      exact h
    · intro x
      have h := bar_pairing_h e.symm x (C.one ())
      rw [Morita.QuasiFunctor.mapCohomology_one, Morita.cohomComp_id] at h
      exact h

end

end OAI.CategoryTheory.DG.DerivedBimodule

/-! ## Common localizations are `DerivedBaseChange` -/

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex BigradedDG

open OAI.Geometry.ExoticSphere.RestorationSquare
open scoped BigradedDG.Morita.AlgebraMorphismClass

variable {A B C D : Morita.DGAlgebra}

lemma DerivedBaseChange.quasiFunctor_square_comm [HasCofModel Morita.DGAlgebra]
    {f : DerivedHom A B} {g : DerivedHom A C} {i : DerivedHom B D} {j : DerivedHom C D}
    (h : DerivedBaseChange f g i j) : Geometry.ExoticSphere.RestorationSquare.BeckChevalley (quasiFunctorClass f) (quasiFunctorClass g)
      (quasiFunctorClass i) (quasiFunctorClass j) := by
  rw [← Represents.representative, ← Represents.representative g, ← Represents.representative i,
    ← Represents.representative j, beckChevalley_iff]
  exact h.quasiFunctor_square (.representative _) (.representative _) (.representative _)
    (.representative _)

lemma ArrowIso.localizesEnd {f : DerivedHom A B} {j : DerivedHom C D} (e : ArrowIso f j)
    (fr : Morita.FractionCalculus) {S : Set (Morita.AlgebraCohomology A)}
      (h : Geometry.ExoticSphere.RestorationSquare.Localizes (quasiFunctorClass f) S) :
    Geometry.ExoticSphere.RestorationSquare.Localizes (quasiFunctorClass j) ((quasiFunctorClass e.left.hom).algebraMap '' S) := by
  refine h.across fr
    (.iso (quasiFunctorClass_iso e.left.hom) (quasiFunctorClass_iso e.right.hom) ?_) ?_
  · rw [← quasiFunctorClass_comp, e.comm, quasiFunctorClass_comp]
  · exact h.denominators.map _ (fun x hx => preservesAdNilpotence_iso (quasiFunctorClass_iso _) x
        (h.denominators.adLocallyNilpotent x hx))

section Strict

variable {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
variable {S : Set (Morita.AlgebraCohomology A)}

lemma localizes_localizesEnd (h : Geometry.ExoticSphere.RestorationSquare.Localizes (quasiFunctorClass (ho f)) S) :
    Morita.IsLocalization (Morita.generatedFamilies S) (Morita.toQuasiFunctor f) :=
  localizes_iff.mp (by rwa [Represents.ho])

lemma mapDenom_image :
    mapDenom f '' Morita.generatedFamilies S = Morita.generatedFamilies
      ((quasiFunctorClass (ho f)).algebraMap '' S) := by
  rw [← Represents.ho]
  apply Set.Subset.antisymm
  · rintro _ ⟨d, h, rfl⟩
    exact map_closure (Morita.toQuasiFunctor f).algebraClass (d ()) h
  · intro d h
    change d () ∈ Submonoid.closure ((Morita.toQuasiFunctor f).ring '' S) at h
    have aux (y : Morita.AlgebraCohomology B) (hy : y ∈ Submonoid.closure
          ((Morita.toQuasiFunctor f).ring '' S)) :
        ∃ x ∈ Submonoid.closure S, (Morita.toQuasiFunctor f).ring x = y := by
      induction hy using Submonoid.closure_induction with
      | mem _ h =>
        obtain ⟨x, hx, rfl⟩ := h
        exact ⟨x, Submonoid.subset_closure hx, rfl⟩
      | one => exact ⟨1,one_mem _,map_one _⟩
      | mul _ _ _ _ a b =>
        obtain ⟨x, hx, rfl⟩ := a
        obtain ⟨y, hy, rfl⟩ := b
        exact ⟨x*y, mul_mem hx hy, map_mul _ x y⟩
    obtain ⟨x, hx, e⟩ := aux _ h
    exact ⟨fun _ => x, hx, funext fun _ => e⟩

lemma TwoSidedBaseChange.localizesEnd (fr : Morita.FractionCalculus) (k : f ≫ i = g ≫ j)
    (l : Geometry.ExoticSphere.RestorationSquare.Localizes (quasiFunctorClass (ho g)) S)
    (r : Geometry.ExoticSphere.RestorationSquare.Localizes (quasiFunctorClass (ho i)) ((quasiFunctorClass (ho f)).algebraMap '' S)) :
    TwoSidedBaseChange k := by
  refine TwoSidedBaseChange.localizes k fr (localizes_localizesEnd l) ?_
  rw [mapDenom_image]
  exact localizes_localizesEnd r

end Strict

lemma ArrowIso.ring_image {f : DerivedHom A B} {j : DerivedHom C D} (e : ArrowIso f j)
    (S : Set (Morita.AlgebraCohomology A)) :
    (quasiFunctorClass j).algebraMap '' ((quasiFunctorClass e.left.hom).algebraMap '' S) =
      (quasiFunctorClass e.right.hom).algebraMap '' ((quasiFunctorClass f).algebraMap '' S) := by
  rw [Set.image_image, Set.image_image]
  congr 1
  funext x
  rw [← Morita.AlgebraMorphismClass.comp_algebraMap, ← quasiFunctorClass_comp, ← e.comm, quasiFunctorClass_comp,
      Morita.AlgebraMorphismClass.comp_algebraMap]

variable {s t : ArrowDiagram Morita.DGAlgebra} {d : DerivedHom s t}
variable {f : DerivedHom A B} {g : DerivedHom A C} {i : DerivedHom B D} {j : DerivedHom C D}
variable {S : Set (Morita.AlgebraCohomology A)}

lemma SquarePresentation.arrowBaseChange_localizesEnd_vert (q : SquarePresentation f g i j d)
    (fr : Morita.FractionCalculus)
    (l : Geometry.ExoticSphere.RestorationSquare.Localizes (quasiFunctorClass g) S)
    (r : Geometry.ExoticSphere.RestorationSquare.Localizes (quasiFunctorClass i) ((quasiFunctorClass f).algebraMap '' S)) :
    DerivedBimodule.ArrowBaseChange d := by
  intro _ _ k e
  let p := q.trans e
  have a := p.leftSide.localizesEnd fr l
  have b := p.rightSide.localizesEnd fr r
  simp only [leftSide, rightSide, hoEval_ho] at a b
  refine TwoSidedBaseChange.localizesEnd fr _ a ?_
  rw [p.top.ring_image]
  exact b

lemma DerivedBaseChange.localizesEnd_vert [HasCofModel Morita.DGAlgebra]
    (fr : Morita.FractionCalculus) (e : f ≫ i = g ≫ j)
    (l : Geometry.ExoticSphere.RestorationSquare.Localizes (quasiFunctorClass g) S)
    (r : Geometry.ExoticSphere.RestorationSquare.Localizes (quasiFunctorClass i) ((quasiFunctorClass f).algebraMap '' S)) :
    DerivedBaseChange f g i j := by
  obtain ⟨_, _, _, ⟨q⟩⟩ := SquarePresentation.exists_squarePresentation e
  exact q.arrowBaseChange (q.arrowBaseChange_localizesEnd_vert fr l r)

end

end OAI.CategoryTheory.DG.DerivedBimodule
