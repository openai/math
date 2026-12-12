import OAI.Geometry.ExoticSphere.MeridianTrace.MeridianModel
import OAI.Geometry.ExoticSphere.MeridianTrace.ThroughAction

/-!
Natural agreement on the selected generators gives a criterion for the through action on cohomology.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (tensorVec chainHom)

local infixr:70 " ◦ " => composition

open OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.DG.Seam.Color
open OAI.CategoryTheory.DG.Seam (NullaryArrow)
open CupCap CupCap.Diagram

namespace CohomologyIso
variable {A B : DGCat} {a b c d : A.Obj} {f : A ⟶ B}
  {i k : B.Obj}

lemma reflect (hf : QuasiFullyFaithful f) (h : f.obj a = i) (e : f.obj b = k)
    (j : CohomologyIso B i k) :
    ∃ t : CohomologyIso A a b, MapsClassTo f t.morphism j.morphism := by
  let p := mapHom_bijective (inducedHomologyMap_bijectiveOnHoms hf) h e
  let q := mapHom_bijective (inducedHomologyMap_bijectiveOnHoms hf) e h
  let X : GradedHom A a b := isoInverse p j.morphism
  let Y : GradedHom A b a := isoInverse q j.flip.morphism
  have u : MapsClassTo f X j.morphism :=
    isoInverse_mapsTo (inducedHomologyMap_bijectiveOnHoms hf) ..
  have v : MapsClassTo f Y j.flip.morphism :=
    isoInverse_mapsTo (inducedHomologyMap_bijectiveOnHoms hf) ..
  have fg : X ◦ Y = identityClass b := by
    have t := u.mul v
    rw [j.return_turn] at t
    exact t.same (MapsTo.unit e) (inducedHomologyMap_bijectiveOnHoms hf)
  have gf : Y ◦ X = identityClass a := by
    have t := v.mul u
    rw [j.flip_comp_self] at t
    exact t.same (MapsTo.unit h) (inducedHomologyMap_bijectiveOnHoms hf)

  exact ⟨{
    val := X
    degree := (isoInverse p).preservesDegree j.degree
    inv := Y
    inv_degree := (isoInverse q).preservesDegree j.inv_degree
    inverse_laws := ⟨fg, gf⟩
  }, u⟩

variable {j : CohomologyIso A a c} {t : CohomologyIso A b d} {x : GradedHom A a b}
  {y : GradedHom A c d}

lemma via_of (j : CohomologyIso A a c) (t : CohomologyIso A b d) (y : GradedHom A c d) :
    ∃ x, Via j t x y := by
  obtain ⟨x, h⟩ := (t.post_bij a).surjective (y ◦ j.morphism)
  exact ⟨x, h⟩

variable {a₁ b₁ c₁ d₁ : B.Obj}
  {j₁ : CohomologyIso B a₁ c₁} {t₁ : CohomologyIso B b₁ d₁}
  {x₁ : GradedHom B a₁ b₁} {y₁ : GradedHom B c₁ d₁}

lemma Via.push
    (nj : MapsClassTo f j.morphism j₁.morphism) (nt : MapsClassTo f t.morphism t₁.morphism)
    (nx : MapsClassTo f x x₁) (ny : MapsClassTo f y y₁)
    (h : Via j t x y) : Via j₁ t₁ x₁ y₁ := by
  have e := nt.mul nx
  rw [h] at e
  exact e.uniq (ny.mul nj)

lemma Via.pull (hf : QuasiFullyFaithful f)
    (nj : MapsClassTo f j.morphism j₁.morphism) (nt : MapsClassTo f t.morphism t₁.morphism)
    (nx : MapsClassTo f x x₁) (ny : MapsClassTo f y y₁)
    (h : Via j₁ t₁ x₁ y₁) : Via j t x y := by
  have e := nt.mul nx
  rw [h] at e
  exact e.same (ny.mul nj) (inducedHomologyMap_bijectiveOnHoms hf)

end CohomologyIso

section
variable {S A B C : DGCat} {I J : Type}

abbrev mapClass (f : A ⟶ B) {a b : A.Obj} (x : GradedHom A a b) :=
  (inducedHomologyMap f).map a b x

lemma mapClass_two {a b : A.Obj} (f : A ⟶ B) (g : B ⟶ C) (x : GradedHom A a b) :
    mapClass (f ≫ g) x = mapClass g (mapClass f x) :=
  (mapsClassTo_seq (map_mapsTo _ _) (map_mapsTo _ _)).image

def IsomorphicOnObjects (f g : A ⟶ B) (u : I → A.Obj) :=
  ∃ j : (i : I) → CohomologyIso B (f.obj (u i)) (g.obj (u i)),
    ∀ i k (x : GradedHom A (u i) (u k)), CohomologyIso.Via (j i) (j k) (mapClass f x) (mapClass g x)

namespace IsomorphicOnObjects
variable {f g : A ⟶ B} {u v : I → A.Obj}

lemma refl (f : A ⟶ B) (u : I → A.Obj) : IsomorphicOnObjects f f u :=
  ⟨fun _ => Morita.CohomologyIso.refl _ _, fun _ _ _ =>
    (unit_composition _).trans (composition_unit _).symm⟩

lemma postcompose_iff (u : I → A.Obj) {k : B ⟶ C} (t : QuasiFullyFaithful k) :
    IsomorphicOnObjects (f ≫ k) (g ≫ k) u ↔ IsomorphicOnObjects f g u := by
  constructor
  · rintro ⟨j, h⟩
    choose l w using fun i =>
      CohomologyIso.reflect (a := f.obj (u i)) (b := g.obj (u i)) t rfl rfl (j i)
    refine ⟨l, fun i i' x => ?_⟩
    have e := h i i' x
    rw [mapClass_two, mapClass_two] at e

    exact CohomologyIso.Via.pull t (w i) (w i') (map_mapsTo _ _) (map_mapsTo _ _) e
  · rintro ⟨j, h⟩
    refine ⟨fun i => (j i).carry k rfl rfl, fun i i' x => ?_⟩
    rw [mapClass_two, mapClass_two]
    exact CohomologyIso.Via.push ((j i).carry_mapsClassTo k rfl rfl)
      ((j i').carry_mapsClassTo k rfl rfl)
      (map_mapsTo _ _) (map_mapsTo _ _) (h i i' x)

lemma before {k : S ⟶ A} (t : QuasiFullyFaithful k) (b : I → S.Obj) :
    IsomorphicOnObjects (k ≫ f) (k ≫ g) b ↔ IsomorphicOnObjects f g (k.obj ∘ b) := by
  constructor
  · rintro ⟨j, h⟩
    refine ⟨j, fun i i' x => ?_⟩
    obtain ⟨x, rfl⟩ := (inducedHomologyMap_bijectiveOnHoms t (b i) (b i')).surjective x
    have e := h i i' x
    rw [mapClass_two, mapClass_two] at e
    exact e
  · rintro ⟨j, h⟩
    refine ⟨j, fun i i' x => ?_⟩
    rw [mapClass_two, mapClass_two]
    exact h i i' _

lemma via (j : (i : I) → CohomologyIso A (u i) (v i)) :
    IsomorphicOnObjects f g u → IsomorphicOnObjects f g v := by
  rintro ⟨l, t⟩
  refine ⟨fun i => (((j i).carry f rfl rfl).flip.chain (l i)).chain
    ((j i).carry g rfl rfl), fun i i' y => ?_⟩
  obtain ⟨x, h⟩ := (j i).via_of (j i') y
  have p (k : A ⟶ B) := CohomologyIso.Via.push
    ((j i).carry_mapsClassTo k rfl rfl) ((j i').carry_mapsClassTo k rfl rfl)
    (map_mapsTo _ _) (map_mapsTo _ _) h
  exact (((p f).reverse).seq (t i i' x)).seq (p g)

lemma akin (j : (i : I) → CohomologyIso A (u i) (v i)) :
    IsomorphicOnObjects f g u ↔ IsomorphicOnObjects f g v :=
  ⟨IsomorphicOnObjects.via j, IsomorphicOnObjects.via fun i => (j i).flip⟩

lemma small (h : IsomorphicOnObjects f g u) {y : J → A.Obj}
    (t : ∀ i, ∃ k, Nonempty (CohomologyIso A (u k) (y i))) :
    IsomorphicOnObjects f g y := by
  choose k q using t
  have p : IsomorphicOnObjects f g (u ∘ k) :=
    let ⟨j, h⟩ := h
    ⟨fun i => j (k i), fun i i' => h (k i) (k i')⟩
  exact IsomorphicOnObjects.via (fun i => (q i).some) p

end IsomorphicOnObjects
end

section
variable {I : Type}

abbrev EquivalentPair (k : MarkedArrowPair I) :=
  WeakEq k.first ∧ IsomorphicOnObjects k.first k.second k.object

lemma equivalentPair_step {k l : MarkedArrowPair I} (s : MarkedArrowPair.Equivalence k l) :
    EquivalentPair k ↔ EquivalentPair l := by
  unfold EquivalentPair
  apply and_congr
  · rw [← s.target_equivalence.left, s.first_comm, s.source_equivalence.right]
  · rw [← IsomorphicOnObjects.postcompose_iff _ (show QuasiFullyFaithful
          s.m from (show MoritaEquivalence s.m from s.target_equivalence).1),
        s.first_comm, s.second_comm, IsomorphicOnObjects.before (show QuasiFullyFaithful s.a from (show MoritaEquivalence s.a from s.source_equivalence).1)]
    exact IsomorphicOnObjects.akin s.comparisonIso

lemma equivalentPair_alike {k l : MarkedArrowPair I} (h : k.Equivalent l) :
    EquivalentPair k ↔ EquivalentPair l := by
  induction h with
  | rel _ _ s => exact equivalentPair_step s.some
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h g => exact h.trans g

lemma equivalentPair {k : MarkedArrowPair I} (h : k.EquivalentToTrivial) : EquivalentPair k :=
  let ⟨_, _, h⟩ := h
  (equivalentPair_alike h).mpr ⟨WeakEq.id _, IsomorphicOnObjects.refl ..⟩

end

lemma gen_cohomologyIso {S : Morita.BundledCategory} {I J : Type} {u : I → S} {v : J → S}
    (g : S.Generates u) (h : ∀ i, ∃ j, S.Isomorphic (u i) (v j)) : S.Generates v := by
  refine Morita.BundledCategory.generates_iff.mpr fun y => (g.builtFrom y).bind ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, e⟩ := h i
  exact (Morita.BundledCategory.BuiltFrom.of ⟨j, rfl⟩).isomorphic e.symm

namespace CyclicAction
variable {s : Seam.{0}} {p : s.Node} {F : SplitDiagram (TermContext s.Color) DGCat}
  {c : NullaryArrow p p} (B : GeneratorData F c)
  {x : ModuleObject p F}

section

abbrev AlgebraValue (p : s.Node) (F : SplitDiagram (TermContext s.Color) DGCat) :=
  F.obj (AlgebraContext p)

variable {k : AlgebraValue p F ⟶ pairValue p F}
  (route : k ≫ peelOne F (arrow p p) (ModuleContext p) = rightPt _ x)
  {m : ModuleOperation p} (hm : preservesUnit c m)

include route in
lemma mapsClassTo_algebraValue {a b : Multiplicity} (u : gradedHoms F c a b) :
    MapsClassTo (peelOne F (arrow p p) (ModuleContext p))
      (mapClass k u) (tensorPair u (identityClass x)) := by
  apply (mapsClassTo_then (map_mapsTo (inducedHomologyMap k) u)).mp
  rw [route]
  exact mapsClassTo_rightPt u x

private lemma via_trivial {A : DGCat} {a b : A.Obj} (u : GradedHom A a b) :
    CohomologyIso.Via (Morita.CohomologyIso.refl _ _) (Morita.CohomologyIso.refl _ _) u u :=
  (unit_composition _).trans (composition_unit _).symm

include route in
lemma algebraValue_bridge :
    ∃ j : (a : Multiplicity) → CohomologyIso (moduleValue p F)
      ((k ≫ F.act m).obj (generator F c a)) (actionAt c x m a),
    ∀ a b (u : gradedHoms F c a b),
      CohomologyIso.Via (j a) (j b) (mapClass (k ≫ F.act m) u) (B.actionPath x hm u) := by
  have ff : QuasiFullyFaithful (peelOne F (arrow p p) (ModuleContext p)) := (B.seg _).1
  have init (a : Multiplicity) :
      (peelOne F (arrow p p) (ModuleContext p)).obj (k.obj (generator F c a)) =
      (generator F c a, x) := congrArg (fun d => d.obj (generator F c a)) route
  have fits := matchesEndpoints_actionAt c x hm
  choose j via using fun a =>
    CohomologyIso.reflect ff (init a) (fits a).restrictOne_insert (Morita.CohomologyIso.refl _ _)
  refine ⟨fun a => (j a).carry (F.act m) rfl (fits a).mapsToLabel, fun a b u => ?_⟩
  obtain ⟨t, g, h⟩ := B.actionPath_mapsTensorTo x hm u
  have e : CohomologyIso.Via (j a) (j b) (mapClass k u) t :=
    CohomologyIso.Via.pull ff (via a) (via b) (mapsClassTo_algebraValue route u) g (via_trivial _)
  rw [mapClass_two]
  exact CohomologyIso.Via.push
    ((j a).carry_mapsClassTo (F.act m) rfl (fits a).mapsToLabel)
    ((j b).carry_mapsClassTo (F.act m) rfl (fits b).mapsToLabel)
    (map_mapsTo _ _) h e

end

abbrev GeneratorObject (F : SplitDiagram (TermContext s.Color) DGCat) (c : NullaryArrow p p) :=
  diagramObj (generator F c)

theorem insertionPairTest (k : InsertionPair F p p x x)
    (h : MoritaEquivalence k.gluedHom.rightAction)
    (u : IsomorphicOnObjects k.gluedHom.rightAction k.gluedHom.leftAction (GeneratorObject F c)) :
    Nonempty (ActionComparison B x) := by
  obtain ⟨t, ht⟩ := u
  obtain ⟨j, hj⟩ := algebraValue_bridge B k.insertSourceBimodule_split (m := ρμ p) (rn_nil c)
  obtain ⟨l, hl⟩ := algebraValue_bridge B k.insertTargetBimodule_split (m := ℓμ p) (ln_nil c)
  exact ⟨{
    bijectiveOnHoms a b := CohomologyIso.via_bij (j a) (j b) (hj a b)
      (inducedHomologyMap_bijectiveOnHoms h.1 (generator F c a) (generator F c b))
    gen := gen_cohomologyIso (B.gen.transOp (quasiFunctor k.gluedHom.rightAction) h.2)
      (fun a => ⟨a, ⟨j (multiplicity a)⟩⟩)
    leftRightIso a := ((j (multiplicity a)).flip.chain (t a)).chain (l (multiplicity a))
    natural {a b} w :=
      (((hj (multiplicity a) (multiplicity b) w).reverse).seq (ht a b w)).seq (hl (multiplicity a) (multiplicity b) w)
  }⟩

theorem nonempty_actionComparison (k : InsertionPair F p p x x) {I : Type}
    {v : I → (AlgebraValue p F).Obj}
    {hit} (h : (instrument k.gluedHom I v hit).EquivalentToTrivial)
    (u : ∀ a, ∃ i, (AlgebraValue p F).bundled.Isomorphic (v i) (GeneratorObject F c a)) :
    Nonempty (ActionComparison B x) :=
  insertionPairTest B k (equivalentPair h).1 ((equivalentPair h).2.small u)

end CyclicAction
end MeridianTrace.DotAction

namespace MeridianTrace.DotAction
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG CupCap CupCap.Diagram

/-! ## `HasDualityBases` and generation cross changes of model -/

variable {S T : Morita.BundledCategory}

structure CohomologyIdentification (x : Multiplicity → S) (y : Multiplicity → T) where
  mapHomology {a b} : Morita.CohomologyMap (S.homComplex (x a) (x b)) (T.homComplex (y a) (y b))
  bij (a b) : Function.Bijective (@mapHomology a b)
  mul {a b c} (v : S.cohomology (x b) (x c)) (u : S.cohomology (x a) (x b)) :
    mapHomology (v ⋄ u) = mapHomology v ⋄ mapHomology u
  one (a) : mapHomology (S.one (x a)) = T.one (y a)

variable {x : Multiplicity → S} {y : Multiplicity → T}

namespace CohomologyIdentification

def fill (F : S ⥤ₕ T) (ff : F.underlying.FullyFaithful)
    (t : ∀ a, T.Iso (F.obj (x a)) (y a)) : CohomologyIdentification x y where
  mapHomology {a b} :=
    (Morita.CohomologyMap.atLeft (T.underlying.compPair ..) (t b).degree).comp
      ((Morita.CohomologyMap.atRight (T.underlying.compPair ..) (t a).inv_degree).comp F.underlying.mapCohomology)
  bij a b := by
    apply Function.Bijective.comp (f := fun g => F.underlying.mapCohomology g ⋄ (t a).inv)
      (g := fun g => (t b).val ⋄ g)
    · exact Morita.CohomologyIso.post_bijective (t b) (y a)
    · exact ((t a).symm.pre_bijective (F.obj (x b))).comp (ff (x a) (x b))
  mul {a b c} v u := by
    change (t c).val ⋄ F.underlying.mapCohomology (v ⋄ u) ⋄ (t a).inv =
      ((t c).val ⋄ F.underlying.mapCohomology v ⋄ (t b).inv) ⋄ (t b).val ⋄ F.underlying.mapCohomology u ⋄ (t a).inv
    rw [F.underlying.mapCohomology_mul]
    simp only [Morita.cohomComp_assoc]
    rw [← Morita.cohomComp_assoc (t b).inv, (t b).inverse_laws.2, Morita.id_cohomComp]
  one a := by
    change (t a).val ⋄ F.underlying.mapCohomology (S.underlying.one (x a)) ⋄ (t a).inv = _
    rw [F.underlying.mapCohomology_one, Morita.id_cohomComp]
    exact (t a).inverse_laws.1

variable (n : CohomologyIdentification x y)

abbrev inverseMap {a b} := n.mapHomology.inv (n.bij a b)

def symm : CohomologyIdentification y x where
  mapHomology := n.inverseMap
  bij _ _ := n.mapHomology.inv_bijective _
  mul v u := by
    apply (n.bij _ _).injective
    rw [n.mul, n.mapHomology.apply_inv, n.mapHomology.apply_inv, n.mapHomology.apply_inv]
  one a := by
    apply (n.bij _ _).injective
    rw [n.one, n.mapHomology.apply_inv]

variable (m : TensorLaw y)

abbrev pullPairing (a a' b b' : Diagram) :
    S.cohomology (diagramObj x a) (diagramObj x a') →ₗ[ℂ] S.cohomology (diagramObj x b)
      (diagramObj x b') →ₗ[ℂ]
    S.cohomology (x (pairMultiplicity a b)) (x (pairMultiplicity a' b')) :=
  ((m.tensor a a' b b').compl₁₂ n.mapHomology.toLinearMap n.mapHomology.toLinearMap).compr₂
    n.inverseMap.toLinearMap

lemma shift_twist (a a' b b') (u v) :
    n.mapHomology (n.pullPairing m a a' b b' u v) =
      m.tensor a a' b b' (n.mapHomology u) (n.mapHomology v) :=
  n.mapHomology.apply_inv (n.bij _ _) _

def pullMultiplication : TensorLaw x where
  tensor := n.pullPairing m
  graded g h := by
    apply n.mapHomology.reflects_degree (n.bij _ _).1
    rw [n.shift_twist]
    exact m.graded (n.mapHomology.map_degree g) (n.mapHomology.map_degree h)
  tensor_comp u u' v v' := by
    apply (n.bij _ _).injective
    rw [n.mul, n.shift_twist, n.shift_twist, n.shift_twist, n.mul, n.mul, m.tensor_comp]
  tensor_id a b := by
    apply (n.bij _ _).injective
    rw [n.shift_twist, n.one, n.one, n.one, m.tensor_id]
  left_unit u := by
    apply (n.bij _ _).injective
    rw [n.shift_twist, n.one, m.left_unit]
  right_unit u := by
    apply (n.bij _ _).injective
    rw [n.shift_twist, n.one, m.right_unit]

lemma shift_transportProduct (a a' b b') (u v) :
    n.mapHomology ((n.pullMultiplication m).tensor a a' b b' u v) =
      m.tensor a a' b b' (n.mapHomology u) (n.mapHomology v) := n.shift_twist ..

lemma melt (h : CupCap.Balanced m) : CupCap.Balanced (n.pullMultiplication m) where
  coevaluation d u := by
    apply (n.bij _ _).injective
    unfold TensorLaw.leftAction TensorLaw.rightAction
    rw [n.mul, n.mul, n.shift_transportProduct m cupCap cupCap cupCap cupCap,
        n.shift_transportProduct m cupCap cupCap cupCap cupCap,
        n.shift_transportProduct m through through cupCap cupCap,
        n.shift_transportProduct m cupCap cupCap through through, n.one]
    exact h.coevaluation ..
  evaluation d u := by
    apply (n.bij _ _).injective
    unfold TensorLaw.leftAction TensorLaw.rightAction
    rw [n.mul, n.mul, n.shift_transportProduct m cupCap cupCap cupCap cupCap,
        n.shift_transportProduct m cupCap cupCap cupCap cupCap,
        n.shift_transportProduct m through through cupCap cupCap,
        n.shift_transportProduct m cupCap cupCap through through, n.one]
    exact h.evaluation ..

variable {A : Algebra.Graded.KoszulDuality.PositiveCategory Diagram} {i j : Diagram}
  {a b : Multiplicity}

def transportAction (d : HomBasis A i j (S.homComplex (x a) (x b))) :
    HomBasis A i j (T.homComplex (y a) (y b)) where
  realize := n.mapHomology.toLinearMap.comp d.realize
  bijective := (n.bij a b).comp d.bijective
  homogeneous u := n.mapHomology.map_degree (d.homogeneous u)

lemma shift_evaluation (d : HomBasis A i j (S.homComplex (x a) (x b))) (u) :
    (n.transportAction d).realize u = n.mapHomology (d.realize u) := rfl

def restrictAction (e : DualityBases (n.pullMultiplication m)) : DualityBases m where
  arrows := e.arrows
  reversed a b := n.transportAction (e.reversed a b)
  forward a b := n.transportAction (e.forward a b)
  coevaluation a b := n.transportAction (e.coevaluation a b)
  evaluation a b := n.transportAction (e.evaluation a b)
  dot := e.dot
  dot_degree := e.dot_degree
  nonzeroSecondaryClass := e.nonzeroSecondaryClass

  reversed_comp a b c u v := by simp only [shift_evaluation,e.reversed_comp,n.mul]
  forward_comp a b c u v := by simp only [shift_evaluation,e.forward_comp,n.mul]
  reversed_id a := by simp only [shift_evaluation,e.reversed_id,n.one]
  forward_id a := by simp only [shift_evaluation,e.forward_id,n.one]

  coevaluation_left a b c u v := by simp only [shift_evaluation,e.coevaluation_left,n.mul,n.shift_transportProduct,n.one]
  coevaluation_right a b c u v := by simp only [shift_evaluation,e.coevaluation_right,n.mul,n.shift_transportProduct,n.one]
  evaluation_left a b c u v := by simp only [shift_evaluation,e.evaluation_left,n.mul,n.shift_transportProduct,n.one]
  evaluation_right a b c u v := by simp only [shift_evaluation,e.evaluation_right,n.mul,n.shift_transportProduct,n.one]

  dot_left a := by
    rw [shift_evaluation, shift_evaluation, e.dot_left a]
    unfold TensorLaw.leftAction
    rw [n.shift_transportProduct m through through a a, n.one]
  dot_right a := by
    rw [shift_evaluation, shift_evaluation, e.dot_right a]
    unfold TensorLaw.rightAction
    rw [n.shift_transportProduct m a a through through, n.one]

include n in
theorem preserves_noReflections (h : HasDualityBases x) : HasDualityBases y where
  concentrated a b g u gu e := by
    obtain ⟨u, rfl⟩ := (n.bij a b).2 u
    exact h.concentrated a b g u (n.mapHomology.reflects_degree (n.bij a b).1 gu)
      (fun t => e (by rw [t, map_zero]))
  exists_bases m s := (h.exists_bases (n.pullMultiplication m) (n.melt m s)).map (n.restrictAction m)

end CohomologyIdentification

abbrev GeneratingDualityBases (x : Multiplicity → S) :=
  HasDualityBases x ∧ S.Generates (diagramObj x)

theorem generatingDualityBases_iff (F : S ⥤ₕ T) (ff : F.underlying.FullyFaithful) (g : T.Generates F.obj)
    (t : ∀ a, T.Isomorphic (F.obj (x a)) (y a)) :
    GeneratingDualityBases x ↔ GeneratingDualityBases y := by
  let n := CohomologyIdentification.fill F ff (fun a => (t a).some)
  unfold GeneratingDualityBases
  apply and_congr ⟨n.preserves_noReflections, n.symm.preserves_noReflections⟩
  constructor
  · exact fun hx => gen_cohomologyIso (hx.transOp F g) (fun a => ⟨a, t _⟩)
  · intro hy
    apply Morita.BundledCategory.generates_iff.mpr
    intro u
    apply (Morita.BundledCategory.BuiltFrom.map_iff F ff).mp
    apply (hy.builtFrom (F.obj u)).bind
    rintro _ ⟨a, rfl⟩
    exact (Morita.BundledCategory.BuiltFrom.of ⟨_, ⟨a, rfl⟩, rfl⟩).isomorphic (t (multiplicity a))

end MeridianTrace.DotAction

end

end OAI.Geometry.ExoticSphere
