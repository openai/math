import OAI.CategoryTheory.BigradedDG.Morita.LocalNilpotence
import OAI.CategoryTheory.BigradedDG.Morita.Localization
import OAI.Geometry.ExoticSphere.Charge.OppositeDiagonal
import OAI.Geometry.ExoticSphere.JetCharts.LocalizedBounds

/-!
We describe localization of marked modules, including external products and restriction to a single
factor.
-/

open scoped OAI.CategoryTheory

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.Diagonal
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.Pointed OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {A B C D : Morita.DGAlgebra}

def LocalizationRelation (S : Set (Morita.EndFamily A)) (x y : MarkedClass A Morita.scalarAlgebra) :
    Prop :=
  KernelClass.LocalizesLeft S x.asMarkedClass y.asMarkedClass

abbrev Inverts (S : Set (Morita.AlgebraCohomology A)) :=
  LocalizationRelation (Morita.constantFamilies S)

def LocalizedMap (S : Set (Morita.AlgebraCohomology A)) {P Q : Morita.PointedLeftModule A ()}
    (p : Morita.PointedMap P Q) :
    Prop :=
  Morita.FractionCriterion S (fun s x => s.val ▷ x) (fun s x => s.val ▷ x)
    (fun x : P.bimodule.cohomology () () => p.map.cohomMap x)

lemma inverts_iff {S : Set (Morita.AlgebraCohomology A)} {P Q : Morita.PointedLeftModule A ()} :
    Inverts S P.toPointedAlgebraHom Q.toPointedAlgebraHom ↔ ∃ p : Morita.PointedMap P Q,
      LocalizedMap S p := by
  rw [Inverts, LocalizationRelation, MarkedClass.asMarkedClass_markedClass,
      MarkedClass.asMarkedClass_markedClass, KernelClass.localizesLeft_iff]
  refine exists_congr fun p => ?_
  constructor
  · intro h
    have w := h () ()
    refine ⟨fun _ hs => w.action_bijective (fun _ => _) hs, ?_, ?_⟩
    · intro x k; obtain ⟨s, t, h⟩ := w.kernel_torsion x k; exact ⟨_, t, h⟩
    · intro x; obtain ⟨s, t, y, h⟩ := w.clearsDenominators x; exact ⟨_, t, y, h⟩
  · rintro ⟨u, k, s⟩ ⟨⟩ ⟨⟩
    refine ⟨fun _ hs => u _ hs, ?_, ?_⟩
    · intro x a; obtain ⟨t, h, j⟩ := k x a; exact ⟨fun _ => t, h, j⟩
    · intro y; obtain ⟨t, h, x, j⟩ := s y; exact ⟨fun _ => t, h, x, j⟩

lemma inverts_seq {S : Set (Morita.AlgebraCohomology A)} {T : Set (Morita.AlgebraCohomology B)}
    {x y : MarkedClass B Morita.scalarAlgebra} (h : Inverts T x y)
    (f : Morita.AlgebraMorphismClass A B) (den : f.algebraMap '' S = T) :
    Inverts S (f.pointedClass ⋈ₘ x) (f.pointedClass ⋈ₘ y) := by
  induction f using ind with | ofAlgebraClass F =>
  rw [Inverts, LocalizationRelation, MarkedClass.asMarkedClass_compose,
      MarkedClass.asMarkedClass_compose, MarkedClass.asMarkedClass_quasiFunctorClass,
      asPointedFunctor_ofMorphism]
  exact KernelClass.LocalizesLeft.prepend h (Morita.QuasiFunctor.matchesDenominators_of_image den)

lemma localizationRelation_loc (b : Morita.FractionCalculus) {S : Set (Morita.EndFamily A)}
    {F : Morita.AlgebraMorphism A C}
    (h : Morita.IsLocalization S F) {x y : MarkedClass A Morita.scalarAlgebra} :
    LocalizationRelation S x y ↔ F.pointedBimodule.toPointedAlgebraHom ⋈ₘ
      F.rightAdjointData.pointedBimodule.toPointedAlgebraHom ⋈ₘ x = y := by
  rw [LocalizationRelation, h.localizationL_iff b, PointedFunctor.rightAdjoint_pointedFunctor
      F.rightAdjointData, PointedFunctor.kernel_pointedFunctor,
    ← MarkedClass.asMarkedClass_bij.injective.eq_iff (a := F.pointedBimodule.toPointedAlgebraHom ⋈ₘ _),
    MarkedClass.asMarkedClass_compose, MarkedClass.asMarkedClass_compose, MarkedClass.asMarkedClass_markedClass, MarkedClass.asMarkedClass_markedClass]

lemma unique (b : Morita.FractionCalculus) {S : Set (Morita.EndFamily A)} (ore : Morita.OreSystem S)
    {x y z : MarkedClass A Morita.scalarAlgebra} (h : LocalizationRelation S x y)
      (k : LocalizationRelation S x z) : y = z := by
  obtain ⟨_, _, l⟩ := b.localize _ ore
  rw [localizationRelation_loc b l] at h k
  exact h.symm.trans k

open OAI.CategoryTheory.BigradedDG.Morita.TensorFractions

lemma box_externalProduct (a : MarkedClass A C) (b : MarkedClass B D)
    (x : MarkedClass C Morita.scalarAlgebra) (y : MarkedClass D Morita.scalarAlgebra) :
    a.tensor b ⋈ₘ externalProduct x y = externalProduct (a ⋈ₘ x) (b ⋈ₘ y) := by
  rw [externalProduct, ← MarkedClass.assoc, MarkedClass.tensor_compose, externalProduct]

attribute [local irreducible] MarkedClass.compose MarkedClass.tensor
  Morita.QuasiFunctor.rightAdjointData

lemma localizationRelation_externalProduct (b : Morita.FractionCalculus)
    {X : Set (Morita.AlgebraCohomology A)} {Y : Set (Morita.AlgebraCohomology B)}
    {x x' : MarkedClass A Morita.scalarAlgebra} {y y' : MarkedClass B Morita.scalarAlgebra}
    (s : Morita.OreSystem (Morita.generatedFamilies X)) (t : Morita.OreSystem
        (Morita.generatedFamilies Y))
    (h : LocalizationRelation (Morita.generatedFamilies X) x x') (k : LocalizationRelation
        (Morita.generatedFamilies Y) y y') :
    LocalizationRelation (Morita.generatedFamilies (factors X Y)) (externalProduct x y)
      (externalProduct x' y') := by
  obtain ⟨_, f, l⟩ := b.localize _ s
  obtain ⟨_, g, m⟩ := b.localize _ t
  have pair :
      (Morita.AlgebraMorphism.prod f g).pointedBimodule.toPointedAlgebraHom =
        f.pointedBimodule.toPointedAlgebraHom.tensor g.pointedBimodule.toPointedAlgebraHom :=
    (MarkedClass.tensor_eq f.pointedBimodule g.pointedBimodule).symm
  rw [localizationRelation_loc b (l.tensor m), ← JetCharts.adj_box f.rightAdjointData
      g.rightAdjointData (Morita.AlgebraMorphism.prod f g).rightAdjointData, pair,
    box_externalProduct, box_externalProduct, (localizationRelation_loc b l).mp h, (localizationRelation_loc b m).mp k]

lemma refl_empty (x : MarkedClass A Morita.scalarAlgebra) :
    LocalizationRelation (Morita.generatedFamilies ∅) x x := by
  rw [generatedFamilies_empty]
  induction x using MarkedClass.ind with | mk P =>
  rw [LocalizationRelation, MarkedClass.asMarkedClass_markedClass, KernelClass.localizesLeft_iff]
  refine ⟨⟨Morita.Zigzag.refl _, Morita.Zigzag.refl_cohomMap _⟩, fun i j =>
    Morita.FractionCriterion.of_identity (Set.singleton_nonempty _) ?_ (fun _ => map_zero _) (Morita.Zigzag.refl_cohomMap)⟩
  rintro _ rfl
  change Function.Bijective (fun x => A.one i ▷ x)
  simp only [Morita.one_leftAction]
  exact Function.bijective_id

lemma localization_firstFactor (B : Morita.DGAlgebra) {X : Set (Morita.AlgebraCohomology A)}
    (o : Morita.OreSystem (Morita.constantFamilies X)) :
    Morita.generatedFamilies (factors X (∅ : Set (Morita.AlgebraCohomology B))) =
      Morita.constantFamilies ((Morita.includeLeft A B).ring '' X) := by
  rw [factors, Set.image_empty, Set.union_empty, ← push_generatedFamilies, ← constantFamilies_eq o]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, h, rfl⟩
    exact ⟨_, h, rfl⟩
  · rintro t ⟨x, h, e⟩
    exact ⟨fun _ => x, h, funext fun _ => e⟩

lemma oreSystem_includeLeft (b : Morita.FractionCalculus) (B : Morita.DGAlgebra)
    {X : Set (Morita.AlgebraCohomology A)} (o : Morita.OreSystem (Morita.constantFamilies X)) :
    Morita.OreSystem (Morita.constantFamilies ((Morita.includeLeft A B).ring '' X)) := by
  obtain ⟨_, _, l⟩ := b.localize _ o
  rw [← localization_firstFactor B o]
  exact (l.of_generated.tensor (by rw [generatedFamilies_empty]; exact empty_localization B)).ore

lemma inverts_externalProduct_left (b : Morita.FractionCalculus) {X : Set (Morita.AlgebraCohomology A)}
    (o : Morita.OreSystem (Morita.constantFamilies X))
    {x x' : MarkedClass A Morita.scalarAlgebra} (h : Inverts X x x')
      (y : MarkedClass B Morita.scalarAlgebra) :
    Inverts ((Morita.includeLeft A B).ring '' X) (externalProduct x y) (externalProduct x' y) := by
  rw [Inverts, ← localization_firstFactor B o]
  apply localizationRelation_externalProduct b _ _ _ (refl_empty y)
  · rwa [← constantFamilies_eq o]
  · rw [generatedFamilies_empty]; exact (empty_localization B).ore
  · rw [← constantFamilies_eq o]; exact h

end Charge.Diagonal

end

end OAI.Geometry.ExoticSphere

/-!
## Switching between two close sets of denominators

Use a comparison of denominators on the *source*. If all of them commute and images differ
locally nilpotently, either side gives fractions if the other does.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.Diagonal
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.Saturation Function

variable {A : Morita.DGAlgebra}

def moduleAction (P : Morita.PointedLeftModule A ()) :
    Morita.AlgebraCohomology A →ₐ[ℂ] Module.End ℂ (P.bimodule.cohomology () ()) := by
  let f : Morita.AlgebraCohomology A →ₗ[ℂ] Module.End ℂ (P.bimodule.cohomology () ()) :=
    P.bimodule.leftAction
  exact AlgHom.ofLinearMap f
    (DFunLike.ext _ _ (fun x => Morita.one_leftAction x))
    (fun a b => DFunLike.ext _ _ (fun x => Morita.leftAction_assoc a.val b.val x))

section
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {a b : Module.End ℂ Y} {z : X →ₗ[ℂ] Y}

private lemma exists_preimage_iterate (r : NilpotentDifference b a)
    (imA : ∀ x, ∃ u, z u = a (z x))
    (imB : ∀ x, ∃ u, z u = b (z x))
    (y) (x) (e : z x = a y) :
    ∃ n u, z u = b^[n] y := by

  -- b^i y = (b-a)^i y + image a b^i y in image by repeated b stability.
  have h (i : ℕ) :
      (∃ u, z u = a (b^[i] y)) ∧
      ∃ v, z v = b^[i] y - (b - a : Module.End ℂ Y)^[i] y := by
    induction i with
    | zero => exact ⟨⟨x,e⟩,0,by simp⟩
    | succ i ih =>
      obtain ⟨⟨u, hu⟩, v, hv⟩ := ih
      obtain ⟨u', hu'⟩ := imB u
      obtain ⟨v', hv'⟩ := imB v
      obtain ⟨w, hw⟩ := imA v
      rw [iterate_succ_apply', iterate_succ_apply']
      refine ⟨⟨u', by rw [hu', hu, r.comm]⟩, u + (v' - w), ?_⟩
      rw [map_add, map_sub, hu, hv', hw, hv, map_sub, map_sub, LinearMap.sub_apply]
      abel
  obtain ⟨n, g⟩ := r.gap y
  exact ⟨n, by simpa only [g, sub_zero] using (h n).2⟩
end

section
variable {P Q : Morita.PointedLeftModule A ()}
  (p : Morita.PointedMap P Q)
  {R : Type} [CommRing R] [_root_.Algebra ℂ R]
  {S : Set R} {l r : R →ₐ[ℂ] Morita.AlgebraCohomology A}
  (w : LocalizedMap (l '' S) p)
  (comm : ∀ x y, Commute (l x) (r y))
  (close : ∀ x, NilpotentDifference (moduleAction P (l x)) (moduleAction P (r x)))

include w comm close

private lemma close_after s :
    NilpotentDifference (moduleAction Q (l s)) (moduleAction Q (r s)) where
  comm := Morita.LocalNilpotence.function_commute ((comm ..).map _)
  gap y := by
    obtain ⟨_, ⟨t, ht, rfl⟩, x, e⟩ := w.clearsDenominators y
    let g := moduleAction Q (l s) - moduleAction Q (r s)
    have c : Function.Commute (moduleAction Q (l t)) g :=
      Morita.LocalNilpotence.function_commute ((((Commute.all _ _).map l).map _).sub_right ((comm ..).map _))
    have sem : Semiconj p.map.cohomMap
        (moduleAction P (l s) - moduleAction P (r s) : Module.End ℂ _)
        g := by
      intro a; rw [LinearMap.sub_apply, map_sub]
      exact congrArg₂ (·-·) (p.map.leftAction ..) (p.map.leftAction ..)
    obtain ⟨n, h⟩ := (close s).gap x
    have inj : Injective (moduleAction Q (l t)) :=
      (w.action_bijective _ ⟨_, ht, rfl⟩).1
    change moduleAction Q (l t) y = _ at e
    refine ⟨n, inj ?_⟩
    change moduleAction Q (l t) (g^[n] y) = _
    rw [c.iterate_right, e, ← sem.iterate_right, h, map_zero, map_zero]

lemma localizedMap_switch (pow : ∀ s ∈ S, ∀ n : ℕ, s^n ∈ S) :
    LocalizedMap (r '' S) p := by
  have a := close_after p w comm close
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (a s).bij (w.action_bijective _ ⟨_, hs, rfl⟩)
  · intro x h
    obtain ⟨_, ⟨s, hs, rfl⟩, k⟩ := w.kernel_torsion x h
    obtain ⟨n, h⟩ := (close s).symm.ker x k
    refine ⟨_, ⟨_, pow s hs n, rfl⟩, ?_⟩
    change moduleAction P (r (s ^ n)) x = 0
    rw [map_pow, map_pow, Module.End.pow_apply, h]
  · intro y
    obtain ⟨_, ⟨s, hs, rfl⟩, x, e⟩ := w.clearsDenominators y
    obtain ⟨n, u, h⟩ := exists_preimage_iterate (z := p.map.cohomMap.toLinearMap) (a s).symm
      (fun v => ⟨_, p.map.leftAction ..⟩) (fun v => ⟨_, p.map.leftAction ..⟩) y x e.symm
    refine ⟨_, ⟨_, pow s hs n, rfl⟩, u, ?_⟩
    change moduleAction Q (r (s ^ n)) y = _
    rw [map_pow, map_pow, Module.End.pow_apply]
    exact h.symm

end

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DerivedBimodule MvPolynomial

lemma inverts_switch
    {I : Type} (P : Morita.PointedLeftModule A ()) {z : MarkedClass A Morita.scalarAlgebra}
    {S : Set (Morita.PolynomialRing I)} (pow : ∀ s ∈ S, ∀ n : ℕ, s^n ∈ S)
    (l r : Morita.PolynomialRing I →ₐ[ℂ] Morita.AlgebraCohomology A)
    (h : Inverts (l '' S) P.toPointedAlgebraHom z)
    (comm : ∀ x y, Commute (l x) (r y))
    (gap : ∀ i, Morita.LocallyNilpotent (moduleAction P (l (X i)) - moduleAction P (r (X i)) :
          Module.End ℂ _)) :
    Inverts (r '' S) P.toPointedAlgebraHom z := by
  induction z using MarkedClass.ind
  rw [inverts_iff] at h ⊢
  obtain ⟨p, h⟩ := h
  exact ⟨p, localizedMap_switch p h comm (Morita.LocalNilpotence.locallyNilpotent_polynomial
        ((moduleAction P).comp l) ((moduleAction P).comp r)
    (fun x y => (comm x y).map (moduleAction P)) gap) pow⟩

end Charge.Diagonal

end

end OAI.Geometry.ExoticSphere

/-! ## Mixed fractions for the diagonal -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.Diagonal
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
open MvPolynomial (X)

variable {A B : Morita.DGAlgebra}

def envelopingMap (f : Morita.AlgebraMorphismClass A B) :
    Morita.AlgebraMorphismClass (Morita.envelopingAlgebra A) (Morita.envelopingAlgebra B) :=
  f.tensor f.opposite

def firstFactor (A : Morita.DGAlgebra) := Morita.includeLeft A A.op

def lastFactor (A : Morita.DGAlgebra) := Morita.includeRight A A.op

lemma firstFactor_envelopingMap (f : Morita.AlgebraMorphismClass A B) :
    (firstFactor A).algebraClass ≫ₜ envelopingMap f = f ≫ₜ (firstFactor B).algebraClass :=
  first_tensor ..

lemma lastFactor_envelopingMap (f : Morita.AlgebraMorphismClass A B) :
    (lastFactor A).algebraClass ≫ₜ envelopingMap f = f.opposite ≫ₜ (lastFactor B).algebraClass :=
  last_tensor ..

lemma envelopingMap_firstFactor (f : Morita.AlgebraMorphismClass A B)
    (x : Morita.AlgebraCohomology A) :
    (envelopingMap f).algebraMap ((firstFactor A).ring x) =
      (firstFactor B).ring (f.algebraMap x) := by
  rw [← ofMorphism_algebraMap, ← comp_algebraMap, firstFactor_envelopingMap, comp_algebraMap,
      ofMorphism_algebraMap]

lemma envelopingMap_lastFactor (f : Morita.AlgebraMorphismClass A B)
    (x : Morita.AlgebraCohomology A) :
    (envelopingMap f).algebraMap ((lastFactor A).ring (Morita.toEnd x.val)) =
      (lastFactor B).ring (Morita.toEnd (f.algebraMap x).val) := by
  rw [← ofMorphism_algebraMap, ← comp_algebraMap, lastFactor_envelopingMap, comp_algebraMap,
      opposite_algebraMap, ofMorphism_algebraMap]

lemma via_reverseDiagonal (A) :
    diagonalClass A = (braiding A A.op).pointedClass ⋈ₘ reverseDiagonal A := by
  erw [reverseDiagonal_chord, ← MarkedClass.assoc, ← pointedClass_comp, braiding_twice,
      pointedClass_id, MarkedClass.unit_compose]

lemma envelopingMap_diagonalClass (f : Morita.AlgebraMorphismClass A B) :
    diagonalClass A ≤ (envelopingMap f).pointedClass ⋈ₘ diagonalClass B := by
  erw [via_reverseDiagonal, via_reverseDiagonal B, ← MarkedClass.assoc, ← pointedClass_comp,
      envelopingMap, braiding_natural, pointedClass_comp,
    MarkedClass.assoc]
  exact MarkedClass.mono le_rfl (reverseDiagonal_le f)

lemma firstFactor_point (x : A.cohomHom () ()) :
    (firstFactor A).mapCohomology (i := ()) (i' := ()) x ▷ (marked A).point = x :=
  firstAction_marked ..

lemma lastFactor_point (x : A.op.cohomHom () ()) :
    (lastFactor A).mapCohomology (i := ()) (i' := ()) x ▷ (marked A).point = x :=
  lastAction_marked ..

lemma lift_firstFactor (x y : A.cohomHom () ()) :
    (firstFactor A).mapCohomology (i := ()) (i' := ()) x ▷ (show (marked A).bimodule.cohomology ()
        () from y) = x ⋄ y := by
  conv_lhs => arg 2; rw [← firstFactor_point y]
  rw [← Morita.leftAction_assoc, ← Morita.QuasiFunctor.mapCohomology_mul, firstFactor_point]

attribute [local irreducible] firstFactor lastFactor envelopingMap

private lemma scale_localization (F : Morita.AlgebraMorphism A B)
    (G : Morita.AlgebraMorphism (Morita.envelopingAlgebra A) (Morita.envelopingAlgebra B))
    (h : G.algebraClass = envelopingMap F.algebraClass) (x : A.cohomHom () ())
      (y : (marked B).bimodule.cohomology () ()) :
    (firstFactor A).mapCohomology (i := ()) (i' := ()) x ▷ (G.mark () ⋈ y) =
      G.mark () ⋈ (show (marked B).bimodule.cohomology () () from F.mapCohomology (i := ())
          (i' := ()) x ⋄ (show B.cohomHom () () from y)) := by
  have a := envelopingMap_firstFactor F.algebraClass (Morita.toEnd x)
  rw [← h, ofMorphism_algebraMap, ofMorphism_algebraMap] at a
  change G.mapCohomology (i := ()) (i' := ()) ((firstFactor A).mapCohomology (i := ())
      (i' := ()) x) =
    (firstFactor B).mapCohomology (i := ()) (i' := ()) (F.mapCohomology (i := ()) (i' := ()) x) at a
  rw [← Morita.QuasiFunctor.leftAction_barPairing, a]
  exact congrArg (fun z : (marked B).bimodule.cohomology () () => G.mark () ⋈ z)
    (lift_firstFactor _ y)

private lemma unit_localization (F : Morita.AlgebraMorphism A B)
    (G : Morita.AlgebraMorphism (Morita.envelopingAlgebra A) (Morita.envelopingAlgebra B))
    (h : G.algebraClass = envelopingMap F.algebraClass)
    (p : Morita.PointedMap (marked A) (G.pointedBimodule.comp (marked B)))
    (x : A.cohomHom () ()) :
    p.map.cohomMap (i := ()) (j := ()) x =
      G.mark () ⋈ (show (marked B).bimodule.cohomology () () from F.mapCohomology (i := ())
          (i' := ()) x) := by
  conv_lhs => rw [← firstFactor_point x]
  rw [Morita.Zigzag.leftAction, p.map_point]
  exact (scale_localization F G h x (marked B).point).trans
    (congrArg (fun z : (marked B).bimodule.cohomology () () => G.mark () ⋈ z) (Morita.cohomComp_id _))

private lemma localizedMap_firstFactor {S : Set (Morita.AlgebraCohomology A)}
    {F : Morita.AlgebraMorphism A B} (l : Morita.IsLocalization (Morita.constantFamilies S) F)
    (G : Morita.AlgebraMorphism (Morita.envelopingAlgebra A) (Morita.envelopingAlgebra B))
      (h : G.algebraClass = envelopingMap F.algebraClass)
    (p : Morita.PointedMap (marked A) (G.pointedBimodule.comp (marked B))) :
    LocalizedMap ((firstFactor A).ring '' S) p := by
  refine (l.post () ()).transportAlong Function.bijective_id (G.barPairing_bij (marked B).bimodule
      () ())
    rfl (map_zero _) (unit_localization F G h p)
    (fun s t => (firstFactor A).ring (s ()) = t)
    (fun s hs => ⟨_, ⟨_, hs, rfl⟩, rfl⟩) ?_ ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩; exact ⟨fun _ => u, hu, rfl⟩
  · rintro s _ rfl x
    exact (lift_firstFactor ..).symm
  · rintro s _ rfl y
    exact (scale_localization F G h ..).symm

lemma inverts_firstAction {S : Set (Morita.AlgebraCohomology A)}
    {F : Morita.AlgebraMorphism A B} (l : Morita.IsLocalization (Morita.constantFamilies S) F) :
    Inverts ((firstFactor A).ring '' S) (diagonalClass A)
      ((envelopingMap F.algebraClass).pointedClass ⋈ₘ diagonalClass B) := by
  have t := envelopingMap_diagonalClass F.algebraClass
  rw [← ofMorphism_representative (envelopingMap F.algebraClass), pointedClass_ofMorphism,
      diagonalClass, diagonalClass, ← MarkedClass.comp_eq] at t ⊢
  obtain ⟨p⟩ := MarkedClass.le_iff.mp t
  exact inverts_iff.mpr ⟨p, localizedMap_firstFactor l _ (ofMorphism_representative _) p⟩

lemma commute_factors (x : Morita.AlgebraCohomology A) (y : Morita.AlgebraCohomology A.op)
    (g : Morita.Homogeneous 0 y.val) :
    Commute ((firstFactor A).ring x) ((lastFactor A).ring y) := by
  unfold firstFactor lastFactor Commute SemiconjBy
  rw [Morita.includeLeft_apply, Morita.includeRight_apply,
    Morita.TensorFractions.pureTensor_mul x 1 1 y (.inl (Morita.CentralFractions.centralAntidiagonal_one).degree),
    Morita.TensorFractions.pureTensor_mul 1 y x 1 (.inl ⟨0, g⟩), mul_one, mul_one, one_mul, one_mul]

lemma lastFactor_firstFactor (x : Morita.AlgebraCohomology A) (g : Morita.Homogeneous 0 x.val)
    (y : A.cohomHom () ()) :
    moduleAction (marked A) ((lastFactor A).ring (Morita.toEnd x.val)) y = y ⋄ x.val := by
  let a := (firstFactor A).ring (Morita.toEnd y)
  let b := (lastFactor A).ring (Morita.toEnd x.val)
  have c : Commute a b := commute_factors _ _ g
  have first : moduleAction (marked A) a (marked A).point = y := firstFactor_point _
  have last : moduleAction (marked A) b (marked A).point = x.val := lastFactor_point _
  exact (congrArg (moduleAction (marked A) b) first).symm.trans
    ((Morita.LocalNilpotence.function_commute (c.symm.map (moduleAction (marked A))) _).trans
      ((congrArg (moduleAction (marked A) a) last).trans (lift_firstFactor ..)))

lemma close_lastFactor (x : Morita.AlgebraCohomology A) (g : Morita.Homogeneous 0 x.val)
    (h : A.LocallyNilpotentCommutator x.val x.val) :
    Morita.LocallyNilpotent (moduleAction (marked A) ((firstFactor A).ring x) -
      moduleAction (marked A) ((lastFactor A).ring (Morita.toEnd x.val)) : Module.End ℂ _) := by
  have c : ((moduleAction (marked A) ((firstFactor A).ring x) -
      moduleAction (marked A) ((lastFactor A).ring (Morita.toEnd x.val)) : Module.End ℂ _) : _ → _) =
      fun y => x.val ⋄ y - y ⋄ x.val :=
    funext fun y => congrArg₂ (· - ·) (lift_firstFactor x.val y) (lastFactor_firstFactor x g y)
  rw [c]
  exact h

lemma inverts_mixed {I : Type} {S : Set (Morita.PolynomialRing I)}
    (pow : ∀ s ∈ S, ∀ n : ℕ, s^n ∈ S)
    (e : Morita.PolynomialRing I →ₐ[ℂ] Morita.AlgebraCohomology A)
      (r : Morita.PolynomialRing I →ₐ[ℂ] Morita.AlgebraCohomology (Morita.envelopingAlgebra A))
    (grade : ∀ i, Morita.Homogeneous 0 (e (X i)).val)
    (near : ∀ i, A.LocallyNilpotentCommutator (e (X i)).val (e (X i)).val)
    (mix : ∀ i, r (X i) = (firstFactor A).ring (e (X i)) ∨
      r (X i) = (lastFactor A).ring (Morita.toEnd (e (X i)).val))
    {F : Morita.AlgebraMorphism A B} (l : Morita.IsLocalization (Morita.constantFamilies (e '' S))
        F) :
    Inverts (r '' S) (diagonalClass A) ((envelopingMap F.algebraClass).pointedClass ⋈ₘ diagonalClass
        B) := by
  apply inverts_switch (marked A) pow ((firstFactor A).ring.comp e)
  · have h := inverts_firstAction l
    rw [Set.image_image] at h
    exact h
  · intro x y
    induction y using MvPolynomial.induction_on with
    | C c =>
      rw [show MvPolynomial.C (σ := I) c = _root_.Algebra.algebraMap _ _ c from rfl, r.commutes]
      exact (Algebra.commutes _ _).symm
    | add _ _ h k => rw [map_add]; exact h.add_right k
    | mul_X _ i h =>
      rw [map_mul]
      refine h.mul_right ?_
      rcases mix i with k|k <;> rw [k]
      · exact (Commute.all x (X i)).map ((firstFactor A).ring.comp e)
      · exact commute_factors (e x) (Morita.toEnd (e (X i)).val) (grade i)
  · intro i
    rcases mix i with k|k <;> rw [k,AlgHom.comp_apply]
    · rw [sub_self]; exact fun x => ⟨1, rfl⟩
    · exact close_lastFactor _ (grade i) (near i)

end Charge.Diagonal

end

end OAI.Geometry.ExoticSphere
