import OAI.CategoryTheory.DG.DGLocalization.PointedAlgebras
import OAI.CategoryTheory.DG.MoritaDescent
import OAI.CategoryTheory.DG.PresheafRealization
import OAI.CategoryTheory.DG.RestrictionEquivalence
import OAI.CategoryTheory.DG.SubstitutionDescent
import OAI.Geometry.ExoticSphere.Holonomy.FilteredComparison

/-!
Compatible marked comparisons lift through a change of labels and compose along spans.
-/

/-! ## Spanning a ribbon over an erasure -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Charge.CollarCoefficients.Transport
open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SplitDiagram

lemma isIso_left {I : Type} [SmallCategory I] [HasProjections I]
    {X Y : SplitDiagram I CategoryTheory.BigradedDG.Morita.DGAlgebra} (f : DerivedHom X Y)
    (h : ∀ i, IsIso (derivedEval i f)) : IsIso f := by
  apply DGLocalization.detectsAlgebraLocalizations.detectD
  intro i
  dsimp only [DGLocalization.evalAlg, HoAction.trans_apply]
  have := h i
  infer_instance

end Charge.CollarCoefficients.Transport

namespace Charge.CollarCoefficients.Transport
open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG Holonomy OAI.CategoryTheory.FilteredDG
open OAI.CategoryTheory.FilteredDG.FilteredCat OAI.CategoryTheory.DG.SplitDiagram

attribute [local instance] DGCat.relativeDK

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  [HasProjections I] [HasProjections J] [HasProjections K]

structure MarkedSpan {X : SplitDiagram I DGCat}
    (x : Pointing X) extends FilteredCat.ComparisonDiagram I where
  derivedMap : DerivedHom toComparisonDiagram.totalDiagram X

section
variable [HasInitialNullary I] {X : SplitDiagram I DGCat} {x : Pointing X}

abbrev ray (R : MarkedSpan x) := R.totalPointing.derivedEnd x R.derivedMap

abbrev componentComparison (R : MarkedSpan x) (i : I) :=
  derivedEval i R.endComparison ≫ derivedEval i (ray R)

structure SegalComparison (R : MarkedSpan x) : Prop where
  segal₁ : R.first.Segal
  segal₂ : R.second.Segal
  regularSpan : R.toComparisonDiagram.VerticallyAcyclic
  iso : IsIso (ray R)

section
variable {A : Atlas} [HasInitialNullary (AtlasContexts A)]
  {U : SplitDiagram (AtlasContexts A) DGCat} {u : Pointing U}

abbrev markedSpan (l : FilteredComparison u) : MarkedSpan u := ⟨l.toComparisonDiagram, l.realize⟩

lemma segalComparison (l : FilteredComparison u) : SegalComparison (markedSpan l) :=
  ⟨l.first_stable.segal, l.second_stable.segal, l.balmy, l.iso⟩

end

namespace SegalComparison
variable {R : MarkedSpan x} (h : SegalComparison R)

abbrev span : CategoryTheory.FilteredDG.ComparisonDiagram I Unit := R.toMarked h.regularSpan

lemma sheet₁ : h.span.first.Segal := R.first.pointing.segal_pointedFiltered h.segal₁

lemma sheet₂ : h.span.second.Segal := R.second.pointing.segal_pointedFiltered h.segal₂

def totalIso : Ho.of h.span.totalAlgebra ≅ Ho.of x.endAlgebra :=
  asIso (R.totalEndMap h.regularSpan) ≪≫ @asIso _ _ _ _ (ray R) h.iso

lemma componentComparison_eq_comp (i : I) :
    componentComparison R i = (h.span.evaluate i).algebraComparison ≫
      derivedEval i h.totalIso.hom := by
  rw [componentComparison, R.eval_endComparison_eq_algebraMap h.regularSpan, totalIso,
      Iso.trans_hom, asIso_hom,
    asIso_hom, HoAction.comp, R.derivedEval_totalEndMap]
  erw [id_comp]

lemma secondGraded_map {i j : I} {a : i ⟶ j} (ha : Active a) :
    ho (h.span.secondGraded.map ha) = ho (R.secondGrPointing.pointedFiltered.map ha) :=
  rfl

end SegalComparison
end

section Bow
variable {u : I ⥤ J} {p : PreservesCuts u}
  {C : Type*} [Category* C] [Relative C] [MonoidalCategory C] [SymmetricCategory C]
  {A : SplitDiagram I C} {B : SplitDiagram J C}
  (a : RestrictionIso p A B)

@[reassoc]
lemma legEquiv_natural {i j : I} {f : i ⟶ j} (hf : Active f) :
    ho (B.map (p.active hf)) ≫ a.app j =
      a.app i ≫ ho (A.map hf) :=
  (derivedEval_natural hf a.arrow).symm

variable {A' : SplitDiagram I C} {B' : SplitDiagram J C} {a} {b : RestrictionIso p A' B'}
  {f : DerivedHom A A'} {g : DerivedHom B B'}

lemma taut_square (a : RestrictionIso p A B) (b : RestrictionIso p A' B') (g : DerivedHom B B') :
    ∃ f, a.Commutes b f g :=
  ⟨_, (IsIso.hom_inv_id_assoc a.arrow _).symm⟩

lemma join_iso (h : a.Commutes b f g) [IsIso g] : IsIso f :=
  IsIso.of_isIso_fac_left (Eq.symm h)

variable [HasCofFactorization C] [CofCategory C] [RelativeTensor C]
include a

lemma bow_segal (h : B.Segal) : A.Segal :=
  (segal_congr a.arrow).mp (h.pull _)

lemma unbow_segal (t : PreservesSlots u) (s : Function.Surjective u.obj) (h : A.Segal) : B.Segal :=
  have : u.EssSurj := ⟨fun j => by obtain ⟨i, rfl⟩ := s j; exact ⟨i, ⟨Iso.refl _⟩⟩⟩
  (t.segal_pull_iff B).mp ((segal_congr a.arrow).mpr h)

end Bow

variable {u : I ⥤ J} {v : I ⥤ K} {p : PreservesCuts u} {q : PreservesCuts v}
  {X : SplitDiagram I DGCat} {Y : SplitDiagram J DGCat} {Z : SplitDiagram K DGCat}
  {x : Pointing X} {y : Pointing Y} {z : Pointing Z}

structure CompatibleMap (r : RestrictionIso p X Y) (R : MarkedSpan x) (S : MarkedSpan y) extends
    FilteredRestriction p R.toComparisonDiagram S.toComparisonDiagram where
  join : toFilteredRestriction.totalComparison.Commutes r R.derivedMap S.derivedMap

namespace CompatibleMap
variable [HasInitialNullary I] [HasInitialNullary J]
  {r : RestrictionIso p X Y} {R : MarkedSpan x} {S : MarkedSpan y}
  (s : CompatibleMap r R S)

include s

lemma joins : s.ungradedComparison.Commutes (r.endomorphisms x y) (ray R) (ray S) :=
  s.join.whiskerLabels _ _ _ _

lemma segalComparison (h : SegalComparison S) : SegalComparison R :=
  have := h.iso
  ⟨bow_segal (a := s.one) h.segal₁,
    bow_segal (a := s.two) h.segal₂,
    s.verticallyAcyclic h.regularSpan,
    join_iso s.joins⟩

lemma target_regular (t : PreservesSlots u) (e : Function.Surjective u.obj)
    (h : SegalComparison R) : SegalComparison S := by
  refine ⟨unbow_segal (a := s.one) t e h.segal₁,
    unbow_segal (a := s.two) t e h.segal₂,
    ?_, isIso_left _ ?_⟩
  · intro j; obtain ⟨i, rfl⟩ := e j
    exact (s.warm_iff _).mpr (h.regularSpan i)
  · intro j; obtain ⟨i, rfl⟩ := e j
    have := h.iso
    exact IsIso.of_isIso_fac_right (s.joins.app i)

lemma componentComparison_legEquiv (i : I) :
    componentComparison S (u.obj i) ≫ (r.endomorphisms x y).app i =
      PointedCat.homotopical_weightZero.map (s.gradedComparison.app i) ≫
        componentComparison R i := by
  rw [componentComparison, assoc, s.joins.app, ← assoc, s.scroll_tip, assoc]

end CompatibleMap

section
variable (C : Type*) [Category* C] [Relative C] [MonoidalCategory C] [SymmetricCategory C]

def Chain (p : PreservesCuts u) : Prop :=
  ∀ {B B' : SplitDiagram J C}, Function.Bijective (p.derivedPull.map (x := B) (y := B'))

variable {C}

def CoveredDiagrams (p : PreservesCuts u) (q : PreservesCuts v) (B : SplitDiagram J C) : Prop :=
  ∃ (A : SplitDiagram I C) (D : SplitDiagram K C), Nonempty (RestrictionIso p A B) ∧
    Nonempty (RestrictionIso q A D)

lemma invert (c : Chain C p) {B B' : SplitDiagram J C} (g : DerivedHom B B')
    (w : IsIso (p.derivedPull g)) : IsIso g := by
  obtain ⟨a, eq⟩ := c.2 (inv (p.derivedPull g))
  exact ⟨a, c.1 (by rw [HoAction.comp, HoAction.id, eq, IsIso.hom_inv_id]),
    c.1 (by rw [HoAction.comp, HoAction.id, eq, IsIso.inv_hom_id])⟩

end

lemma both (S : MarkedSpan y)
    (w : Chain DGCat q) (g : Chain (FilteredCat .graded) q)
    (h1 : CoveredDiagrams p q S.first) (h2 : CoveredDiagrams p q S.second)
    (x : Pointing X) (z : Pointing Z) (r : RestrictionIso p X Y) (s : RestrictionIso q X Z) :
    ∃ (R : MarkedSpan x) (T : MarkedSpan z),
      Nonempty (CompatibleMap r R S) ∧ Nonempty (CompatibleMap s R T) := by
  obtain ⟨A, D, ⟨a⟩, ⟨d⟩⟩ := h1
  obtain ⟨B, E, ⟨b⟩, ⟨e⟩⟩ := h2

  obtain ⟨ρ, hρ⟩ := taut_square (a.post homotopical_firstGr)
    (b.post (homotopical_collapse _) :) S.firstComparison
  have := join_iso hρ
  obtain ⟨σ, hσ⟩ := RestrictionIso.exists_commutes (d.post homotopical_firstGr)
    (e.post (homotopical_collapse _) :) g.2 ρ
  have := hσ.isIso_target (Transport.invert g)
  obtain ⟨φ, hφ⟩ := taut_square (a.post (homotopical_total _)) r S.derivedMap
  obtain ⟨χ, hχ⟩ := RestrictionIso.exists_commutes (d.post (homotopical_total _)) s w.2 φ
  exact ⟨⟨{first:=A, second:=B, firstComparison:=ρ}, φ⟩, ⟨{first:=D, second:=E, firstComparison:=σ}, χ⟩,
    ⟨⟨⟨a, b, hρ⟩, hφ⟩⟩, ⟨⟨⟨d, e, hσ⟩, hχ⟩⟩⟩

variable [HasInitialNullary I] [HasInitialNullary J] [HasInitialNullary K]

structure ComparisonLift (p : PreservesCuts u) (q : PreservesCuts v) (S : MarkedSpan y)
    (z : Pointing Z)
    (changeBasis : ∀ i, DerivedHom (y.endAlgebra.obj (u.obj i)) (z.endAlgebra.obj (v.obj i))) where
  span : CategoryTheory.FilteredDG.ComparisonDiagram K Unit
  segal₁ : span.first.Segal
  segal₂ : span.second.Segal
  totalIso : Ho.of span.totalAlgebra ≅ Ho.of z.endAlgebra
  componentIso (i : I) : Ho.of (S.secondGrPointing.pointedFiltered.obj (u.obj i)) ≅ Ho.of (span.secondGraded.obj (v.obj i))

  step {i j} {a : i ⟶ j} (ha : Active a) :
    ho (S.secondGrPointing.pointedFiltered.map (p.active ha)) ≫ (componentIso j).hom =
      (componentIso i).hom ≫ ho (span.secondGraded.map (q.active ha))
  compatibility (i : I) :
    PointedCat.homotopical_weightZero.map (componentIso i).hom ≫
      (span.evaluate (v.obj i)).algebraComparison ≫ derivedEval (v.obj i) totalIso.hom =
      componentComparison S (u.obj i) ≫ changeBasis i

abbrev changeBasis (y : Pointing Y) (z : Pointing Z)
    (c : DerivedHom (p.pullObj Y) (q.pullObj Z)) (i : I) :
    DerivedHom (y.endAlgebra.obj (u.obj i)) (z.endAlgebra.obj (v.obj i)) :=
  derivedEval i ((y.pull p).derivedEnd (z.pull q) c)

section
variable {S : MarkedSpan y} {T : MarkedSpan z}
  {A : MarkedSpan (z.pull q)}
  {r : RestrictionIso p (q.pullObj Z) Y}
  (a : CompatibleMap r A S)
  (b : CompatibleMap (RestrictionIso.refl q Z) A T)

def componentIso (i : I) :
    Ho.of (S.secondGrPointing.pointedFiltered.obj (u.obj i)) ≅ Ho.of
      (T.secondGrPointing.pointedFiltered.obj (v.obj i)) :=
  asIso (a.gradedComparison.app i) ≪≫ (asIso (b.gradedComparison.app i)).symm

lemma componentIso_comp (i : I) :
    (componentIso a b i).hom ≫ b.gradedComparison.app i = a.gradedComparison.app i := by
  simp only [componentIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    assoc, IsIso.inv_hom_id, comp_id]

lemma componentIso_step {i j : I} {f : i ⟶ j} (hf : Active f) :
    ho (S.secondGrPointing.pointedFiltered.map (p.active hf)) ≫ (componentIso a b j).hom =
      (componentIso a b i).hom ≫ ho (T.secondGrPointing.pointedFiltered.map (q.active hf)) := by
  rw [← cancel_mono (b.gradedComparison.app j), assoc, componentIso_comp, legEquiv_natural _ hf,
      assoc,
    legEquiv_natural _ hf, ← assoc, componentIso_comp]

lemma componentComparison_gradedComparison (i : I) :
    PointedCat.homotopical_weightZero.map (b.gradedComparison.app i) ≫ componentComparison A i =
      componentComparison T (v.obj i) := by
  rw [← b.componentComparison_legEquiv, RestrictionIso.app_endomorphisms]
  change componentComparison T _ ≫ derivedEval i ((z.pull q).derivedEnd (z.pull q) (𝟙 _)) = _
  rw [Pointing.derivedEnd_id, HoAction.id]
  exact comp_id _

lemma componentIso_compatibility (i : I) :
    PointedCat.homotopical_weightZero.map (componentIso a b i).hom ≫ componentComparison T
      (v.obj i) =
      componentComparison S (u.obj i) ≫ changeBasis y z r.arrow i := by
  rw [← componentComparison_gradedComparison b i, ← assoc, ← Homotopical.map_comp, componentIso_comp,
    ← a.componentComparison_legEquiv, RestrictionIso.app_endomorphisms]

def comparisonLift (h : SegalComparison T) :
    ComparisonLift p q S z (changeBasis y z r.arrow) where
  span := h.span
  segal₁ := h.sheet₁
  segal₂ := h.sheet₂
  totalIso := h.totalIso
  componentIso := componentIso a b
  step hf := by rw [h.secondGraded_map]; exact componentIso_step a b hf
  compatibility i := by rw [← h.componentComparison_eq_comp]; exact componentIso_compatibility a b i

end

structure LiftedComparison (p : PreservesCuts u) (q : PreservesCuts v) (S : MarkedSpan y)
    (z : Pointing Z) (c : DerivedHom (p.pullObj Y) (q.pullObj Z)) where
  between : MarkedSpan (z.pull q)
  lift : MarkedSpan z
  iso : IsIso c
  chosenSeams : CompatibleMap (p := p)
    (letI := iso; { arrow := c }) between S
  second : CompatibleMap (RestrictionIso.refl q Z) between lift
  segalComparison : SegalComparison lift

abbrev LiftedComparison.comparisonLift {c} {S : MarkedSpan y} (d : LiftedComparison p q S z c) :
    ComparisonLift p q S z (changeBasis y z c) :=
  Transport.comparisonLift d.chosenSeams d.second d.segalComparison

theorem span {S : MarkedSpan y} (h : SegalComparison S)
    (w : Chain DGCat q) (g : Chain (FilteredCat .graded) q)
    (h1 : CoveredDiagrams p q S.first) (h2 : CoveredDiagrams p q S.second)
    (t : PreservesSlots v) (e : Function.Surjective v.obj)
    (z : Pointing Z) (c : DerivedHom (p.pullObj Y) (q.pullObj Z)) (k : IsIso c) :
    Nonempty (LiftedComparison p q S z c) := by
  obtain ⟨A, T, ⟨a⟩, ⟨b⟩⟩ :=
    both S w g h1 h2 (z.pull q) z { arrow := c } (RestrictionIso.refl q Z)
  exact ⟨⟨A, T, k, a, b, b.target_regular t e (a.segalComparison h)⟩⟩

end Charge.CollarCoefficients.Transport

namespace Charge.CollarCoefficients.Transport
open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG Holonomy OAI.CategoryTheory.FilteredDG
open OAI.CategoryTheory.FilteredDG.FilteredCat OAI.CategoryTheory.DG.SplitDiagram
attribute [local instance] DGCat.relativeDK

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  [HasProjections I] [HasProjections J] [HasProjections K]

section
variable {m : SplitPrismAction I} {u : I ⥤ J} {v : I ⥤ K}
  (C : Type*) [Category* C] [Relative C] [MonoidalCategory C] [SymmetricCategory C]

structure CoversDiagrams (m : SplitPrismAction I) (q : PreservesCuts v) : Prop where
  chain : Chain C q
  covers (A : SplitDiagram I C) (h : m.activeCat.IsLocal A.activeCat) :
    ∃ D : SplitDiagram K C, Nonempty (RestrictionIso q A D)

def LiftsSpans : Prop :=
  ∀ {I K : Type} [SmallCategory I] [SmallCategory K] [HasProjections I] [HasProjections K]
    {m : SplitPrismAction I} {v : I ⥤ K}
    (e : LocalDescent m (SplitPrismAction.constant _) v),
      CoversDiagrams C m e.preservesSlots.toPreservesCuts

variable {C}

lemma CoversDiagrams.coveredDiagrams {p : PreservesCuts u} {q : PreservesCuts v}
    (k : CoversDiagrams C m q)
    {B : SplitDiagram J C} (h : m.activeCat.IsLocal (p.pullObj B).activeCat) :
    CoveredDiagrams p q B :=
  let ⟨D, a⟩ := k.covers _ h
  ⟨_, D, ⟨RestrictionIso.refl p B⟩, a⟩

variable [PointwiseConservative C] [ExtendsLeft C] [Finality C] [Saturated C]
  {q : PreservesCuts v}

variable (l : PrismExtension C q (SplitPrismAction.constant _).activeCat)

abbrev comparisonCover : DerivedAdjunction (q.pull C) where
  extend := l.E
  Q := l.Q
  R := l.R
  q := l.replacementMap
  r := l.η
  unit := l.unitLeg
  counit := l.counitLeg
  natural := l.compat
  restriction_derives := q.homotopical_pull C
  extension_derives := l.homotopical_E
  Q_derives := l.homotopical_Q
  R_derives := l.homotopical_R
  q_weakEquivalence := l.weakEq_replacementMap

include l in
lemma coversDiagrams
    (d : LocalDiagramEquiv C m.activeCat.entries (SplitPrismAction.constant _).activeCat.entries
        q.activeCat) :
    CoversDiagrams C m q where
  chain := fun {B B'} =>
    (comparisonCover l).bijective (x := B) (y := B')
      (l.weakEq_counitLeg d (PrismAction.isLocal_trivialAction _))
      ((l.weakEq_eta_iff _).mpr (PrismAction.isLocal_trivialAction _))
  covers A h := by
    have : IsIso (l.arrow A) := by
      have := (l.weakEq_unitLeg d h.inverts).isIso
      unfold PrismExtension.arrow
      infer_instance
    exact ⟨_, ⟨{arrow := inv (l.arrow A)}⟩⟩

end

open Limits in
lemma liftsSpans (C : Type*) [Category* C] [Relative C] [MonoidalCategory C] [SymmetricCategory C]
    [HasCofFactorization C] [HasColimitsOfSize.{0, 0} C] [CofCategory C] [CofibrantUnit C]
    [Finality C] [HasLimitsOfSize.{0, 0} C] [MatchingAcyclicity C] [LeftProper C]
      [HasPresheafModels C] :
    LiftsSpans C :=
  fun e => coversDiagrams e.derivedReflection e.localDiagramEquiv_activeCat

lemma actual : LiftsSpans DGCat := liftsSpans DGCat

lemma filtered_liftsSpans (c : GradingBounds) : LiftsSpans (FilteredCat c) := liftsSpans _

variable [HasInitialNullary I] [HasInitialNullary K]
  {A : Atlas} [HasInitialNullary (AtlasContexts A)]
  {u : I ⥤ AtlasContexts A} {v : I ⥤ K}
  {p : PreservesCuts u} {q : PreservesCuts v}
  {m : SplitPrismAction I}
  {Y : SplitDiagram (AtlasContexts A) DGCat} {Z : SplitDiagram K DGCat} {y : Pointing Y}

theorem nonempty_liftedComparison
    (e : LocalDescent m (SplitPrismAction.constant _) v)
    (s : m.activeCat.Commutes (contextEnvironment A) p.activeCat)
    (l : FilteredComparison y)
    (z : Pointing Z)
    (c : DerivedHom (p.pullObj Y) (q.pullObj Z))
    (h : IsIso c) :
    Nonempty (LiftedComparison p q (markedSpan l) z c) :=
  span (segalComparison l)
    (actual e).chain ((filtered_liftsSpans _) e).chain
    (((filtered_liftsSpans _) e).coveredDiagrams (l.first_stable.satisfiesLocalCondition.res s))
    (((filtered_liftsSpans _) e).coveredDiagrams (l.second_stable.satisfiesLocalCondition.res s))
    e.preservesSlots e.surj z c h

end Charge.CollarCoefficients.Transport

end

end OAI.Geometry.ExoticSphere
