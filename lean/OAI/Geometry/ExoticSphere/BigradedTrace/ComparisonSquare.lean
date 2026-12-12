import OAI.CategoryTheory.DG.GeneratingDenominators
import OAI.Geometry.ExoticSphere.BigradedTrace.DiagramLocalization
import OAI.Geometry.ExoticSphere.JetCharts.TensorBases

/-!
Ore localization on each side of a comparison gives a commuting square of labeled diagrams.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open JetCharts OAI.CategoryTheory.DG.DerivedBimodule

variable {A B C : Morita.DGAlgebra}

/-- Localization at `Morita.OreSystem` generators. -/
structure LocalizesAt (S : Set (Morita.AlgebraCohomology A)) (f : DerivedHom A B) : Prop where
  denominators : Morita.OreSystem (Morita.generatedFamilies S)
  localization : LocalizesAlg (algDenoms S) f

namespace LocalizesAt

variable {S : Set (Morita.AlgebraCohomology A)} {f : DerivedHom A B}

theorem gr (w : LocalizesAt S f) : HomogeneousSet S :=
  homogeneous_of_generatedFamilies w.denominators

theorem exists_of_ore (h : Morita.OreSystem (Morita.generatedFamilies S)) :
    ∃ (B : Morita.DGAlgebra) (f : DerivedHom A B), LocalizesAt S f := by
  obtain ⟨B, f, hf⟩ := (algDenoms S).exists_localizes
  exact ⟨B, ho f, h, hf⟩

theorem denominators_eq_uniform (h : Morita.OreSystem (Morita.constantFamilies S)) :
    Morita.generatedFamilies S = Morita.constantFamilies S := by
  unfold Morita.generatedFamilies
  congr 1
  refine Set.Subset.antisymm ?_ Submonoid.subset_closure
  intro s hs
  induction hs using Submonoid.closure_induction with
  | mem _ hx => exact hx
  | one => exact h.one_mem
  | mul x y _ _ hx hy => exact h.mul_mem (s := fun _ => x) (t := fun _ => y) hx hy

variable [HasOreLocalization]

variable {F : Morita.AlgebraMorphism A B}

theorem spec (w : LocalizesAt S f) (h : Represents f F) :
    Morita.IsLocalization (Morita.generatedFamilies S) F :=
  (localizesAlg_algDenoms_iff w.denominators h).mp w.localization

theorem of_spec (h : Represents f F) (l : Morita.IsLocalization (Morita.generatedFamilies S) F) :
    LocalizesAt S f :=
  ⟨l.ore, (localizesAlg_algDenoms_iff l.ore h).mpr l⟩

theorem of_uniform (h : Represents f F) (l : Morita.IsLocalization (Morita.constantFamilies S) F) :
    LocalizesAt S f :=
  of_spec h ((denominators_eq_uniform l.ore).symm ▸ l)

omit [HasOreLocalization] in
private theorem ring (f : DerivedHom A B) : (representative f).ring = homologyMap f :=
  (Represents.representative f).ring

theorem localizes (w : LocalizesAt S f) : JetCharts.Localizes S (homologyMap f) := by
  rw [← ring]
  exact JetCharts.localizes (w.spec (.representative f))

theorem of_localizes (h : Morita.OreSystem (Morita.generatedFamilies S))
    (k : JetCharts.Localizes S (homologyMap f)) :
    LocalizesAt S f := by
  rw [← ring] at k
  exact of_spec (.representative f) (k.loc h)

/-- Further localization. -/
theorem localizes_comp (w : LocalizesAt S f)
    (T : Set (Morita.AlgebraCohomology A)) (h : Morita.OreSystem (Morita.generatedFamilies (S ∪ T)))
    {g : DerivedHom B C} (w' : LocalizesAt (homologyMap f '' T) g) :
    LocalizesAt (S ∪ T) (f ≫ g) := by
  apply of_localizes h
  rw [show homologyMap (f ≫ g) = (homologyMap g).comp (homologyMap f) from DFunLike.ext _ _
      (homologyMap_comp f g)]
  apply w.localizes.comp Set.subset_union_left

  apply w'.localizes.widen (Set.image_mono Set.subset_union_right)
  rintro _ ⟨x,(hx|hx),rfl⟩
  · exact (w.localizes.inv x hx).map _
  · exact w'.localizes.inv _ ⟨x, hx, rfl⟩

end LocalizesAt
end BigradedTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open Incidence SlotAction

abbrev RestrictColors (B : SignedColor → Morita.DGAlgebra) : HandleColors → Morita.DGAlgebra :=
  B ∘ HandleColors.includeColor

variable {A C E : HandleColors → Morita.DGAlgebra} {B D F : SignedColor → Morita.DGAlgebra}
variable {k : LabeledDiagram B} {l : LabeledDiagram D} {m : LabeledDiagram F}

structure ChartComparison (A : HandleColors → Morita.DGAlgebra) (k : LabeledDiagram B) where
  classic : LabeledDiagram A
  actual : LabeledDiagram (RestrictColors B)
  derivedAgreement : DerivedAgreement actual k.restrictHandles
  map : DiagramMap classic actual

abbrev ChartComparison.compare (x : ChartComparison A k) (a) := x.map.run a

theorem ChartComparison.leg (x : ChartComparison A k) (i hi j) :
    x.classic.leg i hi j ≫ x.compare (.vertex i hi) =
      x.compare .band ≫ k.leg i trivial j := by
  erw [x.map.leg, x.derivedAgreement.leg, k.handleColors_leg]

structure ComparisonSquare (t : DiagramMap k l) (x : ChartComparison A k)
    (y : ChartComparison C l) where
  left : DiagramMap x.classic y.classic
  right : DiagramMap x.actual y.actual
  comm : x.map.f ≫ right.f = left.f ≫ y.map.f
  sync (a) : right.run a = t.run (HandleColors.includeColor a)

variable {x : ChartComparison A k} {y : ChartComparison C l} {z : ChartComparison E m}
variable {t : DiagramMap k l} {u : DiagramMap l m}

abbrev ComparisonSquare.classic (p : ComparisonSquare t x y) (a) := p.left.run a

theorem ComparisonSquare.commutes (p : ComparisonSquare t x y) (a) :
    p.classic a ≫ y.compare a =
      x.compare a ≫ t.run (HandleColors.includeColor a) := by
  rw [← p.sync]
  unfold ComparisonSquare.classic ChartComparison.compare
  rw [← DiagramMap.comp_run, ← DiagramMap.comp_run,
    show x.map.comp p.right = p.left.comp y.map from DiagramMap.eq _ _ p.comm]

def ComparisonSquare.comp (p : ComparisonSquare t x y) (q : ComparisonSquare u y z) :
    ComparisonSquare (t.comp u) x z where
  left := p.left.comp q.left
  right := p.right.comp q.right
  comm := by
    dsimp only [DiagramMap.comp]
    rw [← assoc, p.comm, assoc, q.comm, assoc]
  sync a := by rw [DiagramMap.comp_run,DiagramMap.comp_run,p.sync,q.sync]

theorem ComparisonSquare.comp_classic (p : ComparisonSquare t x y) (q : ComparisonSquare u y z)
    (a) :
    (p.comp q).classic a = p.classic a ≫ q.classic a :=
  DiagramMap.comp_run ..

abbrev ChartComparison.mapDenominators (x : ChartComparison A k)
    (S : BigradedTrace.Denominators A) :
    BigradedTrace.Denominators (RestrictColors B) :=
  fun a => homologyMap (x.compare a) '' S a

structure LocalizesComparison (S : BigradedTrace.Denominators A) (p : ComparisonSquare t x y) :
    Prop where
  classic (a) : LocalizesAt (S a) (p.classic a)
  actual (a) : LocalizesAt (x.mapDenominators S a) (t.run (HandleColors.includeColor a))

variable {S : BigradedTrace.Denominators A}

theorem PreservesDegreeSets.mapDenominators (hx : PreservesDegreeSets S x.classic) :
    PreservesDegreeSets (x.mapDenominators S) x.actual where
  gr a := (hx.gr a).image _
  op {a b f} hf := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, hx.op hf hs, by
      rw [← homologyMap_comp, ← homologyMap_comp]
      simp only [ChartComparison.compare, x.map.natural hf]⟩

theorem PreservesDegreeSets.comparisonSquare (hx : PreservesDegreeSets S x.classic)
    {L : ∀ a, DerivedHom (A a) (C a)}
    (c : ∀ a, LocalizesAt (S a) (L a))
    (d : ∀ a, LocalizesAt (x.mapDenominators S a) (t.run (HandleColors.includeColor a))) :
    ∃ (y : ChartComparison C l) (p : ComparisonSquare t x y),
      LocalizesComparison S p ∧ ∀ a, p.classic a = L a := by
  have g : LocalizesPointwise (x.mapDenominators S) t.restrictHandles.run :=
    fun a => (d a).localization
  obtain ⟨j, j', q, h, h', e, r, r'⟩ :=
    x.map.realize hx hx.mapDenominators (fun a => (c a).localization) g
      (fun _ s hs => ⟨s, hs, rfl⟩)
  have re :=
    x.derivedAgreement.localizesPointwise hx.mapDenominators g h' t.restrictHandles r'
      (fun _ => rfl)
  exact ⟨⟨j, j', re, q⟩, ⟨h, h', congrArg DiagramMap.f e, r'⟩,
    ⟨fun a => show LocalizesAt _ (h.run a) from (r a).symm ▸ c a, d⟩, r⟩

end BigradedTrace

end

end OAI.Geometry.ExoticSphere
