import OAI.CategoryTheory.FilteredDG.WeightEstimates
import OAI.Geometry.ExoticSphere.BigradedTrace.ChartTransport
import OAI.Geometry.ExoticSphere.Jet.CommutativeDiagonal
import OAI.Geometry.ExoticSphere.Jet.FilteredEstimate

/-!
Tensoring the Day comparisons for the three handles preserves the values of the individual boundary
parameters.
-/

/-! Package a `OAI.CategoryTheory.FilteredDG` comparison on isomorphic copies of both its
classical and actual bases (`FilteredChart`). -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Jet.Handles.FilteredEstimate
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG JetBounds JetCharts
  OAI.CategoryTheory.BigradedDG.Morita.CentralFractions
  OAI.CategoryTheory.BigradedDG.Morita.TensorFractions BigradedTrace
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DerivedBimodule OAI.CategoryTheory.FilteredDG
open _root_.CategoryTheory MonoidalCategory Category

attribute [local irreducible] Morita.QuasiFunctor.compose Morita.tensorMapFamily Morita.includeLeft
  Morita.includeRight

variable {A B C D : Morita.DGAlgebra} {S : Set (Morita.AlgebraCohomology A)}
  {T : Set (Morita.AlgebraCohomology C)}

structure FilteredChart (A B : Morita.DGAlgebra) (S : Set (Morita.AlgebraCohomology A)) where
  filtration : ComparisonData Unit
  classicalEquiv : Ho.of A ≅ Ho.of filtration.gradedAlgebra
  realizedEquiv : Ho.of filtration.totalAlgebra ≅ Ho.of B
  layer_bounds : WeightEstimates filtration.secondGraded (cohomologyMap classicalEquiv.hom '' S)
  centralEven : ∀ x ∈ S, CentralAntidiagonal x
  symmetricLayers : AdmitsCommutativeModel filtration.secondGraded

namespace FilteredChart

variable (R : FilteredChart A B S) (U : FilteredChart C D T)

abbrev comparisonMap : DerivedHom A B :=
  R.classicalEquiv.hom ≫ R.filtration.algebraComparison ≫ R.realizedEquiv.hom

lemma ore :
    Morita.OreSystem (Morita.generatedFamilies (cohomologyMap R.classicalEquiv.hom '' S)) := by
  apply centralAntidiagonal_ore
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨⟨n, gr⟩, comm⟩ := R.centralEven x hx
  refine ⟨⟨n, ?_⟩, fun y => ?_⟩
  · unfold cohomologyMap
    rw [← (Represents.representative R.classicalEquiv.hom).ring]
    exact Morita.JetEvaluation.map_degree _ _ gr
  · have eq : cohomologyMap R.classicalEquiv.hom (cohomologyMap R.classicalEquiv.inv y) = y := by
      rw [← cohomologyMap_comp, Iso.inv_hom_id, cohomologyMap_id]
    conv => rhs; rw [← eq]
    exact (comm _).map _

include R U in
lemma centralEven_factors : ∀ z ∈ factors S T, CentralAntidiagonal z := by
  rintro z (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
  · exact (R.centralEven x hx).includeLeft _
  · exact (U.centralEven x hx).includeRight _

lemma cohomologyMap_tensor (f : DerivedHom A B) (g : DerivedHom C D) :
    cohomologyMap (DerivedHom.tensor f g) '' factors S T =
      factors (cohomologyMap f '' S) (cohomologyMap g '' T) := by
  rw [factors, factors, Set.image_union]
  simp only [Set.image_image, cohomologyMap_first, cohomologyMap_last]

open OAI.CategoryTheory.FilteredDG.IndexedFiltered Functor.LaxMonoidal Functor.Monoidal

variable [HasCofModel (PointedCat .bigraded)]

lemma pair (localization : Morita.FractionCalculus)
    (w : ComparisonData Unit)
    (a : Ho.of (R.filtration.secondGraded ⊗ U.filtration.secondGraded) ≅ Ho.of w.secondGraded)
    (g : Ho.of (R.filtration.totalAlgebra ⊗ U.filtration.totalAlgebra) ≅ Ho.of w.totalAlgebra)
    (comm : ho (μ PointedCat.weightZero R.filtration.secondGraded U.filtration.secondGraded) ≫
      PointedCat.homotopical_weightZero.map a.hom ≫ w.algebraComparison =
        DerivedHom.tensor R.filtration.algebraComparison U.filtration.algebraComparison ≫ g.hom) :
    ∃ v : FilteredChart (A ▪ C) (B ▪ D) (factors S T),
      v.comparisonMap = DerivedHom.tensor R.comparisonMap U.comparisonMap := by
  have := DerivedHom.tensor_isIso R.classicalEquiv.hom U.classicalEquiv.hom
  have := DerivedHom.tensor_isIso R.realizedEquiv.hom U.realizedEquiv.hom
  let i :=
    (localizationFunctor Morita.DGAlgebra).mapIso (μIso PointedCat.weightZero
        R.filtration.secondGraded U.filtration.secondGraded)
  let key := asIso (DerivedHom.tensor R.classicalEquiv.hom U.classicalEquiv.hom) ≪≫
    i ≪≫ PointedCat.homotopical_weightZero.lift.mapIso a
  let page := g.symm ≪≫ asIso (DerivedHom.tensor R.realizedEquiv.hom U.realizedEquiv.hom)
  have money : WeightEstimates w.secondGraded (cohomologyMap key.hom '' factors S T) := by
    have fees :=
      (WeightEstimates.tensor localization R.ore U.ore R.layer_bounds U.layer_bounds).via a
    rw [← cohomologyMap_tensor] at fees
    change WeightEstimates w.secondGraded (cohomologyMap
        (PointedCat.homotopical_weightZero.map a.hom) ''
      (cohomologyMap i.hom '' (cohomologyMap _ '' _))) at fees
    simp only [Set.image_image, ← cohomologyMap_comp] at fees
    rw [assoc] at fees
    exact fees
  refine ⟨⟨w, key, page, money, R.centralEven_factors U,
    symmetricLayers_iso a.symm (symmetricLayers_tensor R.symmetricLayers U.symmetricLayers)⟩, ?_⟩
  change (DerivedHom.tensor R.classicalEquiv.hom U.classicalEquiv.hom ≫
      ho (μ PointedCat.weightZero R.filtration.secondGraded U.filtration.secondGraded) ≫
      PointedCat.homotopical_weightZero.map a.hom) ≫ w.algebraComparison ≫
      g.inv ≫ DerivedHom.tensor R.realizedEquiv.hom U.realizedEquiv.hom = _
  rw [assoc, assoc (ho _), ← assoc (PointedCat.homotopical_weightZero.map _), ← assoc (ho _), comm,
    assoc, Iso.hom_inv_id_assoc, ← DerivedHom.tensor_comp, ← DerivedHom.tensor_comp]

lemma tensor (localization : Morita.FractionCalculus) :
    ∃ v : FilteredChart (A ▪ C) (B ▪ D) (factors S T),
      v.comparisonMap = DerivedHom.tensor R.comparisonMap U.comparisonMap := by
  apply R.pair U localization (R.filtration.tensor U.filtration)
    ((localizationFunctor _).mapIso (μIso secondGr R.filtration.second U.filtration.second))
    ((localizationFunctor _).mapIso (μIso PointedCat.total R.filtration.first U.filtration.first))
  change ho _ ≫ PointedCat.homotopical_weightZero.map
    (ho (μ secondGr R.filtration.second U.filtration.second)) ≫ _ = _
  rw [Homotopical.map_ho, ← assoc, ← ho_comp]
  exact R.filtration.tensor_algebraComparison U.filtration

lemma unit : Nonempty (FilteredChart Morita.scalarAlgebra Morita.scalarAlgebra ∅) := by
  let w := ComparisonData.unit Unit
  let i : Ho.of (𝟙_ (PointedCat .bigraded)) ≅ Ho.of w.secondGraded :=
    (localizationFunctor _).mapIso (εIso secondGr)
  let key :=
    ((localizationFunctor Morita.DGAlgebra).mapIso
        (εIso (PointedCat.weightZero (c := .bigraded)))) ≪≫
    PointedCat.homotopical_weightZero.lift.mapIso i
  let page :=
    ((localizationFunctor Morita.DGAlgebra).mapIso (εIso (PointedCat.total (c := .filtered)))).symm
  refine ⟨⟨w, key, page, ?_, fun _ h => h.elim, symmetricLayers_iso i.symm symmetricLayers_unit⟩⟩
  simpa only [Set.image_empty] using (WeightEstimates.unit ∅).via i

lemma list_tensor (localization : Morita.FractionCalculus)
    {I : Type} {a b : I → Morita.DGAlgebra} {s : ∀ i, Set (Morita.AlgebraCohomology (a i))}
    (x : ∀ i, FilteredChart (a i) (b i) (s i)) (l : List I) (nd : l.Nodup) :
    ∃ v : FilteredChart (Morita.tensorList a l) (Morita.tensorList b l) (listDenominators s l),
      ∀ i h z, cohomologyMap v.comparisonMap ((Morita.includeFactorList a i l h).ring z) =
        (Morita.includeFactorList b i l h).ring (cohomologyMap (x i).comparisonMap z) := by
  induction l with
  | nil =>
    rw [show listDenominators s [] = ∅ by
      ext; constructor
      · rintro ⟨_, h, _⟩; simp at h
      · simp]
    exact ⟨FilteredChart.unit.some, fun i h => by simp at h⟩
  | cons j l ih =>
    obtain ⟨hj, nd⟩ := List.nodup_cons.mp nd
    obtain ⟨u, pu⟩ := ih nd
    rw [factorDenominators_cons s hj]
    obtain ⟨v, hv⟩ := (x j).tensor u localization
    refine ⟨v, fun i h z => ?_⟩
    rw [hv]
    by_cases e : i = j
    · subst j
      rw [includeFactor_head, includeFactor_head]
      exact cohomologyMap_first _ _ _
    · have hi := (List.mem_cons.mp h).resolve_left e
      rw [includeFactor_tail e h hi, includeFactor_tail e h hi, Morita.comp_algebraMap,
          Morita.comp_algebraMap, ← pu]
      exact cohomologyMap_last _ _ _

lemma finite_tensor (localization : Morita.FractionCalculus)
    {I : Type} [Fintype I] {a b : I → Morita.DGAlgebra} {s : ∀ i,
        Set (Morita.AlgebraCohomology (a i))}
    (x : ∀ i, FilteredChart (a i) (b i) (s i)) (e : Ho.of (Morita.tensorFamily b) ≅ Ho.of B) :
    ∃ v : FilteredChart (Morita.tensorFamily a) B (Morita.TensorFractions.factorDenominators s),
      ∀ i z, cohomologyMap v.comparisonMap ((Morita.includeFactor a i).ring z) =
        cohomologyMap e.hom ((Morita.includeFactor b i).ring
            (cohomologyMap (x i).comparisonMap z)) := by
  have eq :
      Morita.TensorFractions.factorDenominators s = listDenominators s Finset.univ.toList := by
    ext; constructor
    · rintro ⟨i, h⟩; exact ⟨i, by simp, h⟩
    · rintro ⟨i, _hi, h⟩; exact ⟨i, h⟩
  rw [eq]
  obtain ⟨v, h⟩ := list_tensor localization x _ (Finset.nodup_toList Finset.univ)
  refine ⟨{ v with realizedEquiv := v.realizedEquiv ≪≫ e }, fun i z => ?_⟩
  change cohomologyMap (v.classicalEquiv.hom ≫ v.filtration.algebraComparison ≫
      v.realizedEquiv.hom ≫ e.hom) _ = _
  rw [← assoc v.filtration.algebraComparison, ← assoc, cohomologyMap_comp]
  exact congrArg _ (h i (by simp) z)

end FilteredChart

attribute [local irreducible] Morita.tensorFamily Morita.includeFactor

lemma nonnegative_along (f : DerivedHom A B) [IsIso f] (h : Nonnegative A) : Nonnegative B :=
  (Morita.ConeBound.of_bij ((Represents.representative f).qff () ())).vanishesBelow h

variable {c : SurfaceAlgebras} {a : c.Layers}

lemma handle_layer_bound (sound : c.Compatible) (bright : a.WeightBounds)
    (r : ComparisonData Unit) (b : LayerChart a .handle r.secondGraded) :
    WeightEstimates r.secondGraded (cohomologyMap b.base.hom '' c.algebraDenominators .handle
        false) := by
  have cw (p n d) (h : layerBound p n d) :
      BoundedModule (PointedCat.weightModule r.secondGraded (p+1, n))
        (cohomologyMap b.base.hom '' c.algebraDenominators .handle false) d := by
    have cs : BoundedModule (a.edge .handle p n) (c.algebraDenominators .handle false) d :=
      ⟨bright.degree_bounds _ _ _ _ h, bright.tensor_bounds _ _ _ _ h⟩
    exact cs.via b.base.hom (b.edge_columnClass p n)
  exact ⟨r.grVerticallyAcyclic, nonnegative_along b.base.hom (sound.depth _),
    fun _ _ _ h => (cw _ _ _ h).lower, fun _ _ _ h => (cw _ _ _ h).tensorBound⟩

def handleChart (sound : c.Compatible) (bright : a.WeightBounds) (s : HandleCharts a B)
    (i : Fin 3) :
    FilteredChart (c.algebra .handle) (s.surface i).totalAlgebra
      (c.algebraDenominators .handle false) :=
  ⟨s.surface i, (s.layerChart i).base, Iso.refl _, handle_layer_bound sound bright _ _,
    AnnularComparison.allowedDenominators_dew sound _ _, s.admitsCommutativeModel i⟩

/-- The three handles together, with identified bases and raw leg values. -/
lemma exists_triple_chart [HasCofModel (PointedCat .bigraded)]
    (localization : Morita.FractionCalculus)
    (sound : c.Compatible) (bright : a.WeightBounds) (s : HandleCharts a B) :
    ∃ v : FilteredChart (handleTensor c) B (handleDenominators c),
      ∀ k l n, cohomologyMap v.comparisonMap (legJet c k l n) = s.jetCoeff k l n := by
  obtain ⟨v, h⟩ := FilteredChart.finite_tensor localization (handleChart sound bright s) s.page
  refine ⟨v, fun k l n => ?_⟩
  have eq : (handleChart sound bright s k).comparisonMap =
      (s.layerChart k).base.hom ≫ (s.surface k).algebraComparison := by
    change _ ≫ _ ≫ 𝟙 _ = _
    rw [comp_id]
    rfl
  apply (h k ((c.legSeries .handle l).coefficient n)).trans
  rw [eq, cohomologyMap_comp]
  rfl

lemma lower_filtration {T : Morita.LeftModule A} (v : Morita.SequentialFiltration T)
    (low : ∀ n, (v.layer n).VanishesBelow 0) : T.VanishesBelow 0 := by
  have layer (n) : (Morita.unitBimodule A ⊚ v.layer n).VanishesBelow 0 :=
    (pre_lower (A.unit ())).mpr (low n)
  exact (pre_lower (A.unit ())).mp
    (fun _ _ => (v.gap () (fun i => layer (i+1))).vanishesBelow (layer 0 () ()))

lemma lower_filteredBound {P Q : Morita.PointedLeftModule A ()} (v : Morita.PointedFiltration P Q)
    (d : P.bimodule.VanishesBelow 0)
    (low : ∀ p n, (v.layer p n).VanishesBelow 0) : Q.bimodule.VanishesBelow 0 := by
  apply lower_filtration v.toSequentialFiltration
  rintro (_|p)
  · exact d.equiv v.initialEquivalence
  · exact lower_filtration (v.layerFiltration p) (low p)

lemma lower_filtered {P : Morita.PointedLeftModule A ()} {y : MarkedClass A Morita.scalarAlgebra}
    {edge}
    (r : MarkedClass.HasRefinement P.toPointedAlgebraHom y edge)
    (d : P.bimodule.VanishesBelow 0) (low : ∀ p n, (edge p n).LowerBound 0) :
    y.LowerBound 0 := by
  induction y using MarkedClass.ind with | mk Q =>
  obtain ⟨v, h⟩ := r.refinementData
  apply MarkedClass.lowerBound_iff.mpr
  apply lower_filteredBound v d
  intro p n
  rw [← MarkedClass.lowerBound_zero, h]
  exact low p n

lemma runs_lower (f : DerivedHom A B) (Q : Morita.PointedLeftModule B ()) :
    (DerivedBimodule.graphClass f ⋈ₘ Q.toPointedAlgebraHom).LowerBound 0 ↔
      Q.bimodule.VanishesBelow 0 := by
  rw [DerivedBimodule.graphClass, ← MarkedClass.comp_eq, MarkedClass.lowerBound_iff]
  exact pre_lower (representative f)

lemma filtration_nonnegative {layers : ℕ → ℕ → Morita.LeftModule A}
    (f : DerivedHom A B) (d : Nonnegative A)
    (post : MarkedClass.HasRefinement (Morita.pointedCorepresentable A ()).toPointedAlgebraHom
      (DerivedBimodule.graphClass f ⋈ₘ (Morita.pointedCorepresentable B ()).toPointedAlgebraHom)
      (fun p n => (layers p n).zeroMark))
    (fees : ∀ p n, (layers p n).VanishesBelow 0) :
    Nonnegative B :=
  (runs_lower f (Morita.pointedCorepresentable B ())).mp
    (lower_filtered post (fun _ _ => d) (fun p n => MarkedClass.lowerBound_zero.mpr (fees p n))) ()
      ()

namespace FilteredChart

variable (v : FilteredChart A B S)

include v in
lemma classic : Nonnegative A :=
  nonnegative_along v.classicalEquiv.inv v.layer_bounds.vanishesBelow

include v in
lemma actual [HasCofModel (PointedCat .graded)] : Nonnegative B := by
  refine nonnegative_along v.realizedEquiv.hom (filtration_nonnegative
    (layers := fun p n => PointedCat.weightModule v.filtration.secondGraded (p+1, n))
    v.filtration.algebraComparison v.layer_bounds.vanishesBelow v.filtration.columnClass_hasRefinement ?_)
  exact fun p n => v.layer_bounds.lowerBounds p n 0 (fun h => by omega)

/-! ## Copying the layers onto the given classical base -/

abbrev layerModule (p n : ℕ) : Morita.LeftModule A :=
  (representative v.classicalEquiv.hom).bimodule ⊚ PointedCat.weightModule v.filtration.secondGraded
    (p+1, n)

lemma layer_eq (p n) :
    DerivedBimodule.graphClass v.classicalEquiv.hom ⋈ₘ PointedCat.columnClass
      v.filtration.secondGraded (p+1, n) = (v.layerModule p n).zeroMark := by
  rw [DerivedBimodule.graphClass, PointedCat.columnClass, Morita.Bimodule.zeroMark,
      ← MarkedClass.comp_eq]
  apply MarkedClass.eq_of
  refine ⟨Morita.Zigzag.refl _, ?_⟩
  rw [Morita.Zigzag.refl_cohomMap]
  exact map_zero _

lemma transport_bound (p n d) (h : layerBound p n d) :
    TensorBound S (v.layerModule p n) d := by
  have t := v.layer_bounds.tensorBounds p n d h
  have e :
      DerivedBimodule.adjointClass v.classicalEquiv.inv ⋈ₘ PointedCat.columnClass
        v.filtration.secondGraded (p+1, n) =
      (v.layerModule p n).zeroMark := by
    rw [iso_adjointClass, IsIso.Iso.inv_inv, layer_eq]
  have out := t.returns (Represents.representative v.classicalEquiv.inv) e
  have back :
      (representative v.classicalEquiv.inv).ring '' (cohomologyMap v.classicalEquiv.hom '' S) = S := by
    rw [(Represents.representative v.classicalEquiv.inv).ring, Set.image_image]
    change (fun x => cohomologyMap v.classicalEquiv.inv (cohomologyMap v.classicalEquiv.hom x)) ''
      S = S
    simp only [← cohomologyMap_comp, Iso.hom_inv_id, cohomologyMap_id]
    exact Set.image_id _
  rwa [back] at out

open Charge.Diagonal
variable (d : DiagonalFactorization v.filtration.secondGraded v.classicalEquiv.hom)

lemma comparison [HasCofModel (PointedCat .graded)] :
    MarkedClass.HasRefinement (DerivedBimodule.graphClass d.μ ⋈ₘ free A)
      (DerivedBimodule.graphClass (env v.comparisonMap) ⋈ₘ diagonalClass B)
      (fun p n => DerivedBimodule.graphClass d.μ ⋈ₘ (v.layerModule p n).zeroMark) := by
  have actual :
      DerivedBimodule.graphClass (env v.comparisonMap) ⋈ₘ diagonalClass B =
        DerivedBimodule.graphClass (env v.classicalEquiv.hom) ⋈ₘ DerivedBimodule.graphClass (env v.filtration.algebraComparison) ⋈ₘ diagonalClass v.filtration.totalAlgebra := by
    rw [diagonalClass_iso v.realizedEquiv.hom, comparisonMap, env_comp, env_comp,
      DerivedBimodule.graphClass_comp, DerivedBimodule.graphClass_comp, MarkedClass.assoc, MarkedClass.assoc]
  have rise :=
    v.filtration.diagonal_hasRefinement.prepend (DerivedBimodule.graphClass
        (env v.classicalEquiv.hom))
  rw [d.point, DerivedBimodule.graphClass_comp, MarkedClass.assoc,
    ← principal_iso v.classicalEquiv.hom] at rise
  simp only [d.layer, DerivedBimodule.graphClass_comp, MarkedClass.assoc] at rise
  simp only [actual, ← layer_eq]
  exact rise

end FilteredChart

open Charge.Diagonal

lemma enveloping_side (f : DerivedHom A B) (i x) :
    cohomologyMap (env f) (side i x) = side i (cohomologyMap f x) := by
  unfold side
  split
  · exact enveloping_last _ _
  · exact enveloping_first _ _

lemma exists_filtered_comparison [HasCofModel (PointedCat .graded)]
    [HasCofModel (PointedCat .bigraded)]
    (localization : Morita.FractionCalculus) (sound : c.Compatible) (bright : a.WeightBounds)
    (s : HandleCharts a B) :
    ∃ d : ClassicalComparison s, Nonempty (FilteredBound d) := by
  obtain ⟨v, legs⟩ := exists_triple_chart localization sound bright s
  obtain ⟨d⟩ := DiagonalFactorization.exists_symmetric_layers v.symmetricLayers v.classicalEquiv.hom
  let bd : ClassicalComparison s :=
    ⟨v.classic, v.actual, representative d.μ,
     (fun x => by rw [(Represents.representative d.μ).ring]; exact d.left x),
     (fun x => by rw [(Represents.representative d.μ).ring]; exact d.right x),
     representative (env v.comparisonMap),
     fun i k l n => by
       rw [(Represents.representative _).ring]
       exact (enveloping_side _ _ _).trans (congrArg _ (legs k l n))⟩
  exact ⟨bd, ⟨⟨v.layerModule, v.transport_bound, v.comparison d⟩⟩⟩

end Jet.Handles.FilteredEstimate

end

end OAI.Geometry.ExoticSphere
