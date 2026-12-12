import OAI.CategoryTheory.GroupoidCoefficients.BouquetInvariants
import OAI.CategoryTheory.GroupoidCoefficients.CoefficientDiagrams
import OAI.Geometry.ExoticSphere.BigradedTrace.LayerChart

/-!
Comparison of bouquet endomorphisms on the low weight spaces and compatibility with the group
action.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

section

open _root_.CategoryTheory DG FilteredDG OAI.Geometry.ExoticSphere.BigradedTrace
  OAI.Geometry.Skein.EnhancedSewing
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded

set_option backward.isDefEq.respectTransparency false

variable {P N : Type} [Group P] [Group N]
variable {S : DilationGroup P} {R : DilationGroup N} {h : PhaseMode}
variable {X Y Z : PresentedGroupoid}

lemma EquivariantDGA.commutative {I : Type} (A : LabelledDGA h I) :
    GradedCommutative A.vacuumEnd := by
  intro i j x y hx hy
  refine A.evalUnit_injective ?_
  rw [map_smul, A.evalUnit_pair, A.evalUnit_pair]
  exact A.super (A.link_evalUnit.map.preservesDegree hx) (A.link_evalUnit.map.preservesDegree hy)

lemma markedCategory_iso {I : Type} {X Y : IndexedDG I} (f : X ⟶ Y)
    [IsIso f.underlying] : IsIso f := by
  have h (i : I) : (inv f.underlying).obj (Y.markedObj i) = X.markedObj i := by
    rw [← f.preservesMarks i]
    exact congrArg (fun g : X.cat ⟶ X.cat => g.obj (X.markedObj i)) (IsIso.hom_inv_id f.underlying)
  exact ⟨⟨_, h⟩, IndexedDG.ext (IsIso.hom_inv_id f.underlying), IndexedDG.ext
      (IsIso.inv_hom_id f.underlying)⟩

namespace CoefficientSystem

variable (O : GroupoidCoefficients.CoefficientSystem S) (B : GroupSplitting h S R)

def basedCategory (X : PresentedGroupoid) : PointedCat .bigraded :=
  ⟨O.filteredCategory B X, fun _ => LabelledWord.empty⟩

theorem commutative (X : PresentedGroupoid) : AdmitsCommutativeModel (O.basedCategory B X) :=
  ⟨_, ⟨.refl _⟩, (O.groupoidSystem.ceAlgebra B X).commutative⟩

def mapBased (F : X.V ⥤ Y.V) : O.basedCategory B X ⟶ O.basedCategory B Y :=
  ⟨O.mapFiltered B F, (O.groupoidSystem.mapCategoryMarkedCategory B F).preservesMarks⟩

lemma mapBased_comp (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V) :
    O.mapBased B (F ⋙ G) = O.mapBased B F ≫ O.mapBased B G :=
  IndexedFiltered.ext (O.mapFiltered_comp B F G)

lemma mapBased_weakEquiv (σ : O.groupoidSystem.FullyFaithfulOnEquivalences B) (F : X.V ⥤ Y.V)
    [F.IsEquivalence] :
    WeakEq (O.mapBased B F) :=
  (IndexedFiltered.weakEq_trivialFiltration (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (O.mapBased B F)).mpr
    (IndexedDG.weakEq_markedSubcat.mpr (fun _ _ => σ F _ _))

lemma mapBased_equal (σ : O.groupoidSystem.FullyFaithfulOnEquivalences B) {F G : X.V ⥤ Y.V}
    (η : F ⟶ G) :
    ho (O.mapBased B F) = ho (O.mapBased B G) :=
  GroupoidCylinder.equal (fun X => Ho.of (O.basedCategory B X)) (fun F => ho (O.mapBased B F))
    (by intros; rw [mapBased_comp, ho_comp])
    (fun X => (O.mapBased_weakEquiv B σ (GroupoidCylinder.projection X)).isIso) η

def baseMapMarkedCategory (X : PresentedGroupoid) :
    (functionSystem S).markedCategory B X ⟶ IndexedFiltered.weightZero.obj (O.basedCategory B X) :=
  ⟨O.baseMap B X, (O.includeFunctions.enterMarkedCategory (.id B) X).preservesMarks⟩

instance (X : PresentedGroupoid) : IsIso (O.baseMapMarkedCategory B X) :=
  have : IsIso (O.baseMapMarkedCategory B X).underlying := O.baseMap_iso B X
  markedCategory_iso _

def toUnderlying (X : PresentedGroupoid) :
    functionAlgebra B X ⟶ PointedCat.weightZero.obj (O.basedCategory B X) :=
  IndexedDG.endAlgebra.map (O.baseMapMarkedCategory B X)

instance (X : PresentedGroupoid) : IsIso (O.toUnderlying B X) :=
  inferInstanceAs (IsIso (IndexedDG.endAlgebra.map (O.baseMapMarkedCategory B X)))

private lemma map_square {W X Y Z : IndexedDG Unit}
    (a : W ⟶ X) (b : X ⟶ Y)
    (c : W ⟶ Z) (d : Z ⟶ Y)
    (p : a.underlying ≫ b.underlying = c.underlying ≫ d.underlying) :
    IndexedDG.endAlgebra.map a ≫ IndexedDG.endAlgebra.map b =
      IndexedDG.endAlgebra.map c ≫ IndexedDG.endAlgebra.map d := by
  rw [← IndexedDG.endAlgebra.map_comp, ← IndexedDG.endAlgebra.map_comp]
  exact congrArg _ (IndexedDG.ext p)

lemma cap_square (F : X.V ⥤ Y.V) :
    O.toUnderlying B X ≫ PointedCat.weightZero.map (O.mapBased B F) =
      FunctionAlgebra.send B F ≫ O.toUnderlying B Y :=
  map_square (O.baseMapMarkedCategory B X) (IndexedFiltered.weightZero.map (O.mapBased B F))
    ((functionSystem S).mapCategoryMarkedCategory B F) (O.baseMapMarkedCategory B Y)
    (O.baseMap_square B F)

lemma cap_includeFunctions (X : PresentedGroupoid) :
    O.toUnderlying B X ≫ IndexedDG.endAlgebra.map ((IndexedFiltered.subcategoryIncl
          (.weightZero _)).app (O.basedCategory B X)) =
      O.includeFunctions.enterVacuumEnd (.id B) X :=
  (IndexedDG.endAlgebra.map_comp (O.baseMapMarkedCategory B X)
    ((IndexedFiltered.subcategoryIncl (.weightZero _)).app (O.basedCategory B X))).symm

end CoefficientSystem

open OAI.Geometry.ExoticSphere.JetCharts

abbrev boundaryLoopMap (i : Legs .pants) :
    (surfaceBouquet .annulus).V ⥤ (surfaceBouquet .pants).V :=
  substitution (boundaryWord .pants i)

structure BouquetComparison (O : GroupoidCoefficients.CoefficientSystem GL2Jet.dilationGroup)
    (a : surfaceAlgebras.Layers) where
  mapLayer (s : Surface) (p n : ℕ) :
    a.layerRep s p n ⟶
      (PointedCat.weightModules (p+1, n)).obj (O.basedCategory jetGroupSplitting (surfaceBouquet s))
  weakEquiv (s p n) : WeakEq (mapLayer s p n)
  base_eq (s p n) : DerivedBimodule.AlgebraModule.algebra.map (mapLayer s p n) =
    (BouquetVacuum.surfaceBouquetIso s).hom ≫ O.toUnderlying jetGroupSplitting (surfaceBouquet s)
  boundarySquare (i : Legs .pants) :
    CommSq (mapLayer .annulus 0 2) (a.ray i)
      ((PointedCat.weightModules (1, 2)).map (O.mapBased jetGroupSplitting (boundaryLoopMap i))) (mapLayer .pants 0 2)

namespace BouquetComparison

variable {O : GroupoidCoefficients.CoefficientSystem GL2Jet.dilationGroup}
  {a : surfaceAlgebras.Layers}
variable (P : BouquetComparison O a) (σ : O.groupoidSystem.FullyFaithfulOnEquivalences
    jetGroupSplitting)

def bouquetIdentification (s : Surface) :
    LayerChart a s (O.basedCategory jetGroupSplitting (surfaceBouquet s)) where
  base :=
    (WeakEq.iso ((BouquetVacuum.surfaceBouquetIso s).hom ≫ O.toUnderlying jetGroupSplitting (surfaceBouquet s))).isoHo
  layer p n := (P.weakEquiv s p n).isoHo
  agrees_on_base p n := by
    rw [WeakEq.isoHo_hom, DerivedBimodule.AlgebraModule.homotopical_algebra.map_ho, P.base_eq]
    rfl

variable {s : Surface}

def weightIdentification (u : LoopBasis s X.V) :
    LayerChart a s (O.basedCategory jetGroupSplitting X) :=
  (P.bouquetIdentification s).transport (O.mapBased_weakEquiv jetGroupSplitting σ
      u.basisFunctor).isoHo

private lemma slide_base {A B : PointedCat .bigraded}
    (b : LayerChart a s A) (e : Ho.of A ≅ Ho.of B) :
    (b.transport e).base.hom = b.base.hom ≫ PointedCat.homotopical_weightZero.map e.hom := by
  change b.base.hom ≫ PointedCat.homotopical_weightZero.lift.map e.hom = _
  rw [Homotopical.lift_map]

private lemma slide_layer {A B : PointedCat .bigraded}
    (b : LayerChart a s A) (e : Ho.of A ≅ Ho.of B) (p n) :
    ((b.transport e).layer p n).hom = (b.layer p n).hom ≫
      (PointedCat.homotopical_weightModules (p+1, n)).map e.hom := by
  change (b.layer p n).hom ≫ (PointedCat.homotopical_weightModules (p+1, n)).lift.map e.hom = _
  rw [Homotopical.lift_map]

lemma base (u : LoopBasis s X.V) :
    (P.weightIdentification σ u).base.hom = ho (BouquetVacuum.d u) ≫
      ho (O.toUnderlying jetGroupSplitting X) := by
  rw [weightIdentification, slide_base, WeakEq.isoHo_hom]
  change ho ((BouquetVacuum.surfaceBouquetIso s).hom ≫ O.toUnderlying jetGroupSplitting
      (surfaceBouquet s)) ≫
    PointedCat.homotopical_weightZero.map (ho (O.mapBased jetGroupSplitting u.basisFunctor)) = _
  rw [Homotopical.map_ho, ← ho_comp, Category.assoc, O.cap_square,
    ← Category.assoc, ho_comp]
  rfl

lemma layer (u : LoopBasis s X.V) (p n) :
    ((P.weightIdentification σ u).layer p n).hom =
      ho (P.mapLayer s p n) ≫
        (PointedCat.homotopical_weightModules (p+1, n)).map
          (ho (O.mapBased jetGroupSplitting u.basisFunctor)) := by
  rw [weightIdentification, slide_layer, WeakEq.isoHo_hom]
  rfl

lemma pants {u : LoopBasis .annulus X.V} {v : LoopBasis .pants Y.V}
    {i : Legs .pants} {F : X.V ⥤ Y.V}
    (h : u.IntertwinesLoops v (boundaryWord .pants i) F) :
    ((P.weightIdentification σ u).layer 0 2).hom ≫
      (PointedCat.homotopical_weightModules (1, 2)).map (ho (O.mapBased jetGroupSplitting F)) =
      ho (a.ray i) ≫ ((P.weightIdentification σ v).layer 0 2).hom := by
  obtain ⟨η⟩ := h.toBase
  rw [layer, layer, Category.assoc, ← Homotopical.map_comp,
    ← ho_comp, ← O.mapBased_comp, O.mapBased_equal jetGroupSplitting σ η,
    O.mapBased_comp, ho_comp, Homotopical.map_comp, Homotopical.map_ho,
    ← Category.assoc, ← ho_comp, (P.boundarySquare i).w, ho_comp, Category.assoc]

lemma annulus_to_pants {u : LoopBasis .annulus X.V} {v : LoopBasis .pants Y.V}
    {i : Legs .pants} {F : X.V ⥤ Y.V}
    (h : u.IntertwinesLoops v (boundaryWord .pants i) F) :
    (P.weightIdentification σ u).CollarCompatibility (P.weightIdentification σ v) i
      (ho (O.mapBased jetGroupSplitting F)) :=
  LayerChart.collarCompatibility surfaceAlgebras_compatible _ _ _ _ (P.pants σ h)

end BouquetComparison

end

section

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  OAI.Geometry.ExoticSphere.JetCharts FilteredDG DG
open _root_.CategoryTheory
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

variable {P N G : Type} [Group P] [Group N] [Group G]
  {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
  {X : ParameterSpace S} (B : SemidirectProduct S R O)

lemma AlgebraFamily.equivariant_mul_left {A : Type} [Ring A] [_root_.Algebra ℂ A]
    (D : AlgebraFamily X A)
    (x : CESections B X) (y : CEComponents B D.toDifferentialFamily) :
    ((sectionAction B D.toDifferentialFamily x y).val : (D.gradedEquivariantDGA.ceAlgebra B).A) =
      (D.includeFunctions.cross (.id B)).h (inclusion B X x) *
        (show (D.gradedEquivariantDGA.ceAlgebra B).A from y.val) := by
  rw [sectionAction_val]
  generalize inclusion B X x = u
  generalize y.val = v
  induction u with
  | add => simp [add_mul, *]
  | tmul a f =>
    induction v with
    | add => simp [mul_add, *]
    | tmul b v =>
      rw [cup_tmul]
      change _ = (D.includeFunctions.cross (.id B)).h (X.gradedEquivariantDGA.formTensor B a f) *
        D.gradedEquivariantDGA.formTensor B b v
      rw [GradedEquivariantDGA.Map.cross_formTensor, SemidirectProduct.Map.forms_id]
      induction f using X.induction_coordinateRing with
      | add => simp [TensorProduct.tmul_add, add_mul, *]
      | loop n f hf =>
        have e :=
          GradedTensor.tmul_mul (R := R.algebraGrading True)
            (S := underlyingGrading D.gradedEquivariantDGA.dg)
          (D.includeFunctions.dmap.graded hf) a b v
        rw [signElement_loop, RationalRep.one] at e
        rw [DifferentialFamily.scalar_apply, Algebra.smul_def]
        exact e.symm

open BigradedDG

def GradedEquivariantDGA.fold (D : GradedEquivariantDGA S) :
    Cochain.bundle (B.ce D.compatibleAction.compatibleAction) ⟶
      (D.ceAlgebra B).invariantAlgebra.complex :=
  𝟙 _

namespace WeightedFamily

variable (D : WeightedFamily X) (w : Weight)

abbrev ceAlgebra := D.algebraFamily.gradedEquivariantDGA.ceAlgebra B

def includeLayer :
    (DerivedBimodule.AlgebraModule.underlyingComplex.obj (cePair B (D.layer w))) ⟶
      (D.ceAlgebra B).invariantAlgebra.complex :=
  (ceModuleArrow B (D.layerIn w)).app () ≫ D.algebraFamily.gradedEquivariantDGA.fold B

lemma includeLayer_act (x y) :
    ((D.includeLayer B w (sectionAction B (D.layer w) x y) : (D.ceAlgebra B).Fixed).val :
      (D.ceAlgebra B).A) =
      (D.algebraFamily.includeFunctions.cross (.id B)).h (inclusion B X x) *
      (D.includeLayer B w y : (D.ceAlgebra B).Fixed).val := by
  have e : D.includeLayer B w (sectionAction B (D.layer w) x y) =
      sectionAction B D.algebraFamily.toDifferentialFamily x (D.includeLayer B w y) :=
    (ceModuleArrow B (D.layerIn w)).linear (a := ()) (b := ()) x y
  rw [e, D.algebraFamily.equivariant_mul_left]

def residue :=
  (SemidirectProduct.Map.id B).raw (D.layerIn w).pull

lemma residue_tmul (u v) :
    D.residue B w (u ⊗ₜ[ℂ] v) = u ⊗ₜ[ℂ] (D.layerIn w).pull v := by
  rw [residue, SemidirectProduct.Map.raw_tmul, SemidirectProduct.Map.forms_id]; rfl

section
variable {r : (D.ceAlgebra B).A →ₗ[ℂ] (D.ceAlgebra B).A}
variable (hr : ∀ u v, r (D.algebraFamily.gradedEquivariantDGA.formTensor B u v) =
  D.algebraFamily.gradedEquivariantDGA.formTensor B u (D.operator v))
include hr

lemma identifiesEigenspace_residue : IdentifiesEigenspace r w (D.residue B w) :=
  (D.identifiesEigenspace_layerIn w).tensor_of D.diagonalizable_operator (U := R.Form True)
    hr (D.residue_tmul B w)

lemma includeLayer_mem (y) :
    (D.includeLayer B w y : (D.ceAlgebra B).Fixed).val ∈ GroupoidCoefficients.eigenspace r w :=
  (D.identifiesEigenspace_residue B w hr).mem
    (show CEComponents B (D.layer w) from y).val

lemma includeLayer_inj :
    Injective (D.includeLayer B w) := by
  intro y z e
  have e' := congrArg (fun a : (D.ceAlgebra B).Fixed => a.val) e
  exact Subtype.ext ((D.identifiesEigenspace_residue B w hr).inj e')

lemma includeLayer_lift (a : (D.ceAlgebra B).Fixed)
    (ha : a.val ∈ GroupoidCoefficients.eigenspace r w) :
    ∃ y, D.includeLayer B w y = a := by
  have k := D.identifiesEigenspace_residue B w hr
  obtain ⟨y, hy⟩ := k.lift ha
  have eqn (g : G) :
      D.residue B w (B.diagonalAction (D.layer w).gauge g y) =
        (D.ceAlgebra B).ρ g (D.residue B w y) :=
    (SemidirectProduct.Map.id B).raw_diagonalAction (mapSections_equivariant (.id B) (D.layerIn w)) g y
  have h (g : G) : B.diagonalAction (D.layer w).gauge g y = y :=
    k.inj ((eqn g).trans ((congrArg ((D.ceAlgebra B).ρ g) hy).trans
      ((a.property g).trans hy.symm)))
  exact ⟨(⟨y, h⟩ : CEComponents B (D.layer w)), Subtype.ext hy⟩

end

namespace Map
variable {P' N' G' : Type} [Group P'] [Group N'] [Group G']
  {S' : DilationGroup P'} {R' : DilationGroup N'} {O' : CoordinateRing G'}
  {Y : ParameterSpace S'} {B' : SemidirectProduct S' R' O'}
  {D B} {E : WeightedFamily Y}

variable (c : B'.Map B) {f : Y.Map X c.p}
  (m : D.Map E f)

lemma residue_square (t) :
    (m.gradedEquivariantDGA.cross c).h (D.residue B w t) =
      E.residue B' w (c.raw (m.layer w).pull t) := by
  induction t with
  | add => simp [*]
  | tmul u v =>
    rw [residue_tmul, SemidirectProduct.Map.raw_tmul, residue_tmul, m.layer_pull]
    rfl

lemma includeLayer_square (y) :
    Morita.DGAlgebra.chainMap (m.gradedEquivariantDGA.cross c).mapInvariants
      (D.includeLayer B w y) =
      E.includeLayer B' w ((DerivedBimodule.AlgebraModule.underlyingComplex.map
            (cePairHom c (m.layer w))) y) :=
  Subtype.ext (residue_square w c m
    (show CEComponents B (D.layer w) from y).val)

end Map

lemma includeLayer_mul
    (c : B.Map B) (hc : ∀ x, c.p x = x)
    (m : X.gradedEquivariantDGA.Map D.algebraFamily.gradedEquivariantDGA c.p) (hm : ∀ a,
        m.h a = D.algebraFamily.includeFunctions.h a)
    (x y) :
    (D.includeLayer B w (sectionAction B (D.layer w) x y) : (D.ceAlgebra B).Fixed) =
      (show (D.ceAlgebra B).Fixed from Morita.DGAlgebra.chainMap (m.cross c).mapInvariants x) *
        (show (D.ceAlgebra B).Fixed from D.includeLayer B w y) := by
  refine Subtype.ext ((D.includeLayer_act B w x y).trans ?_)
  exact congrArg (· * (D.includeLayer B w y : (D.ceAlgebra B).Fixed).val)
    (GradedEquivariantDGA.Map.cross_congr c (.id B) m D.algebraFamily.includeFunctions hc hm (inclusion B X x)).symm

end WeightedFamily
end

section

open OAI.Algebra.BigradedComplex BigradedDG OAI.RepresentationTheory.Graded
open OAI.Geometry.ExoticSphere.JetCharts FilteredDG DG _root_.CategoryTheory
  OAI.Geometry.Skein.EnhancedSewing

set_option backward.isDefEq.respectTransparency false

variable {c : GradingBounds}

/-- Criterion comparing an algebra-with-module to a layer in a `PointedCat`. -/
structure WeightComparison (w : Weight) (A : DerivedBimodule.AlgebraModule) (X : PointedCat c) where
  base : DerivedBimodule.AlgebraModule.algebra.obj A ⟶ PointedCat.weightZero.obj X
  comparisonMap : DerivedBimodule.AlgebraModule.underlyingComplex.obj A ⟶ (PointedCat.total.obj X).complex
  acts (x y) : comparisonMap ((A.rep.act () ()).e x y) =
    ((PointedCat.total.obj X).compPair () () ()).e (Morita.DGAlgebra.chainMap base x).val (comparisonMap y)
  iso : IsIso base
  inj : Injective comparisonMap
  mem (y) : comparisonMap y ∈ (X.filtration () ()).weightSpace w
  sur (y) : y ∈ (X.filtration () ()).weightSpace w → ∃ z, comparisonMap z = y

namespace WeightComparison

variable {w : Weight} {A B : DerivedBimodule.AlgebraModule} {X Y : PointedCat c}
variable (v : WeightComparison w A X)

def weightMap :
    DerivedBimodule.AlgebraModule.underlyingComplex.obj A ⟶ (IndexedFiltered.weight () () w).obj
      X where
  map := v.comparisonMap.map.codRestrict _ v.mem
  preservesDegree := fun _ _ h =>
    ((PointedCat.total.obj X).complex.cx.mem_restrict ((X.filtration () ()).weight w).graded).2 (v.comparisonMap.preservesDegree h)
  comm x := Subtype.ext (v.comparisonMap.comm x)

instance : IsIso v.weightMap :=
  (Chains.iso_iff _).mpr ⟨fun _ _ e => v.inj (congrArg Subtype.val e),
    fun y => (v.sur _ y.property).imp (fun _ e => Subtype.ext e)⟩

def weightComparisonMap : A ⟶ (PointedCat.weightModules w).obj X where
  base := v.base
  hom := {
    app := fun _ => v.weightMap
    linear := fun x y => Subtype.ext (v.acts x y)
  }

lemma weakEquiv : WeakEq v.weightComparisonMap :=
  have := v.iso
  (DerivedBimodule.AlgebraModule.weakEq _).mpr ⟨WeakEq.iso v.base, WeakEq.iso v.weightMap⟩

lemma square (v' : WeightComparison w B Y)
    (f : A ⟶ B) (g : X ⟶ Y)
    (p : v.base ≫ PointedCat.weightZero.map g = DerivedBimodule.AlgebraModule.algebra.map f ≫
        v'.base)
    (q : ∀ y, Morita.DGAlgebra.chainMap (PointedCat.total.map g) (v.comparisonMap y) =
      v'.comparisonMap ((DerivedBimodule.AlgebraModule.underlyingComplex.map f) y)) :
    v.weightComparisonMap ≫ (PointedCat.weightModules w).map g = f ≫ v'.weightComparisonMap :=
  DerivedBimodule.AlgebraModule.underlyingComplex_ext p (DFunLike.ext _ _
      (fun y => Subtype.ext (q y)))

end WeightComparison

private lemma algIso_bijective {C D : Morita.DGAlgebra} (e : C ≅ D) :
    Bijective (Morita.DGAlgebra.chainMap e.hom) :=
  (Chains.iso_iff _).mp (Morita.DGAlgebra.asChain.mapIso e).isIso_hom

variable {P N : Type} [Group P] [Group N]
variable {S : DilationGroup P} {R : DilationGroup N} {h : PhaseMode}
variable {X Y : PresentedGroupoid}

namespace CoefficientSystem

variable (O : GroupoidCoefficients.CoefficientSystem S) (B : GroupSplitting h S R)

abbrev weightLayer (X : PresentedGroupoid) (w : Weight) : DerivedBimodule.AlgebraModule :=
  cePair (B.productGroup X.V) ((O.family X).layer w)

abbrev mapWeightLayer (F : X.V ⥤ Y.V) (w : Weight) :
    O.weightLayer B X w ⟶ O.weightLayer B Y w :=
  cePairHom ((GroupMap.id B).mapProduct F.obj) ((O.map F).layer w)

abbrev totalAlgebra (X : PresentedGroupoid) := O.groupoidSystem.ceAlgebra B X

abbrev totalIso (X : PresentedGroupoid) :
    (O.totalAlgebra B X).invariantAlgebra ≅ PointedCat.total.obj (O.basedCategory B X) :=
  (O.totalAlgebra B X).invariantIso

abbrev compareBase (X : PresentedGroupoid) :=
  (FunctionAlgebra.invariantIso B X).hom ≫ O.toUnderlying B X

abbrev baseToTotal (X : PointedCat c) :
    PointedCat.weightZero.obj X ⟶ PointedCat.total.obj X :=
  IndexedDG.endAlgebra.map ((IndexedFiltered.subcategoryIncl (.weightZero _)).app X)

lemma compareBase_baseToTotal (X : PresentedGroupoid) :
    O.compareBase B X ≫ baseToTotal (O.basedCategory B X) =
      (O.includeFunctions.ceAlgebra (.id B) X).mapInvariants ≫ (O.totalIso B X).hom := by
  rw [compareBase, Category.assoc, baseToTotal, O.cap_includeFunctions]
  exact EquivariantDGA.Map.invariantIso_post (f := id) (O.includeFunctions.ceAlgebra (.id B) X)

def comparison (X : PresentedGroupoid) (w) :
    DerivedBimodule.AlgebraModule.underlyingComplex.obj (O.weightLayer B X w) ⟶
      (O.totalAlgebra B X).invariantAlgebra.complex :=
  (O.family X).includeLayer (B.productGroup X.V) w

lemma weight_totalIso (w) (x : (O.totalAlgebra B X).Fixed) :
    Morita.DGAlgebra.chainMap (O.totalIso B X).hom x ∈ ((O.basedCategory B X).filtration ()
        ()).weightSpace w ↔
      x.val ∈ GroupoidCoefficients.eigenspace (O.weightEndomorphism B X).operator.toLinearMap
        w := by
  rw [← (O.totalAlgebra B X).evalUnit_invariantIso x]
  refine (O.weight_entries B LabelledWord.empty LabelledWord.empty _ w).trans ?_
  exact ⟨fun h => h _ _, fun h i j =>
    (O.totalAlgebra B X).evalUnit_matrix _ i j ▸ h⟩

lemma comparison_mul (w) (x y) :
    (O.comparison B X w (((O.weightLayer B X w).rep.act () ()).e x y)) =
      ((O.totalAlgebra B X).invariantAlgebra.compPair () () ()).e
        (Morita.DGAlgebra.chainMap (O.includeFunctions.ceAlgebra (.id B) X).mapInvariants x)
        (O.comparison B X w y) :=
  (O.family X).includeLayer_mul (B.productGroup X.V) w
    ((GroupMap.id B).mapProduct id) (fun _ => rfl)
    (O.family X).algebraFamily.includeFunctions (fun _ => rfl)
    x y

lemma weightEndomorphism_formTensor (X : PresentedGroupoid) (u v) :
    (O.weightEndomorphism B X).operator.toLinearMap
      ((O.family X).algebraFamily.gradedEquivariantDGA.formTensor (B.productGroup X.V) u v) =
      (O.family X).algebraFamily.gradedEquivariantDGA.formTensor (B.productGroup X.V) u
        ((O.family X).operator v) :=
  O.weights.ceAlgebra_formTensor B X u v

lemma comparison_inj (X : PresentedGroupoid) (w) : Injective (O.comparison B X w) :=
  (O.family X).includeLayer_inj (B.productGroup X.V) w (O.weightEndomorphism_formTensor B X)

lemma comparison_mem (X : PresentedGroupoid) (w y) :
    Morita.DGAlgebra.chainMap (O.totalIso B X).hom (O.comparison B X w y) ∈
      ((O.basedCategory B X).filtration () ()).weightSpace w :=
  (O.weight_totalIso B w _).mpr
    ((O.family X).includeLayer_mem (B.productGroup X.V) w (O.weightEndomorphism_formTensor B X) y)

lemma comparison_sur (X : PresentedGroupoid) (w y)
    (h : y ∈ ((O.basedCategory B X).filtration () ()).weightSpace w) :
    ∃ z, Morita.DGAlgebra.chainMap (O.totalIso B X).hom (O.comparison B X w z) = y := by
  obtain ⟨a, rfl⟩ := (algIso_bijective (O.totalIso B X)).2 y
  have e : ∃ z, O.comparison B X w z = a :=
    (O.family X).includeLayer_lift (B.productGroup X.V) w (O.weightEndomorphism_formTensor B X) a
      ((O.weight_totalIso B w a).mp h)
  exact e.imp fun _ => congrArg (Morita.DGAlgebra.chainMap (O.totalIso B X).hom)

private lemma act_sq {C D : Morita.DGAlgebra} {X : PointedCat c}
    (g : C ⟶ PointedCat.weightZero.obj X)
    (e : D ⟶ PointedCat.total.obj X) (s : C ⟶ D)
    (p : g ≫ baseToTotal X = s ≫ e)
    (x : C.complex) (t y : D.complex)
    (q : t = (D.compPair () () ()).e (Morita.DGAlgebra.chainMap s x) y) :
    Morita.DGAlgebra.chainMap e t =
      ((PointedCat.total.obj X).compPair () () ()).e
        (Morita.DGAlgebra.chainMap g x).val (Morita.DGAlgebra.chainMap e y) := by
  have h :
      (Morita.DGAlgebra.chainMap g x).val = Morita.DGAlgebra.chainMap e
        (Morita.DGAlgebra.chainMap s x) :=
    congrArg (fun a : C ⟶ PointedCat.total.obj X => Morita.DGAlgebra.chainMap a x) p
  rw [q, h]
  exact e.map_comp _ _

def weightComparison (X : PresentedGroupoid) (w) :
    WeightComparison w (O.weightLayer B X w) (O.basedCategory B X) where
  base := O.compareBase B X
  iso := inferInstanceAs (IsIso (O.compareBase B X))
  comparisonMap := O.comparison B X w ≫ Morita.DGAlgebra.chainMap (O.totalIso B X).hom
  inj := (algIso_bijective (O.totalIso B X)).1.comp (O.comparison_inj B X w)
  mem := O.comparison_mem B X w
  sur := O.comparison_sur B X w
  acts x y :=
    act_sq _ _ _ (O.compareBase_baseToTotal B X) _ _ _ (O.comparison_mul B w x y)

lemma totalIso_mapBased (F : X.V ⥤ Y.V) :
    (O.totalIso B X).hom ≫ PointedCat.total.map (O.mapBased B F) =
      (O.groupoidSystem.inducedCEMap B F).mapInvariants ≫ (O.totalIso B Y).hom :=
  (O.groupoidSystem.inducedCEMap B F).invariantIso_post

lemma compareBase_mapBased (F : X.V ⥤ Y.V) :
    O.compareBase B X ≫ PointedCat.weightZero.map (O.mapBased B F) =
      ceAlgebraHom ((GroupMap.id B).mapProduct F.obj) (PresentedGroupoid.pullback S F) ≫
        O.compareBase B Y := by
  rw [compareBase, compareBase, Category.assoc, O.cap_square,
    ← Category.assoc, FunctionAlgebra.invariantIso_send, Category.assoc]

lemma comparison_mapBased (F : X.V ⥤ Y.V) (w) (y) :
    Morita.DGAlgebra.chainMap (O.groupoidSystem.inducedCEMap B F).mapInvariants
      (O.comparison B X w y) =
      O.comparison B Y w ((DerivedBimodule.AlgebraModule.underlyingComplex.map
            (O.mapWeightLayer B F w)) y) :=
  (O.map F).includeLayer_square w ((GroupMap.id B).mapProduct F.obj) y

private lemma eval_commSq {A B C D : Morita.DGAlgebra}
    {f : A ⟶ B} {g : B ⟶ D} {h : A ⟶ C} {i : C ⟶ D}
    (p : f ≫ g = h ≫ i)
    {x : A.complex} {y : C.complex} (q : Morita.DGAlgebra.chainMap h x = y) :
    Morita.DGAlgebra.chainMap g (Morita.DGAlgebra.chainMap f x) =
      Morita.DGAlgebra.chainMap i y := by
  rw [← q]
  exact congrArg (fun a : A ⟶ D => Morita.DGAlgebra.chainMap a x) p

lemma weightComparison_square (F : X.V ⥤ Y.V) (w) :
    (O.weightComparison B X w).weightComparisonMap ≫ (PointedCat.weightModules w).map
      (O.mapBased B F) =
      O.mapWeightLayer B F w ≫ (O.weightComparison B Y w).weightComparisonMap :=
  WeightComparison.square _ _ _ _ (O.compareBase_mapBased B F)
    (fun y => eval_commSq (O.totalIso_mapBased B F) (O.comparison_mapBased B F w y))

end CoefficientSystem
end

open _root_.CategoryTheory DG FilteredDG OAI.Geometry.ExoticSphere.JetCharts
  OAI.Geometry.ExoticSphere.BigradedTrace
open OAI.RepresentationTheory.Graded OAI.Geometry.Skein.EnhancedSewing
  OAI.RepresentationTheory.Algebraic

set_option backward.isDefEq.respectTransparency false

namespace CoefficientSystem.TensorStructure

variable {O : GroupoidCoefficients.CoefficientSystem GL2Jet.dilationGroup}
  {D : CoefficientModule GL2Jet.dilationGroup} (t : O.TensorStructure D)
  (s : Surface) (w : Weight)

def propagate :
    ((t.bouquetSystem.surfaceFamily s).layer w).Map
      ((O.family (surfaceBouquet s)).layer w) (BouquetVacuum.restrict s) where
  val _ := LinearMap.id
  poly _ := IsPolynomial.const _
  scales _ _ _ := rfl
  equiv _ _ _ := rfl
  comm _ _ := rfl

def reset :
    ((O.family (surfaceBouquet s)).layer w).Map
      ((t.bouquetSystem.surfaceFamily s).layer w) (BouquetVacuum.extend s) where
  val _ := LinearMap.id
  poly _ := IsPolynomial.const _
  scales _ _ _ := rfl
  equiv _ _ _ := rfl
  comm _ _ := rfl

abbrev surfaceLayer :=
  cePair GL2Jet.split ((t.bouquetSystem.surfaceFamily s).layer w)

def comparisonMap : t.surfaceLayer s w ≅ O.weightLayer jetGroupSplitting (surfaceBouquet s) w where
  hom := cePairHom (BouquetVacuum.single s) (t.propagate s w)
  inv := cePairHom (BouquetVacuum.toProduct s) (t.reset s w)
  hom_inv_id := (cePairHom_comp ..).symm.trans
    ((cePairHom_congr (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)).trans
      cePairHom_id)
  inv_hom_id := (cePairHom_comp ..).symm.trans
    ((cePairHom_congr (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)).trans
      cePairHom_id)

abbrev boundaryInclusion (i : Legs .pants) :
    t.surfaceLayer .annulus w ⟶ t.surfaceLayer .pants w :=
  cePairHom (.id GL2Jet.split) ((t.bouquetSystem.leg .pants i).layer w)

section
variable {P1 N1 G1 : Type} [Group P1] [Group N1] [Group G1]
  {S1 : DilationGroup P1} {R1 : DilationGroup N1} {O1 : CoordinateRing G1}
  {B1 : SemidirectProduct S1 R1 O1} {X1 : ParameterSpace S1}
  {V1 : Type} [AddCommGroup V1] [Module ℂ V1] {C1 : DifferentialFamily X1 V1}
variable {P2 N2 G2 : Type} [Group P2] [Group N2] [Group G2]
  {S2 : DilationGroup P2} {R2 : DilationGroup N2} {O2 : CoordinateRing G2}
  {B2 : SemidirectProduct S2 R2 O2} {X2 : ParameterSpace S2}
  {V2 : Type} [AddCommGroup V2] [Module ℂ V2] {C2 : DifferentialFamily X2 V2}
variable {P3 N3 G3 : Type} [Group P3] [Group N3] [Group G3]
  {S3 : DilationGroup P3} {R3 : DilationGroup N3} {O3 : CoordinateRing G3}
  {B3 : SemidirectProduct S3 R3 O3} {X3 : ParameterSpace S3}
  {V3 : Type} [AddCommGroup V3] [Module ℂ V3] {C3 : DifferentialFamily X3 V3}
variable {P4 N4 G4 : Type} [Group P4] [Group N4] [Group G4]
  {S4 : DilationGroup P4} {R4 : DilationGroup N4} {O4 : CoordinateRing G4}
  {B4 : SemidirectProduct S4 R4 O4} {X4 : ParameterSpace S4}
  {V4 : Type} [AddCommGroup V4] [Module ℂ V4] {C4 : DifferentialFamily X4 V4}

private lemma cePairHom_commSq
    (c0 : B2.Map B1) {f0 : X2.Map X1 c0.p} (m0 : C1.Map C2 f0)
    (c1 : B4.Map B2) {f1 : X4.Map X2 c1.p} (m1 : C2.Map C4 f1)
    (c2 : B3.Map B1) {f2 : X3.Map X1 c2.p} (m2 : C1.Map C3 f2)
    (c3 : B4.Map B3) {f3 : X4.Map X3 c3.p} (m3 : C3.Map C4 f3)
    (pc : ∀ g, c0.p (c1.p g) = c2.p (c3.p g))
    (pf : ∀ x, f0 (f1 x) = f2 (f3 x))
    (pm : ∀ x a, m1.val x (m0.val (f1 x) a) = m3.val x (m2.val (f3 x) a)) :
    CommSq (cePairHom c0 m0) (cePairHom c2 m2)
      (cePairHom c1 m1) (cePairHom c3 m3) :=
  ⟨(cePairHom_comp ..).symm.trans
    ((cePairHom_congr pc pf pm).trans (cePairHom_comp ..))⟩

end

lemma comparisonMap_boundaryInclusion (i : Legs .pants) :
    CommSq (t.comparisonMap .annulus w).hom (t.boundaryInclusion w i)
      (O.mapWeightLayer jetGroupSplitting (boundaryLoopMap i) w) (t.comparisonMap .pants w).hom :=
  (cePairHom_commSq (BouquetVacuum.single _) (t.propagate .annulus w)
    ((GroupMap.id jetGroupSplitting).mapProduct (boundaryLoopMap i).obj)
    ((O.map (boundaryLoopMap i)).layer w)
    (.id GL2Jet.split) ((t.bouquetSystem.leg .pants i).layer w)
    (BouquetVacuum.single _) (t.propagate .pants w)
    (fun _ => rfl)
    (fun x => ((wordMap_row GL2Jet.dilationGroup (boundaryWord .pants i) x).symm.trans
      (congrArg (fun f => f.toFun x) (wordMap_boundaryWord .pants i))))
    (fun _ _ => rfl) :)

def compareLayer : t.surfaceLayer s w ⟶
    (PointedCat.weightModules w).obj (O.basedCategory jetGroupSplitting (surfaceBouquet s)) :=
  (t.comparisonMap s w).hom ≫ (O.weightComparison jetGroupSplitting
      (surfaceBouquet s) w).weightComparisonMap

lemma compareLayer_weakEquiv : WeakEq (t.compareLayer s w) :=
  (WeakEq.iso _).comp (WeightComparison.weakEquiv _)

lemma compareLayer_floor :
    DerivedBimodule.AlgebraModule.algebra.map (t.compareLayer s w) =
      (BouquetVacuum.surfaceBouquetIso s).hom ≫ O.toUnderlying jetGroupSplitting
        (surfaceBouquet s) :=
  (DerivedBimodule.AlgebraModule.algebra.map_comp _ _).trans
    (Category.assoc (BouquetVacuum.classicalIso s).hom
      (FunctionAlgebra.invariantIso jetGroupSplitting (surfaceBouquet s)).hom _).symm

lemma compareLayer_boundaryInclusion (i : Legs .pants) :
    CommSq (t.compareLayer .annulus w) (t.boundaryInclusion w i)
      ((PointedCat.weightModules w).map (O.mapBased jetGroupSplitting (boundaryLoopMap i)))
        (t.compareLayer .pants w) :=
  ((t.comparisonMap_boundaryInclusion w i).horiz_comp
    (CommSq.mk (O.weightComparison_square jetGroupSplitting (boundaryLoopMap i) w)) :)

abbrev coefficients : surfaceAlgebras.Layers := t.bouquetSystem.coefficientFamilies.layers

def bouquetComparison : BouquetComparison O t.coefficients where
  mapLayer s p n := t.compareLayer s (p+1, n)
  weakEquiv s p n := t.compareLayer_weakEquiv s (p+1, n)
  base_eq s p n := t.compareLayer_floor s (p+1, n)
  boundarySquare i := t.compareLayer_boundaryInclusion (1, 2) i

end CoefficientSystem.TensorStructure

end

end OAI.CategoryTheory.GroupoidCoefficients
