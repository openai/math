import OAI.CategoryTheory.GroupoidCoefficients.ScaledPullback
import OAI.CategoryTheory.GroupoidCoefficients.VertexEdgeFactors
import OAI.CategoryTheory.GroupoidCoefficients.WeightedDiagrams

/-!
Bouquet coefficient systems and their free vertex and edge factors. Projection onto selected factors
defines intermediate subspaces.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG
open scoped TensorProduct
open FilteredDG (Weight eigenvalue)

variable {P Q R : Type} [Group P] [Group Q] [Group R]
variable {S : DilationGroup P} {T : DilationGroup Q} {U : DilationGroup R}
variable {V W M : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup M] [Module ℂ M]
variable {X : ParameterSpace S} {Y : ParameterSpace T} {Z : ParameterSpace U}
variable {p : P →* Q} {q : Q →* R}

open ParameterSpace

variable {E J K : Type}

def vertexEdgeSum (l : V →ₗ[ℂ] W) (p : E → V →ₗ[ℂ] W) : (Option E →₀ V) →ₗ[ℂ] W :=
  Finsupp.lsum ℂ (Option.elim · l p)

theorem vertexEdgeSum_none (l : V →ₗ[ℂ] W) (p : E → V →ₗ[ℂ] W) (v : V) :
    vertexEdgeSum l p (Finsupp.single none v) = l v :=
  Finsupp.lsum_single ..

theorem vertexEdgeSum_some (l : V →ₗ[ℂ] W) (p : E → V →ₗ[ℂ] W) (e : E) (v : V) :
    vertexEdgeSum l p (Finsupp.single (some e) v) = p e v :=
  Finsupp.lsum_single ..

structure VertexEdgeDecomposition (D : CoefficientModule S)
    (C : DifferentialFamily (bouquetSpace S E) V) where
  vertex : D.V →ₗ[ℂ] V
  edge (e : E) : D.V →ₗ[ℂ] V
  bij : Bijective (vertexEdgeSum vertex edge)
  vertex_grade : OAI.RepresentationTheory.Graded.PreservesDegree D.L C.L vertex
  edge_shift (e) : Shift D.L C.L (-step) (edge e)
  vertex_maps : D.ρ.Intertwines C.ρ vertex
  edge_maps (e) : D.ρ.Intertwines C.ρ (edge e)
  d_vertex (x v) : C.d x (vertex v) = 0
  d_edge (e x v) : C.d x (edge e v) = vertex (D.ρ (x e) v) - vertex v

  loopComponent (x : E → P) (w : LoopGroup E) : D.V →ₗ[ℂ] V
  loopComponent_generatorLoop (x e v) : loopComponent x (generatorLoop e) v = edge e v
  loopComponent_mul (x w u v) :
    loopComponent x (w*u) v = loopComponent x u v + loopComponent x w (D.ρ (evaluateLoops x u) v)

namespace VertexEdgeDecomposition
variable {D : CoefficientModule S} {C : DifferentialFamily (bouquetSpace S E) V}
  (L : VertexEdgeDecomposition D C)

theorem induction (y : V) {motive : V → Prop}
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (vertex : ∀ v, motive (L.vertex v)) (port : ∀ e v, motive (L.edge e v)) :
    motive y := by
  obtain ⟨y, rfl⟩ := L.bij.surjective y
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; simpa using vertex 0
  | add => rw [map_add]; exact add _ _ ‹_› ‹_›
  | single i v =>
    cases i with
    | none => rw [vertexEdgeSum_none]; exact vertex v
    | some e => rw [vertexEdgeSum_some]; exact port e v

@[simp] theorem loopComponent_one (x v) : L.loopComponent x 1 v = 0 := by
  have e := L.loopComponent_mul x 1 1 v
  rwa [one_mul, map_one, RationalRep.one, left_eq_add] at e

theorem loopComponent_inv (x w v) :
    L.loopComponent x w⁻¹ v = -L.loopComponent x w (D.ρ (evaluateLoops x w)⁻¹ v) := by
  have e := L.loopComponent_mul x w w⁻¹ v
  rw [mul_inv_cancel, loopComponent_one, map_inv] at e
  exact eq_neg_of_add_eq_zero_left e.symm

end VertexEdgeDecomposition

structure BouquetSystem (D : CoefficientModule S) where
  bouquetFamily (E : Type) : WeightedFamily (bouquetSpace S E)
  shift {E J : Type} (s : E → LoopGroup J) : (bouquetFamily E).Map (bouquetFamily J) (wordMap S s)
  unit (E x a) : (shift (@generatorLoop E)).val x a = a
  comp {E J K : Type} (s : E → LoopGroup J) (t : J → LoopGroup K) (x a) :
    (shift (evaluateLoops t ∘ s)).val x a =
      (shift t).val x ((shift s).val (wordMap S t x) a)
  vertexEdgeDecomposition (E : Type) : VertexEdgeDecomposition (D.diagonalPart 2) ((bouquetFamily E).layer (1, 2))
  vertex {E J : Type} (s : E → LoopGroup J) (x v) :
    ((shift s).layer (1, 2)).val x ((vertexEdgeDecomposition E).vertex v) = (vertexEdgeDecomposition J).vertex v
  component {E J : Type} (s : E → LoopGroup J) (x e v) :
    ((shift s).layer (1, 2)).val x ((vertexEdgeDecomposition E).edge e v) = (vertexEdgeDecomposition J).loopComponent x (s e) v

def WeightedFamily.Map.retag {D : WeightedFamily X} {D' : WeightedFamily Y}
    {f : X.Map Y p} (m : D'.Map D f)
    (g : X.Map Y p) (e : ∀ x, f x = g x) :
    D'.Map D g where
  val := m.val
  poly := m.poly
  scales := m.scales
  equiv := m.equiv
  comm x a := by rw [← e]; exact m.comm _ _
  one := m.one
  mul := m.mul
  intertwine := m.intertwine

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG
open scoped TensorProduct
open FilteredDG (Weight eigenvalue)
open _root_.CategoryTheory DG

variable {P : Type} [Group P] {S : DilationGroup P}
variable {X Y Z : PresentedGroupoid} {E I K : Type}

structure CoefficientSystem (S : DilationGroup P) where
  family (X : PresentedGroupoid) : WeightedFamily (X.holonomySpace S)
  map {X Y : PresentedGroupoid} (F : X.V ⥤ Y.V) : (family X).Map (family Y) (PresentedGroupoid.pullback S F)
  unit (X : PresentedGroupoid) (x a) : (map (𝟭 X.V)).val x a = a
  comp {X Y Z : PresentedGroupoid} (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V) (x a) :
    (map (F ⋙ G)).val x a = (map G).val x ((map F).val (PresentedGroupoid.pullback S G x) a)

namespace CoefficientSystem

variable (O : GroupoidCoefficients.CoefficientSystem S)

theorem map_congr (F G : X.V ⥤ Y.V) (e : F = G) (x a) :
    (O.map F).val x a = (O.map G).val x a := by subst G; rfl

theorem take_id (X : PresentedGroupoid) (a) : (O.map (𝟭 X.V)).take a = a :=
  (X.holonomySpace S).evalTensor_ext fun x => by rw [(O.map _).eval_take,PresentedGroupoid.pullback_unit,O.unit]

theorem take_comp (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V) (a) :
    (O.map (F ⋙ G)).take a = (O.map G).take ((O.map F).take a) :=
  (Z.holonomySpace S).evalTensor_ext fun x => by
    rw [(O.map (F ⋙ G)).eval_take, (O.map G).eval_take, (O.map F).eval_take,
      O.comp, PresentedGroupoid.pullback_pullback]

def groupoidSystem : GroupoidSystem S where
  allowsScaling := False
  algebra X := (O.family X).algebraFamily.gradedEquivariantDGA
  mapScaled {_ _} F {z} w := (O.map F).gradedEquivariantDGA.retag _ (fun _ => by
    rw [AllowedScaling.eq_one w]
    exact funext fun _ => (S.dilate_one _).symm)
  mapScaled_id X := O.take_id X
  mapScaled_comp {_ _ _} F G {_ _} _ _ := O.take_comp F G

def weights : O.groupoidSystem.Hom O.groupoidSystem where
  step X := (O.family X).weightEndomorphism.gradedEquivariantDGA
  commute {_ _} F {_} _ _ a := ((O.map F).take_operator a).symm

def includeFunctions : (functionSystem S).Hom O.groupoidSystem where
  step X := (O.family X).algebraFamily.includeFunctions
  commute {X Y} F {z} w w' a := by
    obtain rfl := AllowedScaling.eq_one w'
    show (O.family Y).algebraFamily.includeFunctions.h (((functionSystem S).induced F).h a) = _
    rw [functionSystem_row]
    exact ((O.map F).take_left _).symm

theorem diagonalizable (X : PresentedGroupoid) : Diagonalizable (O.weights.step X).h.toLinearMap :=
  (O.family X).diagonalizable_operator

theorem identifiesEigenspace (X : PresentedGroupoid) :
    IdentifiesEigenspace (O.weights.step X).h.toLinearMap 0
      (O.includeFunctions.step X).h.toLinearMap :=
  (O.family X).identifiesEigenspace_left

def bouquetFamily (E : Type) : WeightedFamily (ParameterSpace.bouquetSpace S E) :=
  (O.family (bouquet E)).base (toBouquetHolonomy S E) (ParameterSpace.diagonal_arrow S _)

def shift (s : E → LoopGroup I) : (O.bouquetFamily E).Map (O.bouquetFamily I) (wordMap S s) :=
  (O.map (substitution s)).rebase (wordMap S s) (toBouquetHolonomy S I) (toBouquetHolonomy S E)
    (fun x => (wordMap_row S s x).symm)
    (fun _ => rfl)
    (ParameterSpace.diagonal_arrow S _) (ParameterSpace.diagonal_arrow S _)

theorem shift_unit (E : Type) (x a) : (O.shift (@generatorLoop E)).val x a = a :=
  (O.map_congr _ _ (substitution_generatorLoop E) x a).trans (O.unit (bouquet E) x a)

theorem shift_comp (s : E → LoopGroup I) (t : I → LoopGroup K) (x a) :
    (O.shift (evaluateLoops t ∘ s)).val x a =
      (O.shift t).val x ((O.shift s).val (wordMap S t x) a) := by
  rw [wordMap_row]
  exact (O.map_congr _ _ (substitution_comp s t).symm x a).trans
    (O.comp (substitution s) (substitution t) x a)

structure TensorStructure (D : CoefficientModule S) where
  monoidal : O.groupoidSystem.Monoidal
  vertexMap (I : Type) : I → SquareZero D.V →ₐ[ℂ] (O.groupoidSystem.algebra (discretePresentation I)).A
  vertexCompatibility (I : Type) :
    VertexCompatibility D (O.groupoidSystem.algebra (discretePresentation I)).dg (O.weights.step (discretePresentation I)).h
      (O.groupoidSystem.algebra (discretePresentation I)).ρ (vertexMap I)
  weightSplitting (I : Type) :
    WeightSplitting D (O.groupoidSystem.algebra (discretePresentation I)).dg (O.weights.step (discretePresentation I)).h (vertexMap I)
  vertexMap_row {I K : Type} (f : I → K) (i a) :
    (O.groupoidSystem.induced (discretePresentationMap f)).h (vertexMap I i a) = vertexMap K (f i) a
  vertexEdgeDecomposition (E : Type) : VertexEdgeDecomposition (D.diagonalPart 2) ((O.bouquetFamily E).layer (1, 2))
  vertex {E I : Type} (s : E → LoopGroup I) (x v) :
    ((O.shift s).layer (1, 2)).val x ((vertexEdgeDecomposition E).vertex v) = (vertexEdgeDecomposition I).vertex v
  on_edgeComponent {E I : Type} (s : E → LoopGroup I) (x e v) :
    ((O.shift s).layer (1, 2)).val x ((vertexEdgeDecomposition E).edge e v) = (vertexEdgeDecomposition I).loopComponent x (s e) v

variable {D : CoefficientModule S}

namespace TensorStructure

variable {O}

def bouquetSystem (t : TensorStructure O D) : BouquetSystem D where
  bouquetFamily := O.bouquetFamily
  shift := O.shift
  unit := O.shift_unit
  comp := O.shift_comp
  vertexEdgeDecomposition := t.vertexEdgeDecomposition
  vertex := t.vertex
  component := t.on_edgeComponent

end TensorStructure

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
  (R : PresentationDiagram J) (k : O.groupoidSystem.Monoidal)

abbrev algebraDiagram (k : O.groupoidSystem.Monoidal) :=
  O.groupoidSystem.algebraDiagram R k (O.groupoidSystem.allowsIdentity J)

abbrev gauge (k : O.groupoidSystem.Monoidal) :=
  O.groupoidSystem.gauge R k (O.groupoidSystem.allowsIdentity J)

abbrev weightOperator (k : O.groupoidSystem.Monoidal) :=
  O.weights.algebraDiagram R k k (O.groupoidSystem.allowsIdentity J)
    (O.groupoidSystem.allowsIdentity J)

theorem gaugeCompatible :
    (O.weightOperator R k).SplitEquivariant (fun _ g => g) (O.gauge R k) (O.gauge R k) :=
  O.weights.gaugeCompatible R k k (O.groupoidSystem.allowsIdentity J)
    (O.groupoidSystem.allowsIdentity J)

namespace TensorStructure

variable {O}

def weightedDiagramData (t : TensorStructure O D) (L : SlotSystem J) : WeightedDiagramData D L where
  algebraDiagram := O.algebraDiagram (.discrete L) t.monoidal
  gauge := O.gauge (.discrete L) t.monoidal
  operator := O.weightOperator (.discrete L) t.monoidal
  inclusion_generator := O.gaugeCompatible _ t.monoidal
  vertexMap x := t.vertexMap (L.slotsAt x)
  vertexCompatibility x := t.vertexCompatibility (L.slotsAt x)
  weightSplitting x := t.weightSplitting (L.slotsAt x)
  vertexMap_map hf := t.vertexMap_row (L.targetSlot hf)
  vertexMap_inj hp := t.vertexMap_row (L.sourceSlot hp)

end TensorStructure

end CoefficientSystem

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG _root_.CategoryTheory SuperAlgebra

variable {P : Type} [Group P] {S : DilationGroup P} {X Y : PresentedGroupoid}

abbrev WeightedFamily.superAlgebra {X : ParameterSpace S} (D : WeightedFamily X) : SuperAlgebra :=
  ⟨D.A, D.algebraFamily.gra, D.algebraFamily.super⟩

theorem WeightedFamily.scalar_injective {X : ParameterSpace S} (D : WeightedFamily X) :
    Injective (algebraMap ℂ D.superAlgebra) :=
  D.weighted.ground.inj

/-- `F` sends generators to generators, strictly. -/
structure PreservesGenerators (F : X.V ⥤ Y.V) (φ : X.E → Y.E) : Prop where
  src (e) : F.obj (X.src e) = Y.src (φ e)
  tgt (e) : F.obj (X.tgt e) = Y.tgt (φ e)
  map (e) : F.map (X.edge e) =
    eqToHom (src e) ≫ Y.edge (φ e) ≫ eqToHom (tgt e).symm

structure InvariantImage {Z : ParameterSpace S} (D : WeightedFamily Z) {A : SuperAlgebra}
    (f : A ⟶ D.superAlgebra) :
    Prop where
  gauge (g a) : D.algebraFamily.ρ g (f a) ∈ Set.range f
  weightsStable (a) : D.weightOperator (f a) ∈ Set.range f

namespace CoefficientSystem

structure FreeFactors (O : GroupoidCoefficients.CoefficientSystem S) where
  Q : SuperAlgebra
  H : SuperAlgebra
  V : Type
  [add : AddCommGroup V]
  [moduleStruct : Module ℂ V]
  letter : V →ₗ[ℂ] Q
  snd : Q →ₗ[ℂ] V
  snd_one : snd 1 = 0
  snd_letter (v) : snd (letter v) = v
  q_ext (W : Submodule ℂ Q) : 1 ∈ W → (∀ v, letter v ∈ W) → W = ⊤

  cons : V →ₗ[ℂ] H →ₗ[ℂ] H
  h_ext (W : Submodule ℂ H) : 1 ∈ W → (∀ v h, cons v h ∈ W) → W = ⊤

  vertexEdgeFactors (X : PresentedGroupoid) : VertexEdgeFactors X.V X.E Q H (O.family X).superAlgebra
  invariantImage_vertexInclusion (X i) : InvariantImage (O.family X) ((vertexEdgeFactors X).vertexInclusion i)
  invariantImage_edgeInclusion (X e) : InvariantImage (O.family X) ((vertexEdgeFactors X).edgeInclusion e)
  d_vertexInclusion (X i x q) : (O.family X).algebraFamily.d x ((vertexEdgeFactors X).vertexInclusion i q) = 0
  d_cons (X e x v h) :
    (O.family X).algebraFamily.d x ((vertexEdgeFactors X).edgeInclusion e (cons v h)) +
      (vertexEdgeFactors X).vertexInclusion (X.src e) (letter v) * (vertexEdgeFactors X).edgeInclusion e h ∈
      (vertexEdgeFactors X).block {X.tgt e} {e}
  map_vertexInclusion {X Y : PresentedGroupoid} (F : X.V ⥤ Y.V) (x i q) :
    (O.map F).val x ((vertexEdgeFactors X).vertexInclusion i q) =
      (vertexEdgeFactors Y).vertexInclusion (F.obj i) q
  map_edgeInclusion {X Y : PresentedGroupoid} (F : X.V ⥤ Y.V) (φ : X.E → Y.E)
    (truss : PreservesGenerators F φ) (x e h) :
      (O.map F).val x ((vertexEdgeFactors X).edgeInclusion e h) =
        (vertexEdgeFactors Y).edgeInclusion (φ e) h

attribute [instance] FreeFactors.add FreeFactors.moduleStruct

namespace FreeFactors

variable {O : GroupoidCoefficients.CoefficientSystem S} (L : FreeFactors O)

abbrev part (X : PresentedGroupoid) (I : Set X.V) (J : Set X.E) :
    Submodule ℂ (O.family X).A :=
  ((L.vertexEdgeFactors X).block I J).toSubmodule

abbrev mapFactors (F : X.V ⥤ Y.V) (φ : X.E → Y.E) :=
  (L.vertexEdgeFactors X).reindex (L.vertexEdgeFactors Y) F.obj φ

theorem map (F : X.V ⥤ Y.V) (φ : X.E → Y.E) (h : PreservesGenerators F φ)
    (x a) :
    (O.map F).val x a = L.mapFactors F φ a := by
  induction a using (L.vertexEdgeFactors X).induction with
  | dot => rw [L.map_vertexInclusion,VertexEdgeFactors.reindex_vertexInclusion]
  | rope => rw [L.map_edgeInclusion F φ h,VertexEdgeFactors.reindex_edgeInclusion]
  | scalar =>
    change (O.map F).point x _ = _
    rw [AlgHom.commutes, AlgHomClass.commutes]
  | add => rw [map_add,map_add]; congr
  | mul => rw [(O.map F).mul,map_mul]; congr

theorem range_mapFactors (F : X.V ⥤ Y.V) (φ : X.E → Y.E) :
    (L.mapFactors F φ).lin.range = L.part Y (Set.range F.obj) (Set.range φ) :=
  congrArg Subalgebra.toSubmodule ((L.vertexEdgeFactors X).reindex_range _ _ _)

variable {I : Set X.V} {J : Set X.E} {a b : (O.family X).A}

theorem part_mono {I' J'} (hi : I ⊆ I') (hj : J ⊆ J') :
    L.part X I J ≤ L.part X I' J' :=
  (L.vertexEdgeFactors X).block_mono hi hj

theorem mul_part (ha : a ∈ L.part X I J) (hb : b ∈ L.part X I J) :
    a * b ∈ L.part X I J :=
  ((L.vertexEdgeFactors X).block I J).mul_mem ha hb

theorem vertexInclusion_part {i} (hi : i ∈ I) (q) :
    (L.vertexEdgeFactors X).vertexInclusion i q ∈ L.part X I J :=
  (L.vertexEdgeFactors X).vertexInclusion_mem hi q

theorem edgeInclusion_part {j} (hj : j ∈ J) (u) :
    (L.vertexEdgeFactors X).edgeInclusion j u ∈ L.part X I J :=
  (L.vertexEdgeFactors X).edgeInclusion_mem hj u

theorem part_grade (I J) :
    GradedSubspace (O.family X).algebraFamily.L (L.part X I J) :=
  (L.vertexEdgeFactors X).block_grade I J

theorem part_gauge (I J) :
    (O.family X).algebraFamily.ρ.Stable (L.part X I J) := by
  intro g a ha
  let f := (O.family X).algebraFamily.acts.hom g
  refine (L.vertexEdgeFactors X).block_le (W := ((L.vertexEdgeFactors X).block I J).comap f) ?_ ?_
    ha
  · intro i hi q
    obtain ⟨q', e⟩ := (L.invariantImage_vertexInclusion X i).gauge g q
    exact Eq.mp (congrArg (· ∈ L.part X I J) e) (L.vertexInclusion_part hi q')
  · intro j hj u
    obtain ⟨u', e⟩ := (L.invariantImage_edgeInclusion X j).gauge g u
    exact Eq.mp (congrArg (· ∈ L.part X I J) e) (L.edgeInclusion_part hj u')

theorem part_weightOperator (ha : a ∈ L.part X I J) :
    (O.family X).weightOperator a ∈ L.part X I J := by
  refine (L.vertexEdgeFactors X).block_le
    (W := ((L.vertexEdgeFactors X).block I J).comap (O.family X).weightOperator) ?_ ?_ ha
  · intro i hi q
    obtain ⟨q', e⟩ := (L.invariantImage_vertexInclusion X i).weightsStable q
    exact Eq.mp (congrArg (· ∈ L.part X I J) e) (L.vertexInclusion_part hi q')
  · intro j hj u
    obtain ⟨u', e⟩ := (L.invariantImage_edgeInclusion X j).weightsStable u
    exact Eq.mp (congrArg (· ∈ L.part X I J) e) (L.edgeInclusion_part hj u')

theorem part_d (both : ∀ j ∈ J, X.src j ∈ I ∧ X.tgt j ∈ I)
    (x) (ha : a ∈ L.part X I J) :
    (O.family X).algebraFamily.d x a ∈ L.part X I J := by
  let M := L.part X I J
  let D := (O.family X).algebraFamily
  refine (L.vertexEdgeFactors X).block_induction ha
    (motive := fun a => D.d x a ∈ M) ?_ ?_ ?_ ?_ ?_
  · intro i hi q; rw [L.d_vertexInclusion]; exact M.zero_mem
  · intro j hj
    have e : M.comap (D.d x ∘ₗ ((L.vertexEdgeFactors X).edgeInclusion j).lin) = ⊤ := by
      refine L.h_ext _ ?_ ?_
      · change D.d x ((L.vertexEdgeFactors X).edgeInclusion j 1) ∈ M
        rw [map_one, D.d_one]
        exact M.zero_mem
      · intro v u
        obtain ⟨s, t⟩ := both j hj
        exact (M.add_mem_iff_left (L.mul_part (L.vertexInclusion_part s (L.letter v))
          (L.edgeInclusion_part hj u))).mp (L.part_mono
            (Set.singleton_subset_iff.mpr t) (Set.singleton_subset_iff.mpr hj)
            (L.d_cons X j x v u))
    exact fun h => show h ∈ M.comap _ from e.symm ▸ Submodule.mem_top
  · intro c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, D.d_one, smul_zero]
    exact M.zero_mem
  · intro _ _ _ _ ha hb; rw [map_add]; exact M.add_mem ha hb
  · intro _ _ ha hb ua ub
    rw [D.leibniz]
    exact M.add_mem (L.mul_part ua hb) (L.mul_part (L.part_grade I J minus ha) ub)

end FreeFactors
end CoefficientSystem

structure IntermediateSubspace {V : Type} [AddCommGroup V] [Module ℂ V]
    (K J B : Submodule ℂ V) (d H : V →ₗ[ℂ] V) : Prop where
  lower : K ≤ J
  upper : J ≤ B
  image ⦃a⦄ : a ∈ B → H a ∈ J
  vanishes ⦃a⦄ : a ∈ J → H a = 0
  back ⦃a⦄ : a ∈ B → d (H a) + a ∈ J
  homotopy_d_mem ⦃a⦄ : a ∈ J → H (d a) + a ∈ K

namespace CoefficientSystem.FreeFactors

variable {O : GroupoidCoefficients.CoefficientSystem S} (L : FreeFactors O)
variable {I : Set X.V} {J : Set X.E} {e : X.E} {a : (O.family X).A}

def projectEdge (e : X.E) : (O.family X).A →ₗ[ℂ] (O.family X).A :=
  (L.vertexEdgeFactors X).twin (X.src e) e
    (L.cons.compr₂ ((L.vertexEdgeFactors X).edgeInclusion e).lin ∘ₗ L.snd)

theorem projectEdge_apply (he : e ∉ J) (hi : X.src e ∉ I) (q h)
    (ha : a ∈ L.part X I J) :
    L.projectEdge e ((L.vertexEdgeFactors X).vertexInclusion (X.src e) q *
        ((L.vertexEdgeFactors X).edgeInclusion e h * a)) =
      (L.vertexEdgeFactors X).edgeInclusion e (L.cons (L.snd q) h) * a :=
  (L.vertexEdgeFactors X).twin_apply hi he _ q h ha

theorem intermediateSubspace (both : ∀ j ∈ J, X.src j ∈ I ∧ X.tgt j ∈ I)
    (hi : X.src e ∉ I) (ht : X.tgt e ∈ I) (x) :
    IntermediateSubspace (L.part X I J) (L.part X I (insert e J))
      (L.part X (insert (X.src e) I) (insert e J))
      ((O.family X).algebraFamily.d x) (L.projectEdge e) := by
  let K := L.part X I J
  let U := L.part X I (insert e J)
  let D := (O.family X).algebraFamily
  let dot := (L.vertexEdgeFactors X).vertexInclusion (X.src e)
  let rope := (L.vertexEdgeFactors X).edgeInclusion e
  let H := L.projectEdge e
  have gap : e ∉ J := fun h => hi (both _ h).1
  have lo : K ≤ U := L.part_mono (by exact le_rfl) (Set.subset_insert _ _)
  have cord (h) : rope h ∈ U := L.edgeInclusion_part (Set.mem_insert _ _) h
  have top {a} (ha : a ∈ K) (q h) :
      H (dot q * (rope h * a)) = rope (L.cons (L.snd q) h) * a :=
    L.projectEdge_apply gap hi q h ha
  have gen (W : Submodule ℂ (O.family X).A)
      (join : ∀ h a, a ∈ K → rope h * a ∈ W) :
      U ≤ W :=
    fun _ ha => (L.vertexEdgeFactors X).edgeInclusion_induction ha (motive := fun a => a ∈ W)
      join (fun _ _ => W.add_mem)
  have generate (W : Submodule ℂ (O.family X).A) (uw : U ≤ W)
      (join : ∀ v h a, a ∈ K → dot (L.letter v) * (rope h * a) ∈ W) :
      L.part X (insert (X.src e) I) (insert e J) ≤ W := by
    intro _ ha
    refine (L.vertexEdgeFactors X).vertexInclusion_induction ha (motive := fun a => a ∈ W)
      ?_ (fun _ _ => W.add_mem)
    intro q y hy
    refine gen (W.comap (LinearMap.mul ℂ _ (dot q))) ?_ hy
    intro h a ha
    let R := (LinearMap.mul ℂ _).flip (rope h * a) ∘ₗ dot.lin
    have t : W.comap R = ⊤ := by
      refine L.q_ext _ ?_ (fun v => join v h a ha)
      change dot 1 * _ ∈ W
      rw [map_one, one_mul]
      exact uw (L.mul_part (cord h) (lo ha))
    exact show q ∈ W.comap R by rw [t]; trivial
  have van {a} (ha : a ∈ U) : H a = 0 := by
    refine gen (LinearMap.ker H) ?_ ha
    intro h a ha
    simpa using (top ha 1 h).trans
      (by rw [L.snd_one, map_zero, LinearMap.zero_apply, map_zero, zero_mul])

  have link (v h a) (ha : a ∈ K) :
      D.d x (rope (L.cons v h) * a) + dot (L.letter v) * (rope h * a) ∈ U := by
    rw [D.leibniz, add_right_comm, ← mul_assoc, ← add_mul]
    exact U.add_mem (L.mul_part
      (L.part_mono (Set.singleton_subset_iff.mpr ht)
        (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) (L.d_cons X e x v h))
      (lo ha))
      (L.mul_part (L.part_grade _ _ minus (cord _))
        (lo (L.part_d both x ha)))
  refine ⟨lo, L.part_mono (Set.subset_insert _ _) le_rfl, ?_, @van, ?_, ?_⟩
  · intro a ha
    refine generate (U.comap H) ?_ ?_ ha
    · intro b hb; show H b ∈ U; rw [van hb]; exact U.zero_mem
    · intro v h b hb
      show H _ ∈ U; rw [top hb]
      exact L.mul_part (cord _) (lo hb)
  · intro a ha
    refine generate (U.comap (D.d x ∘ₗ H + LinearMap.id)) ?_ ?_ ha
    · intro b hb
      change D.d x (H b) + b ∈ U
      rw [van hb, map_zero, zero_add]
      exact hb
    · intro v h b hb
      change D.d x (H _) + _ ∈ U
      rw [top hb, L.snd_letter]
      exact link v h b hb
  · intro a ha
    refine gen (K.comap (H ∘ₗ D.d x + LinearMap.id)) ?_ ha
    intro h b hb
    let W := (K.comap (H ∘ₗ D.d x + LinearMap.id)).comap
      ((LinearMap.mul ℂ _).flip b ∘ₗ rope.lin)
    have t : W = ⊤ := by
      refine L.h_ext W ?_ ?_
      · change H (D.d x (rope 1 * b)) + rope 1 * b ∈ K
        rw [map_one, one_mul, van (lo (L.part_d both x hb)), zero_add]
        exact hb
      · intro v j
        have l := van (link v j b hb)
        rw [map_add, top hb, L.snd_letter] at l
        exact show H (D.d x _) + _ ∈ K from Eq.mp (congrArg (· ∈ K) l.symm) K.zero_mem
    exact show h ∈ W by rw [t]; trivial

end CoefficientSystem.FreeFactors

end

end OAI.CategoryTheory.GroupoidCoefficients
