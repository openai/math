import OAI.CategoryTheory.GroupoidCoefficients.LeafExtensions
import OAI.CategoryTheory.GroupoidCoefficients.WeightExcess

/-!
The coefficient system of functions satisfies the Beck–Chevalley criterion for free presentations.
-/

/-! The gluing test on a common vertex set. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open scoped Classical TensorProduct
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG _root_.CategoryTheory DG OAI.Geometry.Skein.EnhancedSewing

variable {P N : Type} [Group P] [Group N]
variable {S : DilationGroup P} {R : DilationGroup N} {h : PhaseMode}
variable {X Y Z T : PresentedGroupoid}

lemma LabelledWord.holonomyAction (h : PhaseMode) (I : Type) :
    CellExtensions.SpansCoefficients (fun x : LabelledWord h I => x.representation) :=
  (LabelledWord.gaugeMatrix_span h I).le

lemma WeightedFamily.section_weightBounds {A : ParameterSpace S} (D : WeightedFamily A)
    {i w} {a : A.CoordinateRing ⊗[ℂ] D.A}
    (g : a ∈ D.algebraFamily.dg.component i) (t : a ∈ eigenspace D.operator.toLinearMap w)
    (ne : a ≠ 0) :
    WeightBounds w (totalDegree i) := by
  have h := D.identifiesEigenspace_layerIn w
  obtain ⟨v, rfl⟩ := h.lift t
  refine D.within_layer_sections w ((D.layerIn w).link.grade.reflect h.inj g) ?_
  intro e
  exact ne (by rw [e, map_zero])

namespace CoefficientSystem

def weightStructure (O : GroupoidCoefficients.CoefficientSystem S) (X : PresentedGroupoid) :
    (O.groupoidSystem.algebra X).WeightStructure where
  operator := O.weights.step X
  diagonalizable := O.diagonalizable X
  bound g t n := sub_nonneg.mpr ((O.family X).section_weightBounds g t n).high

namespace FreeFactors

variable {i : X.V ⥤ Y.V} {j : X.V ⥤ Z.V} {u : Y.V ⥤ T.V} {v : Z.V ⥤ T.V}
variable {O : GroupoidCoefficients.CoefficientSystem S} (L : O.FreeFactors)
  (B : GroupSplitting h S R) (s : SquareIndexing i j u v)

lemma stable_supportedOn (X I J) : (O.weightStructure X).Stable (L.supportedOn X I J) where
  grade := L.supportedOn_grade _ _
  gauge := L.supportedOn_gauge _ _
  stable_weightOperator _ := L.supportedOn_weights

private lemma sum_empty (A : Type) :
    Bijective (Sum.elim (Empty.elim : Empty → A) id) := by
  constructor
  · rintro (x|x) (y|y) h
    · cases x
    · cases x
    · cases y
    · exact congrArg Sum.inr h
  · exact fun x => ⟨.inr x, rfl⟩

private lemma swap (A C : Type) :
    Bijective (Sum.elim Sum.inr Sum.inl : A ⊕ C → C ⊕ A) := by
  have e : Sum.elim Sum.inr Sum.inl = (Equiv.sumComm A C : _ → _) := by
    funext x; cases x <;> rfl
  rw [e]
  exact Equiv.bijective _

include L
lemma squareIndexing (e : i ⋙ u = j ⋙ v) :
    BeckChevalley (O.groupoidSystem.mapCategory B s.north) (O.groupoidSystem.mapCategory B s.west)
      (O.groupoidSystem.mapCategory B s.east) (O.groupoidSystem.mapCategory B s.south) := by
  have sq : CommSq (O.groupoidSystem.mapCategory B s.north) (O.groupoidSystem.mapCategory B s.west)
      (O.groupoidSystem.mapCategory B s.east) (O.groupoidSystem.mapCategory B s.south) := by
    constructor
    rw [← GroupoidSystem.mapCategory_comp, ← GroupoidSystem.mapCategory_comp]
    exact congrArg (O.groupoidSystem.mapCategory B) (s.comm e)
  refine GradedEquivariantDGA.bc (B.productGroup s.A) (O.groupoidSystem.induced s.north)
    LabelledWord.representation
    (O.groupoidSystem.induced s.west) (O.groupoidSystem.induced s.east) (O.groupoidSystem.induced s.south)
    sq (LabelledWord.holonomyAction h s.A) (O.weightStructure s.nw) (O.weightStructure s.ne)
    ((O.map s.north).take_operator) _ (L.stable_supportedOn s.ne ∅ Set.univ) ?_ ?_
  · refine L.free s.preservesGenerators_north (PreservesGenerators.refl s.ne) Function.bijective_id
      (sum_empty s.ne.E) _ (fun x a => ?_)
    rw [GroupoidSystem.induced_id]; rfl
  · exact L.free s.preservesGenerators_south s.preservesGenerators_east Function.bijective_id
      (swap s.sw.E s.ne.E) _ (fun _ _ => rfl)

end FreeFactors
end CoefficientSystem

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open scoped Classical TensorProduct
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG _root_.CategoryTheory DG OAI.Geometry.Skein.EnhancedSewing

variable {P N : Type} [Group P] [Group N]
variable {S : DilationGroup P} {R : DilationGroup N} {h : PhaseMode}
variable {X Y Z T : PresentedGroupoid}

variable {B : GroupSplitting h S R}

theorem CoefficientSystem.FreeFactors.excision {O : GroupoidCoefficients.CoefficientSystem S}
    (L : O.FreeFactors)
    (r : (functionSystem S).PreservesEssSurj B) :
    O.groupoidSystem.HasExcision B :=
  GroupoidSystem.ExcisionCriteria.hasExcision ⟨fun _ l => L.fullyFaithful_leafExtension B l,
      L.squareIndexing B⟩
    (GroupoidSystem.Map.preservesEssSurj (GroupMap.id B) O.includeFunctions r)

namespace GroupoidSystem

open DG.DGCat Restriction

lemma Map.dk_step {D E : GroupoidSystem S} (B : GroupSplitting h S R)
    (m : D.Hom E) (X : PresentedGroupoid) (i : Bijective (m.step X).h) :
    DKEquivalence (m.component (GroupMap.id B) X) := by
  let s := m.step X
  refine ⟨fullyFaithful_vertical B s (s.crossing _ i.injective rfl ?_), ?_⟩
  · rw [LinearMap.range_eq_top.mpr i.surjective]
    have e : (E.algebra X).coefficientSpan (B.productGroup X.V) ⊤ = ⊤ := by
      refine top_unique fun x _ => GradedEquivariantDGA.ceAlgebra_induction x
        (motive := fun x => x ∈ _) (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
        (fun _ _ => GradedEquivariantDGA.reach_formTensor _ _ Submodule.mem_top)
    rw [e]
    exact AcyclicQuotient.refl ..
  · exact fun y => ⟨y, Morita.BundledCategory.Isomorphic.refl ..⟩

lemma HasExcision.of_equiv {D E : GroupoidSystem S} (m : D.Hom E)
    (i : ∀ X, Bijective (m.step X).h)
    (r : D.PreservesEssSurj B) (v : E.HasExcision B) :
    D.HasExcision B := by
  let u := GroupMap.id B
  have h (X) : DKEquivalence (m.component u X) := m.dk_step B X (i X)
  refine ⟨r, ?_, ?_⟩
  · intro X Y F _
    refine ⟨QuasiFullyFaithful.left ?_ (h Y).1, r F⟩
    rw [m.enter_mapCategory u F]
    exact (h X).1.comp (v.dk F).1
  · intro X Y Z T f g p q w
    refine (BeckChevalley.morita_iff ?_ (v.bc w).sq (h X).morita (h Y).morita (h Z).morita
        (h T).morita
      (m.enter_mapCategory u f) (m.enter_mapCategory u g) (m.enter_mapCategory u p) (m.enter_mapCategory u q)).mpr (v.bc w)
    exact ⟨by rw [← mapCategory_comp, ← mapCategory_comp, w.comm]⟩

end GroupoidSystem

namespace TrivialSystem

open SuperAlgebra

def scalar (X : ParameterSpace S) : WeightedFamily X where
  A := base
  algebraFamily := AlgebraFamily.plain X base.gra base.super (RationalRep.trivial _ _)
    (fun _ _ _ => rfl) ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  weightOperator := .id ℂ _
  action _ _ := rfl
  diff _ _ := rfl
  weighted := by
    refine ⟨fun _ _ h => h, Diagonalizable.id, ?_, ?_⟩
    · intro w i a hw hi ne
      have h0 : a ∈ eigenspace LinearMap.id 0 := by rw [eigenspace_id_zero]; trivial
      obtain rfl : w = 0 := by
        by_contra bad
        exact ne ((Diagonalizable.id.projection_eq_self h0).symm.trans
            (Diagonalizable.id.other hw bad))
      have k : a ∈ base.L.component 0 := base.gra.scalar a
      obtain rfl : i = 0 := by
        by_contra bad
        exact ne ((base.L.mem_component.mp hi).symm.trans (base.L.proj_eq_zero_of_ne bad k))
      exact WeightBounds.zero
    · refine ⟨Function.injective_id, ?_⟩
      change (Algebra.linearMap ℂ base).range = eigenspace LinearMap.id 0
      rw [eigenspace_id_zero]
      exact LinearMap.range_eq_top.mpr surjective_id

def coefficientSystem (S : DilationGroup P) : GroupoidCoefficients.CoefficientSystem S where
  family _ := TrivialSystem.scalar _
  map _ := {
    val := fun _ => LinearMap.id
    poly := fun _ => IsPolynomial.const _
    scales := fun _ _ _ => rfl
    equiv := fun _ _ _ => rfl
    comm := fun _ _ => rfl
    one := fun _ => rfl
    mul := fun _ _ _ => rfl
    intertwine := fun _ _ => rfl }
  unit _ _ _ := rfl
  comp _ _ _ _ := rfl

def vertexEdgeFactors (I J : Type) : VertexEdgeFactors I J base base base where
  vertexInclusion _ := 𝟙 base
  edgeInclusion _ := 𝟙 base
  coproductData := by
    constructor
    · rintro (i|j) <;> exact .id base
    · exact top_unique fun c _ => Subalgebra.algebraMap_mem _ c
    · intro D f
      refine ⟨D.scalar, ?_⟩
      rintro (i|j) <;> exact Subsingleton.elim (α:=base ⟶ D) _ _

lemma gen {U : Submodule ℂ base} (h : 1 ∈ U) : U = ⊤ := by
  refine top_unique fun x _ => ?_
  change algebraMap ℂ base x ∈ U
  rw [Algebra.algebraMap_eq_smul_one]
  exact U.smul_mem _ h

def trivialFactors (S : DilationGroup P) : (coefficientSystem S).FreeFactors where
  Q := base
  H := base
  V := Unit
  letter := 0
  snd := 0
  snd_one := rfl
  snd_letter _ := rfl
  q_ext _ h _ := gen h
  cons := 0
  h_ext _ h _ := gen h
  vertexEdgeFactors X := vertexEdgeFactors X.V X.E
  invariantImage_vertexInclusion _ _ := ⟨fun _ a => ⟨a, rfl⟩, fun a => ⟨a, rfl⟩⟩
  invariantImage_edgeInclusion _ _ := ⟨fun _ a => ⟨a, rfl⟩, fun a => ⟨a, rfl⟩⟩
  d_vertexInclusion _ _ _ _ := rfl
  d_cons _ _ _ _ a := by
    change (0 : base) + 0 * a ∈ (vertexEdgeFactors _ _).block _ _
    rw [zero_mul, zero_add]
    exact Subalgebra.zero_mem _
  map_vertexInclusion _ _ _ _ := rfl
  map_edgeInclusion _ _ _ _ _ _ := rfl

lemma bij (S : DilationGroup P) (X : PresentedGroupoid) :
    Bijective ((coefficientSystem S).includeFunctions.step X).h :=
  (TensorProduct.rid ℂ (X.holonomySpace S).CoordinateRing).symm.bijective

end TrivialSystem

theorem functionSystem_excision (r : (functionSystem S).PreservesEssSurj B) :
    (functionSystem S).HasExcision B :=
  GroupoidSystem.HasExcision.of_equiv (TrivialSystem.coefficientSystem S).includeFunctions
    (TrivialSystem.bij S) r ((TrivialSystem.trivialFactors S).excision r)

end

end OAI.CategoryTheory.GroupoidCoefficients
