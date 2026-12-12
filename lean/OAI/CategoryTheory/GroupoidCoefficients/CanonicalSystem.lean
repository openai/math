import OAI.CategoryTheory.GroupoidCoefficients.FunctionExcision
import OAI.CategoryTheory.GroupoidCoefficients.GeneratingLetters
import OAI.CategoryTheory.GroupoidCoefficients.HolonomyMaps
import OAI.CategoryTheory.GroupoidCoefficients.MatrixEvaluation
import OAI.CategoryTheory.GroupoidCoefficients.SystemsWithExcision

/-!
Infinitesimal gauge variation defines a square-zero differential on the vertex and edge algebras.
The resulting coefficient system satisfies excision.
-/

/-! The graph differential as an odd gauge field. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG _root_.CategoryTheory
open SuperAlgebra Shuffle

set_option backward.isDefEq.respectTransparency false

variable {P : Type} [Group P] {S : DilationGroup P}

namespace CoefficientModule

variable (D : CoefficientModule S)

variable {A : SuperAlgebra} {X Y : PresentedGroupoid} {i j k : X.V}

/-- Vertex gauge for the differential. -/
def endpointGauge (i : X.V) : Shuffle.Gauge D.desuspend (D.graphAlgebra X) where
  a := D.vertexLetter X i
  odd v := by
    rw [flipSign, scale_shiftGrading, map_smul, (D.grade_vertexLetter X i).scale]
    rw [show character minus (-step) = -1 by norm_num [character, minus, step, totalDegree]]
    rw [neg_one_smul]

namespace EvenEnd

variable {D}

abbrev pullGauge (u : D.EvenEnd) (a : Shuffle.Gauge D.desuspend A) :=
  a.pull D.desuspend u.m u.even_low

lemma pull_vary (u : D.EvenEnd) (a b : Shuffle.Gauge D.desuspend A)
    (p : Point D.desuspend A) :
    u.pull (vary a b p) =
      vary (u.pullGauge a) (u.pullGauge b) (u.pull p) :=
  pre_vary ..

end EvenEnd

variable (x : X.E → P)

abbrev transportedGauge (f : i ⟶ j) : Shuffle.Gauge D.desuspend (D.graphAlgebra X) :=
  (D.actionHom (X.pathProduct x f)).pullGauge (D.endpointGauge j)

lemma transportedGauge_id (i : X.V) :
    D.transportedGauge x (𝟙 i) = D.endpointGauge i := by
  rw [transportedGauge, X.pathProduct_id, map_one]
  rfl

lemma transportedGauge_comp (f : i ⟶ j) (g : j ⟶ k) :
    D.transportedGauge x (f ≫ g) =
      (D.actionHom (X.pathProduct x f)).pullGauge (D.transportedGauge x g) := by
  rw [transportedGauge, X.pathProduct_comp, map_mul]
  rfl

lemma actOnPoints_vary (g) (a b : Shuffle.Gauge D.desuspend A) (p : Point D.desuspend A) :
    D.actOnPoints g (vary a b p) =
      vary ((D.actionHom g).pullGauge a) ((D.actionHom g).pullGauge b) (D.actOnPoints g p) :=
  (D.actionHom g).pull_vary ..

def edgeVariation (f : i ⟶ j) : Point D.desuspend (D.graphAlgebra X).dual :=
  vary (D.endpointGauge i) (D.transportedGauge x f) (D.pathValue x f)

lemma edgeVariation_id (i : X.V) : D.edgeVariation x (𝟙 i) = 1 := by
  rw [edgeVariation, transportedGauge_id, pathValue_id, vary_one]

lemma edgeVariation_comp (f : i ⟶ j) (g : j ⟶ k) :
    D.edgeVariation x (f ≫ g) = D.edgeVariation x f * D.actOnPoints (X.pathProduct x f)
      (D.edgeVariation x g) := by
  rw [edgeVariation, edgeVariation, edgeVariation, actOnPoints_vary, transportedGauge_comp,
      pathValue_comp]
  exact (vary_mul ..).symm

lemma edgeVariation_inv (f : i ⟶ j) :
    D.edgeVariation x (inv f) =
      (D.actOnPoints (X.pathProduct x (inv f)) (D.edgeVariation x f))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← edgeVariation_comp, IsIso.inv_hom_id, edgeVariation_id]

def variationMap : D.graphAlgebra X ⟶ (D.graphAlgebra X).dual :=
  D.lift X (fun i => D.vertexMap X i ≫ Dual.incl _)
    (fun e => D.edgeVariation x (X.edge e))

lemma variationMap_vertexLetter (i v) :
    D.variationMap x (D.vertexLetter X i v) = Dual.incl _ (D.vertexLetter X i v) := by
  rw [variationMap, lift_vertexLetter, SuperAlgebra.comp_apply, vertexMap_vertexGenerator]

lemma variationMap_edgeValue (e) :
    post D.desuspend (D.variationMap x) (D.edgeValue X e) = D.edgeVariation x (X.edge e) :=
  D.lift_edgeValue ..

lemma variationMap_pathValue (f : i ⟶ j) :
    post D.desuspend (D.variationMap x) (D.pathValue x f) = D.edgeVariation x f := by
  induction f using X.induction with
  | id => rw [pathValue_id,map_one,edgeVariation_id]
  | edge => rw [pathValue_edge,variationMap_edgeValue]
  | comp f g ih jh =>
    rw [pathValue_comp, edgeVariation_comp, map_mul, actOnPoints, EvenEnd.post_pull, jh, ih]
  | inv f ih =>
    rw [pathValue_inv, edgeVariation_inv, map_inv, actOnPoints, EvenEnd.post_pull, ih]

lemma variationMap_body :
    D.variationMap x ≫ Dual.body _ = 𝟙 _ := by
  refine D.graphAlgebra_ext X ?_ ?_
  · intro i v
    rw [SuperAlgebra.comp_apply, variationMap_vertexLetter, Dual.body_incl, SuperAlgebra.id_apply]
  · intro e
    rw [post_comp, variationMap_edgeValue, edgeVariation, body_vary, pathValue_edge, post_id]

lemma variationMap_poly (a : D.graphAlgebra X) :
    IsPolynomial (X.holonomySpace S).O (fun x => D.variationMap x a) := by
  have p (e : X.E) (v) :
      IsPolynomial (X.holonomySpace S).O (fun x => (D.transportedGauge x (X.edge e)).a v) :=
    ((D.ρ.poly v).comp (X.reg_pathProduct S (X.edge e))).map (D.vertexLetter X (X.tgt e))
  refine D.graphAlgebra_poly X (D.variationMap) ?_ ?_ a
  · intro i v
    simp only [variationMap_vertexLetter]
    exact IsPolynomial.const _
  · intro e
    simp only [variationMap_edgeValue, edgeVariation]
    exact family_vary (fun _ => IsPolynomial.const _) (p e) (D.pathValue_family _)

namespace Intertwines

variable {D x}
variable {F : X.V ⥤ Y.V} {y : Y.E → P}
  {u : X.V → D.EvenEnd} {c : ℂ} {m : D.graphAlgebra X ⟶ D.graphAlgebra Y}
  (h : D.Intertwines F x y u c m)
include h

lemma push_endpointGauge (i : X.V) :
    (D.endpointGauge i).push c m =
      ((u i).weightOperator c).pullGauge (D.endpointGauge (F.obj i)) := by
  refine Shuffle.Gauge.ext (fun v => ?_)
  change c • m (D.vertexLetter X i v) =
    D.vertexLetter Y (F.obj i) (c • (u i).m v)
  rw [h.vertexLetter, map_smul]

lemma push_transportedGauge (f : i ⟶ j) :
    (D.transportedGauge x f).push c m =
      ((u i).weightOperator c).pullGauge (D.transportedGauge y (F.map f)) := by
  refine Shuffle.Gauge.ext (fun v => ?_)
  change ((D.endpointGauge j).push c m).a _ = _
  rw [h.push_endpointGauge]
  change D.vertexLetter Y (F.obj j)
    ((((u j).weightOperator c) * D.actionHom (X.pathProduct x f)).m v) = _
  rw [h.scaling_natural]
  rfl

lemma push_edgeVariation (f : i ⟶ j) :
    post D.desuspend (Dual.map c m) (D.edgeVariation x f) =
      ((u i).weightOperator c).pull (D.edgeVariation y (F.map f)) := by
  rw [edgeVariation, post_vary, h.push_endpointGauge, h.push_transportedGauge, h.path,
      edgeVariation, EvenEnd.pull_vary]

lemma variationMap_map :
    D.variationMap x ≫ Dual.map c m = m ≫ D.variationMap y := by
  refine D.graphAlgebra_ext X ?_ ?_
  · intro i v
    rw [SuperAlgebra.comp_apply, variationMap_vertexLetter, Dual.map_incl,
      SuperAlgebra.comp_apply, h.vertexLetter, variationMap_vertexLetter]
  · intro e
    rw [post_comp, variationMap_edgeValue, h.push_edgeVariation, post_comp, h.edge,
      EvenEnd.post_pull, variationMap_pathValue]

end Intertwines

def differential : D.graphAlgebra X →ₗ[ℂ] D.graphAlgebra X :=
  Dual.velocity (D.variationMap x)

lemma differential_vertexLetter (i v) :
    D.differential x (D.vertexLetter X i v) = 0 := by
  change Dual.tangent _ (D.variationMap x _) = _
  rw [variationMap_vertexLetter, Dual.tangent_incl]

lemma differential_poly (a : D.graphAlgebra X) :
    IsPolynomial (X.holonomySpace S).O (fun x => D.differential x a) :=
  (D.variationMap_poly a).map (Dual.tangent _)

lemma differential_vector :
    Dual.OddDerivation (𝟙 _) (D.differential x) :=
  D.variationMap_body x ▸ Dual.vector (D.variationMap x)

lemma differential_mul (a b) :
    D.differential x (a*b) =
      D.differential x a * b + flipSign (D.graphAlgebra X).L a * D.differential x b :=
  (D.differential_vector x).mul a b

lemma differential_one : D.differential x 1 = 0 := by
  change Dual.tangent _ (D.variationMap x _) = _
  rw [map_one, Dual.tangent_one]

lemma differential_square (a) : D.differential x (D.differential x a) = 0 := by
  induction a using D.graphAlgebra_induction X with
  | dock => rw [differential_vertexLetter,map_zero]
  | yarn e b =>
    have h := D.variationMap_edgeValue x e
    rw [edgeVariation, pathValue_edge] at h
    exact square_velocity (D.variationMap x) (D.variationMap_body x)
      (D.endpointGauge (X.src e)) (D.transportedGauge x (X.edge e)) (D.edgeValue X e)
      (D.vertexLetter_square X (X.src e)) (fun _ _ => D.vertexLetter_square X _ _ _)
      (D.differential_vertexLetter x (X.src e)) (fun _ => D.differential_vertexLetter x _ _) h b
  | scalar =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, differential_one, smul_zero, map_zero]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | mul a b ha hb =>
    rw [differential_mul, map_add, differential_mul, differential_mul,
        (D.differential_vector x).odd,
      ha, hb, zero_mul, mul_zero, zero_add, add_zero, neg_mul, add_neg_cancel]

namespace Intertwines

variable {D x}
variable {F : X.V ⥤ Y.V} {y : Y.E → P}
  {u : X.V → D.EvenEnd} {c : ℂ} {m : D.graphAlgebra X ⟶ D.graphAlgebra Y}

lemma differential_map (h : D.Intertwines F x y u c m) (a) :
    D.differential y (m a) = c • m (D.differential x a) := by
  change Dual.tangent _ ((m ≫ D.variationMap y) a) = _
  rw [← h.variationMap_map, SuperAlgebra.comp_apply, Dual.tangent_map]
  rfl

lemma differential_plain (h : D.Intertwines F x y u 1 m) (a) :
    D.differential y (m a) = m (D.differential x a) :=
  (h.differential_map a).trans (one_smul ..)

end Intertwines

lemma differential_auto (z : GradingTorus) (a) :
    RepresentationTheory.Graded.scale (D.graphAlgebra X).L z
      (D.differential ((X.holonomySpace S).ν z x) a) =
      z.1.val • D.differential x (RepresentationTheory.Graded.scale (D.graphAlgebra X).L z a) := by
  change _ = z.1.val • D.differential x ((D.graphAlgebra X).auto z a)
  rw [(D.intertwines_auto x z).differential_map, smul_smul]
  have e : z.1.val * character z (-step) = 1 := by
    simp [character, step, totalDegree]
  rw [e, one_smul]
  rfl

lemma differential_edgeMap (e b) :
    D.differential x (D.edgeMap X e b) =
      Dual.tangent _ ((vary (D.endpointGauge (X.src e))
        (D.transportedGauge x (X.edge e)) (D.edgeValue X e)).hom b) := by
  change Dual.tangent _ ((post D.desuspend (D.variationMap x) (D.edgeValue X e)).hom b) = _
  rw [variationMap_edgeValue, edgeVariation, pathValue_edge]

lemma differential_edgeLetter (e v) :
    D.differential x (D.edgeLetter X e v) =
      D.vertexLetter X (X.tgt e) (D.ρ (x e) v) - D.vertexLetter X (X.src e) v := by
  rw [edgeLetter, LinearMap.comp_apply, SuperAlgebra.Hom.lin_apply, differential_edgeMap,
    tangent_vary_letter, transportedGauge, X.pathProduct_edge]
  rfl

private lemma cup_block (E : Subalgebra ℂ (D.graphAlgebra X))
    {a b : D.edgeAlgebra →ₗ[ℂ] D.graphAlgebra X}
    (ha : ∀ h, a h ∈ E) (hb : ∀ h, b h ∈ E)
    (h : D.edgeAlgebra) :
    convolution D.desuspend a b h ∈ E := by
  rw [convolution_apply]
  generalize delta D.desuspend h = t
  induction t with
  | add _ _ ia ib => rw [map_add]; exact E.add_mem ia ib
  | tmul => rw [tensorEvaluate_tmul]; exact E.mul_mem (ha _) (hb _)

lemma differential_cons (e v b) :
    D.differential x (D.edgeMap X e (cons D.desuspend v b)) +
      D.vertexLetter X (X.src e) v * D.edgeMap X e b ∈
      (D.tensorFactors X).block {X.tgt e} {e} := by
  rw [D.differential_edgeMap, tangent_vary_cons,
    show (D.endpointGauge (X.src e)).a = D.vertexLetter X (X.src e) from rfl,
    show (D.edgeValue X e).hom = D.edgeMap X e from rfl,
    sub_add_cancel]
  refine D.cup_block _ ?_ ?_ _
  · intro h
    change flipSign (D.graphAlgebra X).L (D.edgeMap X e h) ∈ _
    rw [← (D.edgeMap X e).flip]
    exact (D.tensorFactors X).edgeInclusion_mem (Set.mem_singleton e) _
  · intro h
    exact (D.tensorFactors X).vertexInclusion_mem (Set.mem_singleton (X.tgt e)) _

end CoefficientModule

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG _root_.CategoryTheory
open SuperAlgebra Shuffle

set_option backward.isDefEq.respectTransparency false

variable {P : Type} [Group P] {S : DilationGroup P}

namespace CoefficientModule

variable (D : CoefficientModule S)

def algebraFamily (X : PresentedGroupoid) :
    AlgebraFamily (X.holonomySpace S) (D.graphAlgebra X) where
  L := (D.graphAlgebra X).L
  ρ := D.gaugeAction X
  compat := D.gaugeAction_compat X
  d := D.differential
  poly := D.differential_poly
  square := D.differential_square
  raises z x := D.differential_auto x z
  equiv g x v := ((D.intertwines_gaugeMap x g).differential_plain v).symm
  unit := (D.graphAlgebra X).gra.unit
  degree := (D.graphAlgebra X).gra.mul
  super := (D.graphAlgebra X).super
  acts := D.gaugeAction_acts X
  leibniz := D.differential_mul

def weightedFamily (X : PresentedGroupoid) : WeightedFamily (X.holonomySpace S) where
  A := D.graphAlgebra X
  algebraFamily := D.algebraFamily X
  weightOperator := (D.weightAction X).alg
  weighted := D.graphAlgebra_weighted X
  action := D.weightAction_gaugeAction X
  diff x a := (D.intertwines_weightAction x).differential_plain a

variable {X Y : PresentedGroupoid}

def familyMap (F : X.V ⥤ Y.V) :
    (D.weightedFamily X).Map (D.weightedFamily Y) (PresentedGroupoid.pullback S F) where
  val y := (D.inducedMap F y).lin
  poly := D.inducedMap_poly F
  scales z y a := DFunLike.congr_fun (D.inducedMap_auto F y z) a
  equiv g y a := DFunLike.congr_fun (D.inducedMap_gaugeMap F y g) a
  comm y a := (D.intertwines_inducedMap F y).differential_plain a
  one y := map_one (D.inducedMap F y)
  mul y := map_mul (D.inducedMap F y)
  intertwine y a := (DFunLike.congr_fun (D.inducedMap_weightAction F y) a).symm

def system : GroupoidCoefficients.CoefficientSystem S where
  family := D.weightedFamily
  map := D.familyMap
  unit _ x a := DFunLike.congr_fun (D.inducedMap_id x) a
  comp F G z a := DFunLike.congr_fun (D.inducedMap_comp F G z) a

lemma changeBasis_vertexMap (u : X.V → D.EvenEnd) (c i q) :
    D.changeBasis X u c (D.vertexMap X i q) = D.vertexMap X i ((u i).mapVertex q) :=
  (D.tensorFactors X).lift_vertexInclusion ..

lemma invariantImage_vertexMap (X : PresentedGroupoid) (i) :
    InvariantImage (D.weightedFamily X) (D.vertexMap X i) where
  gauge g a := ⟨_, (D.changeBasis_vertexMap (D.actionHom ∘ g) 1 i a).symm⟩
  weightsStable a := ⟨_, (D.changeBasis_vertexMap (fun _ => D.weightEnd) 1 i a).symm⟩

lemma invariantImage_edgeMap (X : PresentedGroupoid) (e) :
    InvariantImage (D.weightedFamily X) (D.edgeMap X e) where
  gauge g a := ⟨_, (D.changeBasis_edgeMap X (D.actionHom ∘ g) 1 e a).symm⟩
  weightsStable a := ⟨_, (D.changeBasis_edgeMap X (fun _ => D.weightEnd) 1 e a).symm⟩

lemma differential_vertexMap (x : X.E → P) (i q) :
    D.differential x (D.vertexMap X i q) = 0 := by
  rw [← SquareZero.decompose q, map_add, map_smul, map_one, map_add, map_smul,
    differential_one, smul_zero, zero_add]
  exact D.differential_vertexLetter x i _

lemma inducedMap_vertexMap (F : X.V ⥤ Y.V) (y i q) :
    D.inducedMap F y (D.vertexMap X i q) = D.vertexMap Y (F.obj i) q :=
  (D.tensorFactors X).lift_vertexInclusion ..

def freeFactors : D.system.FreeFactors where
  Q := D.vertexAlgebra
  H := D.edgeAlgebra
  V := D.V
  letter := SquareZero.letter
  snd := SquareZero.snd
  snd_one := SquareZero.snd_one
  snd_letter := SquareZero.snd_letter
  q_ext W h k := by
    refine top_unique (fun q _ => ?_)
    rw [← SquareZero.decompose q]
    exact W.add_mem (W.smul_mem _ h) (k _)
  cons := cons D.desuspend
  h_ext W h k := by
    refine top_unique (fun q t => ?_)
    clear t
    induction q using Shuffle.induction with
    | one => exact h
    | cons => exact k _ _
    | add => exact W.add_mem ‹_› ‹_›
    | smul => exact W.smul_mem _ ‹_›
  vertexEdgeFactors := D.tensorFactors
  invariantImage_vertexInclusion := D.invariantImage_vertexMap
  invariantImage_edgeInclusion := D.invariantImage_edgeMap
  d_vertexInclusion _ i x := D.differential_vertexMap x i
  d_cons _ e x := D.differential_cons x e
  map_vertexInclusion := D.inducedMap_vertexMap
  map_edgeInclusion F φ h y := D.inducedMap_preservesGenerators F y φ h

end CoefficientModule

end

end OAI.CategoryTheory.GroupoidCoefficients

/-! Concrete fiber calculations at dots. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG _root_.CategoryTheory
open SuperAlgebra Shuffle

set_option backward.isDefEq.respectTransparency false

variable {P : Type} [Group P] {S : DilationGroup P}

namespace CoefficientModule

variable (D : CoefficientModule S)

open scoped TensorProduct

variable (I : Type)

def discreteDGA := (D.graphAlgebra (discretePresentation I)).gra.zeroDifferential

def vertexInsertion (i : I) :
    GroupoidCoefficients.SquareZero D.V →ₐ[ℂ] D.graphAlgebra (discretePresentation I) :=
  (D.vertexMap (discretePresentation I) i).alg

lemma vertexInsertion_vertexCompatibility :
    VertexCompatibility D (D.discreteDGA I) (D.weightAction (discretePresentation I)).alg
      (D.gaugeAction (discretePresentation I))
    (D.vertexInsertion I) where
  vertexMap_dmap i := ⟨((D.tensorFactors (discretePresentation I)).regular_vertexInclusion i).graded,
    fun _ => map_zero (D.vertexInsertion I i)⟩
  vertexMap_action i g q := D.changeBasis_vertexMap (D.actionHom ∘ g) 1 i q
  vertexMap_weightOperator i q := D.changeBasis_vertexMap (fun _ => D.weightEnd) 1 i q

lemma vertexInsertion_weightSplitting :
    WeightSplitting D (D.discreteDGA I) (D.weightAction (discretePresentation I)).alg
      (D.vertexInsertion I) where
  d_zero _ := rfl
  weighted := D.graphAlgebra_weighted (discretePresentation I)
  diagonal_eq hw hi ha :=
    (D.weightedAlgebra_full (discretePresentation I)).extremal hw hi ha ⟨fun e => nomatch e⟩
  seed_bijective n := D.letters_capture (discretePresentation I) n Sum.inl
    ⟨Sum.inl_injective, fun | .inl i => ⟨i,rfl⟩ | .inr e => nomatch e⟩
    _ (fun i v => sumInclusions_single D (D.vertexInsertion I) n i v)
  single i _ := by
    let : Subsingleton ((discretePresentation I).V ⊕ (discretePresentation I).E) := ⟨by
      rintro (i|e) (j|e')
      · exact congrArg Sum.inl (Subsingleton.elim (α := I) _ _)
      · exact nomatch e'
      · exact nomatch e
      · exact nomatch e⟩
    exact (D.tensorFactors (discretePresentation I)).coproductData.singleton_bijective (.inl i)

lemma discretePresentation_differential (x) (a : D.graphAlgebra (discretePresentation I)) :
    D.differential x a = 0 := by
  induction a using D.graphAlgebra_induction (discretePresentation I) with
  | dock => exact D.differential_vertexLetter ..
  | yarn e => exact nomatch e
  | scalar => rw [Algebra.algebraMap_eq_smul_one,map_smul,differential_one,smul_zero]
  | add => simp [*]
  | mul => rw [differential_mul]; simp [*]

def evaluateDiscrete : D.graphAlgebra (discretePresentation I) →ₐ[ℂ]
    ((discretePresentation I).holonomySpace S).CoordinateRing ⊗[ℂ] D.graphAlgebra
      (discretePresentation I) :=
  Algebra.TensorProduct.includeRight

lemma eval_evaluateDiscrete (a x) :
    ((discretePresentation I).holonomySpace S).evalTensor x (D.evaluateDiscrete I a) = a :=
  ((discretePresentation I).holonomySpace S).evalTensor_right ..

lemma evaluateDiscrete_bijective : Bijective (D.evaluateDiscrete I) := by
  let x : (discretePresentation I).E → P := fun e => nomatch e
  refine ⟨?_, ?_⟩
  · intro a b h
    rw [← D.eval_evaluateDiscrete I a x, h, eval_evaluateDiscrete]
  · intro y
    exact ⟨((discretePresentation I).holonomySpace S).evalTensor x y,
        ((discretePresentation I).holonomySpace S).evalTensor_ext fun x' => by
      have e : x = x' := funext fun e => nomatch e
      rw [eval_evaluateDiscrete, e]⟩

lemma evaluateDiscrete_dmap :
    IsDGMap (D.discreteDGA I) (D.algebraFamily (discretePresentation I)).dg
      (D.evaluateDiscrete I) := by
  refine ⟨((discretePresentation I).holonomySpace S).tensorGrading_right
      (D.graphAlgebra (discretePresentation I)).gra,
    fun a => ((discretePresentation I).holonomySpace S).evalTensor_ext fun x => ?_⟩
  change _ = ((discretePresentation I).holonomySpace S).evalTensor _
    ((D.algebraFamily (discretePresentation I)).toDifferentialFamily.diff _)
  rw [eval_evaluateDiscrete, DifferentialFamily.eval_diff]
  exact (D.discretePresentation_differential I x _).symm

lemma evaluateDiscrete_operator (a) :
    D.evaluateDiscrete I ((D.weightAction (discretePresentation I)).alg a) =
      (D.weightedFamily (discretePresentation I)).operator (D.evaluateDiscrete I a) :=
  ((discretePresentation I).holonomySpace S).evalTensor_ext fun x => by
    rw [eval_evaluateDiscrete]; erw [(D.weightedFamily (discretePresentation I)).eval_operator, D.eval_evaluateDiscrete I a x]
    rfl

lemma evaluateDiscrete_gaugeAction (g a) :
    (D.algebraFamily (discretePresentation I)).toDifferentialFamily.gauge g
      (D.evaluateDiscrete I a) =
      D.evaluateDiscrete I (D.gaugeAction (discretePresentation I) g a) :=
  ((discretePresentation I).holonomySpace S).inducedAction_right
    (D.gaugeAction (discretePresentation I)) g a

def evaluateVertex (i : I) := (D.evaluateDiscrete I).comp (D.vertexInsertion I i)

lemma evaluateVertex_weightSplitting :
    WeightSplitting D (D.algebraFamily (discretePresentation I)).dg
      (D.weightedFamily (discretePresentation I)).operator
    (D.evaluateVertex I) :=
  (D.vertexInsertion_weightSplitting I).transfer (D.evaluateDiscrete I)
    (D.evaluateDiscrete_bijective I)
    (D.evaluateDiscrete_dmap I) (D.evaluateDiscrete_operator I) (fun _ _ => rfl)

lemma evaluateVertex_vertexCompatibility :
    VertexCompatibility D (D.algebraFamily (discretePresentation I)).dg
      (D.weightedFamily (discretePresentation I)).operator
    (D.algebraFamily (discretePresentation I)).toDifferentialFamily.gauge (D.evaluateVertex I) where
  vertexMap_dmap i := (D.evaluateDiscrete_dmap I).comp ((D.vertexInsertion_vertexCompatibility I).vertexMap_dmap i)
  vertexMap_action i g a := by
    simp only [evaluateVertex, AlgHom.comp_apply, evaluateDiscrete_gaugeAction,
        (D.vertexInsertion_vertexCompatibility I).vertexMap_action]
  vertexMap_weightOperator i a := by
    simp only [evaluateVertex, AlgHom.comp_apply]
    erw [← D.evaluateDiscrete_operator I (D.vertexInsertion I i a),
        (D.vertexInsertion_vertexCompatibility I).vertexMap_weightOperator]

variable {I} {K : Type}

lemma evaluateVertex_row (f : I → K) (i a) :
    (D.familyMap (discretePresentationMap f)).take (D.evaluateVertex I i a) =
      D.evaluateVertex K (f i) a :=
  ((discretePresentation K).holonomySpace S).evalTensor_ext fun y => by
    simp only [evaluateVertex, AlgHom.comp_apply]
    erw [(D.familyMap (discretePresentationMap f)).eval_take,
      D.eval_evaluateDiscrete I (D.vertexInsertion I i a), D.eval_evaluateDiscrete K (D.vertexInsertion K (f i) a)]
    exact D.inducedMap_vertexMap (discretePresentationMap f) y i a

end CoefficientModule

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG _root_.CategoryTheory
open SuperAlgebra Shuffle

set_option backward.isDefEq.respectTransparency false

variable {P : Type} [Group P] {S : DilationGroup P}

namespace CoefficientModule

variable (D : CoefficientModule S)

variable {A : SuperAlgebra}

lemma pull_letter (t : D.EvenEnd) (p : Point D.desuspend A) (v) :
    (t.pull p).hom (letter D.desuspend v) = p.hom (letter D.desuspend (t.m v)) := by
  change p.hom (t.mapEdge (letter D.desuspend v)) = _
  rw [EvenEnd.mapEdge, map_letter]

variable {X Y : PresentedGroupoid} {i j k : X.V}

def pathLetter (x : X.E → P) (f : i ⟶ j) : D.V →ₗ[ℂ] D.graphAlgebra X :=
  (D.pathValue x f).hom.lin ∘ₗ letter D.desuspend

lemma pathLetter_edge (x : X.E → P) (e) :
    D.pathLetter x (X.edge e) = D.edgeLetter X e := by
  rw [pathLetter, pathValue_edge]
  rfl

lemma pathLetter_comp (x : X.E → P) (f : i ⟶ j) (g : j ⟶ k) (v) :
    D.pathLetter x (f ≫ g) v =
      D.pathLetter x f v + D.pathLetter x g (D.ρ (X.pathProduct x f) v) := by
  rw [pathLetter, LinearMap.comp_apply, Hom.lin_apply, pathValue_comp, mul_letter, actOnPoints,
      pull_letter]
  rfl

lemma weightAction_pathLetter (x : X.E → P) (f : i ⟶ j) (v) :
    D.weightAction X (D.pathLetter x f v) = D.pathLetter x f (D.operator v) := by
  have h := (D.intertwines_weightAction x).path f
  rw [EvenEnd.rate_one, Functor.id_map] at h
  have a := DFunLike.congr_fun (congrArg Point.hom h) (letter D.desuspend v)
  rw [pull_letter] at a
  exact a

lemma pathLetter_mem (x : X.E → P) (f : i ⟶ j) (n : ℕ) (v : (D.diagonalPart n).V) :
    D.pathLetter x f (D.includePart n v) ∈ eigenspace (D.weightAction X).lin (1, n) := by
  have h : D.includePart n v ∈ diagonal D.L n := v.property
  rw [mem_eigenspace, Hom.lin_apply, weightAction_pathLetter, D.operator_diagonal h, map_smul]

lemma inducedMap_edgeLetter (F : X.V ⥤ Y.V) (y e v) :
    D.inducedMap F y (D.edgeLetter X e v) =
      D.pathLetter y (F.map (X.edge e)) v :=
  DFunLike.congr_fun (congrArg Point.hom (D.inducedMap_edgeValue F y e)) (letter D.desuspend v)

variable (E : Type)

abbrev FirstWeightSpace := eigenspace (D.weightAction (bouquet E)).lin (1, 2)

def vertexComponent : (D.diagonalPart 2).V →ₗ[ℂ] D.FirstWeightSpace E :=
  (D.vertexLetter (bouquet E) default ∘ₗ D.includePart 2).codRestrict (D.FirstWeightSpace E)
    (fun v => D.letters_mem (bouquet E) 2 (.inl default) (D.includePart 2 v) v.property)

def edgeComponent (e : E) : (D.diagonalPart 2).V →ₗ[ℂ] D.FirstWeightSpace E :=
  (D.edgeLetter (bouquet E) e ∘ₗ D.includePart 2).codRestrict (D.FirstWeightSpace E)
    (fun v => D.letters_mem (bouquet E) 2 (.inr e) (D.includePart 2 v) v.property)

def pathComponent (x : E → P) (w : LoopGroup E) : (D.diagonalPart 2).V →ₗ[ℂ] D.FirstWeightSpace E :=
  (D.pathLetter (X := bouquet E) x (asLoop E w) ∘ₗ D.includePart 2).codRestrict
    (D.FirstWeightSpace E)
    (D.pathLetter_mem (X := bouquet E) x (asLoop E w) 2)

lemma firstWeightSpace_bijective :
    Bijective (vertexEdgeSum (D.vertexComponent E) (D.edgeComponent E)) := by
  let t : Option E ≃ (bouquet E).V ⊕ (bouquet E).E :=
    (Equiv.optionEquivSumPUnit E).trans (Equiv.sumComm _ _)
  let f := vertexEdgeSum (D.vertexComponent E) (D.edgeComponent E)
  have h := D.letters_capture (bouquet E) 2 t t.bijective
    ((D.FirstWeightSpace E).subtype ∘ₗ f) (by
      rintro (_ | e) v
      · unfold f
        rw [LinearMap.comp_apply, vertexEdgeSum_none]
        rfl
      · unfold f
        rw [LinearMap.comp_apply, vertexEdgeSum_some]
        rfl)
  refine ⟨fun _ _ hxy => h.inj (congrArg Subtype.val hxy), fun y => ?_⟩
  obtain ⟨x, hx⟩ := h.lift y.property
  exact ⟨x, Subtype.ext hx⟩

abbrev firstWeightSpaceDifferentialFamily :
    DifferentialFamily (ParameterSpace.bouquetSpace S E) (D.FirstWeightSpace E) :=
  (D.system.bouquetFamily E).layer (1, 2)

lemma vertexComponent_grade :
    OAI.RepresentationTheory.Graded.PreservesDegree (D.diagonalPart 2).L (D.firstWeightSpaceDifferentialFamily E).L (D.vertexComponent E) :=
  fun _ _ h => ((D.system.bouquetFamily E).lift_grade_iff (1, 2)).mpr
    (D.grade_vertexLetter (bouquet E) default (D.enter_grade 2 h))

lemma edgeComponent_shift (e : E) :
    Shift (D.diagonalPart 2).L (D.firstWeightSpaceDifferentialFamily E).L (-step)
      (D.edgeComponent E e) :=
  fun _ _ h => ((D.system.bouquetFamily E).lift_grade_iff (1, 2)).mpr
    (D.low_edgeLetter (bouquet E) e (D.enter_grade 2 h))

lemma vertexComponent_maps :
    (D.diagonalPart 2).ρ.Intertwines (D.firstWeightSpaceDifferentialFamily E).ρ
      (D.vertexComponent E) :=
  fun g v => Subtype.ext (D.changeBasis_vertexLetter (bouquet E) (fun _ => D.actionHom g)
    1 default (D.includePart 2 v)).symm

lemma edgeComponent_maps (e : E) :
    (D.diagonalPart 2).ρ.Intertwines (D.firstWeightSpaceDifferentialFamily E).ρ
      (D.edgeComponent E e) := by
  intro g v
  have h := D.changeBasis_edgeLetter (bouquet E) (fun _ => D.actionHom g) 1 e (D.includePart 2 v)
  rw [EvenEnd.rate_one] at h
  exact Subtype.ext h.symm

lemma d_vertexComponent (x v) :
    (D.firstWeightSpaceDifferentialFamily E).d x (D.vertexComponent E v) = 0 :=
  Subtype.ext (D.differential_vertexLetter (X := bouquet E) x default (D.includePart 2 v))

lemma d_edgeComponent (e : E) (x : E → P) (v) :
    (D.firstWeightSpaceDifferentialFamily E).d x (D.edgeComponent E e v) =
      D.vertexComponent E ((D.diagonalPart 2).ρ (x e) v) - D.vertexComponent E v :=
  Subtype.ext (D.differential_edgeLetter (X := bouquet E) x e (D.includePart 2 v))

lemma pathComponent_generatorLoop (x : E → P) (e v) :
    D.pathComponent E x (generatorLoop e) v = D.edgeComponent E e v :=
  Subtype.ext (DFunLike.congr_fun (D.pathLetter_edge (X := bouquet E) x e) (D.includePart 2 v))

lemma pathComponent_mul (x : E → P) (w u v) :
    D.pathComponent E x (w*u) v = D.pathComponent E x u v +
      D.pathComponent E x w ((D.diagonalPart 2).ρ (evaluateLoops x u) v) :=
  Subtype.ext (D.pathLetter_comp (X := bouquet E) x (asLoop E u) (asLoop E w) (D.includePart 2 v))

def firstWeightDecomposition :
    VertexEdgeDecomposition (D.diagonalPart 2) (D.firstWeightSpaceDifferentialFamily E) where
  vertex := D.vertexComponent E
  edge := D.edgeComponent E
  bij := D.firstWeightSpace_bijective E
  vertex_grade := D.vertexComponent_grade E
  edge_shift := D.edgeComponent_shift E
  vertex_maps := D.vertexComponent_maps E
  edge_maps := D.edgeComponent_maps E
  d_vertex := D.d_vertexComponent E
  d_edge := D.d_edgeComponent E
  loopComponent := D.pathComponent E
  loopComponent_generatorLoop := D.pathComponent_generatorLoop E
  loopComponent_mul := D.pathComponent_mul E

variable {E} {I : Type}

lemma firstWeightSpace_vertex (s : E → LoopGroup I) (x v) :
    ((D.system.shift s).layer (1, 2)).val x ((D.firstWeightDecomposition E).vertex v) =
      (D.firstWeightDecomposition I).vertex v :=
  Subtype.ext (D.inducedMap_vertexLetter (substitution s) x default (D.includePart 2 v))

lemma firstWeightSpace_edge (s : E → LoopGroup I) (x e v) :
    ((D.system.shift s).layer (1, 2)).val x ((D.firstWeightDecomposition E).edge e v) =
      (D.firstWeightDecomposition I).loopComponent x (s e) v := by
  have h := D.inducedMap_edgeLetter (substitution s) x e (D.includePart 2 v)
  rw [substitution_edge] at h
  exact Subtype.ext h

end CoefficientModule

end

end OAI.CategoryTheory.GroupoidCoefficients

/-! Conclusion on color coefficients. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG _root_.CategoryTheory
open SuperAlgebra Shuffle

set_option backward.isDefEq.respectTransparency false

variable {P : Type} [Group P] {S : DilationGroup P}

namespace CoefficientModule

variable (D : CoefficientModule S)

def tensorStructure : D.system.TensorStructure D where
  monoidal := D.freeFactors.monoidal
  vertexMap := D.evaluateVertex
  vertexCompatibility := D.evaluateVertex_vertexCompatibility
  weightSplitting := D.evaluateVertex_weightSplitting
  vertexMap_row := D.evaluateVertex_row
  vertexEdgeDecomposition := D.firstWeightDecomposition
  vertex := D.firstWeightSpace_vertex
  on_edgeComponent := D.firstWeightSpace_edge

variable (U : CoefficientModule GL2Jet.dilationGroup)

def canonicalSystem : U.SystemWithExcision :=
  ⟨U.system, U.tensorStructure, U.freeFactors.excision (functionSystem_reaches jetGroupSplitting)⟩

opaque canonicalWitness : {a : U.SystemWithExcision // a = U.canonicalSystem} :=
  ⟨U.canonicalSystem, rfl⟩

def systemWithExcision : U.SystemWithExcision := U.canonicalWitness.val

end CoefficientModule

end

end OAI.CategoryTheory.GroupoidCoefficients
