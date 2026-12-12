import OAI.CategoryTheory.GroupoidCoefficients.FreeFactors
import OAI.Geometry.ExoticSphere.JetCharts.GaugeDescent

/-!
Loop bases and the word of an oriented boundary in a bouquet presentation of a surface.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open _root_.CategoryTheory OAI.RepresentationTheory.Graded OAI.Geometry.ExoticSphere.JetCharts

variable {D : CoefficientModule GL2Jet.dilationGroup}

def boundaryWord (s : Surface) (i : Legs s) (_ : Edges .annulus) : LoopGroup (Edges s) :=
  legWord s i generatorLoop

theorem evaluateLoops_boundaryWord {P : Type} [Group P] (s : Surface) (i : Legs s)
    (x : Edges s → P) (e : Edges .annulus) :
    evaluateLoops x (boundaryWord s i e) = legWord s i x := by
  rw [boundaryWord, legWord_map]
  exact congrArg (legWord s i) (funext fun _ => evaluateLoops_generatorLoop ..)

theorem wordMap_boundaryWord (s : Surface) (i : Legs s) :
    wordMap GL2Jet.dilationGroup (boundaryWord s i) = (legMap s i).actionMap :=
  ParameterSpace.Map.ext _ _ fun x => funext (evaluateLoops_boundaryWord s i x)

def inverseAnnulusLoop (e : Edges .annulus) : LoopGroup (Edges .annulus) := (generatorLoop e)⁻¹

theorem evaluateLoops_inverseAnnulusLoop {P : Type} [Group P] (x : Edges .annulus → P) (e) :
    evaluateLoops x (inverseAnnulusLoop e) = (x e)⁻¹ := by rw [inverseAnnulusLoop,map_inv,evaluateLoops_generatorLoop]

theorem wordMap_inverseAnnulusLoop :
    wordMap GL2Jet.dilationGroup inverseAnnulusLoop = reverse.actionMap :=
  ParameterSpace.Map.ext _ _ fun _ => funext (evaluateLoops_inverseAnnulusLoop _)

namespace BouquetSystem

variable (m : BouquetSystem D)

def surfaceFamily (s : Surface) : WeightedFamily (gaugeAction s) := m.bouquetFamily (Edges s)

/-- Collar map. -/
def leg (s : Surface) (i : Legs s) :
    (m.surfaceFamily .annulus).Map (m.surfaceFamily s) (legMap s i).actionMap :=
  (m.shift (boundaryWord s i)).retag _ (fun x => congrArg (fun f => f.toFun x)
      (wordMap_boundaryWord s i))

def coefficientFamilies : CoefficientFamilies where
  layer s p n := {
    V := (m.surfaceFamily s).WeightSpace (p+1, n)
    differentialFamily := (m.surfaceFamily s).layer (p+1, n) }
  collar i := (m.leg .pants i).layer (1, 2)

theorem coefficientFamilies_band : m.coefficientFamilies.Band := by
  intro s p n i a ha hn
  have h := (m.surfaceFamily s).within_layer (p+1, n) ha hn
  exact ⟨h.bottom, by simpa using h.low, h.high⟩

def weightTwoComparison (s : Surface) :
    VertexEdgeDecomposition (D.diagonalPart 2) (m.coefficientFamilies.layer s 0 2).differentialFamily :=
  m.vertexEdgeDecomposition (Edges s)

theorem collar_component (i x e v) :
    (m.coefficientFamilies.collar i).val x ((m.weightTwoComparison .annulus).edge e v) =
      (m.weightTwoComparison .pants).loopComponent x (legWord .pants i generatorLoop) v :=
  m.component (boundaryWord .pants i) x e v

end BouquetSystem

namespace VertexEdgeDecomposition
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic

variable {P : Type} [Group P] {S : DilationGroup P} {E : Type}
  {R : CoefficientModule S} {V : Type} [AddCommGroup V] [Module ℂ V]
  {C : DifferentialFamily (ParameterSpace.bouquetSpace S E) V} (L : VertexEdgeDecomposition R C)

/-- Vertex/port coordinates. -/
def parts : V ≃ₗ[ℂ] (Option E →₀ R.V) := (LinearEquiv.ofBijective _ L.bij).symm

theorem parts_vertex (v) : L.parts (L.vertex v) = Finsupp.single none v :=
  (LinearEquiv.eq_symm_apply L.parts).mp (vertexEdgeSum_none L.vertex L.edge v).symm

theorem parts_edge (e v) : L.parts (L.edge e v) = Finsupp.single (some e) v :=
  (LinearEquiv.eq_symm_apply L.parts).mp (vertexEdgeSum_some L.vertex L.edge e v).symm

theorem vertex_injective : Injective L.vertex := by
  intro v w h
  simpa [parts_vertex] using DFunLike.congr_fun (congrArg L.parts h) none

theorem separate {e f} (hne : e ≠ f) {u v u' v'}
    (h : L.edge e u + L.edge f v = L.edge e u' + L.edge f v') :
    u = u' ∧ v = v' := by
  have a := DFunLike.congr_fun (congrArg L.parts h)
  constructor
  · simpa [parts_edge, Finsupp.single_apply, hne.symm] using a (some e)
  · simpa [parts_edge, Finsupp.single_apply, hne] using a (some f)

def base : V →ₗ[ℂ] R.V := Finsupp.lapply none ∘ₗ L.parts.toLinearMap

theorem base_vertex (v) : L.base (L.vertex v) = v := by
  change L.parts _ _ = _
  simp [parts_vertex]

theorem base_edge (e v) : L.base (L.edge e v) = 0 := by
  change L.parts _ _ = _
  simp [parts_edge]

theorem base_grade : OAI.RepresentationTheory.Graded.PreservesDegree C.L R.L L.base := by
  refine graded_iff.mpr fun z v => ?_
  induction v using L.induction with
  | add => simp [*]
  | vertex => rw [← L.vertex_grade.scale,L.base_vertex,L.base_vertex]
  | port e v =>
    rw [shift_iff.mp (L.edge_shift e), map_smul, L.base_edge, L.base_edge, map_zero, smul_zero]

theorem base_eq_zero {v} (h : v ∈ diagonal C.L 1) : L.base v = 0 := by
  refine on_region h (by simp) ?_ ?_
  · intros; simp [*]
  · intro i hi v hv
    by_contra hn
    have he := R.high (L.base_grade hv) hn
    omega

theorem cycle (e : E) [Subsingleton E]
    {v} (h : v ∈ diagonal C.L 1) (x) (hd : C.d x v = 0) :
    ∃ w, L.edge e w = v ∧ R.ρ (x e) w = w := by
  let w := L.parts v (some e)
  have eq : L.edge e w = v := by
    apply L.parts.injective
    rw [parts_edge]
    ext (_|e')
    · rw [Finsupp.single_apply, ite_eq_right (by simp)]
      exact (L.base_eq_zero h).symm
    · rw [Subsingleton.elim e' e]
      simp [w]
  refine ⟨w, eq, L.vertex_injective (sub_eq_zero.mp ?_)⟩
  rw [← L.d_edge, eq, hd]

theorem loopComponent_pair_inv (x e f v) :
    L.loopComponent x ((generatorLoop f * generatorLoop e)⁻¹) v =
      -(L.edge e (R.ρ ((x f * x e)⁻¹) v) + L.edge f (R.ρ (x f)⁻¹ v)) := by
  rw [loopComponent_inv, loopComponent_mul, map_mul, loopComponent_generatorLoop,
      loopComponent_generatorLoop, evaluateLoops_generatorLoop, evaluateLoops_generatorLoop,
    ← RationalRep.mul, mul_inv_rev, mul_inv_cancel_left]

end VertexEdgeDecomposition

theorem BouquetSystem.coefficientFamilies_eye (m : BouquetSystem D)
    (h : D.NoDiagonalTwoInvariants) :
    m.coefficientFamilies.Eye := by
  let : Subsingleton (Edges .annulus) := inferInstanceAs (Subsingleton (Fin 1))
  refine m.coefficientFamilies.eye_of_fox (D.diagonalPart 2).compat Set.univ
    (fun _ _ _ => trivial)
    (fun _ _ hv => le_of_eq h.part_two hv)
    ((m.weightTwoComparison .annulus).edge 0)
    (map_zero ((m.weightTwoComparison .annulus).edge 0))
    ?_ ((m.weightTwoComparison .pants).edge 0) ((m.weightTwoComparison .pants).edge 1)
    (fun _ _ _ _ _ _ _ _ => (m.weightTwoComparison .pants).separate (by decide : (0 : Fin 2) ≠ 1))
    ?_
  · intro x v hv hd
    obtain ⟨w, h'⟩ := (m.weightTwoComparison .annulus).cycle 0 hv x hd
    exact ⟨w, trivial, h'⟩
  · intro x w _
    exact
      ⟨(m.collar_component 0 x 0 w).trans ((m.weightTwoComparison .pants).loopComponent_generatorLoop x 0 w),
       (m.collar_component 1 x 0 w).trans ((m.weightTwoComparison .pants).loopComponent_generatorLoop x 1 w),
       (m.collar_component 2 x 0 w).trans ((m.weightTwoComparison .pants).loopComponent_pair_inv x 0 1 w)⟩

end

end OAI.CategoryTheory.GroupoidCoefficients

/-! Fundamental groupoid frame for a surface chart. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical

open _root_.CategoryTheory Category OAI.Geometry.ExoticSphere.JetCharts

structure LoopBasis (s : Surface) (X : Type) [Groupoid.{0} X] where
  basepoint : X
  e : Edges s → CategoryTheory.End basepoint
  freely : Freely e
  cover : (x : X) → Nonempty (basepoint ⟶ x)

namespace LoopBasis
variable {s t : Surface} {X Y X' Y' : Type}
  [Groupoid.{0} X] [Groupoid.{0} Y] [Groupoid.{0} X'] [Groupoid.{0} Y']

variable (u : LoopBasis s X) (v : LoopBasis t Y)

def basisFunctor : (bouquet (Edges s)).V ⥤ X := liftLoops u.e

theorem basisFunctor_edge (i) : u.basisFunctor.map ((bouquet _).edge i) = u.e i := liftLoops_edge ..

instance : u.basisFunctor.IsEquivalence := u.freely.liftLoops_equiv u.cover

/-- Compatibility up to a whisker. Endomorphism-group multiplication is composition order, not
traversal order. -/
def IntertwinesLoops (w : Edges s → LoopGroup (Edges t)) (F : X ⥤ Y) : Prop :=
  ∃ p : F.obj u.basepoint ⟶ v.basepoint, ∀ i, F.map (u.e i) ≫ p = p ≫ evaluateLoops v.e (w i)

theorem braids_generatorLoop (v : LoopBasis s Y) (F : X ⥤ Y)
    (p : F.obj u.basepoint ⟶ v.basepoint)
    (h : ∀ i, F.map (u.e i) ≫ p = p ≫ v.e i) :
    u.IntertwinesLoops v generatorLoop F :=
  ⟨p, fun i => by rw [evaluateLoops_generatorLoop, h]⟩

theorem braids_generatorLoop_zero (u : LoopBasis .annulus X) (v : LoopBasis .annulus Y)
    (F : X ⥤ Y) (p : F.obj u.basepoint ⟶ v.basepoint)
    (h : F.map (u.e 0) ≫ p = p ≫ v.e 0) :
    u.IntertwinesLoops v generatorLoop F := by
  let : Subsingleton (Edges .annulus) := inferInstanceAs (Subsingleton (Fin 1))
  refine braids_generatorLoop _ _ _ p (fun i => ?_)
  rwa [Subsingleton.elim i 0]

theorem braids_boundaryWord (u : LoopBasis .annulus X) (v : LoopBasis t Y) (l : Legs t)
    (F : X ⥤ Y) (p : F.obj u.basepoint ⟶ v.basepoint)
    (h : F.map (u.e 0) ≫ p = p ≫ (legWord t l v.e : CategoryTheory.End _)) :
    u.IntertwinesLoops v (boundaryWord t l) F := by
  let : Subsingleton (Edges .annulus) := inferInstanceAs (Subsingleton (Fin 1))
  exact ⟨p, fun i => by rwa [evaluateLoops_boundaryWord, Subsingleton.elim i 0]⟩

theorem braids_inverseAnnulusLoop (u : LoopBasis .annulus X) (v : LoopBasis .annulus Y)
    (F : X ⥤ Y) (p : F.obj u.basepoint ⟶ v.basepoint)
    (h : F.map (u.e 0) ≫ p = p ≫ ((v.e 0)⁻¹ : CategoryTheory.End _)) :
    u.IntertwinesLoops v inverseAnnulusLoop F := by
  let : Subsingleton (Edges .annulus) := inferInstanceAs (Subsingleton (Fin 1))
  exact ⟨p, fun i => by rwa [evaluateLoops_inverseAnnulusLoop, Subsingleton.elim i 0]⟩

theorem IntertwinesLoops.toBase {u : LoopBasis s X} {v : LoopBasis t Y} {w F}
    (h : u.IntertwinesLoops v w F) :
    Nonempty (u.basisFunctor ⋙ F ⟶ substitution w ⋙ v.basisFunctor) := by
  obtain ⟨p, h⟩ := h
  exact ⟨{
    app := fun _ => p
    naturality _ _ f := (bouquet _).natural (F := u.basisFunctor ⋙ F) (G := substitution w ⋙ v.basisFunctor) (fun _ => p) (fun i => by
      rw [Functor.comp_map, basisFunctor_edge, Functor.comp_map, substitution_edge]
      exact (h i).trans (congrArg _ (liftLoops_map _ _).symm)) f
  }⟩

def push (F : X ⥤ X') [F.IsEquivalence] : LoopBasis s X' where
  basepoint := F.obj u.basepoint
  e i := F.map (u.e i)
  freely := u.freely.equiv (mapEndEquiv F u.basepoint)
  cover x := by
    obtain ⟨g⟩ := u.cover (F.objPreimage x)
    exact ⟨F.map g ≫ (F.objObjPreimageIso x).hom⟩

theorem push_evaluateLoops (F : X ⥤ X') [F.IsEquivalence] (w) :
    evaluateLoops (u.push F).e w = F.map (evaluateLoops u.e w) :=
  evaluateLoops_map (F.mapEnd _) _ w

theorem IntertwinesLoops.push {u : LoopBasis s X} {v : LoopBasis t Y} {w F}
    (h : u.IntertwinesLoops v w F) (l : X ⥤ X') (r : Y ⥤ Y')
    [l.IsEquivalence] [r.IsEquivalence] (G : X' ⥤ Y')
    (α : l ⋙ G ⟶ F ⋙ r) :
    (u.push l).IntertwinesLoops (v.push r) w G := by
  obtain ⟨p, h⟩ := h
  refine ⟨α.app u.basepoint ≫ r.map p, fun i => ?_⟩
  rw [push_evaluateLoops]
  have e := α.naturality (u.e i)
  refine (assoc _ _ _).symm.trans ((congrArg (· ≫ r.map p) e).trans ?_)
  erw [assoc, assoc, Functor.comp_map, ← r.map_comp, h, r.map_comp]
  rfl

end LoopBasis

end

end OAI.CategoryTheory.GroupoidCoefficients
