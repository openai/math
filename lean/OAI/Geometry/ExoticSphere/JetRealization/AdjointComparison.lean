import OAI.Geometry.ExoticSphere.JetRealization.AdjointGenerator
import OAI.Geometry.ExoticSphere.JetRealization.MultiplicativeComparison
import OAI.RepresentationTheory.CurrentAlgebra.HomogeneousCocycles

/-!
The adjoint comparison sends first-diagonal classes to linear coordinate generators. Compatibility
with transport and splitting gives a comparison on the truncation.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped Classical

namespace JetRealization.FirstDiagonal
open OAI.Algebra.BigradedComplex _root_.CategoryTheory OAI.CategoryTheory.DG
open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.CurrentAlgebra

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y a b : J}
local notation "locs" => RepresentationTheory.Graded.SlotSystem.slots J
local notation "sites" => RepresentationTheory.Graded.SlotSystem.slotsAt locs

/-- Coefficients in a shape. -/
abbrev SlotVectors (x : J) := sites x → TracelessMatrix

abbrev slotFintype (x : J) : Fintype (sites x) := Fintype.ofFinite (Slot x)
attribute [local instance] slotFintype

/-- Push a sum of slot vectors along an active map. -/
def pushVectors (T : RepresentationTheory.Graded.DilationCharacter J) {f : x ⟶ y} (hf : Active f)
    (v : SlotVectors x) :
    SlotVectors y :=
  fun j => ∑ i, if (locs).targetSlot hf i = j then T.val f • v i else 0

abbrev reductiveAction := phasedAction equivariantCoordinates_free.joint

abbrev freeAction (x : J) := (locs).reductiveAction reductiveAction x

abbrev freeDilation (x : J) := (locs).dilationGroup equivariantCoordinates_free.dilationGroup x

private def projectSlot (i : sites x) :
    RepresentationTheory.Graded.DilationHom (freeDilation x)
      equivariantCoordinates_free.dilationGroup :=
  RepresentationTheory.Graded.SlotSystem.vertexDilationHom _ (some i)

private def includeSlot (i : sites x) :
    RepresentationTheory.Graded.DilationHom equivariantCoordinates_free.dilationGroup
      (freeDilation x) :=
  ⟨_, RepresentationTheory.Graded.DilationGroup.DilationMap.pi fun j =>
    show equivariantCoordinates_free.dilationGroup.DilationMap
      equivariantCoordinates_free.dilationGroup (if i = j then MonoidHom.id _ else 1) by
      by_cases h : i = j
      · rw [ite_eq_left h]; exact RepresentationTheory.Graded.DilationGroup.DilationMap.id _
      · rw [ite_eq_right h]; exact RepresentationTheory.Graded.DilationGroup.DilationMap.one _ _⟩

private theorem includeSlot_apply (i : sites x) (z : FreeGroupOnNonzeroMatrices) (j : sites x) :
    (includeSlot i).groupHom z j = if i = j then z else 1 := by
  change (if i = j then MonoidHom.id _ else 1) z = _
  split <;> rfl

private def linearCoords (x : J) : SlotVectors x →ₗ[ℂ] (freeDilation x).O :=
  ∑ i : sites x, (projectSlot i).pull.toLinearMap ∘ₗ equivariantCoordinates_free.linearCoordinate ∘ₗ
    LinearMap.proj i

private theorem linearCoords_weight (v : SlotVectors x) :
    linearCoords x v ∈ weightSpace (freeDilation x) 1 := by
  rw [linearCoords, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ => (projectSlot i).arrow.pull
    (equivariantCoordinates_free.linearCoordinate_weight (v i))

private theorem ev_linearCoords (v : SlotVectors x) (n : sites x → FreeGroupOnNonzeroMatrices) :
    ev n (linearCoords x v) = ∑ i, traceForm (v i) (sumGenerators (n i)) := by
  rw [linearCoords, LinearMap.sum_apply, map_sum]
  rfl

private theorem linearCoords_includeSlot (v : SlotVectors x) (i : sites x) :
    (includeSlot i).pull (linearCoords x v) = equivariantCoordinates_free.linearCoordinate
      (v i) := by
  refine ev_ext fun z => ?_
  rw [RepresentationTheory.Graded.DilationHom.pull, ev_pull, ev_linearCoords]
  rw [Finset.sum_eq_single i]
  · rw [includeSlot_apply, ite_eq_left rfl]; rfl
  · intro j _ h
    rw [includeSlot_apply, ite_eq_right (Ne.symm h), sumGenerators_one, map_zero]
  · simp

private theorem eval_eq_sum_slots (f : (freeDilation x).O) (hf : Primitive f)
    (n : sites x → FreeGroupOnNonzeroMatrices) :
    ev n f = ∑ i, ev (n i) ((includeSlot i).pull f) := by
  let p (s : Finset (sites x)) : sites x → FreeGroupOnNonzeroMatrices :=
    fun i => if i ∈ s then n i else 1
  have h (s : Finset (sites x)) :
      ev (p s) f = ∑ i ∈ s, ev (n i) ((includeSlot i).pull f) := by
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, show p ∅ = 1 by ext; simp [p]]
        exact hf.one
    | @insert i s hi ih =>
        have : p (insert i s) = (includeSlot i).groupHom (n i) * p s := by
          ext j
          by_cases e : i = j
          · subst j; simp [p, hi, includeSlot_apply]
          · simp [p, e, Ne.symm e, includeSlot_apply]
        rw [this, hf, ih, Finset.sum_insert hi]
        rfl
  simpa [p] using h Finset.univ

private theorem linearCoords_injective (x : J) : Function.Injective (linearCoords x) := by
  intro u v h
  funext i
  apply equivariantCoordinates_free.linearCoordinate_inj
  rw [← linearCoords_includeSlot, ← linearCoords_includeSlot, h]

private theorem linearCoords_image (f : (freeDilation x).O)
    (hf : f ∈ weightSpace (freeDilation x) 1) :
    ∃ v, linearCoords x v = f := by
  choose v hv using (fun i => equivariantCoordinates_free.linearCoordinate_surj ((includeSlot i).arrow.pull hf))
  refine ⟨v, ev_ext fun n => ?_⟩
  rw [ev_linearCoords, eval_eq_sum_slots f (primitive_one (freeAction x).positive hf)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ev (n i) (equivariantCoordinates_free.linearCoordinate (v i)) = _
  rw [hv]
  rfl

private theorem linearCoords_action (g : sites x → GL2.G) (v : SlotVectors x) :
    (freeAction x).coords g (linearCoords x v) = linearCoords x (fun i => adj (g i) (v i)) := by
  refine ev_ext fun n => ?_
  rw [RepresentationTheory.Graded.ReductiveAction.ev_coords, ev_linearCoords, ev_linearCoords]
  exact Finset.sum_congr rfl fun i _ => (equivariantCoordinates_free.linearCoordinate_conjugation
      (g i) (v i) (n i)).symm

private theorem linearCoords_push (T : RepresentationTheory.Graded.DilationCharacter J) {f : x ⟶ y}
    (hf : Active f) (v : SlotVectors x) :
    ((locs).transition _ T f).pull (linearCoords x v) = linearCoords y (pushVectors T hf v) := by
  refine ev_ext fun n => ?_
  rw [RepresentationTheory.Graded.DilationHom.pull, ev_pull, ev_linearCoords, ev_linearCoords]
  simp only [pushVectors, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm (s := Finset.univ (α := sites y))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single ((locs).targetSlot hf i)]
  · rw [ite_eq_left rfl, (locs).transition_some _ T ((locs).loc_active hf i)]
    change traceForm _ (sumGenerators (dilation (T.val f) (n _))) = _
    rw [sumGenerators_dilation, map_smul, map_smul]
    rfl
  · intro j _ h
    rw [ite_eq_right (Ne.symm h), map_zero, LinearMap.zero_apply]
  · simp

private theorem linearCoords_project (T : RepresentationTheory.Graded.DilationCharacter J)
    {p : x ⟶ a} {q : x ⟶ b}
    (c : Cuts p q) (v : SlotVectors x) :
    ((locs).transition _ T p).pull (linearCoords x v) = linearCoords a ((locs).part c.fst v) := by
  refine ev_ext fun n => ?_
  rw [RepresentationTheory.Graded.DilationHom.pull, ev_pull, ev_linearCoords, ev_linearCoords]
  rw [← ((locs).sum c).sum_comp, Fintype.sum_sum_type]
  simp only [RepresentationTheory.Graded.SlotSystem.sum_inl,
      RepresentationTheory.Graded.SlotSystem.sum_inr, (locs).transition_sourceSlot,
    (locs).transition_other _ T c, sumGenerators_one, map_zero, Finset.sum_const_zero, add_zero]

/-- Identification with weight-one coefficients. -/
def firstGenerator (x : J) : SlotVectors x →ₗ[ℂ] (freeDilation x).Form False :=
  (freeDilation x).tau False ∘ₗ linearCoords x

theorem firstGenerator_degree (v : SlotVectors x) :
    firstGenerator x v ∈ ((freeDilation x).form False).component (-1, 2) := by
  rw [show ((-1, 2) : Degree) = bidegree 1 1 from rfl, firstGenerator, LinearMap.comp_apply]
  exact component_tau False (R := freeDilation x) (m := 1) (linearCoords_weight v)

theorem firstGenerator_d (v : SlotVectors x) :
    ((freeDilation x).form False).d (firstGenerator x v) = 0 :=
  d_tau_one (freeAction x).positive False (linearCoords_weight v)

theorem firstGenerator_image (z : (freeDilation x).Form False)
    (h : z ∈ ((freeDilation x).form False).component (-1, 2)) :
    ∃ v, firstGenerator x v = z := by
  obtain ⟨f, hf, rfl⟩ := component_one (m := 1) (freeAction x).positive h
  obtain ⟨v, rfl⟩ := linearCoords_image f hf
  exact ⟨v, rfl⟩

theorem firstGenerator_injective (x : J) : Function.Injective (firstGenerator x) :=
  fun u v h => linearCoords_injective x (omega_tau_inj
    (unit_weight _ (by decide) (linearCoords_weight u)) (unit_weight _ (by decide) (linearCoords_weight v)) h)

theorem firstGenerator_action (g : sites x → GL2.G) (v : SlotVectors x) :
    (freeAction x).forms False g (firstGenerator x v) = firstGenerator x
      (fun i => adj (g i) (v i)) := by
  simp only [firstGenerator, LinearMap.comp_apply,
      RepresentationTheory.Graded.ReductiveAction.forms_tau, linearCoords_action]

theorem firstGenerator_push (T : RepresentationTheory.Graded.DilationCharacter J) {f : x ⟶ y}
    (hf : Active f) (v : SlotVectors x) :
    ((locs).transition _ T f).forms False (firstGenerator x v) = firstGenerator y
      (pushVectors T hf v) := by
  simp only [firstGenerator, LinearMap.comp_apply, RepresentationTheory.Graded.DilationHom.tau,
      linearCoords_push T hf]

theorem firstGenerator_split (T : RepresentationTheory.Graded.DilationCharacter J) {p : x ⟶ a}
    {q : x ⟶ b}
    (c : Cuts p q) (v : SlotVectors x) :
    (locs).decomposeForms equivariantCoordinates_free.dilationGroup T False c (firstGenerator x v) =
      RepresentationTheory.Graded.GradedTensor.left _ _ (firstGenerator a ((locs).part c.fst v)) +
      RepresentationTheory.Graded.GradedTensor.right _ _ (firstGenerator b
          ((locs).part c.snd v)) := by
  simp only [firstGenerator, LinearMap.comp_apply,
      RepresentationTheory.Graded.SlotSystem.decomposeForms_tau, linearCoords_project T c,
    linearCoords_project T c.flip]

end JetRealization.FirstDiagonal

end

end OAI.Geometry.ExoticSphere

/-! At weight zero this is just identification of scalars. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000
set_option genInjectivity false
open scoped Classical TensorProduct

namespace JetRealization
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory OAI.CategoryTheory.DG Function

open OAI.CategoryTheory.GroupoidCoefficients Skein.EnhancedSewing AnnularWords Holonomy
  MonoidalCategory OAI.CategoryTheory.DG.Truncation.SupportCone
  OAI.RepresentationTheory.Graded.MatrixKernel

attribute [local instance] DGCat.relativeDK

local notation "Dsk" => ReflectionContexts diskReflections
local notation "P" => diskMatrixLabels Dsk
local notation "Loc" => RepresentationTheory.Graded.SlotSystem.slots Dsk

variable {R : DiskOperations Dsk} (p : PositiveModel R)
variable {x y a b : Dsk} {f : x ⟶ y} {l : x ⟶ a} {r : x ⟶ b}

open PositiveModel OAI.RepresentationTheory.CurrentAlgebra

variable {p}
variable {s t u : (P).Label x}

abbrev FirstDiagonal.modelComplex (x : Dsk) :=
  (FirstDiagonal.freeAction x).cobarHom ((P).matrixModules x)

abbrev FirstDiagonal.modelCategory (x : Dsk) :=
  ((FirstDiagonal.freeAction x).cobarCategory ((P).matrixModules x)).toCategory

abbrev FirstDiagonal.structureMaps (k : ReflectionSign) :=
  (Loc).formsAction FirstDiagonal.reductiveAction (reflectionTwist diskReflections k) False

abbrev FirstDiagonal.scalarMatrix :
    ScalarIntertwiner ((P).matrixModules x) s t →ₗ[ℂ] FirstDiagonal.modelComplex x s t :=
  (FirstDiagonal.freeAction x).cobarHomScalar ((P).matrixModules x)

lemma FirstDiagonal.scalarInclusion_apply (k : ReflectionSign)
    (m : ScalarIntertwiner ((P).matrixModules x) s t) :
    RepresentationTheory.Graded.chainMap (((firstScalarInclusion k).app x).map s t) m =
      FirstDiagonal.scalarMatrix m :=
  Subtype.ext (Matrix.ext fun j i => (P).includeScalars_entry (FirstDiagonal.structureMaps k) m i j)

lemma FirstDiagonal.scalarMatrix_degree (m : ScalarIntertwiner ((P).matrixModules x) s t) :
    FirstDiagonal.scalarMatrix m ∈ (FirstDiagonal.modelComplex x s t).G 0 :=
  ((P).matrixModule s).includeScalar_gr _ ((FirstDiagonal.freeAction x).equivariantDGA False) m

lemma FirstDiagonal.scalarMatrix_d (m : ScalarIntertwiner ((P).matrixModules x) s t) :
    (FirstDiagonal.modelComplex x s t).d (FirstDiagonal.scalarMatrix m) = 0 :=
  ((P).matrixModule s).includeScalar_d _ ((FirstDiagonal.freeAction x).equivariantDGA False) m

lemma FirstDiagonal.scalarMatrix_injective (x : Dsk) (s t : (P).Label x) :
    Injective (FirstDiagonal.scalarMatrix (s := s) (t := t)) := by
  apply LeftInverse.injective
    (g := ((P).matrixModule s).coeff ((P).matrixModule t) ((FirstDiagonal.freeAction x).gradedAugmentation False).maps)
  intro m
  exact Subtype.ext (Matrix.ext fun i j =>
    ((FirstDiagonal.freeDilation x).aug False).commutes (m.val i j))

lemma FirstDiagonal.scalarMatrix_image (v : FirstDiagonal.modelComplex x s t)
    (h : v ∈ (FirstDiagonal.modelComplex x s t).G 0) :
    ∃ m, FirstDiagonal.scalarMatrix m = v :=
  (FirstDiagonal.freeAction x).mat_zero h

namespace FirstDiagonal.AdjointComparison

variable {F : CycleKernel p firstDegree} (S : AdjointComparison F)

private lemma firstGenerator_equivariant (x : Dsk) :
    (adjointFamily x).Intertwines ((freeAction x).forms False) (firstGenerator x) :=
  fun g v => (firstGenerator_action g v).symm

abbrev firstMatrix : HomCycles p x firstDegree s t →ₗ[ℂ] modelComplex x s t :=
  (((P).matrixModule s).coeff ((P).matrixModule t) (firstGenerator_equivariant x)).comp
    (F.matrixEquiv (S.inducedAction x) s t).toLinearMap

lemma firstMatrix_val (v : HomCycles p x firstDegree s t) :
    (S.firstMatrix v).1 = RepresentationTheory.Graded.Entry.map (firstGenerator x)
      (F.matrixEquiv (S.inducedAction x) s t v).val :=
  rfl

lemma firstMatrix_degree (v : HomCycles p x firstDegree s t) :
    S.firstMatrix v ∈ (modelComplex x s t).G firstDegree :=
  (RepresentationTheory.Graded.MatrixModule.mem (h :=
        ((freeAction x).equivariantDGA False).equivariantComplex) _ _).mpr fun _
    _ => firstGenerator_degree _

lemma firstMatrix_d (v : HomCycles p x firstDegree s t) :
    (modelComplex x s t).d (S.firstMatrix v) = 0 :=
  Subtype.ext (Matrix.ext fun _ _ => firstGenerator_d _)

lemma firstMatrix_injective (x : Dsk) (s t : (P).Label x) :
    Injective (S.firstMatrix (s := s) (t := t)) := by
  intro v w h
  apply (F.matrixEquiv (S.inducedAction x) s t).injective
  exact Subtype.ext (Matrix.ext fun i j =>
    firstGenerator_injective x (congrArg (fun z => z.1 i j) h))

lemma firstMatrix_image (w : modelComplex x s t) (h : w ∈ (modelComplex x s t).G firstDegree) :
    ∃ v, S.firstMatrix v = w := by
  choose v hv using fun i j => firstGenerator_image _ ((freeAction x).mat_entry h i j)
  have e : RepresentationTheory.Graded.Entry.map (firstGenerator x) (Matrix.of v) = w.1 :=
    Matrix.ext hv
  have g : Matrix.of v ∈ ((P).matrixModule s).hom ((P).matrixModule t) (adjointFamily x) := by
    intro g
    have h' :=
      ((P).matrixModule s).conjugateAction_map ((P).matrixModule t) (firstGenerator_equivariant x) g
        (Matrix.of v)
    erw [e, w.property g, ← e] at h'
    exact Matrix.ext fun i j => firstGenerator_injective x (congrArg (fun m => m i j) h'.symm)
  obtain ⟨u, hu⟩ := (F.matrixEquiv (S.inducedAction x) s t).surjective ⟨_, g⟩
  refine ⟨u, Subtype.ext ?_⟩
  rw [S.firstMatrix_val, hu]
  exact e

lemma firstMatrix_left (m : ScalarIntertwiner ((P).matrixModules x) t u)
    (v : HomCycles p x firstDegree s t) :
    S.firstMatrix ((cycleBimodule p x firstDegree).left m v) =
      ((modelCategory x).comp s t u).e (scalarMatrix m) (S.firstMatrix v) := by
  apply Subtype.ext
  rw [S.firstMatrix_val, F.matrixEquiv_left]
  exact (RepresentationTheory.Graded.Entry.map_left ..).trans
    (RepresentationTheory.Graded.Entry.left_matrix ..)

lemma firstMatrix_right (m : ScalarIntertwiner ((P).matrixModules x) s t)
    (v : HomCycles p x firstDegree t u) :
    S.firstMatrix ((cycleBimodule p x firstDegree).right m v) =
      ((modelCategory x).comp s t u).e (S.firstMatrix v) (scalarMatrix m) := by
  apply Subtype.ext
  rw [S.firstMatrix_val, F.matrixEquiv_right]
  exact (RepresentationTheory.Graded.Entry.map_right ..).trans
    (RepresentationTheory.Graded.Entry.right_matrix ..)

lemma firstMatrix_push (h : Active f) (v : HomCycles p x firstDegree s t) :
    RepresentationTheory.Graded.chainMap (((firstCobarDiagram S.reflectionSign).map h).map s t)
      (S.firstMatrix v) =
      S.firstMatrix (mapCycles p firstDegree h s t v) := by
  apply Subtype.ext
  apply Matrix.ext
  intro j i
  obtain ⟨i, rfl⟩ := ((P).col_active h s).2 i
  obtain ⟨j, rfl⟩ := ((P).col_active h t).2 j
  refine ((structureMaps S.reflectionSign).map_entry P h (S.firstMatrix v) i j).trans ?_
  rw [S.firstMatrix_val, S.firstMatrix_val, F.matrixEquiv_val, F.matrixEquiv_val]
  simp only [RepresentationTheory.Graded.Entry.map_apply]
  rw [← F.activeMap_entry]
  refine (firstGenerator_push (reflectionTwist diskReflections S.reflectionSign) h _).trans ?_
  let : Fintype (Slot x) := slotFintype x
  exact congrArg (firstGenerator y) (funext (S.natural h _)).symm

lemma firstMatrix_split (c : Cuts l r)
    (v : HomCycles p a firstDegree ((P).tag l s) ((P).tag l t))
    (m : ScalarIntertwiner ((P).matrixModules b) ((P).tag r s) ((P).tag r t)) :
    RepresentationTheory.Graded.chainMap (((firstCobarDiagram S.reflectionSign).split c).map s t)
      (S.firstMatrix (joinFirst p c s t (v ⊗ₜ[ℂ] scalarCycle p b _ _ m))) =
      tensorElt (A := modelCategory a) (B := modelCategory b) (S.firstMatrix v)
        (scalarMatrix m) := by
  apply (((structureMaps S.reflectionSign).entryTest P a).tensor
      ((structureMaps S.reflectionSign).entryTest P b)).sep
  intro i j hi hj
  obtain ⟨⟨s', i⟩, e, rfl⟩ := ((structureMaps S.reflectionSign).witness_fork P c).full (x := s) hi
  obtain ⟨⟨t', j⟩, d, rfl⟩ := ((structureMaps S.reflectionSign).witness_fork P c).full (x := t) hj
  change s = s' at e; subst s'
  change t = t' at d; subst t'
  refine ((structureMaps S.reflectionSign).split_entry P c _ i j).trans ?_
  change _ = (S.firstMatrix v).1 ((P).col l j) ((P).col l i) ⊗ₜ[ℂ]
    (algebraMap ℂ ((freeDilation b).Form False) (m.val ((P).col r j) ((P).col r i)))
  rw [S.firstMatrix_val, S.firstMatrix_val, F.matrixEquiv_val, F.matrixEquiv_val]
  simp only [RepresentationTheory.Graded.Entry.map_apply]
  refine (firstGenerator_split (reflectionTwist diskReflections S.reflectionSign) c _).trans ?_
  rw [← F.join_entry (degreeZeroKernel p) noIncoming_firstDegree c s t, S.split_left, S.split_right,
      degreeZeroKernel_val,
    map_smul, map_zero, map_zero, add_zero, Algebra.algebraMap_eq_smul_one]
  exact TensorProduct.smul_tmul _ _ _

/-! Extending the inverse maps by zero. -/

lemma degree_cases {i : Degree} (w : modelComplex x s t) (h : w ∈ (modelComplex x s t).G i)
    (n : w ≠ 0) :
    i = 0 ∨ i = firstDegree ∨ 2 < i.2 := by
  obtain ⟨a, b, rfl, h₁, h₂⟩ := (freeAction x).mat_within h n
  rw [bidegree_Q, ← bidegree_zero, show firstDegree = bidegree 1 1 from rfl, bidegree_inj,
      bidegree_inj]
  omega

lemma modelComplex_induction (x : Dsk) (s t : (P).Label x)
    (Q : modelComplex x s t → Prop)
    (base : ∀ m, Q (scalarMatrix m))
    (first : ∀ v, Q (S.firstMatrix v))
    (high : ∀ i : Degree, 2 < i.2 → ∀ w ∈ (modelComplex x s t).G i, Q w)
    (add : ∀ v w, Q v → Q w → Q (v+w)) (w) : Q w := by
  refine (modelComplex x s t).cx.induction w ?_ add
  intro i w hw
  by_cases n : w = 0
  · rw [n, ← map_zero scalarMatrix]
    exact base 0
  rcases degree_cases w hw n with rfl|rfl|h
  · obtain ⟨m, rfl⟩ := scalarMatrix_image w hw; exact base m
  · obtain ⟨v,rfl⟩ := S.firstMatrix_image w hw; exact first v
  exact high i h w hw

structure TruncatedComparison (x : Dsk) (s t : (P).Label x) where
  map : modelComplex x s t ⟶ homComplex p x s t
  map_scalar (m) : RepresentationTheory.Graded.chainMap map (scalarMatrix m) = (scalarCycle p x s t m).val
  map_first (v) : RepresentationTheory.Graded.chainMap map (S.firstMatrix v) = v.val
  map_high_eq_zero (i : Degree) (h : 2 < i.2) (w) (hw : w ∈ (modelComplex x s t).G i) : RepresentationTheory.Graded.chainMap map w = 0

private lemma nonempty_truncatedComparison (x : Dsk) (s t : (P).Label x) :
    Nonempty (S.TruncatedComparison x s t) := by
  obtain ⟨l, hl⟩ := scalarMatrix.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (scalarMatrix_injective x s t))
  obtain ⟨k, hk⟩ := S.firstMatrix.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (S.firstMatrix_injective x s t))
  let A := modelComplex x s t
  let B := homComplex p x s t
  let plant : ScalarIntertwiner ((P).matrixModules x) s t →ₗ[ℂ] B :=
    RepresentationTheory.Graded.chainMap ((p.scalarInclusion.app x).map s t)
  let read : A →ₗ[ℂ] B :=
    plant ∘ₗ l ∘ₗ A.cx.proj 0 +
      (GradedCycles B firstDegree).subtype ∘ₗ k ∘ₗ A.cx.proj firstDegree
  have hi (i : Degree) (h : 2 < i.2) (w) (hw : w ∈ A.G i) : read w = 0 := by
    have n : 0 ≠ i := by rintro rfl; revert h; decide
    have m : firstDegree ≠ i := by rintro rfl; revert h; decide
    simp only [read, LinearMap.add_apply, LinearMap.comp_apply]
    rw [A.cx.proj_eq_zero_of_ne n hw,
      A.cx.proj_eq_zero_of_ne m hw]
    simp only [map_zero, add_zero]
  have base (m) : read (scalarMatrix m) = (scalarCycle p x s t m).val := by
    simp only [read, LinearMap.add_apply, LinearMap.comp_apply]
    rw [A.cx.mem_component.mp (scalarMatrix_degree m),
      A.cx.proj_eq_zero_of_ne (by decide : firstDegree ≠ 0) (scalarMatrix_degree m)]
    simp only [map_zero, add_zero]
    rw [show l (scalarMatrix m) = m from LinearMap.congr_fun hl m]
    rfl
  have fir (v) : read (S.firstMatrix v) = v.val := by
    simp only [read, LinearMap.add_apply, LinearMap.comp_apply]
    rw [A.cx.mem_component.mp (S.firstMatrix_degree v),
      A.cx.proj_eq_zero_of_ne (by decide : 0 ≠ firstDegree) (S.firstMatrix_degree v)]
    simp only [map_zero, zero_add]
    rw [show k (S.firstMatrix v) = v from LinearMap.congr_fun hk v]
    rfl
  refine ⟨⟨⟨read, ?_, ?_⟩, base, fir, hi⟩⟩
  · intro i w hw
    by_cases n : w = 0
    · rw [n, map_zero]; exact Submodule.zero_mem _
    rcases degree_cases w hw n with rfl|rfl|h
    · obtain ⟨m, rfl⟩ := scalarMatrix_image w hw
      rw [base]; exact (scalarCycle p x s t m).property.1
    · obtain ⟨v, rfl⟩ := S.firstMatrix_image w hw
      rw [fir]; exact v.property.1
    rw [hi i h w hw]; exact Submodule.zero_mem _
  · intro w
    induction w using S.modelComplex_induction x s t with
    | base m =>
      rw [base, scalarMatrix_d, map_zero]
      exact ((scalarCycle p x s t m).property.2 : _ = _).symm
    | first v =>
      rw [fir, S.firstMatrix_d, map_zero]
      exact (v.property.2 : _ = _).symm
    | high i h w hw =>
      have q : 2 < (i+step).2 := by simpa [step]
      rw [hi i h w hw, map_zero, hi _ q _ (A.cx.d_mem hw)]
    | add => simp only [map_add, *]

def truncatedComparison (x : Dsk) (s t : (P).Label x) : S.TruncatedComparison x s t :=
  (S.nonempty_truncatedComparison x s t).some

/-! Compatibility on low weights. -/

lemma comparison_scalar (x : Dsk) (s t : (P).Label x) :
    (((firstScalarInclusion S.reflectionSign).app x).map s t) ≫ (S.truncatedComparison x s t).map =
      (p.scalarInclusion.app x).map s t := by
  apply CochainMap.eq_of_apply_eq
  intro m
  exact (congrArg (RepresentationTheory.Graded.chainMap _)
      (scalarInclusion_apply S.reflectionSign m)).trans ((S.truncatedComparison x s t).map_scalar m)

include S in
private lemma scalarMatrix_comp (m : ScalarIntertwiner ((P).matrixModules x) t u)
    (n : ScalarIntertwiner ((P).matrixModules x) s t) :
    scalarMatrix (compose m n) = ((modelCategory x).comp s t u).e (scalarMatrix m)
      (scalarMatrix n) := by
  rw [← scalarInclusion_apply S.reflectionSign, ← scalarInclusion_apply S.reflectionSign m,
      ← scalarInclusion_apply S.reflectionSign n]
  exact ((firstScalarInclusion S.reflectionSign).app x).map_comp m n

lemma comparison_left (m : ScalarIntertwiner ((P).matrixModules x) t u) (v : modelComplex x s t) :
    RepresentationTheory.Graded.chainMap (S.truncatedComparison x s u).map
      (((modelCategory x).comp s t u).e (scalarMatrix m) v) =
      ((p.relabeled.obj x).comp s t u).e (scalarCycle p x t u m).val
        (RepresentationTheory.Graded.chainMap (S.truncatedComparison x s t).map v) := by
  induction v using S.modelComplex_induction x s t with
  | base n => rw [← scalarMatrix_comp S, TruncatedComparison.map_scalar, TruncatedComparison.map_scalar, scalarCycle_comp]
  | first v => rw [← S.firstMatrix_left, TruncatedComparison.map_first, TruncatedComparison.map_first]; rfl
  | high i h w hw =>
    have hv := ((modelCategory x).comp s t u).deg (scalarMatrix_degree m) hw
    rw [zero_add] at hv
    rw [TruncatedComparison.map_high_eq_zero _ i h w hw, map_zero,
        TruncatedComparison.map_high_eq_zero _ i h _ hv]
  | add => simp only [map_add, *]

lemma comparison_right (m : ScalarIntertwiner ((P).matrixModules x) s t) (v : modelComplex x t u) :
    RepresentationTheory.Graded.chainMap (S.truncatedComparison x s u).map
      (((modelCategory x).comp s t u).e v (scalarMatrix m)) =
      ((p.relabeled.obj x).comp s t u).e (RepresentationTheory.Graded.chainMap
          (S.truncatedComparison x t u).map v) (scalarCycle p x s t m).val := by
  induction v using S.modelComplex_induction x t u with
  | base n => rw [← scalarMatrix_comp S, TruncatedComparison.map_scalar, TruncatedComparison.map_scalar, scalarCycle_comp]
  | first v => rw [← S.firstMatrix_right, TruncatedComparison.map_first, TruncatedComparison.map_first]; rfl
  | high i h w hw =>
    have hv := ((modelCategory x).comp s t u).deg hw (scalarMatrix_degree m)
    rw [add_zero] at hv
    rw [TruncatedComparison.map_high_eq_zero _ i h w hw, map_zero, LinearMap.zero_apply,
        TruncatedComparison.map_high_eq_zero _ i h _ hv]
  | add => simp only [map_add, LinearMap.add_apply, *]

private lemma scalarMatrix_push (h : Active f) (m : ScalarIntertwiner ((P).matrixModules x) s t) :
    RepresentationTheory.Graded.chainMap (((firstCobarDiagram S.reflectionSign).map h).map s t)
      (scalarMatrix m) = scalarMatrix (mapScalar h m) := by
  rw [← scalarInclusion_apply S.reflectionSign, ← scalarInclusion_apply S.reflectionSign]
  exact congrArg (fun g => RepresentationTheory.Graded.chainMap g m)
    (DGCat.on_congr ((firstScalarInclusion S.reflectionSign).natural h).symm
    (a := s) (b := t) rfl rfl rfl rfl)

lemma comparison_active (h : Active f) (v : modelComplex x s t) :
    RepresentationTheory.Graded.chainMap ((p.relabeled.map h).map s t)
      (RepresentationTheory.Graded.chainMap (S.truncatedComparison x s t).map v) =
      RepresentationTheory.Graded.chainMap (S.truncatedComparison y ((P).tag f s) ((P).tag f t)).map
        (RepresentationTheory.Graded.chainMap (((firstCobarDiagram S.reflectionSign).map h).map s t)
          v) := by
  induction v using S.modelComplex_induction x s t with
  | base n => rw [S.scalarMatrix_push, TruncatedComparison.map_scalar, TruncatedComparison.map_scalar, ← mapCycles_scalarCycle]; rfl
  | first v => rw [S.firstMatrix_push, TruncatedComparison.map_first, TruncatedComparison.map_first]; rfl
  | high i hi w hw =>
    rw [TruncatedComparison.map_high_eq_zero _ i hi w hw, map_zero]
    exact (TruncatedComparison.map_high_eq_zero _ i hi _
        ((((firstCobarDiagram S.reflectionSign).map h).map s t).preservesDegree hw)).symm
  | add => simp only [map_add, *]

private lemma scalarMatrix_tensor (c : Cuts l r) (s t : (P).Label x)
    (m : ScalarIntertwiner ((P).matrixModules a) ((P).tag l s) ((P).tag l t))
    (n : ScalarIntertwiner ((P).matrixModules b) ((P).tag r s) ((P).tag r t)) :
    RepresentationTheory.Graded.chainMap (((firstCobarDiagram S.reflectionSign).split c).map s t)
      (scalarMatrix ((P).tensorScalar c s t (m ⊗ₜ[ℂ] n))) =
      tensorElt (A := modelCategory a) (B := modelCategory b) (scalarMatrix m)
        (scalarMatrix n) := by
  let z := (P).tensorScalar c s t (m ⊗ₜ[ℂ] n)
  have h := congrArg (fun g => RepresentationTheory.Graded.chainMap g z)
    (DGCat.on_congr ((firstScalarInclusion S.reflectionSign).split c) (a := s) (b := t) rfl rfl rfl rfl)
  rw [← scalarInclusion_apply S.reflectionSign, ← scalarInclusion_apply S.reflectionSign,
      ← scalarInclusion_apply S.reflectionSign]
  refine h.trans ?_
  have dz :
      RepresentationTheory.Graded.chainMap (((P).scalarDiagram.split c).map s t) z =
        tensorElt m n :=
    ((P).tensorScalar c s t).symm_apply_apply _
  exact congrArg (RepresentationTheory.Graded.chainMap
      ((((firstScalarInclusion S.reflectionSign).app a) ⊗ₘ
    ((firstScalarInclusion S.reflectionSign).app b)).map _ _)) dz

private lemma split_zero (c : Cuts l r) (m : ScalarIntertwiner ((P).matrixModules x) s t) :
    RepresentationTheory.Graded.chainMap ((p.relabeled.split c).map s t)
      (scalarCycle p x s t m).val =
      RepresentationTheory.Graded.chainMap ((S.truncatedComparison a _ _).map ⊗ₘ
          (S.truncatedComparison b _ _).map)
        (RepresentationTheory.Graded.chainMap (((firstCobarDiagram S.reflectionSign).split c).map s
              t) (scalarMatrix m)) := by
  obtain ⟨m, rfl⟩ := ((P).tensorScalar c s t).surjective m
  induction m using TensorProduct.inductionOn with
  | add _ _ h k =>
    simp only [map_add, Submodule.coe_add]
    rw [h, k]
  | tmul m n =>
    rw [S.scalarMatrix_tensor, split_scalarCycle, ← (S.truncatedComparison a _ _).map_scalar m,
        ← (S.truncatedComparison b _ _).map_scalar n]
    rfl

private lemma firstMatrix_flipped (c : Cuts l r)
    (v : HomCycles p b firstDegree ((P).tag r s) ((P).tag r t))
    (m : ScalarIntertwiner ((P).matrixModules a) ((P).tag l s) ((P).tag l t)) :
    RepresentationTheory.Graded.chainMap (((firstCobarDiagram S.reflectionSign).split c).map s t)
      (S.firstMatrix (joinFirst p c.flip s t (v ⊗ₜ[ℂ] scalarCycle p a _ _ m))) =
      tensorElt (A := modelCategory a) (B := modelCategory b) (scalarMatrix m)
        (S.firstMatrix v) := by
  apply (MapsTo.app _ _).unique
  have h : MapsTo ((firstCobarDiagram S.reflectionSign).split c.flip)
      (S.firstMatrix (joinFirst p c.flip s t (v ⊗ₜ[ℂ] scalarCycle p a _ _ m)))
      (tensorElt (A := modelCategory b) (B := modelCategory a) (S.firstMatrix v) (scalarMatrix m)) :=
    ⟨rfl, rfl, S.firstMatrix_split c.flip v m⟩
  change MapsTo (b := ((P).tag l s, (P).tag r s)) (b' := ((P).tag l t, (P).tag r t))
    ((firstCobarDiagram S.reflectionSign).split c)
      (S.firstMatrix (joinFirst p c.flip s t (v ⊗ₜ[ℂ] scalarCycle p a _ _ m)))
      (tensorElt (A := modelCategory a) (B := modelCategory b) (scalarMatrix m) (S.firstMatrix v))
  rw [(firstCobarDiagram S.reflectionSign).flip c.flip]
  exact h.comp (MapsTo.braid (S.firstMatrix_degree v) (scalarMatrix_degree m) (Or.inr rfl))

lemma comparison_split (c : Cuts l r) (i : Degree) (hi : i.2 ≤ 2) (w : modelComplex x s t)
    (hw : w ∈ (modelComplex x s t).G i) :
    RepresentationTheory.Graded.chainMap ((p.relabeled.split c).map s t)
      (RepresentationTheory.Graded.chainMap (S.truncatedComparison x s t).map w) =
      RepresentationTheory.Graded.chainMap ((S.truncatedComparison a _ _).map ⊗ₘ
          (S.truncatedComparison b _ _).map)
        (RepresentationTheory.Graded.chainMap (((firstCobarDiagram S.reflectionSign).split c).map s
              t) w) := by
  by_cases n : w = 0
  · simp only [n, map_zero]
  have m := degree_cases w hw n
  clear n
  rcases m with rfl|rfl|m
  · obtain ⟨m, rfl⟩ := scalarMatrix_image w hw
    rw [TruncatedComparison.map_scalar]
    exact S.split_zero c m
  · obtain ⟨v, rfl⟩ := S.firstMatrix_image w hw
    clear hw
    induction v using joinFirst_induction p c s t with
    | _zero => simp only [map_zero]
    | add => simp only [map_add, *]
    | fst v m =>
      rw [TruncatedComparison.map_first, S.firstMatrix_split, split_joinCycles,
          ← (S.truncatedComparison a _ _).map_first v, ← (S.truncatedComparison b _ _).map_scalar m]
      rfl
    | snd v m =>
      rw [TruncatedComparison.map_first, S.firstMatrix_flipped]
      rw [← joinCycles_flip p c noIncoming_firstDegree (zero_add firstDegree) (add_zero firstDegree)
          (Or.inl rfl) s t (scalarCycle p a _ _ m) v, split_joinCycles]
      rw [← (S.truncatedComparison b _ _).map_first v, ← (S.truncatedComparison a _ _).map_scalar m]
      rfl
  exact False.elim ((not_lt_of_ge hi) m)

def firstOrderRealization : LinearComparison p where
  reflectionSign := S.reflectionSign
  linearMap x s t := (S.truncatedComparison x s t).map
  includeScalars := S.comparison_scalar
  left m v := by rw [scalarInclusion_apply]; exact S.comparison_left m v
  right m v := by rw [scalarInclusion_apply]; exact S.comparison_right m v
  push h _ _ := CochainMap.eq_of_apply_eq (S.comparison_active h)
  split c _ _ i hi w hw := S.comparison_split c i hi w hw
  high i hi w hw := TruncatedComparison.map_high_eq_zero _ i hi w hw
  closed w hw := by
    obtain ⟨v, rfl⟩ := S.firstMatrix_image w hw
    erw [TruncatedComparison.map_first]
    exact v.property.2
  injective w hw := by
    obtain ⟨v, rfl⟩ := S.firstMatrix_image w hw
    erw [TruncatedComparison.map_first]
    intro h
    rw [show v = 0 from Subtype.ext h, map_zero]
  cycleQuotient w hw dw := ⟨S.firstMatrix ⟨w, hw, dw⟩, S.firstMatrix_degree _, TruncatedComparison.map_first _ _⟩

end FirstDiagonal.AdjointComparison

variable (p)

theorem PositiveModel.hasLinearComparison : Nonempty (LinearComparison p) := by
  obtain ⟨F⟩ := FirstDiagonal.nonempty_cycleKernel p FirstDiagonal.firstDegree
  obtain ⟨S⟩ := F.nonempty_adjointComparison
  exact ⟨S.firstOrderRealization⟩

end JetRealization

end

end OAI.Geometry.ExoticSphere
