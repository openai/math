import OAI.CategoryTheory.GroupoidCoefficients.GradedWeightActions
import OAI.Geometry.ExoticSphere.Jet.BottomCycles

/-!
Bounds on the homogeneous terms in each matrix entry give bounds on the marked jet diagram.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped TensorProduct Classical

namespace Jet.TransverseComparison
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic

set_option backward.isDefEq.respectTransparency false

variable {P N G : Type} [Group P] [Group N] [Group G]
    {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}

open OAI.CategoryTheory.GroupoidCoefficients OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {L : SlotSystem J} {D : CoefficientModule S}

abbrev homogeneousPart (D : CoefficientModule S) (L : SlotSystem J) (x : J) [Finite (L.slotsAt x)]
    (n : ℕ) :
    CoefficientModule (L.dilationGroup S x) :=
  (D.diagonalPart n).productModule (L.slotsAt x)

section

variable (g : WeightedDiagramData D L) (x : J) [Finite (L.slotsAt x)] (n : ℕ)

lemma homogeneousPart_lowerBound (D : CoefficientModule S) :
    BoundedBelow (homogeneousPart D L x n).diagonalComplex n := by
  intro i v hv ne
  by_contra h
  apply ne
  funext j
  by_contra nz
  exact h (D.within_part n ((D.diagonalPart n).productModule_eval_grade j hv) nz).ge

def coefficientInclusion : (homogeneousPart D L x n).V →ₗ[ℂ] g.algebraDiagram.A x :=
  sumInclusions D (g.vertexMap x) n ∘ₗ (Finsupp.linearEquivFunOnFinite ℂ _ _ |>.symm |>.toLinearMap)

lemma coefficientInclusion_single [DecidableEq (L.slotsAt x)] (i : L.slotsAt x)
    (v : (D.diagonalPart n).V) :
    coefficientInclusion g x n (Pi.single i v) = g.letter x i (D.includePart n v) := by
  change sumInclusions D _ n _ = _
  convert sumInclusions_single D (g.vertexMap x) n i v using 2
  apply Finsupp.ext
  intro j
  change (Pi.single i v : L.slotsAt x → (D.diagonalPart n).V) j = _
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  rfl

lemma coefficientInclusion_link :
    ChainCompatible (homogeneousPart D L x n).diagonalComplex (g.algebraDiagram.dg x).toComplex
      (coefficientInclusion g x n) where
  grade := by
    intro i v hv
    let := Fintype.ofFinite (L.slotsAt x)
    change ((L.slotsAt x) → (D.diagonalPart n).V) at v
    rw [← leaf_sum v, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [coefficientInclusion_single]
    exact g.letter_grade x j (D.enter_grade n ((D.diagonalPart n).productModule_eval_grade j hv))
  d _ := (map_zero _).trans ((g.weightSplitting x).d_zero _).symm

lemma coefficientInclusion_maps :
    (homogeneousPart D L x n).ρ.Intertwines (g.gauge.act x) (coefficientInclusion g x n) := by
  intro a v
  change ((L.slotsAt x) → (D.diagonalPart n).V) at v
  induction v using leaf_induction with
  | zero => simp
  | add => simp only [map_add, *]
  | single i u =>
    have p : (homogeneousPart D L x n).ρ a (Pi.single i u) =
        Pi.single i ((D.diagonalPart n).ρ (a i) u) := by
      funext j
      rw [CoefficientModule.productModule_act]
      by_cases e : j = i <;> simp [e]
    rw [p, coefficientInclusion_single, coefficientInclusion_single, g.letter_action,
        D.enter_maps n (a i) u]

lemma coefficientInclusion_captures :
    IdentifiesEigenspace (g.operator.app x).toLinearMap (1, n) (coefficientInclusion g x n) :=
  ((g.weightSplitting x).seed_bijective n).pre
    (Finsupp.linearEquivFunOnFinite ℂ _ _).symm.toLinearMap
    (Finsupp.linearEquivFunOnFinite ℂ _ _).symm.bijective
    (fun _ => rfl)

lemma coefficientInclusion_rotor (s : SemidirectProduct S R O) :
    IdentifiesEigenspace ((g.weightAction.weightAction s).app x).toLinearMap (1, n)
      ((coefficientInclusion g x n).lTensor ((L.dilationGroup R x).Form True)) :=
  (coefficientInclusion_captures g x n).tensor_of (g.weightAction.diagonalizable x)
    (g.weightAction.weightAction_formTensor s x) (fun _ _ => rfl)

variable {x} {y a b : J} [Finite (L.slotsAt y)] [Finite (L.slotsAt a)] [Finite (L.slotsAt b)]

lemma coefficientInclusion_map {f : x ⟶ y} (hf : Active f) (v : (L.slotsAt x) →
      (D.diagonalPart n).V) :
    g.algebraDiagram.map hf (coefficientInclusion g x n v) = coefficientInclusion g y n
      (sumFibers (L.targetSlot hf) v) := by
  induction v using leaf_induction with
  | zero => simp
  | add => simp only [map_add, *]
  | single => rw [sumFibers_single, coefficientInclusion_single, coefficientInclusion_single, g.letter_map]

lemma coefficientInclusion_inj {p : x ⟶ a} (hp : Projects p) (v : (L.slotsAt a) →
      (D.diagonalPart n).V) :
    g.algebraDiagram.inj hp (coefficientInclusion g a n v) = coefficientInclusion g x n
      (sumFibers (L.sourceSlot hp) v) := by
  induction v using leaf_induction with
  | zero => simp
  | add => simp only [map_add, *]
  | single => rw [sumFibers_single, coefficientInclusion_single, coefficientInclusion_single, g.letter_inj]

lemma coefficientInclusion_join {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    (v : (L.slotsAt x) → (D.diagonalPart n).V) :
    g.algebraDiagram.inj c.fst (coefficientInclusion g a n (pullIndices (L.sourceSlot c.fst) v)) +
    g.algebraDiagram.inj c.snd (coefficientInclusion g b n (pullIndices (L.sourceSlot c.snd) v)) =
      coefficientInclusion g x n v := by
  rw [coefficientInclusion_inj, coefficientInclusion_inj, ← map_add]
  apply congrArg
  have disj (i j) : L.sourceSlot c.fst i ≠ L.sourceSlot c.snd j :=
    fun e => nomatch (L.sum c).injective (a₁ := Sum.inl i) (a₂ := Sum.inr j) e
  induction v using leaf_induction with
  | zero => simp
  | add => rw [map_add, map_add, map_add, map_add, add_add_add_comm]; simp only [*]
  | single i v =>
    obtain ⟨j|j, rfl⟩ := (L.sum c).surjective i
    · rw [L.sum_inl, pullIndices_single _ (L.sourceSlot_injective _),
        pullIndices_single_miss _ _ (fun k => (disj j k).symm),
        sumFibers_single, map_zero, add_zero]
    · rw [L.sum_inr, pullIndices_single_miss _ _ (fun k => disj k j),
        pullIndices_single _ (L.sourceSlot_injective _), sumFibers_single, map_zero, zero_add]

end

variable (g : WeightedDiagramData D L) (s : SemidirectProduct S R O) {x : J} {d : Degree}

section
variable [Finite (L.slotsAt x)]

abbrev homogeneousInclusion (x : J) [Finite (L.slotsAt x)] (n : ℕ) :
    (homogeneousPart D L x n).V →ₗ[ℂ] (g.gauge.coefficientForms s).A x :=
  g.gauge.pureTensor s x 1 ∘ₗ coefficientInclusion g x n

lemma homogeneousInclusion_map {y : J} [Finite (L.slotsAt y)] {f : x ⟶ y}
    (hf : Active f) (n : ℕ) (v : (homogeneousPart D L x n).V) :
    (g.gauge.coefficientForms s).map hf (homogeneousInclusion g s x n v) =
      homogeneousInclusion g s y n (sumFibers (L.targetSlot hf) v) := by
  change (g.gauge.coefficientForms s).map hf (g.gauge.pureTensor s x 1
      (coefficientInclusion g x n v)) = _
  rw [g.gauge.map_tmul, map_one, coefficientInclusion_map]
  rfl

lemma homogeneousInclusion_split {a b : J} [Finite (L.slotsAt a)] [Finite (L.slotsAt b)]
    {p : x ⟶ a} {q : x ⟶ b}
    (c : Cuts p q) (n : ℕ) (v : (homogeneousPart D L x n).V) :
    (g.gauge.coefficientForms s).split c (homogeneousInclusion g s x n v) =
      GradedTensor.left _ _ (homogeneousInclusion g s a n (pullIndices (L.sourceSlot c.fst) v)) +
      GradedTensor.right _ _ (homogeneousInclusion g s b n
          (pullIndices (L.sourceSlot c.snd) v)) := by
  rw [← CommutativeCoefficients.split_left (g.gauge.coefficientForms s) c,
      ← CommutativeCoefficients.split_right (g.gauge.coefficientForms s) c, ← map_add]
  unfold homogeneousInclusion
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [g.gauge.inj_tmul, g.gauge.inj_tmul, map_one ((L.restrictSlots R c.fst).forms True),
    map_one ((L.restrictSlots R c.snd).forms True), ← map_add, coefficientInclusion_join g n c]

lemma homogeneousTerm_lowerBound (n : ℕ) (lo : totalDegree d < n)
    {v : (g.gauge.coefficientForms s).A x}
    (hv : v ∈ eigenspace ((g.weightAction.weightAction s).app x).toLinearMap (1, n))
    (grade : v ∈ ((g.gauge.coefficientForms s).dg x).component d) :
    v = 0 :=
  pointedMap_lowerBound (L.split s x)
    (homogeneousPart D L x n).compatible_trivialDifferential
      (g.gauge.equivariantAlgebra x).compatibleAction
    (coefficientInclusion_maps g x n) (coefficientInclusion_link g x n)
    (coefficientInclusion_rotor g x n s).inj (homogeneousPart_lowerBound x n D)
    grade ((coefficientInclusion_rotor g x n s).lift hv) lo

end

variable [Unique (L.slotsAt x)]

lemma filteredPart_empty (p n : ℕ) (bad : p ≠ 0 ∨ n < 2) :
    eigenspace (g.operator.app x).toLinearMap (p+1, n) = ⊥ := by
  refine bot_unique fun v hv => ?_
  obtain ⟨u, rfl⟩ := ((g.weightSplitting x).single default).2 v
  have hu : u ∈ eigenspace D.weightOperator.toLinearMap (p+1, n) :=
    (eigenspace_iff (f := (g.vertexMap x default).toLinearMap)
      ((g.weightSplitting x).single default).1
      (fun u => ((g.vertexCompatibility x).vertexMap_weightOperator default u).symm)).mp hv
  have e : u = 0 := by
    refine D.on_weightOperator hu rfl (fun x y a b => by rw [a, b, add_zero]) ?_ ?_
    · intro h
      exact absurd (show p+1 = 0 from congrArg Prod.fst h) (by omega)
    · intro m low h
      have : p+1 = 1 := congrArg Prod.fst h
      have : n = m := congrArg Prod.snd h
      exfalso; omega
  rw [e, map_zero]
  exact zero_mem _

lemma filteredModel_square (P : MatrixLabels L O) (a b : P.Label x)
    (p n : ℕ) (bad : p ≠ 0 ∨ n < 2) :
    (((g.filteredBy s P).obj x).filtration a b).weightSpace (p+1, n) = ⊥ :=
  g.weightAction.initialLayer_zero s P (filteredPart_empty g p n bad) a b

end Jet.TransverseComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Jet.TransverseComparison

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG _root_.CategoryTheory
  OAI.CategoryTheory.DG OAI.CategoryTheory.FilteredDG

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

abbrev weightComplex (S : FilteredCat .bigraded) (x y : S.Obj) (w : Weight) : Cochain :=
  ((S.filtration x y).weight w).S

structure FiltrationBounds (S : FilteredCat .bigraded) : Prop where
  nonnegative (x y : S.Obj) (n : ℕ) : Subsingleton (weightComplex S x y (0, n+1))
  square (x y : S.Obj) (p n : ℕ) : (p ≠ 0 ∨ n < 2) →
    Subsingleton (weightComplex S x y (p+1, n))
  order (x y : S.Obj) (n : ℕ) : Morita.VanishesBelow (weightComplex S x y (1, n)) n

lemma filtrationBounds_class {X : Cochain} (h : Subsingleton X) :
    Subsingleton (Morita.Cohomology X) := by
  constructor
  intro x y
  obtain ⟨a, _, rfl⟩ := X.surj x
  obtain ⟨b, _, rfl⟩ := X.surj y
  exact Cochain.cl_congr X (h.1 a b)

end Jet.TransverseComparison

end

end OAI.Geometry.ExoticSphere

/-! Disk bounds for the symmetric calculation. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped TensorProduct

namespace Jet.TransverseComparison
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic

set_option backward.isDefEq.respectTransparency false

variable {P N G : Type} [Group P] [Group N] [Group G]
    {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}

open OAI.CategoryTheory.GroupoidCoefficients OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory OAI.CategoryTheory.DG

variable {J : Type} [SmallCategory J] [HasProjections J]
  {L : SlotSystem J} {D : CoefficientModule S}

open OAI.CategoryTheory.FilteredDG Skein.EnhancedSewing

section
variable {C : Cochain} (f : CategoryTheory.FilteredDG.WeightFiltration C) (w : Weight)

lemma weight_supportBound (k : ℤ)
    (h : ∀ d, totalDegree d < k → ∀ x : C, x ∈ f.weightSpace w →
      x ∈ C.cx.component d → C.d x = 0 → x = 0) :
    Morita.VanishesBelow (f.weight w).S k := by
  intro d lo y hy
  let T := f.weight w
  obtain ⟨x, hx, dx, rfl⟩ := T.S.surj_G hy
  have : x = 0 :=
    T.uniq (h d lo _ (T.inclusion_mem x) (T.inclusion.preservesDegree hx)
      (congrArg (fun u => T.inclusion u) dx))
  subst x
  exact T.S.cl_zero _

lemma weight_empty (h : f.weightSpace w = ⊥) :
    Subsingleton (f.weight w).S := by
  let T := f.weight w
  have hx (x : T.S) : T.inclusion x = 0 := h.le (T.inclusion_mem x)
  exact ⟨fun x y => T.uniq ((hx x).trans (hx y).symm)⟩

end

variable (g : WeightedDiagramData D L)

section
variable (s : SemidirectProduct S R O) (Q : MatrixLabels L O) (x : J)
  [Unique (L.slotsAt x)]

lemma filteredModel_filtrationBounds : FiltrationBounds ((g.filteredBy s Q).obj x) where
  nonnegative a b n :=
    weight_empty _ _ (g.weight_tip s Q x (Nat.succ_ne_zero n) a b)
  square a b p n bad :=
    weight_empty _ _ (filteredModel_square g s Q a b p n bad)
  order a b n := by
    refine weight_supportBound _ _ _ (fun d lo z hz grade _ => ?_)
    have hm := (g.weight_entries s Q x a b z (1, n)).mp hz
    exact Subtype.ext (Matrix.ext fun i j =>
      homogeneousTerm_lowerBound g s n lo (hm i j)
        (((g.gauge.reductiveAction s).tensorCoefficients.matrixSplit Q (s := a) (t := b) j i).preservesDegree grade))

end

section
variable {h : PhaseMode} (B : GroupSplitting h S R)
  (F : WeightedDiagramData D (SlotSystem.slots J))
  (x : J) (hx : arity x = 1)

private lemma one : arity x = 1 → Nonempty (Unique ((SlotSystem.slots J).slotsAt x)) := by
  intro e
  obtain ⟨_, ⟨i⟩⟩ := Nat.card_eq_one_iff_unique.mp e
  exact ⟨⟨⟨i⟩, fun j => Subsingleton.elim (α := Slot x) j i⟩⟩

include hx

lemma comparisonModel_filtrationBounds : FiltrationBounds ((F.filteredDiagram B).obj x) := by
  obtain ⟨_⟩ := one x hx
  exact filteredModel_filtrationBounds F _ _ x

end

lemma FiltrationBounds.lowerBounded {C : FilteredCat .bigraded} (b : FiltrationBounds C)
    (x y : C.Obj) (w : Weight) (hw : 1 < w.1) :
    Chains.Acyclic (weightComplex C x y w) := by
  rcases w with ⟨_|p,n⟩
  · simp at hw

  · change 1 < p + 1 at hw
    exact Chains.acyclic_iff.mpr (filtrationBounds_class (b.square x y p n (.inl (by omega))))

end Jet.TransverseComparison

end

end OAI.Geometry.ExoticSphere
