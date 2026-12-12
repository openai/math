import OAI.CategoryTheory.GroupoidCoefficients.DifferentialAlgebras
import OAI.CategoryTheory.GroupoidCoefficients.SquareZeroFactors
import OAI.RepresentationTheory.Graded.MatrixLabels

/-!
Weight bounds on graded algebras and direct sums of vertex and edge generators assemble into
weighted diagram data.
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

structure WeightBounds (w : Weight) (d : ℤ) : Prop where
  bottom : 2*w.1 ≤ w.2
  low : (w.2 : ℤ) - w.1 ≤ d
  high : d ≤ w.2
  snd_eq_zero : w.1 = 0 → w.2 = 0

namespace WeightBounds

theorem zero : WeightBounds 0 0 := by constructor <;> simp

theorem add {w w' : Weight} {d d'} (h : WeightBounds w d) (k : WeightBounds w' d') :
    WeightBounds (w+w') (d+d') := by
  rcases h with ⟨h1, h2, h3, h4⟩
  rcases k with ⟨k1, k2, k3, k4⟩
  constructor <;> simp <;> omega

theorem nonneg {w d} (h : WeightBounds w d) : 0 ≤ d := by
  rcases h with ⟨h1, h2, _⟩; omega

end WeightBounds

structure Weighted {A : Type} [Ring A] [_root_.Algebra ℂ A] (L : Grading ℂ A)
    (hand : A →ₐ[ℂ] A) : Prop where
  grade : OAI.RepresentationTheory.Graded.PreservesDegree L L hand.toLinearMap
  diagonalizable : Diagonalizable hand.toLinearMap
  bound {w : Weight} {i : Degree} {a : A} :
    a ∈ GroupoidCoefficients.eigenspace hand.toLinearMap w → a ∈ L.component i → a ≠ 0 → WeightBounds w (totalDegree i)
  ground : IdentifiesEigenspace hand.toLinearMap 0 (Algebra.linearMap ℂ A)

structure WeightedFamily (X : ParameterSpace S) where
  A : Type
  [ring : Ring A]
  [algebra : _root_.Algebra ℂ A]
  algebraFamily : AlgebraFamily X A
  weightOperator : A →ₐ[ℂ] A
  weighted : Weighted algebraFamily.L weightOperator
  action : algebraFamily.ρ.Intertwines algebraFamily.ρ weightOperator.toLinearMap
  diff (x a) : algebraFamily.d x (weightOperator a) = weightOperator (algebraFamily.d x a)

attribute [instance] WeightedFamily.ring WeightedFamily.algebra

namespace Diagonalizable

variable {L : Grading ℂ V} {d : V →ₗ[ℂ] V}

theorem gr_eigenspace (hd : OAI.RepresentationTheory.Graded.PreservesDegree L L d) (w) :
    GradedSubspace L (GroupoidCoefficients.eigenspace d w) :=
  fun i _ hv => map_eigenspace (fun v => (hd.scale i v).symm) hv

theorem gr_projection (h : Diagonalizable d) (hd : OAI.RepresentationTheory.Graded.PreservesDegree L L d) (w) :
    OAI.RepresentationTheory.Graded.PreservesDegree L L (h.projection w) :=
  fun i _ hv => h.stable (L.component i) (fun _ h => hd h) w hv

end Diagonalizable

theorem exists_H_eigenspace {L : Grading ℂ V} {d : V →ₗ[ℂ] V}
    (hd : OAI.RepresentationTheory.Graded.PreservesDegree L L d) {w v} (hv : v ∈ GroupoidCoefficients.eigenspace d w) (hne : v ≠ 0) :
    ∃ i v, v ∈ L.component i ∧ v ∈ GroupoidCoefficients.eigenspace d w ∧ v ≠ 0 := by
  by_contra! bad
  apply hne
  have g := Diagonalizable.gr_eigenspace hd w
  let s := GroupoidCoefficients.eigenspace d w
  suffices ∀ x, s.subtype x = 0 from this ⟨v, hv⟩
  intro x
  refine g.sub.induction x ?_ ?_
  · intro i x hx; exact bad i _ (g.into hx) x.2
  · intros; simp only [map_add, *, zero_add]

theorem exists_eigenspace_H {L : Grading ℂ V} {d : V →ₗ[ℂ] V}
    (h : Diagonalizable d) (hd : OAI.RepresentationTheory.Graded.PreservesDegree L L d) {i v} (hv : v ∈ L.component i) (hne : v ≠ 0) :
    ∃ w v, v ∈ GroupoidCoefficients.eigenspace d w ∧ v ∈ L.component i ∧ v ≠ 0 := by
  by_contra! bad
  apply hne
  obtain ⟨s, e⟩ := h.sum v
  rw [← e]
  exact Finset.sum_eq_zero (fun w _ => bad w _ (h.mem ..) (h.gr_projection hd w hv))

namespace Weighted

variable {A : Type} [Ring A] [_root_.Algebra ℂ A]
  {L : Grading ℂ A} {hand : A →ₐ[ℂ] A} (h : Weighted L hand)
include h

theorem initialEigenspace_zero {n : ℕ} (hne : n ≠ 0) :
    GroupoidCoefficients.eigenspace hand.toLinearMap (0, n) = ⊥ := by
  refine bot_unique fun v hv => show v = 0 from ?_
  by_contra hnv
  obtain ⟨i, a, ha, hw, hn⟩ := exists_H_eigenspace h.grade hv hnv
  exact hne ((h.bound hw ha hn).snd_eq_zero rfl)

theorem within : SupportedIn L (fun i => 0 ≤ totalDegree i) := by
  intro i v hv hn
  obtain ⟨w, a, hw, ha, hn⟩ := exists_eigenspace_H h.diagonalizable h.grade hv hn
  exact (h.bound hw ha hn).nonneg

end Weighted

namespace WeightedFamily

variable (D : WeightedFamily X) (w : Weight)

abbrev face := GroupoidCoefficients.eigenspace D.weightOperator.toLinearMap w

theorem slice : D.algebraFamily.toDifferentialFamily.Slice (D.face w) where
  grade := Diagonalizable.gr_eigenspace D.weighted.grade w
  stable g _ hv := map_eigenspace (fun a => (D.action g a).symm) hv
  mem x _ hv := map_eigenspace (D.diff x) hv

/-- Underlying vector space of the layer. -/
def WeightSpace : Type := D.face w

instance : AddCommGroup (D.WeightSpace w) := inferInstanceAs (AddCommGroup (D.face w))

instance : Module ℂ (D.WeightSpace w) := inferInstanceAs (Module ℂ (D.face w))

def lift : D.WeightSpace w →ₗ[ℂ] D.A := (D.face w).subtype

def layer : DifferentialFamily X (D.WeightSpace w) := (D.slice w).sub

def layerIn : (D.layer w).Hom D.algebraFamily.toDifferentialFamily := (D.slice w).inclusion

theorem lift_identifiesEigenspace :
    IdentifiesEigenspace D.weightOperator.toLinearMap w (D.lift w) :=
  IdentifiesEigenspace.subtype

theorem lift_mem (v) : D.lift w v ∈ D.face w := (D.lift_identifiesEigenspace w).mem v

theorem lift_injective : Injective (D.lift w) := (D.lift_identifiesEigenspace w).inj

theorem layer_pull : (D.layerIn w).pull = TensorProduct.map LinearMap.id (D.lift w) :=
  (D.layerIn w).pull_constant' _ fun _ => rfl

theorem lift_grade : OAI.RepresentationTheory.Graded.PreservesDegree (D.layer w).L D.algebraFamily.L (D.lift w) := (D.slice w).grade.into

theorem lift_grade_iff {i v} :
    v ∈ (D.layer w).L.component i ↔ D.lift w v ∈ D.algebraFamily.L.component i :=
  ⟨(fun h => D.lift_grade w h), fun h => (D.layer w).L.mem_component.mpr <|
    D.lift_injective w ((D.lift_grade w |>.proj i v).trans (D.algebraFamily.L.mem_component.mp h))⟩

theorem within_layer : SupportedIn (D.layer w).L (fun i => WeightBounds w (totalDegree i)) :=
  fun _ v hv hn => D.weighted.bound (D.lift_mem w v) (D.lift_grade w hv)
    (fun h => hn (D.lift_injective w (h.trans (map_zero _).symm)))

theorem within_layer_sections :
    SupportedIn (D.layer w).levels (fun i => WeightBounds w (totalDegree i)) :=
  DifferentialFamily.within_levels (D.within_layer w)

structure Map (E : WeightedFamily Y) (D : WeightedFamily X) (f : X.Map Y p)
    extends toAlgebraFamilyMap : E.algebraFamily.Map D.algebraFamily f where
  intertwine (x a) : val x (E.weightOperator a) = D.weightOperator (val x a)

abbrev Hom (D : WeightedFamily X) (E : WeightedFamily X) := D.Map E (.id X)

def weightEndomorphism : D.Hom D where
  val _ := D.weightOperator.toLinearMap
  poly _ := IsPolynomial.const _
  scales z _ a := (D.weighted.grade.scale z a).symm
  equiv g _ a := (D.action g a).symm
  comm := D.diff
  one _ := map_one D.weightOperator
  mul _ := map_mul D.weightOperator
  intertwine _ _ := rfl

/-- Endomorphism on total sections. -/
def operator : X.CoordinateRing ⊗[ℂ] D.A →ₐ[ℂ] X.CoordinateRing ⊗[ℂ] D.A :=
  D.weightEndomorphism.take

theorem eval_operator (t x) : X.evalTensor x (D.operator t) = D.weightOperator (X.evalTensor x t) :=
  D.weightEndomorphism.eval_take t x

theorem operator_map : D.operator.toLinearMap =
    TensorProduct.map LinearMap.id D.weightOperator.toLinearMap :=
  LinearMap.ext fun _ => X.evalTensor_ext fun x => (D.eval_operator _ x).trans
    (X.evalTensor_map D.weightOperator.toLinearMap ..).symm

theorem diagonalizable_operator : Diagonalizable D.operator.toLinearMap :=
  D.operator_map.symm ▸ Diagonalizable.id.tensor D.weighted.diagonalizable

theorem identifiesEigenspace_layerIn :
    IdentifiesEigenspace D.operator.toLinearMap w (D.layerIn w).pull := by
  rw [D.operator_map, D.layer_pull]
  exact (D.lift_identifiesEigenspace w).tensor D.weighted.diagonalizable

theorem identifiesEigenspace_left :
    IdentifiesEigenspace D.operator.toLinearMap 0
      (Algebra.TensorProduct.includeLeft (S := ℂ) (B := D.A)).toLinearMap := by
  rw [D.operator_map]
  let u := (TensorProduct.rid ℂ X.CoordinateRing).symm
  let f :=
    TensorProduct.map (LinearMap.id : X.CoordinateRing →ₗ[ℂ] X.CoordinateRing)
      (Algebra.linearMap ℂ D.A)
  have e : (Algebra.TensorProduct.includeLeft (S := ℂ) (B := D.A)).toLinearMap =
      f ∘ₗ u.toLinearMap := by
    apply LinearMap.ext; intro a
    change a ⊗ₜ[ℂ] 1 = TensorProduct.map LinearMap.id (Algebra.linearMap ℂ D.A)
      (a ⊗ₜ[ℂ] (1 : ℂ))
    rw [TensorProduct.map_tmul, Algebra.linearMap_apply, map_one]; rfl
  rw [e]
  have c := D.weighted.ground.tensor D.weighted.diagonalizable (U := X.CoordinateRing)
  refine ⟨fun _ _ h => u.injective (c.inj h), le_antisymm ?_ ?_⟩
  · rintro _ ⟨a, rfl⟩; exact c.mem (u a)
  · intro t ht
    obtain ⟨s, rfl⟩ := c.lift ht
    obtain ⟨a, rfl⟩ := u.surjective s
    exact ⟨a, rfl⟩

theorem initial_operator {n : ℕ} (hn : n ≠ 0) :
    GroupoidCoefficients.eigenspace D.operator.toLinearMap (0, n) = ⊥ := by
  refine bot_unique fun t ht => show t = 0 from X.evalTensor_ext fun x => ?_
  rw [map_zero]
  have h : X.evalTensor x t ∈ GroupoidCoefficients.eigenspace D.weightOperator.toLinearMap (0, n) :=
    map_eigenspace (fun t => D.eval_operator t x) ht
  rwa [D.weighted.initialEigenspace_zero hn] at h

namespace Map

variable {D} {E : WeightedFamily Y} {F : WeightedFamily Z}
  {f : X.Map Y p} {g : Y.Map Z q} (m : E.Map D f)

def layer (m : E.Map D f) (w : Weight) : (E.layer w).Map (D.layer w) f :=
  (m.toMap.comp (E.layerIn w)).codRestrict (D.slice w)
    (fun x a => map_eigenspace (f := m.val x) (m.intertwine x) (E.lift_mem w a))

theorem layer_val (x a) :
    D.lift w ((m.layer w).val x a) = m.val x (E.lift w a) := rfl

theorem layer_pull (t) :
    (D.layerIn w).pull ((m.layer w).pull t) = m.take ((E.layerIn w).pull t) :=
  X.evalTensor_ext fun x => by
    rw [(D.layerIn w).eval_pull, m.eval_take]
    change D.lift w (X.evalTensor x ((m.layer w).pull t)) = _
    rw [(m.layer w).eval_pull, m.layer_val, (E.layerIn w).eval_pull]
    rfl

theorem take_operator (t) :
    m.take (E.operator t) = D.operator (m.take t) :=
  X.evalTensor_ext fun x => by rw [m.eval_take,D.eval_operator,m.eval_take,E.eval_operator,m.intertwine]

end Map

def base (E : WeightedFamily Y) (f : X.Map Y p) (h : S.DilationMap T p) :
    WeightedFamily X where
  A := E.A
  algebraFamily := E.algebraFamily.base f h
  weightOperator := E.weightOperator
  weighted := E.weighted
  action g := E.action (p g)
  diff x := E.diff (f x)

/-- A map over base change can be passed to base change. -/
def Map.rebase
    {P' Q' : Type} [Group P'] [Group Q'] {S' : DilationGroup P'} {T' : DilationGroup Q'}
    {X' : ParameterSpace S'} {Y' : ParameterSpace T'}
    {p' : P' →* Q'} {i : P' →* P} {j : Q' →* Q}
    {f : X.Map Y p} (f' : X'.Map Y' p') (g : X'.Map X i) (g' : Y'.Map Y j)
    (sq : ∀ x, f (g x) = g' (f' x)) (sqG : ∀ x, p (i x) = j (p' x))
    (hi : S'.DilationMap S i) (hj : T'.DilationMap T j)
    {D : WeightedFamily X} {E : WeightedFamily Y} (m : E.Map D f) :
    (E.base g' hj).Map (D.base g hi) f' where
  val x := m.val (g x)
  poly a := (m.poly a).comp g.reg
  scales z x a := by rw [g.ν]; exact m.scales z (g x) a
  equiv a x v := by
    rw [g.act]
    change D.algebraFamily.ρ (i a) _ = m.val _ (E.algebraFamily.ρ (j (p' a)) v)
    rw [← sqG]
    exact m.equiv _ _ _
  comm x a := by
    refine (m.comm (g x) a).trans ?_
    rw [sq]; rfl
  one x := m.one (g x)
  mul x := m.mul (g x)
  intertwine x := m.intertwine (g x)

end WeightedFamily

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG
open FilteredDG (Weight eigenvalue)

set_option backward.isDefEq.respectTransparency false

variable {A : Type} [Ring A] [_root_.Algebra ℂ A]

structure WeightedAlgebra (A : Type) [Ring A] [_root_.Algebra ℂ A] where
  gra : AlgebraGrading A
  weightOperator : A →ₐ[ℂ] A
  extremal : Prop
  diagonalLayer : ℕ → Submodule ℂ A

namespace WeightedAlgebra

variable (B : WeightedAlgebra A)

abbrev L := B.gra.toGrading

structure WeightComponent (w : Weight) (i : Degree) (a : A) : Prop where
  gr : a ∈ B.L.component i
  weight : a ∈ GroupoidCoefficients.eigenspace B.weightOperator.toLinearMap w
  bound : WeightBounds w (totalDegree i)
  extremal : B.extremal → totalDegree i = w.2
  ground : w.1 = 0 → a ∈ LinearMap.range (Algebra.linearMap ℂ A)
  low : w.1 = 1 → a ∈ B.diagonalLayer w.2

variable {w v : Weight} {i j : Degree} {a b : A}

lemma WeightComponent.smul {B : WeightedAlgebra A} (h : B.WeightComponent w i a) (c : ℂ) :
    B.WeightComponent w i (c • a) :=
  ⟨Submodule.smul_mem _ _ h.gr, Submodule.smul_mem _ _ h.weight, h.bound, h.extremal,
    fun z => Submodule.smul_mem _ _ (h.ground z),
    fun z => Submodule.smul_mem _ _ (h.low z)⟩

lemma one : B.WeightComponent 0 0 1 where
  gr := B.gra.unit
  weight := GroupoidCoefficients.mem_eigenspace.mpr (by change B.weightOperator _ = _; rw [map_one, FilteredDG.eigenvalue_zero, one_smul])
  bound := WeightBounds.zero
  extremal _ := rfl
  ground _ := ⟨1, map_one (algebraMap ℂ A)⟩
  low h := by simp at h

lemma scalar (c : ℂ) : B.WeightComponent 0 0 (algebraMap ℂ A c) := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact B.one.smul c

lemma add_delta (i j : Degree) : totalDegree (i+j) = totalDegree i + totalDegree j := by
  simp [totalDegree]; omega

variable {B}

lemma WeightComponent.mul (h : B.WeightComponent w i a) (k : B.WeightComponent v j b) :
    B.WeightComponent (w + v) (i+j) (a*b) where
  gr := B.gra.mul h.gr k.gr
  weight := by
    have ha : B.weightOperator a = _ := GroupoidCoefficients.mem_eigenspace.mp h.weight
    have hb : B.weightOperator b = _ := GroupoidCoefficients.mem_eigenspace.mp k.weight
    rw [GroupoidCoefficients.mem_eigenspace]
    change B.weightOperator _ = _
    rw [map_mul, ha, hb, smul_mul_assoc, mul_smul_comm, smul_smul, FilteredDG.eigenvalue_add]
  bound := by rw [add_delta]; exact h.bound.add k.bound
  extremal s := by rw [add_delta,h.extremal s,k.extremal s]; simp
  ground z := by
    change w.1 + v.1 = 0 at z
    obtain ⟨c, rfl⟩ := h.ground (by omega)
    obtain ⟨d, rfl⟩ := k.ground (by omega)
    exact ⟨c*d, map_mul (algebraMap ℂ A) _ _⟩

  low z := by
    change w.1 + v.1 = 1 at z
    rcases show w.1 = 0 ∨ v.1 = 0 by omega with e|e
    · obtain ⟨c, rfl⟩ := h.ground e
      change algebraMap ℂ A c * b ∈ B.diagonalLayer (w.2 + v.2)
      rw [h.bound.snd_eq_zero e, zero_add, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (k.low (by omega))
    · obtain ⟨c, rfl⟩ := k.ground e
      change a * algebraMap ℂ A c ∈ B.diagonalLayer (w.2 + v.2)
      rw [k.bound.snd_eq_zero e, add_zero, ← Algebra.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (h.low (by omega))

inductive HomogeneousSpan (B : WeightedAlgebra A) : A → Prop
  | piece {w : Weight} {i : Degree} {a : A} (h : B.WeightComponent w i a) : HomogeneousSpan B a
  | add {a b : A} (ha : HomogeneousSpan B a) (hb : HomogeneousSpan B b) : HomogeneousSpan B (a+b)

namespace HomogeneousSpan

lemma smul (e : HomogeneousSpan B a) (c : ℂ) : HomogeneousSpan B (c • a) := by
  induction e with
  | piece h => exact .piece (h.smul c)
  | add _ _ ha hb => rw [smul_add]; exact ha.add hb

lemma mul (e : HomogeneousSpan B a) (d : HomogeneousSpan B b) : HomogeneousSpan B (a*b) := by
  induction e with
  | piece h =>
    induction d with
    | piece k => exact .piece (h.mul k)
    | add _ _ ha hb => rw [mul_add]; exact ha.add hb
  | add _ _ ha hb => rw [add_mul]; exact ha.add hb

end HomogeneousSpan

def Spans (B : WeightedAlgebra A) : Prop := ∀ a, B.HomogeneousSpan a

namespace Spans

variable (h : B.Spans)
include h

lemma diagonalizable : Diagonalizable B.weightOperator.toLinearMap := by
  refine top_unique (fun a t => ?_)
  clear t
  induction h a with
  | piece k => exact span_eigenspace k.weight
  | add _ _ ha hb => exact Submodule.add_mem _ ha hb

lemma eigenspace_le (M : Submodule ℂ A)
    (p : ∀ i a, B.WeightComponent w i a → a ∈ M) :
    GroupoidCoefficients.eigenspace B.weightOperator.toLinearMap w ≤ M := by
  refine fun a ha => h.diagonalizable.on_projection ha (fun a => ?_)
  induction h a with
  | @piece v i a k =>
    by_cases e : v = w
    · subst v; rw [h.diagonalizable.projection_eq_self k.weight]; exact p _ _ k
    · rw [h.diagonalizable.other k.weight e]
      exact M.zero_mem
  | add _ _ ha hb => rw [map_add]; exact M.add_mem ha hb

lemma has_piece (hw : a ∈ GroupoidCoefficients.eigenspace B.weightOperator.toLinearMap w)
    (hi : a ∈ B.L.component i) (ha : a ≠ 0) :
    ∃ b, B.WeightComponent w i b := by
  by_contra! k
  apply ha
  rw [← B.L.mem_component.mp hi]
  refine h.eigenspace_le (B.L.proj i).ker (fun j b p => ?_) hw
  change B.L.proj i b = 0
  rw [← B.L.mem_component.mp p.gr]
  exact B.L.proj_orthogonal _ _ _ (by rintro rfl; exact k b p)

lemma weighted (grade : OAI.RepresentationTheory.Graded.PreservesDegree B.L B.L B.weightOperator.toLinearMap)
    (inj : Injective (algebraMap ℂ A)) : Weighted B.L B.weightOperator where
  grade := grade
  diagonalizable := h.diagonalizable
  bound hw hi ha := by
    obtain ⟨b, p⟩ := h.has_piece hw hi ha
    exact p.bound
  ground := by
    refine ⟨inj, le_antisymm ?_ (h.eigenspace_le _ fun _ _ p => p.ground rfl)⟩
    rintro _ ⟨c, rfl⟩
    exact (B.scalar c).weight

lemma extremal (hw : a ∈ GroupoidCoefficients.eigenspace B.weightOperator.toLinearMap w)
    (hi : a ∈ B.L.component i) (ha : a ≠ 0) :
    B.extremal → totalDegree i = w.2 := by
  obtain ⟨b, p⟩ := h.has_piece hw hi ha
  exact p.extremal

lemma low (n) :
    GroupoidCoefficients.eigenspace B.weightOperator.toLinearMap (1, n) ≤ B.diagonalLayer n :=
  h.eigenspace_le _ fun _ _ p => p.low rfl

end Spans
end WeightedAlgebra

end

end OAI.CategoryTheory.GroupoidCoefficients

/-! The color algebra on vertex sets. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG
open FilteredDG (Weight eigenvalue)

open _root_.CategoryTheory DG

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J] {L : SlotSystem J}
variable {P : Type} [Group P] {S : DilationGroup P} {D : CoefficientModule S}

section
variable (D) {A : Type} [Ring A] [_root_.Algebra ℂ A] {I : Type}

def sumInclusions (seed : I → SquareZero D.V →ₐ[ℂ] A) (n : ℕ) :
    (I →₀ (D.diagonalPart n).V) →ₗ[ℂ] A :=
  Finsupp.lsum ℂ fun i => ((seed i).toLinearMap.comp SquareZero.letter).comp (D.includePart n)

theorem sumInclusions_single (seed : I → SquareZero D.V →ₐ[ℂ] A) (n : ℕ) (i v) :
    sumInclusions D seed n (.single i v) = seed i (SquareZero.letter (D.includePart n v)) := by
  rw [sumInclusions, Finsupp.lsum_single]; rfl

structure VertexCompatibility (dg : DGAlgebra ℂ A) (hand : A →ₐ[ℂ] A)
    (ρ : RationalRep (powers S.O I) A)
    (seed : I → SquareZero D.V →ₐ[ℂ] A) : Prop where
  vertexMap_dmap (i) : IsDGMap D.squareZero dg (seed i)
  vertexMap_action (i g a) : ρ g (seed i a) = seed i (D.action (g i) a)
  vertexMap_weightOperator (i a) : hand (seed i a) = seed i (D.weightOperator a)

/-- Further properties of vertex generators on dot algebras. -/
structure WeightSplitting (dg : DGAlgebra ℂ A) (hand : A →ₐ[ℂ] A)
    (seed : I → SquareZero D.V →ₐ[ℂ] A) : Prop where
  d_zero (a) : dg.d a = 0
  weighted : Weighted dg.toGrading hand
  diagonal_eq {w : Weight} {i : Degree} {a : A} :
    a ∈ GroupoidCoefficients.eigenspace hand.toLinearMap w → a ∈ dg.component i → a ≠ 0 → totalDegree i = w.2
  seed_bijective (n) : IdentifiesEigenspace hand.toLinearMap (1, n) (sumInclusions D seed n)
  single (i) [Subsingleton I] : Bijective (seed i)

end

structure WeightedDiagramData (D : CoefficientModule S) (L : SlotSystem J) where
  algebraDiagram : CommutativeCoefficients J
  gauge : algebraDiagram.SplitAction L (DilationCharacter.none J) S
  operator : algebraDiagram.Hom algebraDiagram
  inclusion_generator : operator.SplitEquivariant (fun _ g => g) gauge gauge
  vertexMap (x : J) : L.slotsAt x → SquareZero D.V →ₐ[ℂ] algebraDiagram.A x
  vertexCompatibility (x : J) : VertexCompatibility D (algebraDiagram.dg x) (operator.app x) (gauge.act x) (vertexMap x)
  weightSplitting (x : J) : WeightSplitting D (algebraDiagram.dg x) (operator.app x) (vertexMap x)
  vertexMap_map {x y : J} {f : x ⟶ y} (hf : Active f) (i a) :
    algebraDiagram.map hf (vertexMap x i a) = vertexMap y (L.targetSlot hf i) a
  vertexMap_inj {x y : J} {p : x ⟶ y} (hp : Projects p) (i a) :
    algebraDiagram.inj hp (vertexMap y i a) = vertexMap x (L.sourceSlot hp i) a

namespace WeightedDiagramData

variable (G : WeightedDiagramData D L) {x y : J}

def letter (x : J) (i : L.slotsAt x) : D.V →ₗ[ℂ] G.algebraDiagram.A x :=
  (G.vertexMap x i).toLinearMap.comp SquareZero.letter

theorem letter_map {f : x ⟶ y} (hf : Active f) (i v) :
    G.algebraDiagram.map hf (G.letter x i v) = G.letter y (L.targetSlot hf i) v :=
  G.vertexMap_map hf i _

theorem letter_inj {p : x ⟶ y} (hp : Projects p) (i v) :
    G.algebraDiagram.inj hp (G.letter y i v) = G.letter x (L.sourceSlot hp i) v :=
  G.vertexMap_inj hp i _

theorem letter_grade (x : J) (i : L.slotsAt x) :
    OAI.RepresentationTheory.Graded.PreservesDegree D.L (G.algebraDiagram.dg x).toGrading (G.letter x i) :=
  OAI.RepresentationTheory.Graded.PreservesDegree.comp ((G.vertexCompatibility x).vertexMap_dmap i).graded (SquareZero.letter_graded D.L)

theorem letter_action (x : J) (i : L.slotsAt x) (g v) :
    G.gauge.act x g (G.letter x i v) = G.letter x i (D.ρ (g i) v) :=
  ((G.vertexCompatibility x).vertexMap_action i g _).trans
    (congrArg (G.vertexMap x i) (SquareZero.map_letter (D.ρ (g i)) v))

end WeightedDiagramData

section
variable {U V W : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {d : V →ₗ[ℂ] V} {e : W →ₗ[ℂ] W} {f : V →ₗ[ℂ] W}

theorem eigenspace_iff (h : Injective f) (k : ∀ v, f (d v) = e (f v)) {w v} :
    f v ∈ GroupoidCoefficients.eigenspace e w ↔ v ∈ GroupoidCoefficients.eigenspace d w := by
  rw [GroupoidCoefficients.mem_eigenspace, GroupoidCoefficients.mem_eigenspace, ← k, ← map_smul,
      h.eq_iff]

theorem IdentifiesEigenspace.transfer (h : Bijective f) (k : ∀ v, f (d v) = e (f v))
    {w} {g : U →ₗ[ℂ] V} (c : IdentifiesEigenspace d w g) {j : U →ₗ[ℂ] W}
    (hj : ∀ u, f (g u) = j u) : IdentifiesEigenspace e w j where
  inj := by
    have : ⇑j = f ∘ g := funext fun u => (hj u).symm
    rw [this]
    exact h.injective.comp c.inj
  range := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      rw [← hj]
      exact map_eigenspace k (c.mem _)
    · intro y hy
      obtain ⟨v, rfl⟩ := h.surjective y
      obtain ⟨u, rfl⟩ := c.lift ((eigenspace_iff h.injective k).mp hy)
      exact ⟨u, (hj u).symm⟩

end

variable {A B : Type} [Ring A] [Ring B] [_root_.Algebra ℂ A] [_root_.Algebra ℂ B]
  {I : Type} {a : A →ₐ[ℂ] A} {b : B →ₐ[ℂ] B}

theorem Weighted.transfer {M : Grading ℂ A} {N : Grading ℂ B}
    (f : A →ₐ[ℂ] B) (h : Bijective f)
    (hd : OAI.RepresentationTheory.Graded.PreservesDegree M N f.toLinearMap) (k : ∀ x, f (a x) = b (f x))
    (c : Weighted M a) : Weighted N b where
  grade := by
    intro i y hy
    obtain ⟨x, rfl⟩ := h.surjective y
    change b (f x) ∈ _
    rw [← k]
    exact hd (c.grade (hd.reflect h.injective hy))
  diagonalizable := c.diagonalizable.descend f.toLinearMap k h.surjective
  bound := by
    intro w i y hy he hn
    obtain ⟨x, rfl⟩ := h.surjective y
    exact c.bound ((eigenspace_iff (f := f.toLinearMap) h.injective
      (d := a.toLinearMap) (e := b.toLinearMap) k).mp hy) (hd.reflect h.injective he)
      (fun hx => hn (by rw [hx, map_zero]))
  ground := c.ground.transfer (f := f.toLinearMap) h k f.commutes

theorem WeightSplitting.transfer {M : DGAlgebra ℂ A} {N : DGAlgebra ℂ B}
    {u : I → SquareZero D.V →ₐ[ℂ] A} {v : I → SquareZero D.V →ₐ[ℂ] B}
    (f : A →ₐ[ℂ] B) (h : Bijective f)
    (hd : IsDGMap M N f) (k : ∀ x, f (a x) = b (f x))
    (hu : ∀ i t, f (u i t) = v i t)
    (c : WeightSplitting D M a u) : WeightSplitting D N b v where
  d_zero y := by
    obtain ⟨x, rfl⟩ := h.surjective y
    rw [← hd.d, c.d_zero, map_zero]
  weighted := c.weighted.transfer f h hd.graded k
  diagonal_eq := by
    intro w i y hy he hn
    obtain ⟨x, rfl⟩ := h.surjective y
    exact c.diagonal_eq ((eigenspace_iff (f := f.toLinearMap) h.injective
      (d := a.toLinearMap) (e := b.toLinearMap) k).mp hy)
      (OAI.RepresentationTheory.Graded.PreservesDegree.reflect hd.graded h.injective he) (fun hx => hn (by rw [hx, map_zero]))
  seed_bijective n := by
    have e : f.toLinearMap.comp (sumInclusions D u n) = sumInclusions D v n := by
      apply Finsupp.lhom_ext
      intro i w
      rw [LinearMap.comp_apply, sumInclusions_single, sumInclusions_single]
      exact hu _ _
    exact (c.seed_bijective n).transfer (f := f.toLinearMap) h k (DFunLike.congr_fun e)
  single i _ := by
    have e : f ∘ u i = v i := funext (hu i)
    rw [← e]
    exact h.comp (c.single i)

end

end OAI.CategoryTheory.GroupoidCoefficients
