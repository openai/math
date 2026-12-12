import OAI.CategoryTheory.DG.BaseChange.Mates
import OAI.CategoryTheory.GroupoidCoefficients.FreeProductFiltration
import OAI.CategoryTheory.GroupoidCoefficients.PairedFiltrations
import OAI.RepresentationTheory.EquivariantMatrices

/-!
Comparison on successive generators extends to a map between paired filtrations.
-/

/-! Matrix-module cellular presentation along a triangular expansion. -/

namespace OAI.CategoryTheory.GroupoidCoefficients.CellExtensions

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped Classical TensorProduct

open _root_.CategoryTheory DG DG.DGModule OAI.RepresentationTheory.Graded
open OAI.RepresentationTheory.Algebraic OAI.Algebra.BigradedComplex BigradedDG

variable {G : Type} [Group G] {O : CoordinateRing G}
variable {I K : Type} [AddCommGroup K] [Module ℂ K] {ρ : RationalRep O K}
variable {A B : Type}
    [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B]
    {dA : DGAlgebra ℂ A} {α : RationalRep O A} {a : EquivariantDGA dA α}
    {dB : DGAlgebra ℂ B} {β : RationalRep O B} {b : EquivariantDGA dB β}

/-- A map of dg algebras respecting the G-action. -/
structure EquivariantMap (_a : EquivariantDGA dA α) (_b : EquivariantDGA dB β) where
  val : A →ₐ[ℂ] B
  dg : IsDGMap dA dB val
  eqv : α.Intertwines β val.toLinearMap

abbrev dgCategory (a : EquivariantDGA dA α) (L : I → MatrixModule O) : DGCat :=
  (a.homCategory L).toCategory

def EquivariantMap.inducedFunctor (s : EquivariantMap a b) (L : I → MatrixModule O) :
    dgCategory a L ⟶ dgCategory b L :=
  a.coeff b L s.dg s.eqv

variable (s : EquivariantMap a b)

/-- Multiplication map A×K→B. -/
def multiply (j : K →ₗ[ℂ] B) : A →ₗ[ℂ] K →ₗ[ℂ] B :=
  ((LinearMap.mul ℂ B).flip ∘ₗ j).flip ∘ₗ s.val.toLinearMap

def TensorBijective (j : K →ₗ[ℂ] B) : Prop :=
  Function.Bijective (TensorProduct.lift (multiply s j))

/-- Generated piece through T. -/
def productSpan (j : K →ₗ[ℂ] B) (T : Submodule ℂ K) : Submodule ℂ B :=
  Submodule.span ℂ {y | ∃ x, ∃ k ∈ T, y = s.val x * j k}

structure Generators (ρ : RationalRep O K) (H : Grading ℂ K) (j : K →ₗ[ℂ] B) : Prop where
  acts : ∀ g, OAI.RepresentationTheory.Graded.PreservesDegree H H (ρ g)
  equivariant : ρ.Intertwines β j
  homogeneous : OAI.RepresentationTheory.Graded.PreservesDegree H dB.toGrading j
  free : TensorBijective s j

def TriangularDifferential (ρ : RationalRep O K) (H : Grading ℂ K) (j : K →ₗ[ℂ] B) : Prop :=
  ∀ T : Submodule ℂ K,
    ρ.Stable T → (RepresentationTheory.Graded.scale H).Stable T → T ≠ ⊤ →
    ∃ (i : Degree) (k : K), k ∈ H.component i ∧ k ∉ T ∧ dB.d (j k) ∈ productSpan s j T

abbrev restrictedModule (L : I → MatrixModule O) (x : I) : DGModule (dgCategory a L) :=
  restrict (s.inducedFunctor L) (corep (A := dgCategory b L) x)

variable {L : I → MatrixModule O} {x z : I}

variable {s}
namespace Generators

variable {H : Grading ℂ K} {j : K →ₗ[ℂ] B} (h : Generators s ρ H j)

def freeProductMap : FreeProductMap ρ α β where
  prod := multiply s j
  free := h.free
  acts g x y := by
    change β g (s.val x * j y) = s.val _ * j _
    rw [b.acts.mul, h.equivariant]
    exact congrArg (· * _) (s.eqv g x).symm

def part (L : I → MatrixModule O) (x : I) (T : Submodule ℂ ((L x).indices → K)) :
    Subfamily (restrictedModule s L x) :=
  fun _ M => ∀ i, M.val i ∈ h.freeProductMap.coefficientSpan T

lemma exhaustiveFiltration (L : I → MatrixModule O) (x : I) :
    ExhaustiveFiltration (h.part L x) where
  bot _ M := by
    unfold part
    simp only [FreeProductMap.coefficientSpan_bot, Submodule.mem_bot]
    constructor
    · intro e
      exact Subtype.ext (Matrix.ext fun i k => congrFun (e i) k)
    · rintro rfl; exact fun _ => rfl
  top := by simp [part,FreeProductMap.coefficientSpan_top]
  lim p d z M := by
    simp only [part, FreeProductMap.coefficientSpan_lim _ p d]
    constructor
    · intro f
      choose g hg using f
      obtain ⟨i, e⟩ := d.finite_le g
      exact ⟨i, fun k => h.freeProductMap.coefficientSpan_mono (e k) (hg k)⟩
    · rintro ⟨i, e⟩; exact fun k => ⟨i, e k⟩

end Generators

def castMap (A : Type) [Ring A] [Algebra ℂ A] : ℂ →ₗ[ℂ] A :=
  Algebra.linearMap _ _

lemma cast_grade (dA : DGAlgebra ℂ A) (c : ℂ) : castMap A c ∈ dA.component 0 :=
  (underlyingGrading dA).scalar c

lemma cast_d (dA : DGAlgebra ℂ A) (c : ℂ) : dA.d (castMap A c) = 0 :=
  (derives_d dA).scalar c

lemma cast_eqv (a : EquivariantDGA dA α) : (RationalRep.trivial O ℂ).Intertwines α (castMap A) :=
  fun g c => ((a.acts.hom g).commutes c).symm

variable {o : RegularGroup O}
    {T : Submodule ℂ ((L x).indices → K)} (n : SplitEquivariantMap o (L z) (rows o (L x) ρ) T)

def idempotent (a : EquivariantDGA dA α) : (dgCategory a L).homComplex z z :=
  ⟨_, (L z).map_mem (L z) (cast_eqv a) _ n.projectorMatrix_scalar⟩

lemma idempotent_val (a : EquivariantDGA dA α) (i k : (L z).indices) :
    (idempotent n a).val i k = algebraMap ℂ A (n.projectorMatrix i k) := rfl

lemma inducedFunctor_idempotent (s : EquivariantMap a b) :
    (s.inducedFunctor L).map z z (idempotent n a) = idempotent n b :=
  Subtype.ext (Matrix.ext fun i k => s.val.commutes (n.projectorMatrix i k))

lemma idempotent_closed (a : EquivariantDGA dA α) :
    idempotent n a ∈ ((dgCategory a L).homComplex z z).cx.cycles 0 :=
  ⟨((L z).mem _ (h := a.equivariantComplex)).mpr (fun _ _ => cast_grade dA _),
   Subtype.ext (Matrix.ext fun _ _ => cast_d dA _)⟩

lemma idempotent_idem (a : EquivariantDGA dA α) :
    joint (dgCategory a L) (idempotent n a) (idempotent n a) = idempotent n a := by
  apply Subtype.ext
  ext i k
  change ((idempotent n a).val * (idempotent n a).val) i k = _
  simp only [Matrix.mul_apply, idempotent_val, ← map_mul, ← map_sum]
  exact congrArg (fun m : Matrix _ _ ℂ => algebraMap ℂ A (m i k)) n.projectorMatrix_mul

namespace Generators

variable {H : Grading ℂ K} {j : K →ₗ[ℂ] B} (h : Generators s ρ H j)

/-- Cell generator, rows from n. -/
def matrixLift : (restrictedModule s L x).C z :=
  have q : (Matrix.of n.post) ∈ (L x).hom (L z) ρ :=
    (hom_rows o _ _ _ _).mpr n.equivariantTuple
  ⟨_, (L x).map_mem _ h.equivariant _ q⟩

lemma matrixLift_val (i : (L z).indices) (k : (L x).indices) :
    (h.matrixLift n).val i k = j (n.post i k) := rfl

lemma fixed :
    applyAction (restrictedModule s L x) (idempotent n a) (h.matrixLift n) = h.matrixLift n := by
  apply Subtype.ext
  ext i k
  change (((s.inducedFunctor L).map z z (idempotent n a)).val * (h.matrixLift n).val) i k = _
  rw [inducedFunctor_idempotent n s]
  simp only [Matrix.mul_apply, idempotent_val, ← Algebra.smul_def, matrixLift_val,
    ← map_smul, ← map_sum]
  apply congrArg j
  simpa using! congrFun (n.sum_projectorMatrix i) k

lemma applyAction_matrixLift {w : I} (p : (dgCategory a L).homComplex z w) (i : (L w).indices) :
    (applyAction (restrictedModule s L x) p (h.matrixLift n)).val i =
      h.freeProductMap.sumEvaluation n (p.val i) := by
  ext k
  rw [FreeProductMap.sumEvaluation_apply, Finset.sum_apply]
  rfl

def extractedMap {w : I} (M : (restrictedModule s L x).C w) : (dgCategory a L).homComplex z w :=
  ⟨Matrix.of (fun i => h.freeProductMap.intermediateSubspace n (M.val i)),
      (hom_rows o (L z) α (L w) _).mpr
    (((hom_rows o (L x) β (L w) _).mp M.property).post (h.freeProductMap.intermediateSubspace_maps n))⟩

lemma extractedMap_applyAction {w : I} (p : (dgCategory a L).homComplex z w) :
    h.extractedMap n (applyAction (restrictedModule s L x) p (h.matrixLift n)) =
      joint (dgCategory a L) p (idempotent n a) := by
  apply Subtype.ext
  ext i k
  change h.freeProductMap.intermediateSubspace n ((applyAction (restrictedModule s L x) p
        (h.matrixLift n)).val i) k =
    (p.val * (idempotent n a).val) i k
  rw [applyAction_matrixLift, FreeProductMap.intermediateSubspace_sumEvaluation, Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun _ _ => by rw [idempotent_val, Algebra.smul_def, Algebra.commutes])

lemma attachCell :
    AttachCell (h.part L x T) (h.part L x n.top) (h.matrixLift n) (idempotent n a) where
  gen {w} M := by
    constructor
    · intro hM
      refine ⟨_, ?_, h.extractedMap n M, (sub_add_cancel M _).symm⟩
      intro i
      change M.val i - (applyAction (restrictedModule s L x) _ (h.matrixLift n)).val i ∈
        h.freeProductMap.coefficientSpan T
      rw [applyAction_matrixLift]
      exact h.freeProductMap.sumEvaluation_remain n (hM i)
    · rintro ⟨P, hP, p, rfl⟩ i
      change (P.val i + (applyAction (restrictedModule s L x) _ (h.matrixLift n)).val i) ∈
        h.freeProductMap.coefficientSpan n.top
      rw [applyAction_matrixLift]
      exact Submodule.add_mem _ (h.freeProductMap.coefficientSpan_mono n.lt.le (hP i))
        (h.freeProductMap.sumEvaluation_mem n _)
  ind p hp := by
    rw [← h.extractedMap_applyAction n]
    exact Subtype.ext (Matrix.ext fun i k => congrFun (h.freeProductMap.intermediateSubspace_old n
          (hp i)) k)

lemma exists_nextCell (span : SpansCoefficients L) (R : Reductive O)
    (tri : TriangularDifferential s ρ H j)
    (ready : FreeProductMap.Stable H R.toRegularGroup ρ T) (small : T ≠ ⊤) :
    ∃ (z : I) (n' : SplitEquivariantMap R.toRegularGroup (L z) (rows R.toRegularGroup (L x) ρ) T),
      FreeProductMap.Stable H R.toRegularGroup ρ n'.top ∧
      ∃ i, Cell (h.part L x T) i (h.matrixLift n') (idempotent n' a) := by
  have air := b.equivariantComplex.d.comp h.equivariant
  obtain ⟨z, n', i, g, d⟩ := h.freeProductMap.attachCell H air h.acts tri span R ready small
  refine ⟨z, n', FreeProductMap.stable_top _ _ ready g, i, ?_, ?_, h.fixed n', idempotent_closed ..,
      idempotent_idem ..⟩
  · exact ((L x).mem (L z) (h := b.equivariantComplex)).mpr
      (fun l k => h.homogeneous
        (g (show n'.post l ∈ n'.inclusion.range from ⟨_, rfl⟩) k trivial))
  · exact d

end Generators

end

end OAI.CategoryTheory.GroupoidCoefficients.CellExtensions

namespace OAI.CategoryTheory.GroupoidCoefficients.CellExtensions

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped Classical TensorProduct

open _root_.CategoryTheory DG DG.DGModule OAI.RepresentationTheory.Graded
open OAI.RepresentationTheory.Algebraic OAI.Algebra.BigradedComplex BigradedDG

variable {G : Type} [Group G] {O : CoordinateRing G}
variable {I K : Type} [AddCommGroup K] [Module ℂ K] {ρ : RationalRep O K}
variable {A B : Type}
    [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B]
    {dA : DGAlgebra ℂ A} {α : RationalRep O A} {a : EquivariantDGA dA α}
    {dB : DGAlgebra ℂ B} {β : RationalRep O B} {b : EquivariantDGA dB β}

variable {C D : Type}
    [Ring C] [_root_.Algebra ℂ C] [Ring D] [_root_.Algebra ℂ D]
    {dC : DGAlgebra ℂ C} {γ : RationalRep O C} {c : EquivariantDGA dC γ}
    {dD : DGAlgebra ℂ D} {η : RationalRep O D} {d : EquivariantDGA dD η}

private lemma entry_swap {X Y : DG.DGCat} {f g : X ⟶ Y} (e : f = g)
    (M : DGModule Y) (x) (k : (restrict f M).C x) :
    HEq ((restrictCast e M).app x k) k := by
  cases e; rfl

variable {s : EquivariantMap a b} {t : EquivariantMap a c} {u : EquivariantMap b d}
  {v : EquivariantMap c d}
    {H : Grading ℂ K} {j : K →ₗ[ℂ] B} {L : I → MatrixModule O}
    (w : CommSq (s.inducedFunctor L) (t.inducedFunctor L) (u.inducedFunctor L) (v.inducedFunctor L))

def restrictComparison (x : I) :
    restrictedModule s L x ⟶ restrict (t.inducedFunctor L) (restrictedModule v L x) :=
  (pull (s.inducedFunctor L)).map (corepMapOver (u.inducedFunctor L) x) ≫ restrictCast w.w
    (corep (A := dgCategory d L) x)

lemma restrictComparison_app (x z : I) (M : (restrictedModule s L x).C z) :
    (restrictComparison w x).app z M = (u.inducedFunctor L).map x z M :=
  eq_of_heq (entry_swap w.w (corep (A := dgCategory d L) x) z ((u.inducedFunctor L).map x z M))

lemma pairedFiltrations (span : SpansCoefficients L) (R : Reductive O)
    (h : Generators s ρ H j) (tri : TriangularDifferential s ρ H j)
    (h' : Generators v ρ H (u.val.toLinearMap ∘ₗ j))
    (x : I) :
    PairedFiltrations (restrictComparison w x) (h.part L x) (h'.part L x)
      (FreeProductMap.Stable H R.toRegularGroup ρ) where
  left := h.exhaustiveFiltration L x
  right := h'.exhaustiveFiltration L x
  first := FreeProductMap.stable_bot H
  lim _ := FreeProductMap.stable_lim H
  step T ready small := by
    obtain ⟨z, n, ok, i, cell⟩ := h.exists_nextCell span R tri ready small
    refine ⟨n.top, ok, n.lt, i, z, _, _, cell, h.attachCell n, ?_⟩
    have e : (restrictComparison w x).app z (h.matrixLift n) = h'.matrixLift n := by
      rw [restrictComparison_app]
      rfl
    rw [e, inducedFunctor_idempotent n t]
    exact h'.attachCell n

include w

/-- Beck–Chevalley on the matrix categories. -/
theorem beckChevalley (span : SpansCoefficients L) (R : Reductive O)
    (h : Generators s ρ H j) (tri : TriangularDifferential s ρ H j)
    (free : TensorBijective v (u.val.toLinearMap ∘ₗ j)) :
    BeckChevalley (s.inducedFunctor L) (t.inducedFunctor L) (u.inducedFunctor L)
      (v.inducedFunctor L) := by
  have h' : Generators v ρ H (u.val.toLinearMap ∘ₗ j) :=
    ⟨h.acts, u.eqv.comp h.equivariant, (fun _ _ m => u.dg.chainCompatible.grade (h.homogeneous m)), free⟩
  refine BeckChevalley.of_y w fun x => ?_
  rw [square_ho]
  have p := pairedFiltrations w span R h tri h' x
  exact ProjectivelyCofibrant.universalArrow_of _ p.hp (restrictComparison w x) p.extend

end

end OAI.CategoryTheory.GroupoidCoefficients.CellExtensions
