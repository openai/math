import OAI.CategoryTheory.GroupoidCoefficients.CoordinateFunctions
import OAI.CategoryTheory.GroupoidCoefficients.WeightSpaces

/-!
Square-zero coefficient algebras, rescaling and pullback along a leaf inclusion.
-/

/-! Square-zero algebra on a `CoefficientModule`. Weight and grading. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
open scoped TensorProduct

variable {P Q R : Type} [Group P] [Group Q] [Group R]
variable {S : DilationGroup P} {T : DilationGroup Q} {U : DilationGroup R}
variable {V W M : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup M] [Module ℂ M]
variable {X : ParameterSpace S} {Y : ParameterSpace T} {Z : ParameterSpace U}
variable {p : P →* Q} {q : Q →* R}

/-- Square-zero algebra on a vector space. -/
def SquareZero (V : Type) := TrivSqZeroExt ℂ V

namespace SquareZero

section

local instance (priority := low) : Module ℂᵐᵒᵖ V :=
  Module.compHom V (RingEquiv.toOpposite ℂ).symm.toRingHom

local instance (priority := low) : IsCentralScalar ℂ V :=
  ⟨fun _ _ => rfl⟩

instance : CommRing (SquareZero V) := inferInstanceAs (CommRing (TrivSqZeroExt ℂ V))

instance : Algebra ℂ (SquareZero V) := inferInstanceAs (_root_.Algebra ℂ (TrivSqZeroExt ℂ V))

def aug : SquareZero V →ₐ[ℂ] ℂ := TrivSqZeroExt.fstHom ℂ ℂ V

def snd : SquareZero V →ₗ[ℂ] V := TrivSqZeroExt.sndHom ℂ V

def letter : V →ₗ[ℂ] SquareZero V := TrivSqZeroExt.inrHom ℂ V

variable {A : Type} [Ring A] [_root_.Algebra ℂ A]

def lift (l : V →ₗ[ℂ] A) (h : ∀ x y, l x * l y = 0) : SquareZero V →ₐ[ℂ] A :=
  TrivSqZeroExt.lift (Algebra.ofId ℂ A) l h (fun r x => by
    rw [map_smul, Algebra.smul_def]; rfl)
    (fun r x => by
      rw [op_smul_eq_smul, map_smul, Algebra.smul_def, Algebra.commutes]; rfl)

theorem lift_letter (l : V →ₗ[ℂ] A) (h : ∀ x y, l x * l y = 0) (v : V) :
    lift l h (letter v) = l v :=
  TrivSqZeroExt.lift_apply_inr ..

end

theorem ext {x y : SquareZero V} (h : aug x = aug y) (h' : snd x = snd y) :
    x = y := Prod.ext h h'

theorem snd_mul (x y : SquareZero V) :
    snd (x*y) = aug x • snd y + aug y • snd x := rfl

theorem aug_letter (v : V) : aug (letter v) = 0 := rfl

theorem snd_letter (v : V) : snd (letter v) = v := rfl

theorem snd_one : snd (1 : SquareZero V) = 0 := rfl

theorem letter_mul_letter (v w : V) : letter v * letter w = 0 :=
  ext (by rw [map_mul, aug_letter, map_zero, zero_mul]) (by simp [snd_mul, aug_letter])

theorem decompose (x : SquareZero V) : aug x • (1 : SquareZero V) + letter (snd x) = x :=
  ext (by simp [aug_letter]) (by simp [snd_one, snd_letter])

theorem induction (x : SquareZero V) {motive : SquareZero V → Prop}
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (scalarTerm : ∀ c : ℂ, motive (c • 1))
    (letter : ∀ v : V, motive (letter v)) : motive x := by
  rw [← decompose x]
  exact add _ _ (scalarTerm _) (letter _)

theorem hom_ext {A : Type} [Ring A] [_root_.Algebra ℂ A] (f g : SquareZero V →ₐ[ℂ] A)
    (h : ∀ v, f (letter v) = g (letter v)) : f = g := by
  apply AlgHom.ext
  intro x
  rw [← decompose x, map_add, map_add, h, map_smul, map_smul, map_one, map_one]

def map (l : V →ₗ[ℂ] W) : SquareZero V →ₐ[ℂ] SquareZero W :=
  lift (letter ∘ₗ l) (fun _ _ => letter_mul_letter ..)

theorem map_letter (l : V →ₗ[ℂ] W) (v : V) :
    map l (letter v) = letter (l v) := lift_letter ..

theorem aug_map (l : V →ₗ[ℂ] W) (x) : aug (map l x) = aug x := by
  rw [← decompose x]
  simp [map_letter, aug_letter]

theorem snd_map (l : V →ₗ[ℂ] W) (x) : snd (map l x) = l (snd x) := by
  rw [← decompose x]
  simp [map_letter, snd_letter, snd_one]

variable {O : CoordinateRing P}

def action (ρ : RationalRep O V) : RationalRep O (SquareZero V) where
  act g := (map (ρ g)).toLinearMap
  one x := by
    change map (ρ 1) x = x
    exact ext (aug_map ..) (by rw [snd_map, RationalRep.one])
  mul g h x := by
    change map (ρ (g*h)) x = map _ (map _ x)
    exact ext (by simp [aug_map]) (by simp [snd_map, RationalRep.mul])
  poly x := by
    change IsPolynomial O (fun g => map (ρ g) x)
    rw [← decompose x]
    simp only [map_add, map_smul, map_one, map_letter]
    exact (IsPolynomial.const _).add ((ρ.poly _).map letter)

theorem acts (ρ : RationalRep O V) : MultiplicativeAction (action ρ) :=
  ⟨fun g => map_one (map (ρ g)), fun g => map_mul (map (ρ g))⟩

theorem action_apply (ρ : RationalRep O V) (g x) : action ρ g x = map (ρ g) x := rfl

variable (L : Grading ℂ V)

def gra : AlgebraGrading (SquareZero V) :=
  .ofAct (action (scale L)) (acts _)

abbrev levels := (gra L).toGrading

theorem scale_squareZero (z x) :
    scale (levels L) z x = map (scale L z) x := by
  change scale (install (action (scale L))) z x = _
  rw [scale_install, action_apply]

theorem letter_graded : OAI.RepresentationTheory.Graded.PreservesDegree L (levels L) letter :=
  graded_iff.mpr fun z v => by rw [scale_squareZero,map_letter]

theorem aug_other {i} {x} (hx : x ∈ (levels L).component i) (h : i ≠ 0) : aug x = 0 := by
  by_contra hne
  refine h (character_ext fun z => ?_)
  have e := congrArg aug (scale_on hx z)
  rw [map_smul, scale_squareZero, aug_map] at e
  rw [character_zero]
  exact mul_right_cancel₀ hne (e.symm.trans (one_mul _).symm)

theorem eq_letter_other {i} {x} (hx : x ∈ (levels L).component i) (h : i ≠ 0) :
    x = letter (snd x) :=
  ext (aug_other L hx h) rfl

theorem super : (gra L).Supercommutative := by
  intro i j x y hx hy
  by_cases hi : i = 0
  · rw [hi, BigradedDG.zero_koszulSign, one_smul, mul_comm]
  by_cases hj : j = 0
  · rw [hj, BigradedDG.koszulSign_zero, one_smul, mul_comm]
  rw [eq_letter_other L hx hi, eq_letter_other L hy hj, letter_mul_letter,
      letter_mul_letter, smul_zero]

theorem maps {A : Type} [Ring A] [_root_.Algebra ℂ A] (M : AlgebraGrading A)
    (f : SquareZero V →ₐ[ℂ] A) :
    (gra L).PreservesGrading M f ↔ OAI.RepresentationTheory.Graded.PreservesDegree L M.toGrading (f.toLinearMap ∘ₗ letter) := by
  refine ⟨fun h => OAI.RepresentationTheory.Graded.PreservesDegree.comp h (letter_graded L), fun h => graded_iff.mpr fun z x => ?_⟩
  change f (scale (levels L) z x) = scale M.toGrading z (f x)
  induction x using induction with
  | add => simp [*]
  | scalarTerm =>
    rw [scale_squareZero, map_smul, map_one, map_smul, map_one, map_smul, M.scale_unit]
  | letter v =>
    rw [scale_squareZero, map_letter]
    exact h.scale z v

end SquareZero

/-- W in the disk square-zero extension. Graded rational representation in δ ≥ 2. -/
structure CoefficientModule (S : DilationGroup P) where
  V : Type
  [group : AddCommGroup V]
  [mod : Module ℂ V]
  L : Grading ℂ V
  ρ : RationalRep S.O V
  compat : S.Compat L ρ
  high : SupportedIn L (fun i => 2 ≤ totalDegree i)

attribute [instance] CoefficientModule.group CoefficientModule.mod

namespace CoefficientModule
open FilteredDG

variable (D : CoefficientModule S)

/-- Additional invariants condition for the actual extension. -/
def NoDiagonalTwoInvariants : Prop :=
  ∀ v ∈ diagonal D.L 2, v ∈ D.ρ.invariants → v = 0

def diagonalPart (n : ℕ) : CoefficientModule S where
  V := diagonal D.L n
  L := (region_gr D.L _).sub
  ρ := D.ρ.sub _ (diagonal_stable D.compat n)
  compat := D.compat.reflect (region_gr _ _).into (D.ρ.maps_sub _ (diagonal_stable D.compat n))
    Subtype.val_injective
  high := D.high.preimage (region_gr _ _).into Subtype.val_injective

abbrev includePart (n : ℕ) : (D.diagonalPart n).V →ₗ[ℂ] D.V := (diagonal D.L n).subtype

theorem enter_grade (n : ℕ) : OAI.RepresentationTheory.Graded.PreservesDegree (D.diagonalPart n).L D.L (D.includePart n) :=
  (region_gr _ _).into

theorem enter_maps (n : ℕ) : (D.diagonalPart n).ρ.Intertwines D.ρ (D.includePart n) :=
  D.ρ.maps_sub _ (diagonal_stable D.compat n)

theorem within_part (n : ℕ) : SupportedIn (D.diagonalPart n).L (fun i => totalDegree i = n) := by
  intro i v hv hn
  have hm : D.includePart n v ≠ 0 := fun e =>
    hn ((show Injective (D.includePart n) from Subtype.val_injective) (e.trans (map_zero _).symm))
  exact region_witness (D.enter_grade n hv) hm v.property

theorem NoDiagonalTwoInvariants.part_two {D : CoefficientModule S} (h : D.NoDiagonalTwoInvariants) :
    (D.diagonalPart 2).ρ.invariants = ⊥ :=
  bot_unique fun v hv => (show Injective (D.includePart 2) from Subtype.val_injective) <|
    (h (D.includePart 2 v) (by exact_mod_cast v.property)
        ((D.enter_maps 2).mem_invariants hv)).trans
      (map_zero _).symm

theorem induction (v : D.V) {motive : D.V → Prop}
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (part : ∀ (n : ℕ), 2 ≤ n → ∀ v ∈ diagonal D.L n, motive v) : motive v := by
  induction v using D.high.induction with
  | zero => exact zero
  | add => exact add _ _ ‹_› ‹_›
  | term i hi v hv => exact part (totalDegree i).toNat (by omega) v (region_on hv (by omega))

def operator : D.V →ₗ[ℂ] D.V :=
  (2 : ℂ) • scale D.L (Units.mk0 3 (by norm_num), 1)

theorem operator_diagonal {n : ℕ} {v} (hv : v ∈ diagonal D.L n) :
    D.operator v = eigenvalue (1, n) • v := by
  rw [operator, LinearMap.smul_apply, mem_diagonal.mp hv, smul_smul]
  simp [eigenvalue]

theorem diagonal_operator (n : ℕ) :
    diagonal D.L n ≤ GroupoidCoefficients.eigenspace D.operator (1, n) :=
  fun _ hv => GroupoidCoefficients.mem_eigenspace.mpr (D.operator_diagonal hv)

theorem operator_grade : OAI.RepresentationTheory.Graded.PreservesDegree D.L D.L D.operator :=
  fun _ _ hv => Submodule.smul_mem _ _ (scale_graded _ _ hv)

theorem operator_maps : D.ρ.Intertwines D.ρ D.operator := by
  intro g v
  induction v using D.induction with
  | zero => simp
  | add => simp [*]
  | part n _ v hv => rw [D.operator_diagonal hv,D.operator_diagonal (n:=n) (diagonal_stable D.compat _ g hv),
      map_smul]

abbrev squareZero := (SquareZero.gra D.L).zeroDifferential

abbrev action := SquareZero.action D.ρ

abbrev weightOperator := SquareZero.map D.operator

theorem weightOperator_letter {w v} (hv : v ∈ GroupoidCoefficients.eigenspace D.operator w) :
    SquareZero.letter v ∈ GroupoidCoefficients.eigenspace D.weightOperator.toLinearMap w := by
  rw [GroupoidCoefficients.mem_eigenspace, AlgHom.toLinearMap_apply, weightOperator,
      SquareZero.map_letter,
    GroupoidCoefficients.mem_eigenspace.mp hv, map_smul]

theorem weightOperator_scalar (c : ℂ) :
    c • (1 : SquareZero D.V) ∈ GroupoidCoefficients.eigenspace D.weightOperator.toLinearMap 0 := by
  rw [GroupoidCoefficients.mem_eigenspace, eigenvalue_zero, AlgHom.toLinearMap_apply, map_smul,
      map_one, one_smul]

theorem squareZero_induction (x : SquareZero D.V) {motive : SquareZero D.V → Prop}
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (scalarTerm : ∀ c : ℂ, motive (c • 1))
    (part : ∀ (n : ℕ), 2 ≤ n → ∀ v ∈ diagonal D.L n, motive (SquareZero.letter v)) :
    motive x := by
  refine SquareZero.induction x add scalarTerm fun v => ?_
  induction v using D.induction with
  | zero => simpa using scalarTerm 0
  | add => rw [map_add]; exact add _ _ ‹_› ‹_›
  | part n h v hv => exact part n h v hv

theorem diagonalizable_weightOperator : Diagonalizable D.weightOperator.toLinearMap := by
  refine .of_span fun x => ?_
  induction x using D.squareZero_induction with
  | add => exact Submodule.add_mem _ ‹_› ‹_›
  | scalarTerm => exact span_eigenspace (D.weightOperator_scalar _)
  | part n _ v hv => exact span_eigenspace (D.weightOperator_letter (D.diagonal_operator n hv))

@[elab_as_elim]
theorem on_weightOperator {w x} (hx : x ∈ GroupoidCoefficients.eigenspace
      D.weightOperator.toLinearMap w)
    {motive : SquareZero D.V → Prop}
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (scalarTerm : w = 0 → ∀ c : ℂ, motive (c • 1))
    (part : ∀ (n : ℕ), 2 ≤ n → w = (1, n) → ∀ v ∈ diagonal D.L n,
      motive (SquareZero.letter v)) : motive x := by

  refine D.diagonalizable_weightOperator.on_projection hx fun y => ?_
  induction y using D.squareZero_induction with
  | add => rw [map_add]; exact add _ _ ‹_› ‹_›
  | scalarTerm c =>
    by_cases hw : 0 = w
    · subst w; rw [D.diagonalizable_weightOperator.projection_eq_self (D.weightOperator_scalar c)]
      exact scalarTerm rfl c
    · rwa [D.diagonalizable_weightOperator.other (D.weightOperator_scalar c) hw]
  | part n h v hv =>
    have hb := D.weightOperator_letter (D.diagonal_operator n hv)
    by_cases hw : (1, n) = w
    · subst w; rw [D.diagonalizable_weightOperator.projection_eq_self hb]
      exact part n h rfl v hv
    · rwa [D.diagonalizable_weightOperator.other hb hw]

end CoefficientModule

end

end OAI.CategoryTheory.GroupoidCoefficients

/-! Ringlets indexed by a finite set of slots. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open scoped TensorProduct Classical

open OAI.RepresentationTheory.Graded

variable {I K : Type} {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W]

def pullIndices (f : I → K) : (K → V) →ₗ[ℂ] (I → V) where
  toFun s i := s (f i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullIndices_apply (f : I → K) (s : K → V) (i : I) :
    pullIndices f s i = s (f i) := rfl

theorem pullIndices_single [DecidableEq I] [DecidableEq K] (f : I → K)
    (hf : Function.Injective f) (i : I) (v : V) :
    pullIndices f (Pi.single (f i) v) = Pi.single i v := by
  funext j
  by_cases e : j = i
  · simp [pullIndices_apply, e]
  · simp [pullIndices_apply, e, hf.ne e]

theorem pullIndices_single_miss [DecidableEq K] (f : I → K)
    (k : K) (h : ∀ i, f i ≠ k) (v : V) :
    pullIndices f (Pi.single k v) = 0 := by
  funext i
  simp [pullIndices_apply, h]

private def pushCoordinates [Fintype I] (f : I → K) : (I → V) →ₗ[ℂ] (K → V) where
  toFun s k := ∑ i, if f i = k then s i else 0
  map_add' s t := by
    funext k
    rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by split <;> simp)
  map_smul' c s := by
    funext k
    rw [Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by split <;> simp)

def sumFibers [Finite I] (f : I → K) : (I → V) →ₗ[ℂ] (K → V) :=
  letI := Fintype.ofFinite I
  pushCoordinates f

theorem sumFibers_apply [fi : Fintype I] [DecidableEq K]
    (f : I → K) (s : I → V) (k : K) :
    sumFibers f s k = ∑ i, if f i = k then s i else 0 := by
  unfold sumFibers
  rw [Subsingleton.elim (Fintype.ofFinite I) fi]
  unfold pushCoordinates
  dsimp
  congr 1
  funext i
  congr 1

theorem sumFibers_single [Finite I] [DecidableEq I] [DecidableEq K]
    (f : I → K) (i : I) (v : V) :
    sumFibers f (Pi.single i v) = Pi.single (f i) v := by
  let := Fintype.ofFinite I
  funext k
  rw [sumFibers_apply, Finset.sum_eq_single i]
  · simp [Pi.single_apply, eq_comm]
  · intro j _ h
    simp [h]
  · simp

/-- Apply a linear map outside a fiber sum. -/
theorem sumFibers_linear [Finite I] (f : I → K)
    (l : V →ₗ[ℂ] W) (s : I → V) (k : K) :
    l (sumFibers f s k) = sumFibers f (fun i => l (s i)) k := by
  let := Fintype.ofFinite I
  rw [sumFibers_apply, map_sum, sumFibers_apply]
  exact Finset.sum_congr rfl (fun _ _ => by split <;> simp)

omit [Module ℂ V] in
/-- Finite sum decomposition. -/
theorem leaf_sum [Fintype I] [DecidableEq I] (s : I → V) :
    ∑ i, Pi.single i (s i) = s := by
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

omit [Module ℂ V] in
@[elab_as_elim]
theorem leaf_induction [Finite I] [DecidableEq I] (s : I → V)
    {motive : (I → V) → Prop} (zero : motive 0)
    (add : ∀ r t, motive r → motive t → motive (r+t))
    (single : ∀ i v, motive (Pi.single i v)) : motive s := by
  let := Fintype.ofFinite I
  rw [← leaf_sum s]
  exact Finset.sum_induction _ _ add zero (fun _ _ => single _ _)

namespace CoefficientModule

variable {G : Type} [Group G] {S : DilationGroup G} (D : CoefficientModule S)

abbrev diagonalComplex : Complex ℂ D.V := (BigradedDG.Cochain.zeroDifferential D.L).cx

theorem compatible_trivialDifferential : S.CompatibleAction D.diagonalComplex D.ρ :=
  ⟨D.compat, fun g _ => (map_zero (D.ρ g)).symm⟩

private def point (I : Type) [Finite I] :
    RationalRep (CoordinateRing.pi (fun _ : I => S.O)) (I → D.V) where
  act g :=
    { toFun s i := D.ρ (g i) (s i)
      map_add' _ _ := funext fun _ => map_add ..
      map_smul' _ _ := funext fun _ => map_smul .. }
  one _ := funext fun _ => D.ρ.one _
  mul _ _ _ := funext fun _ => D.ρ.mul ..
  poly s := IsPolynomial.pi (fun i => (D.ρ.poly (s i)).comp (IsRegular.eval _ i))

private def scalingAction (I : Type) [Finite I] :
    RationalRep torusCoords (I → D.V) where
  act z :=
    { toFun s i := scale D.L z (s i)
      map_add' _ _ := funext fun _ => map_add ..
      map_smul' _ _ := funext fun _ => map_smul .. }
  one _ := funext fun _ => (scale D.L).one _
  mul _ _ _ := funext fun _ => (scale D.L).mul ..
  poly s := IsPolynomial.pi (fun i => (scale D.L).poly (s i))

private theorem mem_homogeneousLetter [Finite I] {j : Degree} {s : I → D.V} :
    s ∈ (install (scalingAction D I)).component j ↔ ∀ i, s i ∈ D.L.component j := by
  rw [mem_install]
  constructor
  · exact fun h i => mem_degree.mpr (fun z => congrFun (h z) i)
  · exact fun h z => funext fun i => mem_degree.mp (h i) z

/-- Pointwise product ringlet. -/
abbrev productModule (I : Type) [Finite I] :
    CoefficientModule (DilationGroup.pi (fun _ : I => S)) where
  V := I → D.V
  L := install (scalingAction D I)
  ρ := point D I
  compat z g s := by
    rw [scale_install]
    exact funext fun i => D.compat z (g i) (s i)
  high := by
    intro j s hs ne
    by_contra b
    exact ne (funext fun i => Classical.byContradiction fun ni =>
      b (D.high ((mem_homogeneousLetter D).mp hs i) ni))

variable [Finite I] [Finite K]

theorem mem_productModule {j : Degree} {s : (D.productModule I).V} :
    s ∈ (D.productModule I).L.component j ↔ ∀ i, s i ∈ D.L.component j :=
  mem_homogeneousLetter D

theorem productModule_act (g : I → G) (s : I → D.V) (i : I) :
    (D.productModule I).ρ g s i = D.ρ (g i) (s i) := rfl

theorem productModule_scale (z : GradingTorus) (s : I → D.V) (i : I) :
    scale (D.productModule I).L z s i = scale D.L z (s i) := by
  change scale (install (scalingAction D I)) _ _ _ = _
  rw [scale_install]
  rfl

theorem productModule_eval_grade (i : I) :
    OAI.RepresentationTheory.Graded.PreservesDegree (D.productModule I).L D.L (LinearMap.proj i) :=
  fun _ _ h => (mem_productModule D).mp h i

theorem productModule_diagonal (d : ℤ) {s : (D.productModule I).V} :
    s ∈ diagonal (D.productModule I).L d ↔ ∀ i, s i ∈ diagonal D.L d := by
  constructor
  · exact fun h i => region_map (productModule_eval_grade D i) h
  · intro h
    refine mem_diagonal.mpr fun t => funext fun i => ?_
    rw [productModule_scale]
    exact mem_diagonal.mp (h i) t

def pullPart (I : Type) [Finite I] (n : ℕ) :
    ((D.diagonalPart n).productModule I).V →ₗ[ℂ] (D.productModule I).V where
  toFun s i := D.includePart n (s i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullPart_injective (n : ℕ) :
    Function.Injective (D.pullPart I n) :=
  fun _ _ e => funext fun i => Subtype.ext (congrFun e i)

theorem pullPart_range (n : ℕ) :
    (D.pullPart I n).range = diagonal (D.productModule I).L n := by
  apply le_antisymm
  · rintro _ ⟨s, rfl⟩
    exact (productModule_diagonal D _).mpr fun i => (s i).property
  · intro s hs
    exact ⟨fun i => ⟨s i, (productModule_diagonal D _).mp hs i⟩, rfl⟩

theorem pullPart_graded (n : ℕ) :
    OAI.RepresentationTheory.Graded.PreservesDegree ((D.diagonalPart n).productModule I).L (D.productModule I).L (D.pullPart I n) :=
  fun _ _ h => (mem_productModule D).mpr (fun i =>
    D.enter_grade n ((mem_productModule _).mp h i))

theorem pullPart_maps (n : ℕ) :
    ((D.diagonalPart n).productModule I).ρ.Intertwines (D.productModule I).ρ (D.pullPart I n) :=
  fun _ _ => funext fun _ => D.enter_maps n _ _

end CoefficientModule

end

end OAI.CategoryTheory.GroupoidCoefficients
