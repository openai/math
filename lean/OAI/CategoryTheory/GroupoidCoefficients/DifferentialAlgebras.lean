import OAI.CategoryTheory.GroupoidCoefficients.CoordinateFunctions
import OAI.CategoryTheory.GroupoidCoefficients.PathSubstitution

/-!
An algebra of families with a compatible odd derivation gives an equivariant differential graded
algebra.
-/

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

open BigradedDG
variable {A B C : Type} [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B]
  [Ring C] [_root_.Algebra ℂ C]

structure AlgebraFamily (X : ParameterSpace S) (A : Type) [Ring A]
    [_root_.Algebra ℂ A] extends DifferentialFamily X A where
  unit : (1 : A) ∈ L.component 0
  degree : Graded₂ L L L (LinearMap.mul ℂ A)
  super : (AlgebraGrading.mk L unit degree).Supercommutative
  acts : MultiplicativeAction ρ
  leibniz (x a b) : d x (a*b) = d x a * b + flipSign L a * d x b

namespace ParameterSpace
variable (X)

theorem evalTensor_one (x) : X.evalTensor x (1 : X.CoordinateRing ⊗[ℂ] A) = 1 := by
  rw [Algebra.TensorProduct.one_def, X.evalTensor_tmul, map_one, one_smul]

theorem evalTensor_mul (x) (t u : X.CoordinateRing ⊗[ℂ] A) :
    X.evalTensor x (t*u) = X.evalTensor x t * X.evalTensor x u := by
  induction t with
  | add => simp [add_mul, *]
  | tmul =>
    induction u with
    | add => simp [mul_add, *]
    | tmul => rw [Algebra.TensorProduct.tmul_mul_tmul,X.evalTensor_tmul,X.evalTensor_tmul,X.evalTensor_tmul,
      map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]

def evalAlg (x : X.X) : X.CoordinateRing ⊗[ℂ] A →ₐ[ℂ] A :=
  .ofLinearMap (X.evalTensor x) (X.evalTensor_one x) (X.evalTensor_mul x)

theorem evalTensor_left (x) (f : X.CoordinateRing) :
    X.evalTensor x (Algebra.TensorProduct.includeLeft (S := ℂ) (B := A) f) = X.eval x f • 1 :=
  X.evalTensor_tmul ..

theorem evalTensor_right (x) (a : A) :
    X.evalTensor x (Algebra.TensorProduct.includeRight a) = a := by
  change X.evalTensor x ((1 : X.CoordinateRing) ⊗ₜ[ℂ] a) = a
  rw [X.evalTensor_tmul, map_one, one_smul]

/-- Algebra of sections, graded. -/
def tensorGrading (L : AlgebraGrading A) : AlgebraGrading (X.CoordinateRing ⊗[ℂ] A) where
  toGrading := tensorL X.levelsOfFunctions L.toGrading
  unit := by
    rw [Algebra.TensorProduct.one_def]
    simpa using degree_tmul X.coordinateDGA.one_mem L.unit
  mul := by
    change Graded₂ _ _ _ (LinearMap.mul ℂ (X.CoordinateRing ⊗[ℂ] A))
    refine graded₂_iff.mpr fun z t u => X.evalTensor_ext fun x => ?_
    simp only [LinearMap.mul_apply', X.evalTensor_mul, X.evalTensor_scale, L.scale_mul]

theorem tensorGrading_left (L : AlgebraGrading A) :
    (underlyingGrading X.coordinateDGA).PreservesGrading (X.tensorGrading L)
      Algebra.TensorProduct.includeLeft :=
  fun _ _ h => by simpa only [add_zero, zero_add] using! degree_tmul h L.unit

theorem tensorGrading_right (L : AlgebraGrading A) :
    L.PreservesGrading (X.tensorGrading L) Algebra.TensorProduct.includeRight :=
  fun _ _ h => by simpa only [add_zero, zero_add] using! degree_tmul X.coordinateDGA.one_mem h

/-- Passing sign multiplies by ±1 only. -/
theorem paritySign_cases (i : Degree) : signElement i = 1 ∨ signElement i = minus := by
  have e : minus ^ (2:ℤ) = 1 := by ext <;> norm_num [minus]
  unfold signElement
  rcases Int.even_or_odd i.1 with ⟨k,h⟩ | ⟨k,h⟩
  · left; rw [h, ← two_mul, zpow_mul, e, one_zpow]
  · right; rw [h, zpow_add, zpow_mul, e, one_zpow, zpow_one, one_mul]

theorem parity_action (i x) : X.ν (signElement i) x = x := by
  rcases paritySign_cases i with e|e
  · rw [e, X.ν_one]
  · rw [e, X.ν_minus]

theorem evalTensor_parity (L : Grading ℂ V) (i t x) :
    X.evalTensor x (scale (tensorL X.levelsOfFunctions L) (signElement i) t) =
      scale L (signElement i) (X.evalTensor x t) := by rw [X.evalTensor_scale,X.parity_action]

theorem evalTensor_flip (L : Grading ℂ V) (t x) :
    X.evalTensor x (flipSign (tensorL X.levelsOfFunctions L) t) =
      flipSign L (X.evalTensor x t) := by rw [flipSign,X.evalTensor_scale,X.ν_minus]

theorem super_tensorGrading {L : AlgebraGrading A} (h : L.Supercommutative) :
    (X.tensorGrading L).Supercommutative := by
  change (X.tensorGrading L).GradedCommute (X.tensorGrading L) (.id ℂ _) (.id ℂ _)
  refine AlgebraGrading.cross_iff.mpr fun i t ht u => X.evalTensor_ext fun x => ?_
  change t ∈ (tensorL _ _).component i at ht
  change X.evalTensor x (t*u) = X.evalTensor x (scale (tensorL X.levelsOfFunctions L.toGrading)
      (signElement i) u * t)
  rw [X.evalTensor_mul, X.evalTensor_mul, X.evalTensor_parity]
  refine on_tmul ht (by simp) ?_ ?_
  · intros; simp [add_mul, mul_add, *]
  · rintro k l rfl f hf a ha
    by_cases e : f = 0
    · rw [e]; simp
    obtain ⟨n, rfl⟩ := X.within_coordinateRing hf e
    rw [X.evalTensor_tmul, signElement_add, signElement_loop, one_mul, smul_mul_assoc,
        mul_smul_comm, h.mul_eq_sign_swap ha]

theorem acts_tensor {ρ : RationalRep S.O A} (h : MultiplicativeAction ρ) :
    MultiplicativeAction (X.inducedAction.tensor ρ) where
  one g := X.evalTensor_ext fun x => by rw [X.evalTensor_inducedAction,X.evalTensor_one,X.evalTensor_one,h.one]
  mul g t u := X.evalTensor_ext fun x => by
    rw [X.evalTensor_mul, X.evalTensor_inducedAction, X.evalTensor_inducedAction,
        X.evalTensor_inducedAction, X.evalTensor_mul, h.mul]

theorem inducedAction_left {ρ : RationalRep S.O A} (h : MultiplicativeAction ρ) (g f) :
    X.inducedAction.tensor ρ g (Algebra.TensorProduct.includeLeft (S := ℂ) f) =
      Algebra.TensorProduct.includeLeft (S := ℂ) (X.inducedAction g f) :=
  X.evalTensor_ext fun x => by rw [X.evalTensor_inducedAction,X.evalTensor_left,X.evalTensor_left,X.eval_inducedAction,
    map_smul, h.one]

theorem inducedAction_right (ρ : RationalRep S.O A) (g a) :
    X.inducedAction.tensor ρ g (Algebra.TensorProduct.includeRight a) =
      Algebra.TensorProduct.includeRight (ρ g a) :=
  X.evalTensor_ext fun x => by rw [X.evalTensor_inducedAction,X.evalTensor_right,X.evalTensor_right]

end ParameterSpace

namespace AlgebraFamily

variable (D : AlgebraFamily X A)

def gra : AlgebraGrading A := ⟨D.L, D.unit, D.degree⟩

theorem d_one (x) : D.d x 1 = 0 := by
  have e := D.leibniz x 1 1
  have u := D.gra.scale_unit minus
  change flipSign D.L 1 = 1 at u
  rwa [mul_one, mul_one, u, one_mul, left_eq_add] at e

theorem derives : (X.tensorGrading D.gra).IsGradedDerivation step D.toDifferentialFamily.diff where
  shift := D.toDifferentialFamily.cx.d_mem
  mul t u := X.evalTensor_ext fun x => by
    rw [signElement_step, map_add, X.evalTensor_mul, X.evalTensor_mul, DifferentialFamily.eval_diff,
      DifferentialFamily.eval_diff, DifferentialFamily.eval_diff, X.evalTensor_mul, D.leibniz]
    rw [← X.evalTensor_flip]; rfl

def dg : DGAlgebra ℂ (X.CoordinateRing ⊗[ℂ] A) :=
  D.derives.dg D.toDifferentialFamily.cx.d_sq

theorem super_dg : (underlyingGrading D.dg).Supercommutative := X.super_tensorGrading D.super

theorem compatibleAction : S.EquivariantAlgebra D.dg D.toDifferentialFamily.gauge :=
  ⟨D.toDifferentialFamily.fit, X.acts_tensor D.acts⟩

theorem dmap_left : IsDGMap X.coordinateDGA D.dg Algebra.TensorProduct.includeLeft := by
  refine ⟨X.tensorGrading_left _, fun f => ?_⟩
  rw [X.d_coordinateRing, map_zero]
  change 0 = D.toDifferentialFamily.diff _
  exact X.evalTensor_ext fun x => by
    rw [map_zero, D.toDifferentialFamily.eval_diff, X.evalTensor_left, map_smul, D.d_one, smul_zero]

theorem gauge_left (g f) :
    D.toDifferentialFamily.gauge g (Algebra.TensorProduct.includeLeft (S := ℂ) f) =
      Algebra.TensorProduct.includeLeft (S := ℂ) (X.inducedAction g f) :=
  X.inducedAction_left D.acts ..

structure Map (E : AlgebraFamily Y B) (D : AlgebraFamily X A) (f : X.Map Y p)
    extends E.toDifferentialFamily.Map D.toDifferentialFamily f where
  one (x) : val x 1 = 1
  mul (x a b) : val x (a*b) = val x a * val x b

abbrev Hom (D : AlgebraFamily X A) (E : AlgebraFamily X B) := D.Map E (.id X)

variable {D} {E : AlgebraFamily Y B} {F : AlgebraFamily Z C}
  {f : X.Map Y p} {g : Y.Map Z q}

namespace Map

variable (m : E.Map D f)

def point (x : X.X) : B →ₐ[ℂ] A :=
  .ofLinearMap (m.val x) (m.one x) (m.mul x)

def take : Y.CoordinateRing ⊗[ℂ] B →ₐ[ℂ] X.CoordinateRing ⊗[ℂ] A :=
  .ofLinearMap m.toMap.pull
    (X.evalTensor_ext fun x => by rw [m.toMap.eval_pull, X.evalTensor_one, Y.evalTensor_one, m.one])
    (fun t u => X.evalTensor_ext fun x => by
      rw [m.toMap.eval_pull, X.evalTensor_mul, Y.evalTensor_mul, m.mul, m.toMap.eval_pull, m.toMap.eval_pull])

theorem eval_take (t x) :
    X.evalTensor x (m.take t) = m.val x (Y.evalTensor (f x) t) :=
  m.toMap.eval_pull t x

theorem dmap : IsDGMap E.dg D.dg m.take := IsDGMap.of_chainCompatible m.toMap.link

theorem gauge_take (g t) :
    m.take (E.toDifferentialFamily.gauge (p g) t) = D.toDifferentialFamily.gauge g (m.take t) :=
  m.toMap.gauge ..

theorem take_left (a : Y.CoordinateRing) :
    m.take (Algebra.TensorProduct.includeLeft (S := ℂ) a) =
      Algebra.TensorProduct.includeLeft (S := ℂ) (f.take a) :=
  X.evalTensor_ext fun x => by rw [eval_take,Y.evalTensor_left,X.evalTensor_left,map_smul,m.one,f.eval_take]

end Map

def base (E : AlgebraFamily Y B) (f : X.Map Y p) (h : S.DilationMap T p) : AlgebraFamily X B where
  toDifferentialFamily := E.toDifferentialFamily.base f h
  unit := E.unit
  degree := E.degree
  super := E.super
  acts := ⟨fun g => E.acts.one (p g), fun g => E.acts.mul (p g)⟩
  leibniz x := E.leibniz (f x)

def toBase (E : AlgebraFamily Y B) (f : X.Map Y p) (h : S.DilationMap T p) :
    E.Map (E.base f h) f :=
  ⟨E.toDifferentialFamily.toBase f h, fun _ => rfl, fun _ _ _ => rfl⟩

def plain (X : ParameterSpace S) (L : AlgebraGrading A) (hs : L.Supercommutative)
    (ρ : RationalRep S.O A)
    (h : S.Compat L.toGrading ρ) (ha : MultiplicativeAction ρ) : AlgebraFamily X A :=
  ⟨.plain X L.toGrading ρ h, L.unit, L.mul, hs, ha,
    fun _ a b => by change 0 = 0*b + _*0; rw [mul_zero,zero_mul,add_zero]⟩

end AlgebraFamily

end

end OAI.CategoryTheory.GroupoidCoefficients

/-! Equivariant dg-algebra coefficients for site construction. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG
open scoped TensorProduct

variable {P P' P'' : Type} [Group P] [Group P'] [Group P'']
section Case
variable {S : CoordinateRing P} {S' : CoordinateRing P'} {S'' : CoordinateRing P''}

/-- dg coefficients for a reductive group. -/
structure EquivariantDGA (S : CoordinateRing P) where
  A : Type
  [ring : Ring A]
  [alg : _root_.Algebra ℂ A]
  dg : DGAlgebra ℂ A
  super : (underlyingGrading dg).Supercommutative
  ρ : RationalRep S A
  equivariantStructure : RepresentationTheory.Graded.EquivariantDGA dg ρ

attribute [instance] EquivariantDGA.ring GroupoidCoefficients.EquivariantDGA.alg

namespace EquivariantDGA

@[ext]
structure Map (D : GroupoidCoefficients.EquivariantDGA S)
    (E : GroupoidCoefficients.EquivariantDGA S') (p : P' →* P) where
  h : D.A →ₐ[ℂ] E.A
  dmap : IsDGMap D.dg E.dg h
  intertwine (g a) : h (D.ρ (p g) a) = E.ρ g (h a)

abbrev Hom (D E : GroupoidCoefficients.EquivariantDGA S) := D.Map E (.id P)

namespace Map

variable {D : GroupoidCoefficients.EquivariantDGA S} {E : GroupoidCoefficients.EquivariantDGA S'}
  {F : GroupoidCoefficients.EquivariantDGA S''}
  {p : P' →* P} {q : P'' →* P'}

def id (D : GroupoidCoefficients.EquivariantDGA S) : D.Hom D where
  h := .id ℂ _
  dmap := ⟨fun _ _ h => h, fun _ => rfl⟩
  intertwine _ _ := rfl

def comp (n : E.Map F q) (m : D.Map E p) : D.Map F (p.comp q) where
  h := n.h.comp m.h
  dmap := n.dmap.comp m.dmap
  intertwine g a := by simp [intertwine]

end Map

end EquivariantDGA
end Case

variable {S : DilationGroup P} {S' : DilationGroup P'} {S'' : DilationGroup P''}

/-- dg coefficients for a gauge group. -/
structure GradedEquivariantDGA (S : DilationGroup P) where
  A : Type
  [ring : Ring A]
  [alg : _root_.Algebra ℂ A]
  dg : DGAlgebra ℂ A
  super : (underlyingGrading dg).Supercommutative
  ρ : RationalRep S.O A
  compatibleAction : S.EquivariantAlgebra dg ρ

attribute [instance] GradedEquivariantDGA.ring GradedEquivariantDGA.alg

namespace GradedEquivariantDGA

@[ext]
structure Map (D : GradedEquivariantDGA S) (E : GradedEquivariantDGA S') (p : P' →* P) where
  h : D.A →ₐ[ℂ] E.A
  dmap : IsDGMap D.dg E.dg h
  intertwine (g a) : h (D.ρ (p g) a) = E.ρ g (h a)

abbrev Hom (D E : GradedEquivariantDGA S) := D.Map E (.id P)

namespace Map

variable {D : GradedEquivariantDGA S} {E : GradedEquivariantDGA S'} {F : GradedEquivariantDGA S''}
  {p : P' →* P} {q : P'' →* P'}

def id (D : GradedEquivariantDGA S) : D.Hom D where
  h := .id ℂ _
  dmap := ⟨fun _ _ h => h, fun _ => rfl⟩
  intertwine _ _ := rfl

def comp (n : E.Map F q) (m : D.Map E p) : D.Map F (p.comp q) where
  h := n.h.comp m.h
  dmap := n.dmap.comp m.dmap
  intertwine g a := by simp [intertwine]

def retag (m : D.Map E p) (u : P' →* P) (h : ∀ g, p g = u g) :
    D.Map E u where
  h := m.h
  dmap := m.dmap
  intertwine g a := by rw [← h]; exact m.intertwine g a

end Map

variable {N G N' G' N'' G'' : Type} [Group N] [Group G] [Group N'] [Group G']
  [Group N''] [Group G'']
  {R : DilationGroup N} {O : CoordinateRing G} {R' : DilationGroup N'} {O' : CoordinateRing G'}
  {R'' : DilationGroup N''} {O'' : CoordinateRing G''}
  {D : GradedEquivariantDGA S} {E : GradedEquivariantDGA S'} {F : GradedEquivariantDGA S''}
  {B : SemidirectProduct S R O} {B' : SemidirectProduct S' R' O'}
    {B'' : SemidirectProduct S'' R'' O''}

def ceAlgebra (D : GradedEquivariantDGA S) (B : SemidirectProduct S R O) :
    GroupoidCoefficients.EquivariantDGA O where
  A := SemidirectProduct.FormsWithCoefficients R D.dg
  dg := B.coefficientDGA D.compatibleAction
  super := B.coefficientDGA_super D.compatibleAction D.super
  ρ := B.coefficientAction D.dg D.ρ
  equivariantStructure := B.equivariantDGA D.compatibleAction

open OAI.RepresentationTheory.Graded.GradedTensor

abbrev formTensor (D : GradedEquivariantDGA S) (B : SemidirectProduct S R O) :
    R.Form True →ₗ[ℂ] D.A →ₗ[ℂ] (D.ceAlgebra B).A := tmul ..

theorem ceAlgebra_induction (z : (D.ceAlgebra B).A) {motive : (D.ceAlgebra B).A → Prop}
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x+y))
    (grain : ∀ t a, motive (D.formTensor B t a)) : motive z :=
  GradedTensor.induction z zero add grain

def Map.cross (f : B'.Map B) (m : D.Map E f.p) :
    (D.ceAlgebra B).Map (E.ceAlgebra B') f.g where
  h := f.fullCEMap m.dmap
  dmap := f.dmap_fullCE D.compatibleAction E.compatibleAction m.intertwine m.dmap
  intertwine := f.fullCEMap_coefficientAction m.intertwine m.dmap

theorem Map.cross_formTensor (f : B'.Map B) (m : D.Map E f.p) (t a) :
    (m.cross f).h (D.formTensor B t a) = E.formTensor B' (f.forms t) (m.h a) := rfl

theorem Map.cross_id (D : GradedEquivariantDGA S) (B : SemidirectProduct S R O) :
    (id D).cross (.id B) = .id _ := by
  apply EquivariantDGA.Map.ext
  apply AlgHom.ext
  intro z
  induction z using ceAlgebra_induction with
  | zero => simp
  | add => simp [*]
  | grain => erw [cross_formTensor,SemidirectProduct.Map.forms_id]; rfl

theorem Map.cross_comp (f : B'.Map B) (g : B''.Map B')
    (m : D.Map E f.p) (n : E.Map F g.p) :
    (n.comp m).cross (f.comp g) = (n.cross g).comp (m.cross f) := by
  apply EquivariantDGA.Map.ext
  apply AlgHom.ext
  intro z
  change _ = (n.cross g).h ((m.cross f).h _)
  induction z using ceAlgebra_induction with
  | zero => simp
  | add => simp [*]
  | grain => erw [cross_formTensor,cross_formTensor,cross_formTensor,SemidirectProduct.Map.forms_comp]; rfl

theorem Map.cross_congr (f g : B'.Map B)
    (m : D.Map E f.p) (n : D.Map E g.p) (hp : ∀ a, f.p a = g.p a) (hm : ∀ a, m.h a = n.h a)
    (z) : (m.cross f).h z = (n.cross g).h z := by
  have e : f = g := SemidirectProduct.Map.ext hp
  subst g
  cases Map.ext (AlgHom.ext hm)
  rfl

end GradedEquivariantDGA

variable {X : ParameterSpace S} {Y : ParameterSpace S'} {p : P' →* P}

def ParameterSpace.gradedEquivariantDGA (X : ParameterSpace S) : GradedEquivariantDGA S where
  A := X.CoordinateRing
  dg := X.coordinateDGA
  super := X.super_coordinateRing
  ρ := X.inducedAction
  compatibleAction := X.compatibleAction_coordinateRing

def ParameterSpace.Map.gradedEquivariantDGA (f : Y.Map X p) :
    X.gradedEquivariantDGA.Map Y.gradedEquivariantDGA p where
  h := f.take
  dmap := f.dmap_take
  intertwine := f.inducedAction_take

variable {A B : Type} [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B]

def AlgebraFamily.gradedEquivariantDGA (D : AlgebraFamily X A) : GradedEquivariantDGA S where
  A := X.CoordinateRing ⊗[ℂ] A
  dg := D.dg
  super := D.super_dg
  ρ := D.toDifferentialFamily.gauge
  compatibleAction := D.compatibleAction

def AlgebraFamily.Map.gradedEquivariantDGA {D : AlgebraFamily X A} {E : AlgebraFamily Y B}
    {f : Y.Map X p}
    (m : D.Map E f) : D.gradedEquivariantDGA.Map E.gradedEquivariantDGA p where
  h := m.take
  dmap := m.dmap
  intertwine := m.gauge_take

def AlgebraFamily.includeFunctions (D : AlgebraFamily X A) :
    X.gradedEquivariantDGA.Hom D.gradedEquivariantDGA where
  h := Algebra.TensorProduct.includeLeft (S := ℂ) (A := X.CoordinateRing) (B := A)
  dmap := D.dmap_left
  intertwine g a := (D.gauge_left g a).symm

end

end OAI.CategoryTheory.GroupoidCoefficients
