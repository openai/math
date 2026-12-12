import OAI.CategoryTheory.GroupoidCoefficients.FreeFactors
import OAI.CategoryTheory.GroupoidCoefficients.GaugeVariation

/-!
Desuspension, change of basis and gauge action on the generators of vertex and edge coefficient
algebras.
-/

/-! The two-sorted coproduct of fiber algebras, and endomorphisms by letter transformations
(scaling degrees, gauge, recording counts). -/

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

/-- Edge-letter grading. -/
abbrev desuspend : Grading ℂ D.V := shiftGrading D.L (-step)

/-- Vertex fiber. -/
abbrev vertexAlgebra : SuperAlgebra :=
  ⟨GroupoidCoefficients.SquareZero D.V, SquareZero.gra D.L, SquareZero.super D.L⟩

/-- Edge fiber. -/
abbrev edgeAlgebra := shuffle D.desuspend

abbrev vertexGenerator (v : D.V) : D.vertexAlgebra := SquareZero.letter v

lemma vertexAlgebra_ext {A : SuperAlgebra} {f g : D.vertexAlgebra ⟶ A}
    (h : ∀ v, f (D.vertexGenerator v) = g (D.vertexGenerator v)) : f = g :=
  Hom.alg_injective (SquareZero.hom_ext _ _ h)

structure EvenEnd where
  m : Module.End ℂ D.V
  even : GroupoidCoefficients.PreservesParity D.L D.L m

namespace EvenEnd

variable {D}

theorem ext {a b : D.EvenEnd} (h : ∀ v, a.m v = b.m v) : a = b := by
  cases a; cases b
  cases LinearMap.ext h
  rfl

instance : Monoid D.EvenEnd where
  one := ⟨LinearMap.id, .id _⟩
  mul a b := ⟨a.m ∘ₗ b.m, a.even.comp b.even⟩
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl

theorem one_m (v) : (1 : D.EvenEnd).m v = v := rfl

theorem mul_m (a b : D.EvenEnd) (v) : (a*b).m v = a.m (b.m v) := rfl

variable (u : D.EvenEnd)

def weightOperator (c : ℂ) : D.EvenEnd where
  m := c • u.m
  even := by
    intro v
    simp only [LinearMap.smul_apply, u.even v, map_smul]

lemma byRate_m (c : ℂ) (v) : (u.weightOperator c).m v = c • u.m v := rfl

lemma rate_one : u.weightOperator 1 = u :=
  ext fun _ => one_smul _ _

lemma rate_mul (v : D.EvenEnd) (c d : ℂ) :
    u.weightOperator c * v.weightOperator d = (u*v).weightOperator (c*d) :=
  ext fun _ => by rw [mul_m,byRate_m,byRate_m,byRate_m,map_smul,smul_smul,mul_m]

lemma even_low : GroupoidCoefficients.PreservesParity D.desuspend D.desuspend u.m := by
  intro v
  rw [flipSign, scale_shiftGrading, scale_shiftGrading, map_smul]
  exact congrArg _ (u.even v)

def mapVertex : D.vertexAlgebra ⟶ D.vertexAlgebra where
  alg := GroupoidCoefficients.SquareZero.map u.m
  even := by
    intro a
    rw [flipSign]
    change (GroupoidCoefficients.SquareZero.map u.m) (RepresentationTheory.Graded.scale
        (SquareZero.levels D.L) _ _) =
      RepresentationTheory.Graded.scale (SquareZero.levels D.L) _ ((GroupoidCoefficients.SquareZero.map u.m) a)
    rw [SquareZero.scale_squareZero, SquareZero.scale_squareZero]
    exact GroupoidCoefficients.SquareZero.ext (by simp [GroupoidCoefficients.SquareZero.aug_map]) (by simp only [SquareZero.snd_map]; exact u.even _)

lemma mapVertex_vertexGenerator (v) :
    u.mapVertex (D.vertexGenerator v) = D.vertexGenerator (u.m v) :=
  SquareZero.map_letter ..

abbrev mapEdge : D.edgeAlgebra ⟶ D.edgeAlgebra :=
  Shuffle.map D.desuspend D.desuspend u.m u.even_low

variable {A B : SuperAlgebra}
variable (p : Point D.desuspend A)

abbrev pull : Point D.desuspend A →* Point D.desuspend A :=
  Shuffle.pre D.desuspend D.desuspend u.m u.even_low

lemma pull_one : (1 : D.EvenEnd).pull p = p := Shuffle.pre_id _ p

lemma pull_mul (v : D.EvenEnd) :
    (u*v).pull p = v.pull (u.pull p) :=
  Shuffle.pre_comp _ _ _ v.m v.even_low u.m u.even_low p

lemma post_pull (g : A ⟶ B) :
    post D.desuspend g (u.pull p) = u.pull (post D.desuspend g p) :=
  Shuffle.post_pre ..

end EvenEnd

def scale (z : GradingTorus) : D.EvenEnd :=
  ⟨RepresentationTheory.Graded.scale D.L z, PreservesParity.of_graded (scale_graded _ _)⟩

lemma low_scale (z : GradingTorus) :
    ((D.scale z).weightOperator (character z (-step))).m =
      RepresentationTheory.Graded.scale D.desuspend z :=
  LinearMap.ext fun v => (scale_shiftGrading D.L _ z v).symm

def shiftedScale (z : GradingTorus) : D.EvenEnd :=
  (D.scale z).weightOperator (character z (-step))

lemma mapEdge_shiftedScale (z : GradingTorus) :
    (D.shiftedScale z).mapEdge = D.edgeAlgebra.auto z := by
  rw [Shuffle.auto_eq_map]
  exact Shuffle.map_congr _ _ (LinearMap.congr_fun (D.low_scale z))

def actionHom : P →* D.EvenEnd where
  toFun g := ⟨D.ρ g, fun v => by
    simpa only [S.ν_minus] using (D.compat minus g v).symm⟩
  map_one' := EvenEnd.ext D.ρ.one
  map_mul' g h := EvenEnd.ext (D.ρ.mul g h)

def weightEnd : D.EvenEnd :=
  ⟨D.operator, PreservesParity.of_graded D.operator_grade⟩

lemma actionHom_scale (z : GradingTorus) (g) :
    D.scale z * D.actionHom (S.ν z g) = D.actionHom g * D.scale z :=
  EvenEnd.ext (D.compat z g)

lemma actionHom_weightEnd (g) : D.weightEnd * D.actionHom g = D.actionHom g * D.weightEnd :=
  EvenEnd.ext (D.operator_maps g)

variable (X : PresentedGroupoid)

/-- Fiber algebra. -/
def graphAlgebra : SuperAlgebra :=
  VertexEdgeFactors.freeProduct X.V X.E D.vertexAlgebra D.edgeAlgebra

def tensorFactors : VertexEdgeFactors X.V X.E D.vertexAlgebra D.edgeAlgebra (D.graphAlgebra X) :=
  VertexEdgeFactors.free ..

abbrev vertexMap (i : X.V) := (D.tensorFactors X).vertexInclusion i

/-- Vertex letter. -/
def vertexLetter (i : X.V) : D.V →ₗ[ℂ] D.graphAlgebra X :=
  (D.vertexMap X i).lin ∘ₗ SquareZero.letter

lemma vertexMap_vertexGenerator (i v) :
    D.vertexMap X i (D.vertexGenerator v) = D.vertexLetter X i v := rfl

lemma grade_vertexLetter (i : X.V) : OAI.RepresentationTheory.Graded.PreservesDegree D.L (D.graphAlgebra X).L (D.vertexLetter X i) :=
  ((D.tensorFactors X).regular_vertexInclusion i).graded.comp (SquareZero.letter_graded D.L)

lemma vertexLetter_square (i : X.V) (v w : D.V) :
    D.vertexLetter X i v * D.vertexLetter X i w = 0 := by
  rw [← vertexMap_vertexGenerator, ← vertexMap_vertexGenerator, ← map_mul]
  exact (congrArg (D.vertexMap X i) (SquareZero.letter_mul_letter v w)).trans (map_zero _)

abbrev edgeMap (e : X.E) := (D.tensorFactors X).edgeInclusion e

def edgeValue (e : X.E) : Point D.desuspend (D.graphAlgebra X) :=
  point (D.edgeMap X e)

variable {A : SuperAlgebra}

lemma graphAlgebra_induction (a : D.graphAlgebra X) {mot : D.graphAlgebra X → Prop}
    (dock : ∀ i v, mot (D.vertexLetter X i v))
    (yarn : ∀ e h, mot (D.edgeMap X e h))
    (scalar : ∀ c, mot (algebraMap ℂ (D.graphAlgebra X) c))
    (add : ∀ a b, mot a → mot b → mot (a+b))
    (mul : ∀ a b, mot a → mot b → mot (a*b)) :
    mot a := by
  refine (D.tensorFactors X).induction a ?_ yarn scalar add mul
  intro i q
  change mot (D.vertexMap X i q)
  rw [← SquareZero.decompose q, map_add, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
  exact add _ _ (scalar _) (dock i _)

lemma graphAlgebra_ext {f g : D.graphAlgebra X ⟶ A}
    (h : ∀ i v, f (D.vertexLetter X i v) = g (D.vertexLetter X i v))
    (k : ∀ e, post D.desuspend f (D.edgeValue X e) = post D.desuspend g (D.edgeValue X e)) :
    f = g :=
  (D.tensorFactors X).ext
    (fun i => DFunLike.congr_fun (D.vertexAlgebra_ext
      (f := D.vertexMap X i ≫ f) (g := D.vertexMap X i ≫ g) (h i)))
    (fun e => DFunLike.congr_fun (congrArg Point.hom (k e)))

lemma graphAlgebra_poly {T : Type} {O : CoordinateRing T}
    (f : T → (D.graphAlgebra X ⟶ A))
    (h : ∀ i v, IsPolynomial O (fun x => f x (D.vertexLetter X i v)))
    (k : ∀ e, Family O (fun x => post D.desuspend (f x) (D.edgeValue X e)))
    (a) : IsPolynomial O (fun x => f x a) := by
  induction a using D.graphAlgebra_induction X with
  | dock => exact h _ _
  | yarn e b => exact k e b
  | scalar =>
    simp only [AlgHomClass.commutes]
    exact IsPolynomial.const _
  | add _ _ ih jh => simp only [map_add]; exact ih.add jh
  | mul _ _ ih jh => simp only [map_mul]; exact ih.mul jh

def lift (a : X.V → (D.vertexAlgebra ⟶ A)) (b : X.E → Point D.desuspend A) :
    D.graphAlgebra X ⟶ A :=
  (D.tensorFactors X).lift a (fun e => (b e).hom)

lemma lift_vertexLetter (a : X.V → (D.vertexAlgebra ⟶ A)) (b : X.E → Point D.desuspend A)
    (i v) :
    D.lift X a b (D.vertexLetter X i v) = a i (D.vertexGenerator v) :=
  (D.tensorFactors X).lift_vertexInclusion a (fun e => (b e).hom) i (D.vertexGenerator v)

lemma lift_edgeValue (a : X.V → (D.vertexAlgebra ⟶ A)) (b : X.E → Point D.desuspend A)
    (e) :
    post D.desuspend (D.lift X a b) (D.edgeValue X e) = b e :=
  Point.ext (Hom.ext ((D.tensorFactors X).lift_edgeInclusion a (fun e => (b e).hom) e))

variable (u v : X.V → D.EvenEnd) (c d : ℂ)

def changeBasis : D.graphAlgebra X ⟶ D.graphAlgebra X :=
  D.lift X (fun i => (u i).mapVertex ≫ D.vertexMap X i)
    (fun e => ((u (X.src e)).weightOperator c).pull (D.edgeValue X e))

lemma changeBasis_vertexLetter (i w) :
    D.changeBasis X u c (D.vertexLetter X i w) = D.vertexLetter X i ((u i).m w) := by
  rw [changeBasis, lift_vertexLetter, SuperAlgebra.comp_apply, EvenEnd.mapVertex_vertexGenerator,
      vertexMap_vertexGenerator]

lemma changeBasis_edgeValue (e) :
    post D.desuspend (D.changeBasis X u c) (D.edgeValue X e) =
      ((u (X.src e)).weightOperator c).pull (D.edgeValue X e) :=
  D.lift_edgeValue ..

lemma changeBasis_one :
    D.changeBasis X (fun _ => 1) 1 = 𝟙 _ := by
  refine D.graphAlgebra_ext X (fun i w => ?_) (fun e => ?_)
  · rw [changeBasis_vertexLetter, EvenEnd.one_m, SuperAlgebra.id_apply]
  · rw [post_id, changeBasis_edgeValue, EvenEnd.rate_one, EvenEnd.pull_one]

lemma changeBasis_mul :
    D.changeBasis X (fun i => u i * v i) (c*d) =
      D.changeBasis X v d ≫ D.changeBasis X u c := by
  refine D.graphAlgebra_ext X (fun i w => ?_) (fun e => ?_)
  · rw [changeBasis_vertexLetter, EvenEnd.mul_m, SuperAlgebra.comp_apply, changeBasis_vertexLetter,
        changeBasis_vertexLetter]
  · rw [changeBasis_edgeValue, post_comp, changeBasis_edgeValue, EvenEnd.post_pull,
        changeBasis_edgeValue,
      ← EvenEnd.pull_mul, EvenEnd.rate_mul]

lemma changeBasis_comm {u v : X.V → D.EvenEnd} (h : ∀ i, u i * v i = v i * u i)
    (a) :
    D.changeBasis X u c (D.changeBasis X v d a) =
      D.changeBasis X v d (D.changeBasis X u c a) := by
  rw [← SuperAlgebra.comp_apply, ← SuperAlgebra.comp_apply,
    ← changeBasis_mul, ← changeBasis_mul, mul_comm c d, funext h]

lemma scale_changeBasis (z : GradingTorus) :
    D.changeBasis X (fun _ => D.scale z) (character z (-step)) =
      (D.graphAlgebra X).auto z := by
  refine D.graphAlgebra_ext X (fun i w => ?_) (fun e => Point.ext (Hom.ext fun h => ?_))
  · rw [changeBasis_vertexLetter]
    exact (D.grade_vertexLetter X i).scale z w
  · rw [D.changeBasis_edgeValue]
    change D.edgeMap X e ((D.shiftedScale z).mapEdge h) = _
    rw [D.mapEdge_shiftedScale]
    exact ((D.tensorFactors X).regular_edgeInclusion e).scale z h

lemma actionHom_family {T : Type} {O : CoordinateRing T} {g : T → P}
    (hg : IsRegular O S.O g)
    {p : T → Point D.desuspend A} (hp : Family O p) :
    Family O (fun x => (D.actionHom (g x)).pull (p x)) :=
  hp.pre (fun v => (D.ρ.poly v).comp hg) _

abbrev gaugeMap (g : X.V → P) :=
  D.changeBasis X (D.actionHom ∘ g) 1

lemma gaugeMap_one : D.gaugeMap X 1 = 𝟙 _ := by
  change D.changeBasis X (fun _ => D.actionHom 1) 1 = _
  rw [map_one, changeBasis_one]

lemma gaugeMap_mul (g h) :
    D.gaugeMap X (g*h) = D.gaugeMap X h ≫ D.gaugeMap X g := by
  simp only [gaugeMap, comp_def, Pi.mul_apply, map_mul]
  rw [← changeBasis_mul, mul_one]

lemma gaugeMap_poly (a) :
    IsPolynomial (productGroup S X.V).O (fun g => D.gaugeMap X g a) := by
  have R (i : X.V) := IsRegular.eval (fun _ : X.V => S.O) i
  refine D.graphAlgebra_poly X (D.gaugeMap X) (fun i v => ?_) (fun e => ?_) a
  · simp only [gaugeMap, changeBasis_vertexLetter]
    exact ((D.ρ.poly v).comp (R i)).map (D.vertexLetter X i)
  · simp only [gaugeMap, changeBasis_edgeValue, EvenEnd.rate_one]
    exact D.actionHom_family (R (X.src e)) (Family.const _)

def gaugeAction : RationalRep (productGroup S X.V).O (D.graphAlgebra X) where
  act g := (D.gaugeMap X g).lin
  one := DFunLike.congr_fun (D.gaugeMap_one X)
  mul g h := DFunLike.congr_fun (D.gaugeMap_mul X g h)
  poly := D.gaugeMap_poly X

lemma gaugeAction_acts : MultiplicativeAction (D.gaugeAction X) :=
  ⟨fun g => map_one (D.gaugeMap X g), fun g => map_mul (D.gaugeMap X g)⟩

lemma gaugeAction_compat : (productGroup S X.V).Compat (D.graphAlgebra X).L (D.gaugeAction X) := by
  intro z g a
  change (D.graphAlgebra X).auto z (D.gaugeMap X (fun i => S.ν z (g i)) a) =
    D.gaugeMap X g ((D.graphAlgebra X).auto z a)
  rw [← D.scale_changeBasis]
  simp only [gaugeMap, ← SuperAlgebra.comp_apply, ← changeBasis_mul, mul_one, one_mul,
    Function.comp_apply, D.actionHom_scale]

abbrev weightAction := D.changeBasis X (fun _ => D.weightEnd) 1

lemma weightAction_grade : (D.weightAction X).Regular := by
  refine (regular_iff _).mpr (fun z => ?_)
  rw [← D.scale_changeBasis]
  exact Hom.ext (D.changeBasis_comm X 1 (character z (-step))
    (fun _ => EvenEnd.ext (D.operator_grade.scale z)))

lemma weightAction_gaugeAction :
    (D.gaugeAction X).Intertwines (D.gaugeAction X) (D.weightAction X).lin :=
  fun g => D.changeBasis_comm X 1 1 (fun i => D.actionHom_weightEnd (g i))

end CoefficientModule

end

end OAI.CategoryTheory.GroupoidCoefficients
