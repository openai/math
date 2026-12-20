module

public import OAI.ArithmeticGeometry.FunctionField.Curve
public import Mathlib.AlgebraicGeometry.Group.Abelian
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Dual abelian variety, Néron–Tate height and regulator
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
namespace OAI.ArithmeticGeometry.FunctionField

open MonoidalCategory CartesianMonoidalCategory MonObj Filter
open scoped Topology

/-- Abelian varieties: proper geometrically integral group varieties. -/
structure AV (K : Type) [Field K] where
  obj : Over (Spec (.of K))
  [group : GrpObj obj]
  [proper : IsProper obj.hom]
  [geom : GeometricallyIntegral obj.hom]

attribute [instance] AV.group AV.proper AV.geom

section Dual

variable {K : Type} [Field K] (P : Picard)
  (A D : AV K) {S T : Over (Spec (.of K))}

instance : IsCommMonObj A.obj :=
  isCommMonObj_of_isProper_of_geometricallyIntegral _

/-- Rational points. -/
abbrev AV.points := Additive (𝟙_ _ ⟶ A.obj)

/-- Algebraic triviality, used over algebraically closed fields. -/
def AlgTrivial (X : Over (Spec (.of K))) (L : P.Pic X.left) : Prop :=
  ∃ (T : Over (Spec (.of K))) (_ : IsSeparated T.hom)
    (_ : LocallyOfFiniteType T.hom) (_ : QuasiCompact T.hom)
    (_ : ConnectedSpace T.left)
    (F : P.Pic (X ⊗ T).left) (s t : 𝟙_ _ ⟶ T),
    P.pull (lift (𝟙 _) (toUnit X ≫ s)).left F = L ∧
    P.pull (lift (𝟙 _) (toUnit X ≫ t)).left F = 0

def reindex (f : S ⟶ T) :=
  P.pull (A.obj ◁ f).left

/-- A family of line classes on A, trivial along the zero section
and algebraically trivial on every geometric fibre. -/
def Family0 (L : P.Pic (A.obj ⊗ T).left) : Prop :=
  P.pull (lift (toUnit T ≫ η[A.obj]) (𝟙 T)).left L = 0 ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : Spec (.of Ω) ⟶ Spec (.of K))
      (t : Over.mk i ⟶ T),
    AlgTrivial P (Over.mk (pullback.snd A.obj.hom i)) (reindex P A t L)

/-- D is the dual abelian variety, with Poincaré bundle L:
it represents the families above (addition corresponds to tensoring). -/
def Dual (L : P.Pic (A.obj ⊗ D.obj).left) : Prop :=
  Family0 P A L ∧
  (∀ (T : Over (Spec (.of K))) (F : P.Pic (A.obj ⊗ T).left),
    Family0 P A F → ∃! f : T ⟶ D.obj, reindex P A f L = F) ∧
  reindex P A μ[D.obj] L =
    reindex P A (fst _ _) L + reindex P A (snd _ _) L

end Dual

section Height

variable {B : Curve} [B.Generic]
  {P : Picard}
  (d : B.Degrees P)

/-- Proper model equipped with an extension of the line bundle. We allow
non-flat models. -/
structure Model (Y : Over (Spec (.of B.K))) (L : P.Pic Y.left) where
  obj : Over B.X
  proper : IsProper obj.hom
  inclusion : Y.left ⟶ obj.left
  generic : IsPullback inclusion Y.hom obj.hom B.η
  line : P.Pic obj.left
  extension : P.pull inclusion line = L

variable {Y : Over (Spec (.of B.K))} {L : P.Pic Y.left}

def Model.Extends (m : Model Y L) (p : 𝟙_ _ ⟶ Y) (s : 𝟙_ _ ⟶ m.obj) : Prop :=
  p.left ≫ m.inclusion = B.η ≫ s.left

def Model.height (m : Model Y L) (s : 𝟙_ _ ⟶ m.obj) : ℝ :=
  d.degree (P.pull s.left m.line)

variable (A D : AV B.K) (L : P.Pic (A.obj ⊗ D.obj).left)

/-- Canonical height pairing for the Poincaré bundle, via Weil heights
(model definition, natural logs). We use the sign for the bundle itself,
not its inverse; sign is immaterial for the absolute regulator. -/
structure NT (h : A.points →+ D.points →+ ℝ) : Prop where
  existence : Nonempty (Model (A.obj ⊗ D.obj) L)
  sections (m : Model (A.obj ⊗ D.obj) L) (p : 𝟙_ _ ⟶ A.obj ⊗ D.obj) :
    ∃! s, m.Extends p s
  limit (m : Model (A.obj ⊗ D.obj) L) (x : A.points) (y : D.points)
      (s : ℕ → (𝟙_ _ ⟶ m.obj)) :
    (∀ n, m.Extends (lift (n • x).toMul (n • y).toMul) (s n)) →
    Tendsto (fun n => m.height d (s n) / (n : ℝ)^2) atTop (𝓝 (h x y))

end Height

variable {K : Type} [Field K]

def AV.rank (A : AV K) := Module.finrank ℤ A.points

def AV.tor (A : AV K) := Submodule.torsion ℤ A.points

def BasisModTor (A : AV K) {n : ℕ} (x : Fin n → A.points) : Prop :=
  ∃ b : Module.Basis (Fin n) ℤ (A.points ⧸ A.tor), ∀ i, A.tor.mkQ (x i) = b i

/-- Absolute determinant (also for rank zero: empty determinant). -/
def Regulator (A D : AV K) (h : A.points →+ D.points →+ ℝ) (r : ℝ) : Prop :=
  ∃ (x : Fin A.rank → A.points) (y : Fin A.rank → D.points),
    BasisModTor A x ∧ BasisModTor D y ∧
    r = |(Matrix.of (fun i j => h (x i) (y j))).det|

end OAI.ArithmeticGeometry.FunctionField
