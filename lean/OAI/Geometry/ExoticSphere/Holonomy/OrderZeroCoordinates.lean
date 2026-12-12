import OAI.CategoryTheory.GroupoidCoefficients.EvaluationOfInvariants
import OAI.Geometry.ExoticSphere.Holonomy.StrandComparison
import OAI.Geometry.ExoticSphere.Holonomy.VacuumRealization

/-!
Ordinary holonomy gives the order-zero coordinates of the vacuum comparison on the annulus and the
pair of pants.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Holonomy.FilteredCharts

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex
open Skein.EnhancedSewing OAI.CategoryTheory.GroupoidCoefficients JetCharts SurfaceContexts
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

open AnnularWords OAI.CategoryTheory.BigradedDG

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModelAt R b models .lifted}
variable {F : ProductChart} {k : Surface}

namespace Realization

variable (Q : Realization R) (r : HolonomyReader D)

def ReadsVacuum : Prop :=
  ∀ {F : ProductChart} (s : F.Decomposable) (ρ : LocalSystem F.surface.X)
    (v : Morita.AlgebraCohomology (functionAlgebra (frameGroupSplitting .lifted) (pathFiber s))),
    r.read ρ (.vac D F) (.vac D F)
      ((DerivedBimodule.quasiFunctorClass (ho (FunctionAlgebra.extendGroup jetGroupSplitting
              (pathFiber s)) ≫ Q.map s)).algebraMap v).val =
        MatrixEvaluation.evalClass .lifted (PlacementComparison.pathRepresentation s ρ)
          (x := .empty) (y := .empty) v.val

/-- A degree-zero reading. -/
def Reads (r : HolonomyReader D) (F : ProductChart) (w : Morita.AlgebraCohomology (cylinderVacuumEnd R F))
    (u : LocalSystem F.surface.X → ℂ) : Prop :=
  Morita.Homogeneous 0 w.val ∧
  ∀ ρ, r.read ρ (.vac D F) (.vac D F) w.val = u ρ • 1

private lemma algebraMap_homogeneous_zero {A B : Morita.DGAlgebra} (f : DerivedHom A B)
    (x : Morita.AlgebraCohomology A) (hx : Morita.Homogeneous 0 x.val) :
    Morita.Homogeneous 0 ((DerivedBimodule.quasiFunctorClass f).algebraMap x).val := by
  rw [← (DerivedBimodule.Represents.representative f).ring]
  exact Morita.JetEvaluation.map_degree _ _ hx

private lemma diskLabel_eq {h : PhaseMode}
    {M : RepHom (Word.nil (h := h)) Word.nil} {x : ℂ}
    (hx : ∀ i j, M i j = x) : M = x • 1 := by
  ext i j
  have : i = j := funext fun k => Fin.elim0 k
  subst j
  rw [hx, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

variable {Q r}

lemma ReadsVacuum.tap (h : Q.ReadsVacuum r) (s : F.Decomposable)
    (v : invariantAlgebra ((pathFiber s).holonomySpace (OAI.CategoryTheory.GroupoidCoefficients.frame .lifted))) :
    Reads r F
      ((DerivedBimodule.quasiFunctorClass (ho (FunctionAlgebra.extendGroup jetGroupSplitting
              (pathFiber s)) ≫ Q.map s)).algebraMap
        (FunctionAlgebra.includeInvariant (frameGroupSplitting .lifted) (pathFiber s) v))
      (fun ρ =>
        ((pathFiber s).frameSpace .lifted).eval ((pathFiber s).edgeValues (PlacementComparison.pathRepresentation s ρ)) v.val) := by
  refine ⟨algebraMap_homogeneous_zero _ _ (FunctionAlgebra.frame_gr .lifted v), fun ρ => ?_⟩
  rw [h]
  exact diskLabel_eq (MatrixEvaluation.evalClass_includeInvariant .lifted
      (PlacementComparison.pathRepresentation s ρ) v)

lemma bearing_edge (s : F.Decomposable) (x : Holonomy.LoopBasis F k) (ρ : LocalSystem F.surface.X)
    (i) :
    (PlacementComparison.pathRepresentation s ρ).transport ((pushedCenters s x).e i) =
      ρ.transport (x.generators i) := by
  have e :
      (PlacementComparison.pathRepresentation s ρ).pull (SurfaceContexts.constantPaths s) =
        PlacementComparison.representation ρ := by
    rw [PlacementComparison.pathRepresentation, ← Holonomy.pull_comp, constantPaths_path]
    rfl
  exact congrArg (fun l : CategoryTheory.GroupoidCoefficients.Holonomy F.Paths => l.transport
      (x := x.post) (y := x.post) (x.generators i)) e

private lemma equality {A B C D : Morita.DGAlgebra} (f : A ⟶ C) (g : B ⟶ C)
    (x : Morita.AlgebraCohomology A) (y : Morita.AlgebraCohomology B) (e : (toArrow f).ring x =
        (toArrow g).ring y) (i : DerivedHom C D) :
    (DerivedBimodule.quasiFunctorClass (ho f ≫ i)).algebraMap x =
      (DerivedBimodule.quasiFunctorClass (ho g ≫ i)).algebraMap y := by
  rw [DerivedBimodule.quasiFunctorClass_comp, DerivedBimodule.quasiFunctorClass_comp,
      Morita.AlgebraMorphismClass.comp_algebraMap, Morita.AlgebraMorphismClass.comp_algebraMap, DerivedBimodule.quasiFunctorClass_ho,
      DerivedBimodule.quasiFunctorClass_ho]
  exact congrArg (DerivedBimodule.quasiFunctorClass i).algebraMap e

lemma ReadsVacuum.reads_chart (h : Q.ReadsVacuum r) (s : F.Decomposable)
    (x : Holonomy.LoopBasis F k)
    {u w} (hw : BouquetVacuum.Represented (pushedCenters s x) u w) :
    Reads r F ((DerivedBimodule.quasiFunctorClass (Q.chart s x)).algebraMap u)
      (fun ρ => w (fun i => ρ.transport (x.generators i))) := by
  obtain ⟨v, hv, eq⟩ := hw
  have m : (fun ρ =>
      ((pathFiber s).frameSpace .lifted).eval ((pathFiber s).edgeValues (PlacementComparison.pathRepresentation s ρ)) v.val) =
      fun ρ => w (fun i => ρ.transport (x.generators i)) := by
    funext ρ
    refine (hv _).trans (congrArg w (funext fun i => ?_))
    exact ((pathFiber s).pathProduct_edgeValues (PlacementComparison.pathRepresentation s ρ)
        _).trans (bearing_edge s x ρ i)
  rw [chart, inducedMap, ← equality _ _ _ _ eq, ← m]
  exact h.tap s v

lemma ReadsVacuum.read_t (h : Q.ReadsVacuum r) (s : F.Decomposable)
    (x : Holonomy.LoopBasis F .annulus) :
    Reads r F ((DerivedBimodule.quasiFunctorClass (Q.chart s x)).algebraMap
        (surfaceAlgebras.legSeries .annulus 0).constantTerm)
      (fun ρ => JetCharts.traceProduct (ρ.transport (x.generators 0))) :=
  h.reads_chart s x (BouquetVacuum.represented_t (pushedCenters s x))

lemma ReadsVacuum.read_b (h : Q.ReadsVacuum r) (s : F.Decomposable)
    (x : Holonomy.LoopBasis F .pants) :
    Reads r F ((DerivedBimodule.quasiFunctorClass (Q.chart s x)).algebraMap
        surfaceAlgebras.mixedTrace)
      (fun ρ => mixedTrace (ρ.transport (x.generators 0)) (ρ.transport (x.generators 1))) :=
  h.reads_chart s x (BouquetVacuum.represented_b (pushedCenters s x))

lemma TorusIdentification.read (h : Q.ReadsVacuum r) {s : torus.Decomposable} {B : Morita.DGAlgebra}
    {p : Morita.AlgebraMorphism B (cylinderVacuumEnd R torus)} (a : Q.TorusIdentification s p) :
    Reads r torus (p.ring ((DerivedBimodule.quasiFunctorClass a.d).algebraMap
          (surfaceAlgebras.legSeries .annulus 0).constantTerm))
      (fun ρ => JetCharts.traceProduct (ρ.transport (annularLoopBasis.generators 0))) := by
  rw [a.ring]; exact h.read_t s annularLoopBasis

end Realization
end Holonomy.FilteredCharts

end

end OAI.Geometry.ExoticSphere
