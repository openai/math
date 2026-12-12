module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Models
public import Mathlib.Analysis.Matrix.Normed
public import OAI.AlgebraicGeometry.ZilberPink.AG.Matrix
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VChart

/-!
# Matrix plots

Some analytic predicates for matrices using matrix plots given entrywise
(as in `OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant.Cone.Basic`, also compatible with
`OAI.AlgebraicGeometry.ZilberPink.AG.Matrix`). Use the Operator matrix norm here for `IsHolModel`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Analytic Plots

variable {m n k : Type}

open AG

variable [Fintype m] [Fintype n] [Fintype k]

/-- Use the entrywise plots also with the topology induced by the matrix norm. -/
scoped instance matrixNormPlots :
    @Plots (Matrix m n ℂ) (PseudoMetricSpace.toUniformSpace.toTopologicalSpace) :=
  (inferInstance : Plots (Matrix m n ℂ))

scoped instance : IsHolModel (Matrix m n ℂ) where
  plotAt_smooth {p} {f} {x} := by
    let e := (Matrix.ofLinearEquiv ℝ (m := m) (n := n) (α := ℂ)).toContinuousLinearEquiv
    let g : _ → m → n → ℂ := f
    erw [show PlotAt _ f x = PlotAt .smooth g x from rfl, plotAt_smooth]
    constructor
    · intro h
      exact (SmoothNear.of_contDiff e.contDiff).comp h
    · intro h
      exact (SmoothNear.of_contDiff e.symm.contDiff).comp h
  plotAt_hol {p} {f} {x} := by
    let e := (Matrix.ofLinearEquiv ℂ (m := m) (n := n) (α := ℂ)).toContinuousLinearEquiv
    let g : _ → m → n → ℂ := f
    erw [show PlotAt _ f x = PlotAt .hol g x from rfl, plotAt_hol]
    exact ⟨fun h => (e.analyticAt _).comp h, fun h => (e.symm.analyticAt _).comp h⟩

variable {X : Type*} [TopologicalSpace X] [Plots X] {x : X}
    {r : Reg} {f : X → Matrix m n ℂ}

lemma regAt_matrix : RegAt r f x ↔ ∀ i j, RegAt r (fun y => f y i j) x :=
  regAt_pi.trans (forall_congr' fun _ => regAt_pi)

lemma _root_.OAI.NumberTheory.Transcendence.Analytic.RegAt.lit_entry (hf : RegAt r f x) (i j) :
    RegAt r (fun y => f y i j) x := regAt_matrix.mp hf i j

lemma _root_.OAI.NumberTheory.Transcendence.Analytic.RegAt.lit_col (hf : RegAt r f x) (j) :
    RegAt r (fun y => (f y).col j) x := RegAt.pi (fun i => hf.lit_entry i j)

lemma _root_.OAI.NumberTheory.Transcendence.Analytic.RegAt.lit_transpose (hf : RegAt r f x) :
    RegAt r (fun y => (f y)ᵀ) x :=
  regAt_matrix.mpr fun i j => hf.lit_entry j i

lemma _root_.OAI.NumberTheory.Transcendence.Analytic.RegAt.lit_matmul {g : X → Matrix n k ℂ}
    (hf : RegAt r f x) (hg : RegAt r g x) :
    RegAt r (fun y => f y * g y) x :=
  regAt_matrix.mpr fun i j =>
    RegAt.sum (fun t _ => (hf.lit_entry i t).mul (hg.lit_entry t j))

lemma _root_.OAI.NumberTheory.Transcendence.Analytic.RegAt.lit_mulVec {v : X → n → ℂ}
    (hf : RegAt r f x) (hv : RegAt r v x) :
    RegAt r (fun y => f y *ᵥ v y) x :=
  RegAt.pi (fun i => RegAt.sum fun t _ => (hf.lit_entry i t).mul (hv.apply t))

lemma _root_.OAI.NumberTheory.Transcendence.Analytic.RegAt.lit_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [Plots E] [IsHolModel E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [Plots F] [IsHolModel F]
    {f : X → E} (hf : RegAt r f x) (L : E →L[ℂ] F) :
    RegAt r (fun y => L (f y)) x :=
  (regAt_clm L).comp hf

variable [DecidableEq n] {a : X → Matrix n n ℂ}

lemma _root_.OAI.NumberTheory.Transcendence.Analytic.RegAt.lit_det (ha : RegAt r a x) :
    RegAt r (fun y => (a y).det) x :=
  ((show Morph (fun M : Matrix n n ℂ => M.det) from Morph.id.det).holAt _).mono
    (Reg.le_hol r) |>.comp ha

lemma _root_.OAI.NumberTheory.Transcendence.Analytic.RegAt.lit_matInv
    (ha : HolAt a x) (hu : IsUnit (a x)) :
    HolAt (fun y => (a y)⁻¹) x :=
  (holAt_of_analyticAt (OAI.NumberTheory.Transcendence.MumfordTate.Spec.mat_inv_analytic hu)).comp ha

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
