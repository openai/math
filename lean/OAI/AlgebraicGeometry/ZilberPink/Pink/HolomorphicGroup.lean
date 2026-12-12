module

public import OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant.MetricCone
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalSubgroups
public import OAI.AlgebraicGeometry.ZilberPink.Pink.GroupPlots
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PlotRegular
import Mathlib.Analysis.Matrix.Normed

/-!
# Holomorphic maps of matrix groups.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Analytic OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant

attribute [local instance 100] LieRing.ofAssociativeRing

variable {T : Type} [TopologicalSpace T] [Plots T] {k : Reg}

namespace Plot

instance {n m : Type} [Finite n] [Finite m] : ViaCoords (Matrix n m ℂ) :=
  inferInstanceAs (ViaCoords (n → m → ℂ))

variable {n : Type} [DecidableEq n] [Fintype n]

lemma regAt_GL {p : T → GL n ℂ} {t} :
    RegAt k p t ↔ RegAt k (fun x => (p x).val) t := by
  have h : Topology.IsInducing (Units.val : GL n ℂ → _) := by
    open scoped Matrix.Norms.Operator in
    exact Units.isOpenEmbedding_val.isEmbedding.isInducing
  exact regAt_induced_iff Units.val h

instance : ViaCoords (GL n ℂ) :=
  via zInducing_units (fun p t => by
    rw [regAt_GL, regAt_prod]
    refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
    simpa only [Function.comp_apply,GeneralLinearGroup.coe_inv] using
      regAt_matrix_inv h (p t).isUnit)

end Plot

open scoped Plot

namespace QGrp

variable {G H : QGrp}

lemma regAt_mat {p : T → G} {t} :
    RegAt k p t ↔ RegAt k (fun x => G.mat (p x)) t :=
  regAt_subtype.trans Plot.regAt_GL

lemma regAt_iff {p : T → G} {t} :
    RegAt k p t ↔ ∀ i j, RegAt k (fun x => G.mat (p x) i j) t :=
  regAt_mat.trans regAt_matrix

lemma regAt_mul {p q : T → G} {t} (hp : RegAt k p t) (hq : RegAt k q t) :
    RegAt k (fun x => p x * q x) t :=
  regAt_mat.mpr (regAt_matrix_mul (regAt_mat.mp hp) (regAt_mat.mp hq))

lemma regAt_inv {p : T → G} {t} (hp : RegAt k p t) :
    RegAt k (fun x => (p x)⁻¹) t :=
  (Plot.regAt (f := fun x : G => x⁻¹) (by fun_prop) _).comp hp

lemma Hom.regAt (f : G.Hom H) (x) : RegAt k f x :=
  Plot.regAt f.regular x

lemma Hom.hol (f : G.Hom H) (x) : HolAt f x := f.regAt x

lemma Hom.regAt_iff (f : G.Hom H) (hf : Function.Injective f) (p : T → G) (t) :
    RegAt k (fun x => f (p x)) t ↔ RegAt k p t :=
  Plot.regAt_iff (f.inducing hf) p t
