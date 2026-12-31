module

public import OAI.NumberTheory.Langlands.ED.Closure
public import OAI.NumberTheory.Langlands.ED.TowerGeometry
public import OAI.NumberTheory.Langlands.ED.TE.TowerMaps
public import OAI.NumberTheory.Langlands.AG.InvSystem.IsAffineLimit.ExactFamily
public import OAI.NumberTheory.Langlands.AG.Section

import OAI.NumberTheory.Langlands.CurvePlus
import OAI.NumberTheory.Langlands.AG.QC.Abelian
import OAI.NumberTheory.Langlands.AG.SectionClosure
import OAI.NumberTheory.Langlands.AG.AffineLimitClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Some dictionary checks for Paper 2

For the standard data.
-/

public section

namespace OAI.NumberTheory.Langlands.ED.Dictionary
open _root_.CategoryTheory AG Space QC
open scoped Standard
open scoped Classical

/-- Curve agreement on K0-points; see `Model.ClassicalPoints` and Group. -/
theorem points :
    (Model.group (0 : E Model.BaseAlg) = 0) ∧
    (∀ x y : E Model.BaseAlg, Model.group (x + y) = Model.group x + Model.group y) ∧
    (∀ x : E Model.BaseAlg, Model.group ((⟨0, 1⟩ : GaussianInt) • x) =
      Model.turn (Model.group x)) := by
  refine ⟨Model.group_realize 0, fun x y => Model.plus_group (x, y), fun x => ?_⟩
  change Model.group ((0 : ℤ) • x + (1 : ℤ) • Model.rot.app x) = _
  rw [zero_smul, one_smul, zero_add]
  exact Model.rot_group x

theorem scheme : IsScheme E :=
  CurveLaw.proper.finiteType.locallyFiniteType.representable.scheme

/-- Origin line regularity: dual evaluation injective on every affine chart.
The zero scheme is specified by `CurveLaw.theta_zero`. -/
theorem origin {A} (x : E A) (h : IsChart x) :
    Function.Injective ((theta.secStamp (Sec.ofHom thetaSec)).e.app x) := by
  have := CurveLaw.infinite_pts
  have hd := CurveLaw.dense _ (Set.finite_singleton 0).infinite_compl
  have := scheme
  apply (mono_iff_chart _).mp _ x h
  have := sectionCartierAPI K0
  apply (SectionCartierAPI.regular CurveLaw.reduced _ _).mono
  rw [theta.good_secIdeal]
  apply hd.mono
  rintro _ ⟨y, ne, rfl⟩
  exact (Sec.nonvanishing_field _ y).mpr (mt (CurveLaw.theta_zero _ y).mp ne)

open TE
variable {d d' : Type} [Fintype d] [Fintype d']

omit [Fintype d] in
/-- Change of variables, projected to a target level. -/
theorem substitution (T : Matrix d d' GaussRat) (m n : Level)
    (S : Matrix d d' GaussianInt)
    (h : ∀ i j, GaussRat.ofInt (S i j) = (n.val / (m.val : GaussRat)) * T i j) :
    TE.change T ≫ TE.level m.val = TE.level n.val ≫ EP.change S := by
  refine Space.hom_ext fun _ x => funext fun i => ?_
  simp only [Space.comp_app, EP.change_app, level_app, change_app]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_smul, GaussRat.smul_def, h]
  congr 1
  have hm := m.val_ne_zero
  have hn := n.val_ne_zero
  field_simp

/-- Meaning of the width line for a square. -/
theorem mark (x : d → GaussRat) (n : Level) (a : d → GaussianInt)
    (h : ∀ i, GaussRat.ofInt (a i) = n.val * x i) :
    Nonempty ((QC.pull (TE.level n.val)).obj
          ((QC.pull (EP.eval a)).obj theta.sheaf) ≅
        (LineData.L (Width.sq x)).sheaf) := by
  have f : TE.level n.val ≫ EP.eval a = TE.eval x := by
    rw [level_eval]
    congr
    funext i
    rw [GaussRat.smul_def, h]
    have hn := n.val_ne_zero
    field_simp
  change Nonempty ((QC.pull (TE.level n.val ≫ EP.eval a)).obj _ ≅ _)
  rw [f]
  exact ⟨LineData.evalIso x⟩

attribute [local instance] affineLimitLaw

variable (d)

theorem globalConstants : Constants (TE d) := TE.constants d

open InvSystem IsAffineLimit

variable (C : Type*) [Category* C]

theorem universal : (TE.isAffineLimit d).Universal C :=
  (TE.isAffineLimit d).universal C

variable {C} [Preadditive C] [Linear K0 C] (T : ExactTest C)

/-- Compatible exact linear families lift to exact linear functors. -/
theorem liftFamily (U : BundleFamily (TE.system d) C)
    (HU : ∀ i, ExactLinear T (U.F i)) :
    ∃ (G : Bund (TE d) ⥤ C) (e : ∀ i, U.F i ≅ ((TE.isAffineLimit d).legs G).F i),
      ExactLinear T G ∧ U.Squares ((TE.isAffineLimit d).legs G) (fun i => (e i).hom) := by
  obtain ⟨G, e, he⟩ := (universal d C).essential U
  exact ⟨G, e, ((TE.isAffineLimit d).detect T G).mpr (fun i => (HU i).of_iso T (e i)), he⟩

/-- Identification of K0 as algebraic numbers respecting our Gaussian convention. -/
theorem embedding :
    ∃ j : K0 →ₐ[ℚ] ℂ, j K0.I = Complex.I ∧ ∀ z, z ∈ Set.range j ↔ IsAlgebraic ℚ z := by
  obtain ⟨j, hj⟩ : ∃ j : K0 →ₐ[ℚ] ℂ, j K0.I = Complex.I := by
    let f : K0 →ₐ[ℚ] ℂ := IsAlgClosed.lift
    have hs : f K0.I ^ 2 = Complex.I ^ 2 := by simp [sq, ← map_mul]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · exact ⟨f, h⟩
    · refine ⟨(Complex.conjAe.toAlgHom.restrictScalars ℚ).comp f, ?_⟩
      simp [h]
  refine ⟨j, hj, fun z => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨x, rfl⟩
    exact (Algebra.IsAlgebraic.isAlgebraic x).algHom j
  · let := j.toRingHom.toAlgebra
    have hz := mem_algebraicClosure_iff.mpr (h.tower_top K0)
    rw [(algebraicClosure K0 ℂ).eq_bot_of_isAlgClosed_of_isAlgebraic] at hz
    exact IntermediateField.mem_bot.mp hz

end OAI.NumberTheory.Langlands.ED.Dictionary
