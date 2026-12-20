module
public import OAI.NumberTheory.BSD.C09.Quaternion.Basic
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Stairs
public import OAI.NumberTheory.BSD.C10.Variation.Dual
public import OAI.NumberTheory.BSD.C11.A.Bridge.Defs
public import OAI.NumberTheory.BSD.C11.B.Box
public import OAI.NumberTheory.BSD.C11.B.QCell

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open HeckeWeil.AR QHerm
open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace

namespace QDegree
variable {ι : Type} [Fintype ι] {L : Type*} [RankLat L] (D : QDegree ι L)

lemma projects_cellMean {g h : Grading L} (r : g.Refinement h) (f : QHerm ι →ₗ[ℝ] ℝ) :
    r.Projects (fun i => f (D.cellMean h i)) (fun i => f (D.cellMean g i)) := by
  intro b
  have hm (k : Grading L) (i : k.I) :
      total (k.Cell i) * f (D.cellMean k i) = f (D.d (k.hi i)) - f (D.d (k.lo i)) := by
    rw [← smul_eq_mul, ← map_smul, total_smul_cellMean, map_sub]
  simp only [hm, Grading.Refinement.up, sub_mul]
  exact r.tele (fun i y => f (D.d y) * b i)

lemma mixSq_le {g h : Grading L} (r : g.Refinement h) (x y : QCol ι) :
    D.mixSq g x y ≤ D.mixSq h x y := by
  rw [mixSq_coords, mixSq_coords]
  exact Finset.sum_le_sum fun j _ =>
    (D.projects_cellMean r
      ((innerSL ℝ (qb j)).toLinearMap.comp (mixLinear x y))).sq_le

/-- Quaternionic chain energy-increment criterion, for realification. We don't
require charging cuts to be mutually nested. -/
def Stairs (β : ℝ) (e : Biform ι) : Prop :=
  ∀ (x y : QCol ι) (X : QHerm ι) (hX : X.PD), rankOne x ≤ X →
  ∀ (J : Type) [Fintype J] (U : J → L) (a : J → ℝ),
    (∀ j, D.reg (U j)) → (∀ j, 0 < a j) →
  ∀ (g : Grading L), g.Positive → D.GradingRegular g →
    ((D.scalar X hX.nonneg).fee U a).Supervised g →
    ((D.scalar X hX.nonneg).fee U a).energy + e (rankOne y) X +
      (∑ j, a j * (D.d (U j)).eval y) +
      β * D.mixSq g x y ≤
    ((D.scalar (X + rankOne y) (add_nonneg hX.nonneg (rankOne_nonneg y))).fee U a).energy

end QDegree

namespace C11
open C10

/-- Conclusions from dual variation, used for both raw and corrected error. -/
class SlopeTheorem : Prop where
  stairs {ι : Type} [Fintype ι] {L : Type 1} [RankLat L]
    {a : ℝ} {D : QDegree ι L} {W : QCol ι → ℝ → Penalty L → ℝ} {e : Biform ι}
    (box : BoxField a D W) (dual : DualVariation a D W e) :
    D.Stairs a⁻¹ e
  bridge {ι : Type} [Fintype ι] {L M : Type 1} [RankLat L] [RankLat M]
    {a : ℝ} {D : QDegree ι L} {W : QCol ι → ℝ → Penalty L → ℝ} {e : Biform ι}
    (box : BoxField a D W) (dual : DualVariation a D W e)
    {x : QCol ι} {i : L → M} {h : Degree M} (hor : Horizontal D W x i h) :
    Bridge i D.reg (D.probe x) h a⁻¹ (e (rankOne x) (rankOne x))

end C11
end OAI.NumberTheory.BSD
