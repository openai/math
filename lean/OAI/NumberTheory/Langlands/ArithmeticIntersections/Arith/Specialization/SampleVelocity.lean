module

public import OAI.NumberTheory.Langlands.STFun.LocalTensor.SampleEmbedding
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormalSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
public import OAI.NumberTheory.Langlands.FBLMSCell
public import OAI.NumberTheory.Langlands.Velocity
public import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace
import OAI.NumberTheory.Langlands.VelocityPrism
import OAI.NumberTheory.Langlands.VelocityChip
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.FormalSpecTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.StripTensor

/-!
# From evaluated arithmetic to local velocity

Under an embedding coming from a local passage at an evaluation,
the specialization ray of an arithmetic flag is the ray with
the corresponding local velocity.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open CategoryTheory.Langlands Geometry.Langlands

variable {R : Arith} {v : R.Place} [v.Central] [SlopeTensor R]
  (s : Specialization v) [s.Good]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LengthComplete C] [GenericKit.{0}]
  {F : STFun v.Tors C} (h : F.LocalTensor)

lemma bl_rect (A : R.Bundle) (u : A.Cut) {w : ℝ} (hw : 0 ≤ w) :
    h.bl (v.formalLat _ (s.strip 0 w A u)) =
      (BL.ofSb (genRed w (s.spGen h.toLocalExact A u))).move w := by
  have h₁ : s.strip 0 w A u = shift (s.strip (-w) 0 A u) w := by
    have l := s.move_strip (-w) 0 w A u
    rw [zero_add, neg_add_cancel] at l
    exact l.symm
  rw [h₁, v.formalLat_shift, ← s.bl_strip h _ _ _ hw]
  exact h.toLocalExact.bl_move ..

private lemma rect_advance [VelocityKit.{0}] (A : R.Bundle) (u : A.Cut)
    {w : ℝ} (hw : 0 ≤ w) :
    ((LForm.baseChart _).embed (h.bl (v.formalLat _ (s.strip 0 w A u)))).val =
      CForm.advance (Finish.mk (LForm.base _))
        ((Score2.ind (s.spGen h.toLocalExact A u)).scale w) := by
  rw [s.bl_rect h _ _ hw, ← LForm.ray_ind_base _ hw,
    LForm.velocity_ray_val, EBT.Cell.val_zero]

variable [LengthComplete R.G] [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}]
  [Subsingleton (Eval C)] [VelocityKit.{0}] [EvalRank]
  (e : v.Eval) (k : ∀ X, len C (F X) = e.length X)
  {A : Row R.B}

theorem velocity_one (x : R.generic A) :
    ((h.rows e k).row A).asCell (h.emb e k (s.evalApp e x)) =
      ((LForm.base _).velocity
        ((s.spGenMono h.toLocalExact A.bdl (s.spGenRank_eval _ e k)).mapScore2
          (A.toScore x))).ray 0 1 := by
  refine (h.emb e k).prism_sends_velocity _ rfl ?_ _ (s.sends_evalApp e x)
  intro u w
  rw [s.rect_prismEval, h.emb_pt, Row.asCell_point]
  exact s.rect_advance h A.bdl u w.2.le

theorem velocity_ray (x : R.generic A) (t : ℝ) :
    ((h.rows e k).row A).asCell (h.emb e k (s.evalApp e (dilate t x))) =
      ((LForm.base _).velocity
        ((s.spGenMono h.toLocalExact A.bdl (s.spGenRank_eval _ e k)).mapScore2
          (A.toScore x))).ray 0 t := by
  rw [velocity_one, Row.toScore_dilate, Score2.dilate_eq, RankMono.mapScore2_scale,
    LForm.velocity_scale_ray_one]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
