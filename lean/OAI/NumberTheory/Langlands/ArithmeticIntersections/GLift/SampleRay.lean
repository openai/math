module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleMarker
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SampleVelocity
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric

/-!
# Thermal markers in arithmetic lifts

Canonical specialization commutes with rays, and thermometers
mark anchor lines.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

open CategoryTheory.Langlands

open EN Arith

variable {K : LabelKit} {R : Arith} [HaveSun] [EvalRank] [Full R] {N : Sky K R}
  (G : GLift N) [G.Good] (t : PosReal)
  {v : R.Place} [v.Central] [SlopeTensor R] [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C]
  [Measured C] [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)] [VelocityKit.{0}]
  {F : STFun v.Tors C} (h : F.LocalTensor)
  (e : v.Eval) (k : ∀ X, len C (F X) = e.length X)

theorem sample_ray : G.SampleRay t h e k v.canSpec := by
  have := G.blue
  intro A x u
  rw [sample, ← Sky.Good.eval_sun, ← G.eval _ _ _ (Sky.Good.reg_sun ..), ← G.solar,
    Print.map_dilate]
  exact (congrArg _ (congrArg _ (v.canSpec.rep_app e (dilate u (G.gen t x))))).trans
    (v.canSpec.velocity_ray h e k (G.gen t x) u)

theorem marks_sampleMeter (A : Lab K) :
    (G.sampleMeter t h e k A).Marks (G.sampleLine t h e k A) :=
  G.marks_of_sampleRay t h e k v.canSpec (G.sample_ray t h e k) A

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
