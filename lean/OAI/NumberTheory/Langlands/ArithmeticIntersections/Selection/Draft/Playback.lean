module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.StageTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Draft.Spans
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.ScreenRun
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RunFired
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RunCorrect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sections

/-! # Playing through a draft -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Draft
open EN Arith

variable {B : Base} {K : LabelKit} {o : Loom K} {T : Meters.Script K}

section
variable [HaveSys] [LengthComplete B.R.G] {S : Stage B o}
    {D : Draft S} (M : Sky.Screen B D.sky T)

theorem run_record (ha : ∀ t A r, (D.gen t).line A r = S.anchor t A r) (t) :
    (D.record M).run t = M.run D.lift t := by
  have e : (D.lift.gen t).line = S.anchor t := funext fun _ => funext fun _ => ha ..
  unfold Sky.Screen.run
  rw [e]
  rfl

theorem Spans.anchor (h : D.Spans) (t A r) : (D.gen t).line A r = S.anchor t A r :=
  congrFun (h.line t A) r

end

variable [HaveSun] [Full B.R] {S : Stage B o} {D : Draft S} {E : Set Nat.Primes}

theorem Valid.run_record (h : D.Valid) (M : Sky.Screen B D.sky T) (t) :
    (D.record M).run t = M.run D.lift t := Draft.run_record M h.anchor t

variable [D.lift.Good] {M : Sky.Screen B D.sky T}

theorem Spans.play (h : D.Spans) (hm : M.Valid E o.rate 1) :
    (D.record M).Valid E ∧ (D.record M).Level := by
  have hF (t) : ((D.record M).run t).Fired E o.rate t := by
    rw [run_record M h.anchor]
    exact hm.fired _ _ (mul_one _).symm
  constructor
  · exact {
      smooth t := (hF t).smooth
      sampleGaussian t := (hF t).sampleGaussian
      sampleCoh _ i := h.wovenLoc _ (M.sample i)
      shotGaussian t := (hF t).shotGaussian
      shotCoh i := h.wovenGen (M.shot i)
      height t := (hF t).height
      correct t := by
        rw [run_record M h.anchor]
        exact hm.run_correct _ _ (mul_one _).symm
    }
  · intro t
    rw [run_record M h.anchor]
    exact hm.level _ _ (mul_one _).symm

theorem valid_of_record (ha : ∀ t A r, (D.gen t).line A r = S.anchor t A r)
    (hr : ∀ A, D.sky.gen.rate A = o.rate A) (h : (D.record M).Valid E) :
    M.Valid E o.rate 1 := by
  have hReg {p} (hp : p ∈ E) (i : T.samples.Name p) : D.sky.reg (M.sample i) :=
    (D.lift.sections_iff 1).mp (h.smooth 1 hp i)
  refine ⟨zero_lt_one, fun A => (hr A).trans (one_mul _).symm, hReg, ?_, ?_⟩
  · intro i b hb
    have u := h.height 1 i b hb
    change B.R.rowCost (D.lift.gen _ (M.shot i)) ≤ _ at u
    rw [D.lift.height] at u
    simpa using u
  · intro p hp ω
    rw [← M.correct_iff D.lift 1 ω (hReg hp), ← run_record M ha, mul_one]
    exact h.correct 1 hp ω

omit [D.lift.Good] in
theorem Valid.record_iff (hd : D.Valid) :
    (D.record M).Valid E ↔ M.Valid E o.rate 1 := by
  have := hd.lift
  exact ⟨valid_of_record hd.anchor hd.rate, fun hm => (hd.play M hm).1⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Draft
