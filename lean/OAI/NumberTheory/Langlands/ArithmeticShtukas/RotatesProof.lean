module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Rotates
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.CueAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Grouped
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.LevelActionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GalCompatible
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal.Matching
import OAI.NumberTheory.Langlands.WireSys.FlagLift

/-! Wave rotation via horizontal action. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open EN ArithmeticIntersections Arith FundamentalCurve

variable {B : Base} [HaveSun] [B.R.Full]
    {K : LabelKit} {N : Sky K B.R}
    (T : Tower B) [T.D.sub.sys.Complete]

theorem rotates [TowerCompletionAPI] [ArtinLevelAPI] [TransitionAPI]
    [SingleLevelActionAPI] [EvalRank] [GLift.CueAPI]
    [B.Valid] [B.R.GroupingKit] [T.Valid] [N.Grouped] (G : GLift N) [G.Good] :
    Rotates T G := by
  intro t E A x hx
  have lev := ArtinLevelAPI.level B E
  have q := (T.proj_artin E).quotient lev
  have := G.blue
  have hc (r) (hr : r ≠ 0) := hx.core (GLift.CueAPI.cues G) t hr
  let y (z) : B.R.wires.Flag ((G.regs t).onNeutral A) := G.flag t (x z)
  have mem (r) (hr : r ≠ 0) : (B.artin E).D.sub.mem ((y 1).ge r) :=
    (lev.sampleAction.D_mem _).mpr ((hc r hr).core 1)
  obtain ⟨f,hf⟩ := T.D.sub.incl.exists_flag_eq (y 1)
    (fun r hr => ⟨⟨_, q.sub_le (mem r hr)⟩, rfl⟩)
  refine ⟨f, fun z => WireSys.flag_ext_ne (fun r hr => ?_)⟩
  apply (T.D.eval_incl z (f.ge r)).symm.trans
  change T.D.eval z ((T.D.sub.incl.flag f).ge r) = _
  rw [hf, q.eval z (mem r hr)]
  exact (lev.sampleAction.D_eval _ ((y 1).ge r)).trans
    (lev.sampleAction.eq_act (hc r hr) _).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas
