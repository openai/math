module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HorizontalLockAPI.LockAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.CueAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal.Matching
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.InSub
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
public import OAI.NumberTheory.Langlands.LevelActionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.MotionArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GalCompatible
import OAI.NumberTheory.Langlands.WireSys.RightAct.ActClosed
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.CutOps

/-! Horizontal on member directions at locks. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open EN ArithmeticIntersections Arith FundamentalCurve WireSys

variable {B : Base} [B.Valid] [B.R.NeutralTensor] [TowerCompletionAPI]
    {T : Tower B} [T.Valid]

private lemma attained (L : T.Lock) : L.ambient.range.AttainClosed := by
  have := T.complete.attained
  have hc : L.unarySub.AttainClosed := RightAct.attainClosed_fix _ _
  have := hc.attained
  exact L.ambient.attainClosed_range

variable [ArtinLevelAPI] [TransitionAPI]

private lemma contains (L : T.Lock) (E : GField) (h : L.H ≤ (GalCompact.artin T.K E).ker) :
    (B.artin E).D.sub ≤ L.ambient.range := by
  rw [← ((T.proj_artin E).quotient (ArtinLevelAPI.level B E)).fix_ker]
  rintro X x ⟨p,hp,rfl⟩
  refine ⟨⟨p, ?_⟩, rfl⟩
  apply L.mem_unarySub.mpr
  intro k hk
  apply hp
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  exact Prod.ext rfl (h hk)

variable [SingleLevelActionAPI] [EvalRank]
    [HaveSys] [B.R.Coherent] [B.R.GroupingKit] [∀ p, (B.prime p).canSpec.Good]
    {K : LabelKit} {N : Sky K B.R} [N.Grouped]

public theorem horizontal_lock {G : GLift N} [G.Sound] (hg : G.Cues)
    (L : T.Lock) (E : GField) (h : L.H ≤ (GalCompact.artin T.K E).ker) :
    Horizontal B N E (G.InSub L.ambient.range) := by
  have c := attained L
  have := G.blue
  have wave {A} {x : TimeGroup Gal(E/ℚ) → State N.gen A}
      (hx : Horizontal.Wave B N E x) (z) : G.InSub L.ambient.range A (x z) := by
    refine GLift.inSub_of_ne c (fun t s hs => contains L E h ?_)
    exact ((ArtinLevelAPI.level B E).sampleAction.D_mem _).mpr
      ((hx.core hg t hs).core _)
  refine ⟨G.closed_inSub c, ?_, fun hx t _ => GLift.inSub_dilate c hx t,
    fun hx hy => GLift.inSub_tens c hx hy, fun g => GLift.inSub_push g,
    fun hx hy => GLift.inSub_interp c hx hy,
    fun hx => GLift.inSub_erase c hx, fun hx => wave hx⟩
  intro A x hx
  refine wave (x := fun _ => x)
    ⟨continuous_const, ?_, ?_, 1, one_pos, ?_⟩ 1
  · exact fun _ he => ⟨1, one_pos, fun _ _ _ => by simpa using he.le⟩
  · intro _ ε he
    exact .of_forall (fun _ => ⟨x, by simpa using he.le, hx.trans_le (EReal.coe_nonneg.mpr he.le)⟩)

  · intro _ η hη
    refine ⟨1, one_pos, fun ε he => .of_forall (fun _ W hw => ?_)⟩
    have : W = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      obtain ⟨_,h⟩ := (hw p hp).2
      rw [Horizontal.lagGap, dist_self, zero_div] at h
      exact hη.not_gt h)
    rw [this, Finset.sum_empty]
    exact he.le

end OAI.NumberTheory.Langlands.ArithmeticShtukas

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve

public theorem horizontalLockAPI [TowerCompletionAPI] [ArtinLevelAPI] [TransitionAPI]
    [SingleLevelActionAPI] [EvalRank] [GLift.CueAPI] :
    HorizontalLockAPI where
  horizontal G _ _ _ := horizontal_lock (GLift.CueAPI.cues G)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
