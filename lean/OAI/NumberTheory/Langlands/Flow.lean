module

public import OAI.NumberTheory.Langlands.GradeSeq
public import OAI.NumberTheory.Langlands.RankMono.RankMono

/-!
# Jensen maps in windows

At two widths in one grade system, a sample-transfer (cf. Jensen) of flags/cuts.
Supports length-averaging tests with broad windows via grading.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter

/-- Sample-transfer on two windows of one system. -/
structure GradeSys.Flow (S : GradeSys) (w v : PosReal) (B : Shares) where
  map : RankMono (B.Power (S.win w)) (S.win v)
  scale : map.scale = 1
  total : B.total = 1
  le : (v : ℝ) ≤ w
  const_le (x : S.win w) : map (B.vec fun _ => x) ≤ S.layer 0 v x
  pref (t : ℝ) : map (B.vec fun _ => S.pref w (w * t)) = S.pref v (v * t)

/-- Sequence of sample-transfers on windows. -/
structure GradeSeq.Flow {I : Type*} {U : UFrame I} (S : GradeSeq U)
    (w v : I → PosReal) (B : Batch U) where
  good : I → Prop
  eventually_good : ∀ᶠ i in U.f, good i
  atIndex (i : I) (hi : good i) : (S.sys i).Flow (w i) (v i) (B.shares i)

end OAI.NumberTheory.Langlands
