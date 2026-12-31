module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Pilot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.DryLower
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.SliceLaw
import OAI.NumberTheory.Langlands.RankLimit.Recorded

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Arith

variable {I : Type} {U : UFrame I} [U.CI] {R S : Arith}
    [Ambient R] [Full S] {p : Passage U (fun _ => R) S}
    {A : I → Row R.B} {u : ∀ i, (A i).bdl.Cut}
    {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {D : Degree L} {H : ∀ i, Score L → Score (A i).bdl.Cut} {F : Fleet p u}
    {e : Pilot D H F}

attribute [local instance] Bridge.cohWide Bridge.cohMid

public theorem Pilot.dry [Full R] {f : Score L} {g : Score F.Y.Cut}
    (h : e.accord.rel f g)
    {f' : ∀ i, Score (A i).bdl.Cut} (he : ∀ i, H i f = f' i) (h2 : ∀ i, (f' i).L2) :
    DryLower U F.harvest f' g := by
  have he' : (fun i => H i f) = f' := funext he
  subst f'
  obtain ⟨z,hz,rfl⟩ := ScorePair.trimmed_rel h
  let s (i) := (F.c i).repeatHom
  let x (i) := (H i f).slice (bot_le (a := u i))
  refine ⟨fun i => (s i).mapScore (x i), ?_, ?_, ?_⟩
  · intro i t
    unfold x
    rw [RankHom.ge_mapScore, Score.ge_slice]
    exact (F.c i).repeat_cut _
  · intro i
    have pos : 0 < (s i).scale := (F.c i).repeatScale.trans_gt (F.c i).tensor.rank_pos_bdl
    exact ((s i).l2_mapScore_iff pos _).mpr ((h2 i).slice ..)
  · intro a ha
    have lower : Score.constant a ≤ F.plank.src.mapScore z := by
      have hz : Score.constant a ≤ z :=
        (F.plank.dst.mapScore_le_mapScore_iff _ _ (by simp)).mp (by simpa using ha)
      simpa using F.plank.src.mapScore_mono hz
    have h := (e.audition.reaches _ hz.bounded.1).caps a
    rw [← e.r.matches_sig hz, inf_eq_right.mpr lower] at h
    refine (h.close_d2 (F.sliced.berth.records_constant a)).congr ?_
    intro i
    simpa only [RankHom.mapScore_inf, RankHom.mapScore_constant] using!
      ((s i).d2_mapScore (x i ⊓ Score.constant a) (.constant a)).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
