module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.RTheorem
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.JSTheorem.Theorem
import OAI.NumberTheory.Langlands.BlochKato.TP.GeometryDone
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PlayChord
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.ChordMerit
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.DisplacementRules
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Mismatch
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Show
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Verdict
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Reach

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open Studio

theorem rFinish : JS.JSTheorem → RTheorem := by
  intro js K _ _ _ _ _ _ _ _ _ receipt S r G C L reach p hp
  have := sprayDone
  let B : R.Base K p := {
    S
    g := L.gleam p
    vertical := r.vertical
    loom _ := r.loom _
    boost _ := r.boost _
    polished _ := r.polished _
    chrom _ := (r.elite _).chromatic receipt
    guard _ := (r.elite _).displacementGuard receipt
    xy _ a _ he := ((r.weft _).chord receipt).coTimerP p a.ne he.nn he.compact
    yx _ a _ he := ((r.weft _).chord receipt).coTimerP' p a.ne he.nn he.compact
    natural f i _ _ := L.natural i (gleam_primary p _) (gleam_primary p _) f
  }
  have vib (M) := (r.weft M).toBasicWeft.vibrato receipt
  have ma : B.Matched := by
    intro a e l h b he F σ hue u v no n k d guard sx sy
    exact JS.mismatch (B.g.clock n) (vib _) a.ne (C.clear _ _) he hue u v no guard sx sy
  have kill (x : digit p 1) : p • x = 0 := by
    simpa using show p^1 • x = 0 by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have report := js S r L p _ kill (vib _)
  exact B.vicinal B.firing ma B.linear (B.effective report)
    (B.raises (fun n => reach p _ (gleam_primary p n))) (B.boundaries report)

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
