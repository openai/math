module

public import OAI.NumberTheory.Langlands.BlochKato.SW.NoProjection.Endpoint
import OAI.NumberTheory.Langlands.BlochKato.SW.Spine
import OAI.NumberTheory.Langlands.BlochKato.SW.Session
import OAI.NumberTheory.Langlands.BlochKato.Assay.AssayLaw
import OAI.NumberTheory.Langlands.BlochKato.Assay.Tickets
import OAI.NumberTheory.Langlands.BlochKato.Cal.WiringClosure
import OAI.NumberTheory.Langlands.BlochKato.SW.Edit
import OAI.NumberTheory.Langlands.BlochKato.SW.Recital
import OAI.NumberTheory.Langlands.BlochKato.SW.Airplay
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.EN.Defect
import OAI.Probability.Langlands.Cov.TangentLimit
import OAI.NumberTheory.Langlands.BlochKato.Engine.PrefixClosure
import OAI.NumberTheory.Langlands.BlochKato.SW.Square
import OAI.NumberTheory.Langlands.BlochKato.SW.Bridge
import OAI.NumberTheory.Langlands.BlochKato.SW.Subsidy
import OAI.NumberTheory.Langlands.BlochKato.SW.Plus
import OAI.NumberTheory.Langlands.BlochKato.SW.Float
import OAI.NumberTheory.Langlands.BlochKato.SW.Fade
import OAI.NumberTheory.Langlands.BlochKato.Test.Proof

/-!
Closure for SW energy. See `Spine` for seams.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Probability.Langlands

open EN

theorem noProjection : NoProjection := by
  apply spine
  · refine @float profileLaw ?_ Test.certificate
    intro K _ _ _ n B R A d g T H M _ _ v win
    refine v.insolvent win fun W L l => v.bid_ready ?_
    intro p hp D pd c h ok
    rcases Set.eq_empty_or_nonempty c.region with e|e
    · exact Manifest.lyric_empty e D
    cases move : c.move with
    | plus => exact v.lyric_plus l hp pd h e ok move
    | square => exact v.lyric_square l hp h e ok move
    | bridge => exact v.lyric_bridge l hp pd h e ok move
    | subsidy => exact v.lyric_subsidy l hp pd h e ok move
  · have extras : EmitAdds := {
      extend := by
        intro G A x hx B
        refine ⟨hx.capped.prod (caps_zero G B).capped,
          hx.emits.prod (emits_zero G B), ?_⟩
        simpa only [zero_tens_zero] using! hx.nonneg.prod (emits_zero G B)
      lon_pos hx := by simpa only [lon_zero] using hx.nonneg.lon_le }
    exact @modelLaw Engine.prefixAPI extras (fun _ _ _ => Cov.tendsto_dist_exp_div)
  · exact @ResponseLaw.proved Cal.Hearing.proved Cal.Compression.proved
  · exact @profitLaw Assay.law Assay.criterion
  · exact ticketLaw

end OAI.NumberTheory.Langlands.BlochKato.SW
