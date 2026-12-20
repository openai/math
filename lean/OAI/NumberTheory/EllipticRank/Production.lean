module

public import OAI.NumberTheory.EllipticRank.Desk.Result
public import OAI.NumberTheory.RankCircuits.Analytic.PNT
public import OAI.NumberTheory.EllipticRank.Desk.Luxury

import OAI.NumberTheory.EllipticRank.Apex.Hospitality
import OAI.NumberTheory.EllipticRank.Star.Main
import OAI.NumberTheory.EllipticRank.Ambient.Fees
import OAI.NumberTheory.EllipticRank.Ambient.Perform
import OAI.NumberTheory.EllipticRank.Particle.Ready
import OAI.NumberTheory.EllipticRank.Geo.Relative
import OAI.NumberTheory.EllipticRank.SAM.Sampling
import OAI.NumberTheory.EllipticRank.Gate.Audience
import OAI.NumberTheory.EllipticRank.FQ.Finish
import OAI.NumberTheory.EllipticRank.PlateBuild.Done
import OAI.NumberTheory.EllipticRank.XTR.Main
import OAI.NumberTheory.EllipticRank.Flux.Main
import OAI.NumberTheory.EllipticRank.XTR.Music
import OAI.NumberTheory.EllipticRank.Desk.Exit
import OAI.NumberTheory.RankCircuits.Spindle.Prism
import OAI.NumberTheory.RankCircuits.W.Rules

namespace OAI.NumberTheory.EllipticRank
open OAI.NumberTheory.RankCircuits

public theorem production (lux : Desk.Luxury) : PNT.Effective ∧ Desk.Arranges := by
  have := prismAPI
  have := Spectrum.wapi_of_prism

  -- Prices to tensor geometry, inventory and uniform fees
  have host := Apex.hospitality Star.star_done
  have gate := Gate.fullAudience
  obtain ⟨fees,hp⟩ := Casting.fees host

  -- Phase sampling and veto
  have geo := Geo.relative (fun c V => SAM.sampling c V)

  -- Raw station construction with commitments
  have raw := Casting.perform geo gate host fees NSA.Oracle.ready FQ.delivery

  -- Refine around a requested concert
  have flux := Flux.reduction PlateBuild.build XTR.solver
  exact ⟨hp, Desk.arranges flux Desk.sheet_music lux Desk.rebase_done raw⟩

end OAI.NumberTheory.EllipticRank
