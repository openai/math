module
public import OAI.ArithmeticGeometry.Langlands.LAND.BeamAPI
public import OAI.NumberTheory.Langlands.RankQuot
public import OAI.NumberTheory.Langlands.WireRealization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PairAPI

import OAI.ArithmeticGeometry.Langlands.LAND.Beam.Prism
import OAI.ArithmeticGeometry.Langlands.LAND.Eliminate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SlotExtend
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.ObsValid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.Maximize
import OAI.NumberTheory.Langlands.RankUL.ULComplete
import OAI.NumberTheory.Langlands.WireSys.ULExist
import OAI.NumberTheory.Langlands.WireSys.UL.ULHom

/-! Closing the slot elimination. -/

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands ArithmeticIntersections

open Measurements

private lemma completion [RankQuotients.{0}] : WireCompletion := by
  intro C _ S h
  obtain ⟨T, ⟨Q⟩⟩ := (WireSys.bdd_const UFrame.omega S).exists_ul
  exact ⟨T, Q.independent, Q.toRankUL.complete, ⟨Q.diag⟩⟩

public theorem shines_of [Serre.Available.{0}] [RankQuotients.{0}]
    [HasWireRealizations.{0}] [PairAPI.{0}] : Shines := by
  intro C _ _ _ _ _ E _ _ light
  have el : Eliminate := eliminate_of Battery.upgradeSeeds completion
  obtain ⟨I,c,J,hJ,D,_,_,_,_,_,G,hg,H,h,⟨b⟩⟩ := light
  have f := Frame.obs_valid c J hJ
  have m t :
      (((WireSys.ofCategory D).spectate H h).pull G).mass
        ((Frame.obs c J hJ) (c.binary t)) = 1 := by
    rw [WireSys.mass_pull, WireSys.mass_spectate, WireSys.mass_ofCategory,
      hg.len_eq, f.len_obj, c.mass_binary]
  obtain ⟨B,_,_,_,_,_,g,k,⟨σ⟩⟩ := el hg (b.room m)
  obtain ⟨p⟩ := b.prism m σ
  obtain ⟨slots⟩ := p.pieces f.toLaw
  obtain ⟨cr,-⟩ := slots.extend (f.push g k.len_eq)
  exact ⟨I,c,J,hJ,B,_,_,_,_,_,g,k.exact,k.len_eq,⟨cr⟩⟩

end OAI.ArithmeticGeometry.Langlands.LAND
