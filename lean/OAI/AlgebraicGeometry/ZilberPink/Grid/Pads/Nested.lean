module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.Band
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-!
Adapted from FullBand.Nesting and Proof.Nesting, here using external filter atTop rather than u.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
open OAI.NumberTheory.Transcendence.PeriodBounds

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

open Nonstandard ValuedLattice Filter
open StateSpace Topology

class NestData (M : World) [Arith M] : Prop where

  nest {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} (x : Roll a t i) (K : Band) :
    ∃ K₀ : Band, ∀ J : Band, K₀ ≤ J →
      (Band.crop K (x.band J)).D (x.band K) ≤ (x.band K).D (x.band K) + 1 ∧
      (x.band K).D (Band.crop K (x.band J)) ≤ (x.band K).D (x.band K) + 1

theorem NestData.event : ∀ᵂ M, NestData M := by
  eventually M =>
  constructor
  all_goals transfer
  all_goals rintro a ⟨_,⟨_⟩⟩ t i
  intro x K
  apply eventually_atTop.1
  have hcrop : Tendsto (fun J => Band.cropRaw a i.α J K (x.restrict (J.all _))) atTop
      (𝓝 (x.restrict (K.all _))) := by
    have hlarge : Tendsto (fun J : Region => J.all (i.α × Bool)) atTop atTop := by
      rw [tendsto_atTop]
      intro B
      obtain ⟨n,hn⟩ := B.eventually_radial.exists
      filter_upwards [eventually_ge_atTop (Region.radius n)] with J hJ using hn.trans (fun _ => hJ)
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_iff_dist_tendsto_zero.mp ((tendsto_restrict x).comp hlarge))
    filter_upwards [eventually_ge_atTop K] with J hJ
    erw [Band.cropRaw,dite_eq_left hJ,← AmbientSpace.restrict_le_embed (t := t)]
    exact AmbientSpace.dist_restrict _ (AmbientSpace.embed_lives _) x.lives
  let y := x.restrict (K.all _)
  have h := (Arena.continuous_defect id).tendsto (y,y)
  exact ((h.comp (tendsto_const_nhds.prodMk_nhds hcrop)).eventually
    (ge_mem_nhds (lt_add_one _))).and ((h.comp (hcrop.prodMk_nhds tendsto_const_nhds)).eventually
    (ge_mem_nhds (lt_add_one _)))

export NestData (
  nest)

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
