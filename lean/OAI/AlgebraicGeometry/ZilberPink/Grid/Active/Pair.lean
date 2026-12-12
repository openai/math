module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Active.DoubleLoop
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SubharmonicEstimate
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
OAI.Analysis.Harmonic.Subharmonic for the difference orbit; cf. PeriodBounds.CuspComparison.SubharmonicEstimate.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Activity
open OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel hiding Alphabet StateSpace
open Circuit Arena CuspComparison Filter Topology Theta
open scoped Alphabet

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

theorem paired_psh (e : Engine)
    {X Q Y : Type} [Alphabet X] [Alphabet Q] [Alphabet Y]
    {l u : ℝ} (h : l ≤ u) (b : e.arena Y) (g : Equiv.Perm (X × Y))
    (hb : run g ((e.arena.anchor X l) ⊠ b) = (e.arena.anchor X l) ⊠ b)
    {w : Q → ℂ} (sw : EvenList w)
    (p : ℂ → X → ℂ) (hp : ∀ x z, AnalyticAt ℂ (fun z => p z x) z) :
    OAI.Analysis.Harmonic.Subharmonic (fun z => (glass e).fee u ((e.arena.anchor X l) ⊠ b)
      (tone (fun i => p z (g i).1 - p z i.1) w)) Set.univ where
  continuousOn := by
    have c : Continuous p := continuous_pi fun x =>
      continuous_iff_continuousAt.2 fun z => (hp x z).continuousAt
    have m : Continuous (fun t => (glass e).fee u (e.arena.anchor X l) (tone t w)) := by
      rw [← reread_const h ()]
      exact (law e).cont_reread h _ sw
    have zero : (glass e).fee u (e.arena.anchor X l) (tone 0 w) = 0 := by
      unfold tone; simp [(law e).zero]
    intro z _
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    have cz : Continuous (fun _ : ℂ => p z) := continuous_const
    have t := ((m.comp (c.sub cz)).add (m.comp (cz.sub c))).tendsto z
    simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply,sub_self,zero,add_zero] at t

    refine squeeze_zero (fun _ => dist_nonneg) (fun v => ((law e).toneDistance ..).trans ?_) t
    have eq :
        (fun i => p v (g i).1 - p v i.1) - (fun i => p z (g i).1 - p z i.1) =
        (fun i => (p v - p z) i.1) ∘ g + (fun i => (p z - p v) i.1) := by
      ext; simp; ring
    rw [eq]
    apply ((law e).toneAdd ..).trans
    rw [← (law e).toneRun,hb,(law e).toneLeft,(law e).toneLeft]
    exact le_rfl
  local_le z _ := .of_forall fun r => by
    rw [OAI.Analysis.Harmonic.avg_eq_integral]
    simpa [tone,← sub_mul] using! paired_disk e h b g hb (fun v => tone (p (z + r * v)) w)
      (fun x _ _ _ => ((hp x _).comp (by fun_prop)).mul analyticAt_const)

end OAI.AlgebraicGeometry.ZilberPink.Grid.Activity
