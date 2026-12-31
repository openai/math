module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Center.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.CanAPI.Can
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Path
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.TapeAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Center.Advance
import OAI.NumberTheory.Langlands.ULPlan.Complete

/-!
# Obtaining joint data over arithmetic towers
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Center

open Script ED ArithmeticGeometry.Langlands.Script ArithmeticIntersections FundamentalCurve
open Join Spike

variable [Serre.Available.{0}]

private lemma completeRank : CompleteRank := by
  intro I U _ C
  change LengthComplete (U.ranked (fun _ => C.cat)).cat
  infer_instance

theorem package [Division] [TorsionData] [HaveLevelContact] [TapeAPI] [CanAPI]
    (path : PathAPI) (eval : Eval.API) : API := by
  intro B _ T _ R L costs cl inL d _ χ real sound
  obtain ⟨book, flare, beacon⟩ := TapeAPI.get T costs
  have := costs.valid
  obtain ⟨I, U, D, y, γ, outfit⟩ := eval book χ real sound
  let A := fun i => (D i).raw (y i)
  have he : Echo (C := B.stageCat) U A γ R.catalog (R.mix χ) Pole.large :=
    ⟨fun i => (y i).J (y i), flare outfit.rises outfit.width outfit.width, outfit.mixed⟩
  obtain ⟨E, ready, gen⟩ :=
    advance (C := B.stageCat) completeRank path A γ
      (outfit.rises.sound outfit.width) outfit.pigment
      (BigPole.piers T.K) (BigPole.piers_mass _) (beacon outfit.rises outfit.width)
      outfit.gd Pole.large_mono he L cl inL outfit.allLengths
  exact ⟨_, E, BigPole.piers_mass _, BigPole.piers_pin _, ready, gen⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Center
