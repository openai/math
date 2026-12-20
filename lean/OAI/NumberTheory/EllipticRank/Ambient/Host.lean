module

public import OAI.NumberTheory.EllipticRank.Gate.House
public import OAI.NumberTheory.RankCircuits.Sharp.Tripods

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Spectrum

structure ConcertHost [WAPI] (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (d : ℕ) where
  scene : Scene
  costs : Config.Costs scene K
  desk : DeskTheory.Proof.Kit costs
  chart : Wind.Chart scene (Housing.Axis d)
  tripods : Sharp.Tripods scene
  estate : DeskTheory.Proof.Estate desk
  spirit {D Z : ℝ} (h : 0 < D) (k : 0 < Z) :
    Apex.Spirit (ι := Housing.Axis d) {
      K := K
      S := scene
      C := costs
      kit := desk
      a := chart
      D := D
      D_pos := h
      Z := Z
      Z_pos := k }

/-- Pressure hosts available; input to the Ambient construction. -/
def Hospitality [WAPI] : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], (∃ i : K, i^2 = -1) →
    ∀ d, Nonempty (ConcertHost K d)

end OAI.NumberTheory.EllipticRank.Casting
