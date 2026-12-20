module
public import OAI.NumberTheory.EllipticRank.Gate.Run
public import OAI.NumberTheory.EllipticRank.ANG.Mask.Initial

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits Spectrum ANG

variable [WAPI] [PrismAPI]

/-- Secure mask supplies and winners on common shards. -/
theorem Script.play {t : Script} (h : t.toTheater.House) :
    ∃ r, Nonempty (Play t r) := by
  obtain ⟨_,⟨m⟩⟩ := Mist.fill h.rolling (fun u => Mask.initial h (t.item u))
    (fun _ => ⟨_, t.fountain_e _, t.fountain_ht _⟩)
  exact m.play h.rolling
