module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Cart
public import OAI.NumberTheory.Langlands.BlochKato.Small
public import OAI.NumberTheory.Langlands.BlochKato.TransverseAPI.TransverseAPI

/-!
# Booth and heat give a definite kit

Radar is selected once and for all per booth, meaningful given
`[TransverseAPI]` with valid score.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Booth

open ArithmeticIntersections Packet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

variable {W} [Square.Gated W.fresh.space]
  {T : Surface (C.G k)} (b : W.Booth T)
open Section

lemma radar_nonempty : Nonempty (Radar b.F) := by
  let g : Gauge b.F := ⟨⟨0, fun _ _ => (sup_idem _).symm, fun _ _ => (inf_idem _).symm⟩, 0, 0⟩
  let z : Gap b.F := ⟨fun _ _ => 0, fun _ => rfl, fun _ _ => add_zero _, fun _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨⟨fun _ => False, fun _ => g, fun _ _ _ => g, z, fun _ _ => z, 0,
    fun _ _ _ _ => ⊥, 0⟩⟩

def radar : Radar b.F :=
  letI := b.radar_nonempty
  Classical.epsilon fun R => R.Valid ∧ ∀ σ, b.studio.corners.Lifts σ → R.symm σ

lemma radar_spec [TransverseAPI] (h : T.score.Valid) :
    b.radar.Valid ∧ ∀ σ, b.studio.corners.Lifts σ → b.radar.symm σ :=
  Classical.epsilon_spec (TransverseAPI.radar h b.finite b.studio.valid b.studio.corners)

variable [Fam.BasicAPI]

@[instance_reducible]
def kit (h : Heat W.Ext) : Kit b.F where
  toCart := b.cart h
  radar := b.radar
  finite := b.finite_bad
  small := b.small

lemma kit_valid' [TransverseAPI] {h : Heat W.Ext} (hs : T.score.Valid) (hh : h.Law)
    (small : ∀ i p, (b.cart h).FarOK (b.small i p)) :
    (b.kit h).Basic ∧ (b.kit h).radar.Valid := by
  obtain ⟨v,g⟩ := b.radar_spec hs
  exact ⟨⟨b.valid_cart hh, fun a => g _ (b.studio.lift_ren a),
    fun a => g _ (b.studio.lift_gate a), small⟩, v⟩

end OAI.NumberTheory.Langlands.BlochKato.World.Booth
