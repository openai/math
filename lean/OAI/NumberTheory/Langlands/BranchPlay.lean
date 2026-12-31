module

public import OAI.NumberTheory.Langlands.UFrame.Branch
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Playback

/-!
# Tempo movement across a branch
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
open Filter

variable {I I' J J' : Type} {U : UFrame I} {U' : UFrame I'}
variable {V : UFrame J} {V' : UFrame J'}
variable {b : U.Branch V} {b' : U'.Branch V'} {f : I' → I} {g : J' → J}

namespace UFrame.Branch

lemma play_aux (b : U.Branch V) {E F : U.Epoch} (h : E ≤ F) :
    ∀ᶠ j in V.f, ∀ᶠ k in (b.after (F.inn (b.base j))).f,
      b.after (E.inn (b.base k)) = b.after (E.inn (b.base j)) := by
  rw [Epoch.le_iff] at h
  filter_upwards [b.tendsto.eventually h] with j hj
  exact ((b.tendsto_after _).eventually hj).mono fun _ => congrArg b.after

@[instance_reducible]
def playback (b : U.Branch V) : U.Playback V where
  r := b.reindex
  up E :=
    { inn := fun j => b.after (E.inn (b.base j))
      fixed := b.play_aux le_rfl
      eventually_iff := (b.eventually_iff.trans E.eventually_iff).trans
        (b.reindex.eventually_iff (P := fun i => ∀ᶠ _ in (b.after (E.inn i)).f, _)).symm }
  mono _ _ h := b.play_aux h
  traces _ _ := b.tendsto_after _

theorem Bridges.play {E : U.Epoch} {E' : U'.Epoch} (k : b.Bridges b' f g)
    (h : Epoch.Traces f E E') : Epoch.Traces g (b.playback.up E) (b'.playback.up E') := by
  intro j
  change Tendsto _ _ (b.after (E.inn (b.base (g j)))).f
  rw [k.base]
  exact k.after (h _)
end UFrame.Branch

namespace LatticeModifications.Supply

abbrev Tempo.roll (s : Tempo U) (b : U.Branch V) := s.play b.playback

theorem Tempo.Valid.sync_roll (b : U.Branch V) {s : Tempo U} (h : s.Valid) :
    s.Sync b.base (s.roll b) :=
  h.sync_play b.playback

theorem Tempo.roll_mono (b : U.Branch V) :
    Monotone (fun s => Tempo.roll s b) :=
  Tempo.play_mono _

theorem Tempo.Sync.roll {s : Tempo U} {s' : Tempo U'} (k : b.Bridges b' f g)
    (h : s.Sync f s') : (s.roll b).Sync g (s'.roll b') :=
  ⟨h.left.play _,h.right.play _,
    fun j => (congrArg s.design.seq (k.base j)).trans (h.design _),
    fun j => (congrArg s.regime.seq (k.base j)).trans (h.regime _),
    k.play h.traces⟩

theorem Tempo.roll_trans {K : Type} {W : UFrame K} (p : V.Branch W) (s : Tempo U) :
    (s.roll b).roll p = s.roll (b.trans p) := rfl

theorem Tempo.roll_left {K : I → Type} (W : ∀ i, UFrame (K i)) (s : Tempo U) :
    s.roll (.left U W) = s.left W := rfl
theorem Tempo.roll_id (s : Tempo U) : s.roll (.id U) = s := rfl

end LatticeModifications.Supply
end OAI.NumberTheory.Langlands
