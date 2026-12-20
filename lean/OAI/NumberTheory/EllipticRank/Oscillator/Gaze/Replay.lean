module
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Cast
public import OAI.NumberTheory.EllipticRank.Oscillator.Aura.Twist

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env}

open HChannel

theorem pull_out (K : PipeKey E) (p : Packet E ⟶ᵢ Packet E) :
    out (pull K p) = out K := by standardize; rfl

theorem Tuneful.pull {K : PipeKey E} (t : Tuneful K) {p : Packet E ⟶ᵢ Packet E}
    (b : Briefly p) : Tuneful (pull K p) :=
  ⟨by brief [t.name], by rw [Gentle,pull_out]; exact t.gentle⟩

theorem replay_eval (k : Keys E) (p : ReadPerm E) (n) :
    replay k p n = pull (k n) (opack fun x => p x) := by standardize; rfl

theorem replay_playable {k : Keys E} (w : Playable k)
    {p : ReadPerm E} (b : Briefly p) : Playable (replay k p) := by
  apply playable; intro n h; rw [replay_eval]
  exact (w.ok n h).pull (by brief)
