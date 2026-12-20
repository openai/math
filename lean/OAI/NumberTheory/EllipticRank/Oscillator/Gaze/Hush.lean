module
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Cast
public import OAI.NumberTheory.RankCircuits.Ramp.SoftBoil
public import OAI.NumberTheory.EllipticRank.Oscillator.Aura.Pin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {B : Obj.{0}}

@[internal] def mute : Keys E := reads (nilRead (Packet E))

theorem playable_mute : Playable (mute (E:=E)) := by
  apply playable; intro _ _; rw [mute,reads_val]
  apply delta_tuneful (by brief)
  have a : info (fixed Unit) = 0 := by standardize; simp
  trop

theorem hears_mute (x : Packet E ⟶ᵢ B) : Hears tickDepth mute x := by
  intro _ _; rw [mute,reads_val]
  exact (delta_keyed _).of (by standardize; exact fun _ _ _ => rfl)

namespace Console

variable {A : Arena topS} {V : A.Obj} (c : Console E V)

@[simp] theorem rise_mute : c.rise mute = c.center := by simp [rise,mute,c.word_reads tick_ok]

variable [Oven V] {k : Keys E}

theorem mute_left (p : Playable k) :
    (c.rise (jointKeys mute k)).Near sampleS (c.rise k) :=
  c.match_word (by trop) le_rfl (playable_mute.joint p) p (by
    intro _ _; rw [jointKeys_val,mute,reads_val]
    exact (swap ..).trans (appendUnit ..).symm)

theorem mute_right (p : Playable k) :
    (c.rise (jointKeys k mute)).Near sampleS (c.rise k) :=
  c.match_word (by trop) le_rfl (p.joint playable_mute) p (by
    intro _ _; rw [jointKeys_val,mute,reads_val]
    exact (appendUnit ..).symm)
