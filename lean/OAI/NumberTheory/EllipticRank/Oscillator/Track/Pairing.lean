module
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Brackets

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

variable [Oven V] {i j : Pin} (p q : Pass) {u v : Keys E}

local notation "X" => voice i p ⋈ voice j q
local notation "Y" => voice i q ⋈ voice j p

private theorem turn_pair (c : Console E V)
    (a : Playable u) (r : Uses (rest (fork i j)) u) :
    (c.rise ((X) ⋈ u)).Near snipS (c.twist (crossed i j) (c.rise ((Y) ⋈ u))) := by
  rw [twist_rise c (by brief) (((left_pair ..).play).joint a),
    replay_joint, replay_joint, replay_crossed r, voice_flip, voice_flop]
  exact left_switch c (voice_ok ..).fit (voice_ok ..).fit a

variable {c : Console E V}

/-- When one diagonal has two copies with signals p,q against q,p,
the other diagonal is its image under the wire swap. -/
theorem Book.pair (b : Book c)
    (a : Playable u) (d : Playable v)
    (r : Uses (rest (fork i j)) u) (s : Uses (rest (fork i j)) v) :
    (sqd c ((X) ⋈ u) ((Y) ⋈ v)).val =ₐ[snipS.v]
      (sqd c (X) (Y)).val + (sqd c u v).val := by
  have j₁ : Left (fork i j) (E:=E) (X) := left_pair ..
  have j₂ : Left (fork i j) (E:=E) (Y) := left_pair ..
  have quad := b.quad j₁ j₂ (r.right a) (s.right d)
  have e := sqd_echo c <| (Echo.near (turn_pair p q c a r) (turn_pair q p c d s)
    (play_mod c (j₁.play.joint a) (j₂.play.joint d))).trans (Echo.iso ..)
  trop

/-- Two forward differences of the squared distance when appending
signals on wires j then i. RHS independent of u,v. -/
theorem Book.diff (b : Book c) (ne : i ≠ j)
    (a : Playable u) (d : Playable v)
    (r : Uses (rest (fork i j)) u) (s : Uses (rest (fork i j)) v) :
    (sqd c (voice i p ⋈ voice j p ⋈ u) (voice i q ⋈ voice j q ⋈ v)).val -
      2 * (sqd c (voice j p ⋈ u) (voice j q ⋈ v)).val + (sqd c u v).val =ₐ[snipS.v]
      2 * (sqd c (voice i p) (voice i q)).val - (sqd c (Y) (X)).val := by
  have slot : j ∈ rest (port i) := by simp [Ne.symm ne]
  have back : ∀ k ∈ rest (fork i j), k ∈ rest (port i) := by simp; tauto
  have quad := b.quad (left_voice i p) (left_voice i q)
    (((voice_zone slot p).joint (r.extend back)).right ((voice_ok ..).fit.joint a))
    (((voice_zone slot q).joint (s.extend back)).right ((voice_ok ..).fit.joint d))
  trop [sqd_bracket c (voice_ok i q).fit (voice_ok j p).fit a
      (voice_ok i p).fit (voice_ok j q).fit d, b.pair q p a d r s]
