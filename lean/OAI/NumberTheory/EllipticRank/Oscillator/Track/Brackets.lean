module
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Ride

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

variable (c : Console E V) [Oven V] {x y z : Keys E}

theorem bracket (p : Playable x) (q : Playable y) (r : Playable z) :
    (c.rise (x ⋈ y ⋈ z)).Near snipS (c.rise ((x ⋈ y) ⋈ z)) :=
  c.match_word (by trop) (by trop) (p.joint (q.joint r)) ((p.joint q).joint r)
    (fun _ _ => by simp only [jointKeys_val]; exact (assoc ..).symm)

theorem switch (p : Playable x) (q : Playable y) :
    (c.rise (x ⋈ y)).Near snipS (c.rise (y ⋈ x)) :=
  c.match_word (by trop) (by trop) (p.joint q) (q.joint p)
    (fun _ _ => by simp only [jointKeys_val]; exact swap ..)

theorem left_switch (p : Playable x) (q : Playable y) (r : Playable z) :
    (c.rise ((x ⋈ y) ⋈ z)).Near snipS (c.rise ((y ⋈ x) ⋈ z)) :=
  c.match_word (by trop) (by trop) ((p.joint q).joint r) ((q.joint p).joint r)
    (fun _ _ => by simp only [jointKeys_val]; exact (swap ..).prod (.refl _))

theorem sqd_bracket {u v w : Keys E}
    (p : Playable x) (q : Playable y) (r : Playable z)
    (a : Playable u) (b : Playable v) (d : Playable w) :
    (sqd c (x ⋈ y ⋈ z) (u ⋈ v ⋈ w)).val =ₐ[snipS.v]
      (sqd c ((x ⋈ y) ⋈ z) ((u ⋈ v) ⋈ w)).val :=
  sqd_echo c <| Echo.near (bracket c p q r) (bracket c a b d)
    (play_mod c (p.joint (q.joint r)) (a.joint (b.joint d)))

theorem replay_joint (x y : Keys E) (e) :
    replay (x ⋈ y) e = replay x e ⋈ replay y e := by standardize; rfl

theorem replay_crossed {i j} (u : Uses (rest (fork i j)) x) :
    replay x (crossed i j) = x := by
  have h := crossed_tune (E:=E) i j
  standardize with u h
  funext n
  unfold Channel.pull
  rw [funext (fun p => u n (h p))]
