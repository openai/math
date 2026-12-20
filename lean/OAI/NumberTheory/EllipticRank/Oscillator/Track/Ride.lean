module
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Visitor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

/-- Vertical key using complementary wires. -/
structure Right (s : Ports) (k : Keys E) : Prop where
  play : Playable k
  zone : Hears tickDepth k (listen (rest s))

/-- Horizontal key using wires in `s`. -/
structure Left (s : Ports) (k : Keys E) : Prop where
  booked : Booked k
  zone : Hears tickDepth k (listen s)

variable {s : Ports} {x y u v : Keys E}

theorem Uses.right (r : Uses (rest s) u) (a : Playable u) : Right s u :=
  ⟨a,fun j _ => r j⟩

theorem Uses.left (r : Uses s x) (a : Booked x) : Left s x :=
  ⟨a,fun j _ => r j⟩

theorem Left.play (l : Left s x) : Playable x := l.booked.play

theorem left_mute : Left s (mute (E:=E)) := ⟨booked_mute, hears_mute _⟩
theorem right_mute : Right s (mute (E:=E)) := ⟨playable_mute, hears_mute _⟩

theorem left_voice (i p) : Left (port i) (voice (E:=E) i p) :=
  (voice_zone (by simp) _).left (booked_voice ..)

theorem left_pair (i p j q) : Left (fork i j) (voice (E:=E) i p ⋈ voice j q) :=
  ((voice_zone (by simp) _).joint (voice_zone (by simp) _)).left (booked_two ..)

variable {c : Console E V} [Oven V]

namespace Book

variable (b : Book c)
include b

omit [Oven V] in
theorem plot (p : Left s x) (q : Left s y) (r : Right s u) (t : Right s v) :
    Stove.Plotter snipS (c.rise (x ⋈ u)) (c.rise (x ⋈ v))
      (c.rise (y ⋈ u)) (c.rise (y ⋈ v)) :=
  b (listen_wide _) (listen_wide _) (tuneout s)
    p.play q.play p.zone q.zone ⟨rfl,p.booked⟩ ⟨rfl,q.booked⟩ r.play t.play r.zone t.zone

/-- On changing horizontal key, movement echoes that of horizontal alone. -/
theorem left (p : Left s x) (q : Left s y) (r : Right s u) :
    Echo snipS (c.rise (x ⋈ u)) (c.rise (y ⋈ u)) (c.rise x) (c.rise y) :=
  (b.plot p q r right_mute).col.trans
    ((Echo.near ((c.mute_right p.play).symm.weaken (by trop))
      ((c.mute_right q.play).symm.weaken (by trop)) (play_mod c p.play q.play)).symm)

/-- On changing vertical key, movement echoes that of vertical alone. -/
theorem right (p : Left s x) (r : Right s u) (t : Right s v) :
    Echo snipS (c.rise (x ⋈ u)) (c.rise (x ⋈ v)) (c.rise u) (c.rise v) :=
  (b.plot p left_mute r t).row.trans
    ((Echo.near ((c.mute_left r.play).symm.weaken (by trop))
      ((c.mute_left t.play).symm.weaken (by trop)) (play_mod c r.play t.play)).symm)

/-- Two-diagonal average cost decomposes. -/
theorem quad (p : Left s x) (q : Left s y) (r : Right s u) (t : Right s v) :
    (sqd c (x ⋈ u) (y ⋈ v)).val + (sqd c (y ⋈ u) (x ⋈ v)).val =ₐ[snipS.v]
      2 * ((sqd c x y).val + (sqd c u v).val) := by
  rw [sqd_comm c (y ⋈ u)]
  unfold sqd
  rtrop [(b.plot p q r t).diagonal, (b.left p q r).dsq, (b.right p r t).dsq]
