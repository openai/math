module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Flag.Share

/-!
# The strict-drop mesh estimate

The fast side has at least twice the aperture rate (a prime shift).
So we can compare simply D with 2D, gaining a full s-b of extra drop.

Suppose E and J share the D-triangles, E lowers there, and J shares even
2D-triangles with F which lowers there. To bound the intersection at ages
a in E and b in J, increase the triangle level v in steps of s-b. The
cap in J maps into the *previous* target triangle; in E this controls
successive losses.

At exact cap accuracy the upper bound is rate·D·a·s. Here we also pay
one cap error per step.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Flag
variable {α : Type*} [Lattice α] [OrderBot α] [Ranked α] [Flow α]
variable {β : Type*} [Lattice β] [OrderBot β] [Ranked β] [Flow β]

omit [Flow α] [Flow β] in
private lemma mesh_gap {f : α → β} (hf : Sends f)
    {x y z : α} {w : β} (xy : x ≤ y) (h : f x ≤ w) (k : f (y ⊓ z) ≤ w) :
    gap x z + (rk (f y) - rk w) ≤ gap y z := by
  have le : x ⊔ (y ⊓ z) ≤ y := sup_le xy inf_le_left
  have fw : f (x ⊔ (y ⊓ z)) ≤ w := by rw [hf.sup]; exact sup_le h k
  have eq := rk_sup_add_rk_inf x (y ⊓ z)
  rw [← inf_assoc,inf_eq_left.mpr xy] at eq
  unfold gap
  linarith [hf.delta le,rk_mono fw]

variable {D s a b err : ℝ}

private lemma double (E : Flag α) (pos : 0 < D) (b v) :
    E.cap D b v ≤ E.tri (2*D) ((v+b)/2) :=
  E.cap_le pos fun a _ a0 d0 ab _ len => E.into_tri (by positivity) a0 d0
    (by linarith [mul_le_mul_of_nonneg_left ab pos.le])

private lemma half (E : Flag α) (pos : 0 < D) (v) :
    E.tri (2*D) v ≤ E.tri D (2*v) :=
  E.cap_le (by positivity : 0 < 2*D) fun a _ a0 d0 _ _ len =>
    E.into_tri pos a0 d0 (by linarith [mul_nonneg pos.le a0])

variable {E J F : Flag α} {E' F' : Flag β} {f : α → β}
section
variable (l : E.Lowers f D s E') (m : F.Lowers f (2*D) s F')
  (ej : E.Share J D) (jf : J.Share F (2*D)) (other : F'.Share E' D)

include l m ej jf other

private lemma strict {v} {x : α}
    (age : J.At b x) (le : x ≤ E.tri D (v+(s-b))) :
    f x ≤ E'.tri D (v-s) := by
  rw [ej.tri] at le
  have h := (J.le_cap ej.pos le age).trans (double J ej.pos ..)
  rw [jf.tri] at h
  have k := ((l.map.toSends.mono h).trans (m.tri _)).trans (half F' ej.pos _)
  rwa [show 2 * ((v+(s-b)+b)/2 - s) = v-s by ring, other.tri] at k

variable (a0 : 0 ≤ a) (bs : b ≤ s)
  (acc : E.Accurate f D s a err) {y : α} (age : J.At b y)
include a0 bs acc age

private lemma step (v : ℝ) :
    gap (E.cap D a v) y + (rk (E.cap D a (v+(s-b)-s)) - err) ≤
    gap (E.cap D a (v+(s-b))) y + rk (E.cap D a (v-s)) := by
  have hit : f (E.cap D a (v+(s-b)) ⊓ y) ≤ E'.cap D a (v-s) := by
    apply E'.le_cap l.pos
    · exact strict l m ej jf other (age.of_le inf_le_right)
        (inf_le_left.trans (E.cap_tri l.pos ..))
    · exact (E'.at_cap l.pos a0 _).of_le
        ((l.map.toSends.mono inf_le_left).trans (l.cap a0 _))
  have le : v ≤ v+(s-b) := by linarith
  have h := mesh_gap l.map.toSends (E.cap_mono l.pos le_rfl le_rfl le) (l.cap a0 v) hit
  rw [sameArea l.pos l.rate a0 (v-s)]
  linarith [acc (v+(s-b))]

private lemma iter (n : ℕ) :
    rk (E.cap D a (n * (s-b)-s)) ≤ gap (E.cap D a (n * (s-b))) y + n * err := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_mul,add_zero,E.cap_nonpos l.pos a
      (sub_nonpos.mpr l.step), rk_bot]
    exact gap_nonneg ..
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith [step l m ej jf other a0 bs acc age (n * (s-b))]

/-- Bound at every duration. `y` can be the tail sum itself. -/
lemma mesh (n : ℕ) (high : a+s ≤ n * (s-b)) {d} (d0 : 0 ≤ d)
    (enough : d ≤ D * (n * (s-b)-a)) :
    rk (E.rect a d ⊓ y) ≤ E.rate * D * a * s + n * err := by
  refine (rk_mono (inf_le_inf_right y (E.into l.pos a0 d0 le_rfl enough))).trans ?_
  have h := iter l m ej jf other a0 bs acc age n
  unfold gap at h
  linarith [E.rank_drop l.pos a0 l.step high]

end

/-- Conversely the caps give a lower bound, plus residual gaps. -/
lemma Share.cap_bill (h : E.Share J D) (a0 : 0 ≤ a) (b0 : 0 ≤ b) {x y : α}
    (xle : E.rect a (D*(a+b)) ≤ x) (yle : J.rect b (D*(a+b)) ≤ y) :
    E.rate * D * a * b + gap (E.tri D (a+b)) (x ⊔ y) +
      gap (x ⊓ y) (E.tri D (a+b)) ≤ rk (x ⊓ y) := by
  have p := h.pos
  have ab := add_nonneg a0 b0
  have dur := mul_nonneg p.le ab
  let u := E.cap D a (a+b)
  let v := J.cap D b (a+b)
  let z := E.tri D (a+b)
  have ux : u ≤ x := ((E.at_cap p a0 _).bound dur (E.killed_cap p a ab)).trans xle
  have vy : v ≤ y := ((J.at_cap p b0 _).bound dur (J.killed_cap p b ab)).trans yle
  have uz : u ≤ z := E.cap_tri p ..
  have vz : v ≤ z := (J.cap_tri p ..).trans_eq (h.tri _).symm
  have miss : u ⊔ v ≤ z ⊓ (x ⊔ y) := le_inf (sup_le uz vz) (sup_le_sup ux vy)
  have lost : u ⊓ v ≤ (x ⊓ y) ⊓ z := le_inf (inf_le_inf ux vy) (inf_le_left.trans uz)
  have sum : rk u + rk v = rk z + E.rate * D * a * b := by
    dsimp [u,v,z]
    rw [E.rank_cap_high p a0 (le_add_of_nonneg_right b0),
        J.rank_cap_high p b0 (le_add_of_nonneg_left a0),
        E.rank_tri p ab,h.rate]
    ring
  unfold gap
  linarith [rk_mono miss,rk_mono lost,rk_sup_add_rk_inf u v]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Flag
