module
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Nat.Find

/-!
# Finite orbits in a triangulation of positive curvature

Let `r` rotate a dart about its vertex and let `s` reverse the dart across its edge.
If each vertex has valence dividing 10 and each edge has at least one endpoint of
valence dividing 5, then every orbit of these permutations is finite. The triangle
condition is `(r ∘ s)^[3] = id`, so the result also covers faces with coincident corners.

Give vertices of valence dividing 5 radius 3, and give all other vertices radius 8.
Measure the length of an edge by the sum of its endpoint radii. To bound distances
to a fixed vertex, assign each vertex height equal to minus its distance from that vertex.

Consider an edge on a shortest path toward the fixed vertex. Its flank vertices are
the opposite corners of the two incident triangles. From the sum of their heights
subtract twice the height interpolated at the point where the endpoint disks touch.
This potential is bounded along the path. At a vertex of radius 3 it strictly decreases.
At a vertex of radius 8 it can increase by at most 4, but strictly decreases overall
within three edges. When a vertex of radius 8 is followed by two vertices of radius 3,
there are two shortest paths across a pair of triangles. Summing their potential drops
gives the required decrease (`Height.diamond`, `Height.center_drop`).

The potential bound and uniform decrease give a diameter bound of 2211. Since all
balls of bounded radius are finite, so is the orbit.
-/

noncomputable section
namespace OAI.Geometry.DiscreteCurvature
namespace Triangulation

open Function
open scoped Classical

class Surface (D : Type*) where
  r : D → D
  s : D → D
  rotate_ten : ∀ x, r^[10] x = x
  edge_involution : Involutive s
  triangle : ∀ x, (r ∘ s)^[3] x = x
  no_adjacent_centers : ∀ x, r^[5] x = x ∨ r^[5] (s x) = s x

open Surface
variable {D : Type*} [Surface D] {x y z : D}

/-- Valence-five dart (or divisor). Other darts are called centers. -/
def Normal (x : D) : Prop := r^[5] x = x

lemma across (h : ¬Normal x) : Normal (s x) := (no_adjacent_centers x).resolve_left h

/-- Darts based at same vertex. -/
def SameVertex (x y : D) : Prop := ∃ n, r^[n] x = y

lemma SameVertex.refl (x : D) : SameVertex x x := ⟨0, rfl⟩

lemma SameVertex.trans : SameVertex x y → SameVertex y z → SameVertex x z := by
  rintro ⟨i, rfl⟩ ⟨j, rfl⟩
  exact ⟨j+i, iterate_add_apply ..⟩

lemma SameVertex.index {p : ℕ} (h : SameVertex x y) (hp : 0 < p) (hx : r^[p] x = x) :
    ∃ i < p, r^[i] x = y := by
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  by_contra! hb
  have e := Nat.find_spec h
  rw [←Nat.sub_add_cancel hb, iterate_add_apply, hx] at e
  have := Nat.find_min' h e
  omega

lemma SameVertex.symm (h : SameVertex x y) : SameVertex y x := by
  obtain ⟨i, hi, rfl⟩ := h.index (by decide) (rotate_ten x)
  refine ⟨10-i, ?_⟩
  rw [← iterate_add_apply, Nat.sub_add_cancel hi.le, rotate_ten]

lemma SameVertex.normal (h : SameVertex x y) : Normal x → Normal y := by
  obtain ⟨i, rfl⟩ := h
  intro hx
  unfold Normal at *
  rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, hx]

/-- Disk radii for edge lengths; an edge costs the sum of endpoint radii. -/
def rad (x : D) : ℤ := if Normal x then 3 else 8

lemma SameVertex.rad_eq (h : SameVertex x y) : rad x = rad y := by
  simp [rad, show Normal x ↔ Normal y from ⟨h.normal, h.symm.normal⟩]

lemma rad_pos (x : D) : 0 < rad x := by unfold rad; split <;> decide

lemma rad_small (x : D) : rad x + rad (s x) ≤ 11 := by
  have : Normal x ∨ Normal (s x) := no_adjacent_centers x
  unfold rad
  split <;> split <;> first | decide | tauto

lemma Normal.rad_eq (h : Normal x) : rad x = 3 := ite_eq_left h
lemma rad_center (h : ¬Normal x) : rad x = 8 := ite_eq_right h

def l (x : D) : D := r^[9] x

lemma lr (x : D) : l (r x) = x := rotate_ten x
lemma rl (x : D) : r (l x) = x := rotate_ten x

/-- Third side of triangle on x and r x. -/
lemma third (x : D) : s (l (s x)) = r (s (r x)) := by
  have h := triangle (s x)
  change r (s (r (s (r (s (s x)))))) = _ at h
  rw [edge_involution] at h
  have h' := congrArg (s ∘ l) h.symm
  rw [Function.comp_apply, Function.comp_apply, lr, edge_involution] at h'
  exact h'

def Adj (x y : D) : Prop := r x = y ∨ r y = x
lemma Adj.symm (h : Adj x y) : Adj y x := Or.symm h

lemma Adj.same (h : Adj x y) : SameVertex x y := by
  rcases h with rfl|rfl
  · exact ⟨1, rfl⟩
  · exact SameVertex.symm ⟨1, rfl⟩

lemma Adj.close (h : Adj x y) : ∃ z, Adj (s x) z ∧ Adj (s y) (s z) := by
  rcases h with rfl|rfl
  · exact ⟨_, .inr (rl _), .inl (third x).symm⟩
  · exact ⟨_, .inl (third y).symm, .inr (by rw [edge_involution, rl])⟩

structure Height (D : Type*) [Surface D] where
  f : D → ℤ
  eq : ∀ {x y}, SameVertex x y → f x = f y
  lip : ∀ x, f (s x) ≤ f x + (rad x + rad (s x))

namespace Height

variable (h : Height D)

/-- Uphill (outgoing) and downhill (incoming) tight darts. -/
def Up (x : D) : Prop := h.f (s x) = h.f x + (rad x + rad (s x))
def Down (x : D) : Prop := h.f (s x) = h.f x - (rad x + rad (s x))

lemma reverse (hup : h.Up x) : h.Down (s x) := by
  unfold Up Down at *
  rw [edge_involution, hup]
  omega

/-- Altitude of neighbor. -/
def neighborHeight (x : D) : ℤ := h.f (s x)

/-- Sum of two flank altitudes. -/
def flankSum (x : D) : ℤ := h.neighborHeight (r x) + h.neighborHeight (l x)

lemma flankSum_across (x : D) : h.flankSum (s x) = h.flankSum x := by
  have e (y : D) : h.neighborHeight (l (s y)) = h.neighborHeight (r y) := by
    unfold neighborHeight
    rw [third]
    exact h.eq (SameVertex.symm ⟨1, rfl⟩)
  unfold flankSum
  rw [e, ←e (s x), edge_involution]
  exact add_comm ..

/-- Outgoing potential, and the same potential viewed from its other end. -/
def outgoing (x : D) : ℤ := h.flankSum x - 2 * (h.f x + rad x)
def incoming (x : D) : ℤ := h.flankSum x - 2 * (h.f x - rad x)

lemma transport (hx : h.Up x) : h.incoming (s x) = h.outgoing x := by
  unfold Up incoming outgoing at *
  rw [h.flankSum_across]
  omega

lemma lateral (e : Adj x y) :
    h.neighborHeight y - h.neighborHeight x ≤ rad (s x) + rad (s y) ∧ rad (s x) + rad (s y) ≤ 11 := by
  obtain ⟨z, hx, hy⟩ := e.close
  unfold neighborHeight
  rw [h.eq hx.same, h.eq hy.same, hx.same.rad_eq, hy.same.rad_eq]
  refine ⟨?_, rad_small z⟩
  have := h.lip z
  omega

def Apart (x y : D) : Prop := x ≠ y ∧ ¬Adj x y
lemma Apart.symm (p : Apart x y) : Apart y x := ⟨Ne.symm p.1, fun e ↦ p.2 e.symm⟩

lemma apart (hx : h.Down x) (hy : h.Up y) : Apart x y := by
  have := rad_pos x
  unfold Down Up at *
  constructor
  · rintro rfl
    have := rad_pos (s x)
    omega
  · intro e
    have l := (h.lateral e).1
    unfold neighborHeight at l
    rw [h.eq e.same.symm, e.same.rad_eq.symm] at hy
    omega

lemma Apart.shorten {k : ℕ} (p : Apart x y) (e : r^[k] x = y) :
    ∃ i, i + 2 = k ∧ r^[i] (r x) = l y := by
  match k with
  | 0 => exact (p.1 e).elim
  | 1 => exact (p.2 (.inl e)).elim
  | i+2 =>
    refine ⟨i, rfl, ?_⟩
    rw [← e, iterate_succ_apply', lr]
    rfl

/-- Flanks of an isolated position versus block of one or two positions
separated from it on both sides. -/
lemma gaps {p : ℕ} (hp : 0 < p) (hper : r^[p] x = x) (hs : SameVertex x y)
    (hy : Apart x y) (hz : Apart x z) (t : ℕ) (ht : t ≤ 1) (he : r^[t] y = z) :
    ∃ i j, i + j + t + 4 = p ∧ r^[i] (r x) = l y ∧ r^[j] (r z) = l x := by
  obtain ⟨k, hk, e⟩ := hs.index hp hper
  have e' : r^[p - (t + k)] z = x := by
    rw [← he, ← e, ← iterate_add_apply _ t, ← iterate_add_apply,
      Nat.sub_add_cancel (by omega), hper]
  obtain ⟨i, hi, u⟩ := hy.shorten e
  obtain ⟨j, hj, v⟩ := hz.symm.shorten e'
  exact ⟨i, j, by omega, u, v⟩

/-- At a normal, one flank stays fixed and the other moves one step. -/
lemma normal_flanks (hn : Normal x) (hs : SameVertex x y) (p : Apart x y) :
    (∃ z, Adj x z ∧ Adj y z) ∧
    (∃ a b, Adj x a ∧ Adj y b ∧ Adj a b ∧ h.flankSum y - h.flankSum x = h.neighborHeight b - h.neighborHeight a) := by
  obtain ⟨i, j, k, e, e'⟩ := gaps (by decide) hn hs p p 0 (by decide) rfl
  have ar (w : D) : Adj w (r w) := .inl rfl
  have al (w : D) : Adj w (l w) := .inr (rl w)
  rcases (by omega : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · change r x = l y at e
    refine ⟨⟨_, ar _, e.symm ▸ al y⟩, _, _, al _, ar _, .inr e', ?_⟩
    unfold flankSum
    rw [e]
    omega
  · change r y = l x at e'
    refine ⟨⟨_, al _, e' ▸ ar y⟩, _, _, ar _, al _, .inl e, ?_⟩
    unfold flankSum
    rw [e']
    omega

/-- At a normal the potential drops. It drops especially much if both
neighbors along the path are centers. -/
lemma normal_turn (hn : Normal x) (hs : SameVertex x y) (hx : h.Down x) (hy : h.Up y) :
    h.outgoing y ≤ h.incoming x - 1 ∧
    (¬Normal (s x) → ¬Normal (s y) → h.outgoing y ≤ h.incoming x - 6) := by
  obtain ⟨a, b, e, e', f, hG⟩ := (h.normal_flanks hn hs (h.apart hx hy)).2
  have lat := h.lateral f
  unfold incoming outgoing
  rw [← h.eq hs, ← hs.rad_eq, hn.rad_eq]
  refine ⟨by omega, fun cx cy ↦ ?_⟩
  have := (h.lateral e).2
  have := (h.lateral e').2
  have := rad_center cx
  have := rad_center cy
  omega

/-- Merge two adjacent incoming normals at a normal. -/
lemma merge (hn : Normal x) (hx : h.Up x) (hs : SameVertex x y)
    (hy : h.Down y) (hz : h.Down z) (ny : Normal (s y)) (nz : Normal (s z)) (e : Adj y z) :
    h.outgoing x = h.incoming y + h.incoming z - 6 := by
  wlog he : r y = z generalizing y z
  · rw [add_comm]
    exact this (hs.trans e.same) hz hy nz ny e.symm (e.resolve_left he)
  obtain ⟨i, j, k, u, v⟩ := gaps (by decide) hn hs
    (h.apart hy hx).symm (h.apart hz hx).symm 1 (by decide) he
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega

  change r x = l y at u
  change r z = l x at v
  unfold Down at hy hz
  rw [ny.rad_eq] at hy
  rw [nz.rad_eq] at hz
  unfold incoming outgoing flankSum neighborHeight
  have hel : l z = y := he ▸ lr y
  rw [he, hel, u, v, hy, hz]
  have := h.eq hs
  have := h.eq e.same
  have := hs.rad_eq
  have := e.same.rad_eq
  have := hn.rad_eq
  omega

/-- In a center link every step costs 6 by nonadjacency of centers. -/
lemma around (c : ¬Normal x) {k : ℕ} (e : r^[k] x = y) :
    -6 * k ≤ h.neighborHeight y - h.neighborHeight x ∧ h.neighborHeight y - h.neighborHeight x ≤ 6 * k := by
  induction k generalizing y with
  | zero =>
    change x = y at e
    subst y
    omega
  | succ k ih =>
    let z := r^[k] x
    have wz : SameVertex x z := ⟨k, rfl⟩
    have wy : SameVertex x y := ⟨_, e⟩
    have az := (across (mt wz.symm.normal c)).rad_eq
    have ay := (across (mt wy.symm.normal c)).rad_eq
    have a : Adj z y := .inl ((iterate_succ_apply' ..).symm.trans e)
    have := (h.lateral a).1
    have := (h.lateral a.symm).1
    have := ih (y := z) rfl
    omega

lemma center_flanks (c : ¬Normal x) (hs : SameVertex x y) (hx : h.Down x)
    (hy : h.Up y) (hz : h.Up z) (t : ℕ) (ht : t ≤ 1) (he : r^[t] y = z) :
    h.neighborHeight (l y) + h.neighborHeight (r z) ≤ h.flankSum x + 6 * (6 - t) := by
  obtain ⟨i, j, k, u, v⟩ := gaps (by decide) (rotate_ten x) hs (h.apart hx hy) (h.apart hx hz) t ht he
  have ux : SameVertex x (r x) := ⟨1, rfl⟩
  have uz : SameVertex x (r z) := (hs.trans ⟨_, he⟩).trans ⟨1, rfl⟩

  have := (h.around (mt ux.symm.normal c) u).2
  have := (h.around (mt uz.symm.normal c) v).1
  unfold flankSum
  omega

lemma center_turn (c : ¬Normal x) (hs : SameVertex x y) (hx : h.Down x) (hy : h.Up y) :
    h.outgoing y ≤ h.incoming x + 4 := by
  have a := h.center_flanks c hs hx hy hy 0 (by decide) rfl
  unfold incoming outgoing
  rw [← h.eq hs, ← hs.rad_eq, rad_center c]
  unfold flankSum at *
  omega

/-- Even when splitting at a center we have the same potential bound. -/
lemma center_split (c : ¬Normal x) (hs : SameVertex x y) (hx : h.Down x)
    (hy : h.Up y) (hz : h.Up z) (e : Adj y z) :
    h.outgoing y + h.outgoing z ≤ h.incoming x + 4 := by
  wlog he : r y = z generalizing y z
  · rw [add_comm]
    exact this (hs.trans e.same) hz hy e.symm (e.resolve_left he)
  have a := h.center_flanks c hs hx hy hz 1 (by decide) he
  have hel : l z = y := he ▸ lr y
  unfold incoming outgoing flankSum neighborHeight at *
  unfold Up at hy hz
  rw [he, hel, hy, hz]
  have := rad_small y
  have := rad_small z
  have := h.eq hs
  have := h.eq e.same
  have := hs.rad_eq
  have := e.same.rad_eq
  have := rad_center c
  omega

/-- A path of two uphill edges starting at a center has an alternate uphill
route with the same endpoints. It passes through a common flank vertex. -/
lemma diamond (c : ¬Normal x) (hx : h.Up x) (hs : SameVertex (s x) y) (hy : h.Up y) :
    ∃ a b, Adj x a ∧ SameVertex (s a) b ∧ Adj (s y) (s b) ∧ h.Up a ∧ h.Up b := by
  have n := across c
  obtain ⟨z, u, v⟩ := (h.normal_flanks n hs (h.apart (h.reverse hx) hy)).1
  obtain ⟨a, e, f⟩ := u.close
  rw [edge_involution] at e
  obtain ⟨b, hb, i⟩ := v.symm.close
  have t := f.same.symm.trans hb.same
  refine ⟨a, b, e, t, i, ?_⟩
  have n' := across (mt e.same.symm.normal c)
  -- The other route has the same length.
  unfold Up at *
  have := h.eq e.same
  have := h.eq i.same
  have := h.eq hs
  have := h.eq t
  have := e.same.rad_eq
  have := i.same.rad_eq
  have := hs.rad_eq
  have := t.rad_eq
  have := n.rad_eq
  have := n'.rad_eq
  have := h.lip a
  have := h.lip b
  omega

/-- At a center we might not get a drop, but we do within three turns. -/
lemma center_drop {w : D} (c : ¬Normal x) (hx : h.Down x)
    (p : SameVertex x y) (hy : h.Up y)
    (q : SameVertex (s y) z) (hz : h.Up z)
    (u : SameVertex (s z) w) (hw : h.Up w) :
    h.outgoing z < h.incoming x ∨ h.outgoing w < h.incoming x := by
  have cy := mt p.symm.normal c
  have turn := h.normal_turn (across cy) q (h.reverse hy) hz
  rw [h.transport hy, edge_involution] at turn
  by_cases n : Normal (s z)
  · -- Split, turn down both branches, merge.
    obtain ⟨a, b, e, t, i, ha, hb⟩ := h.diamond cy hy q hz
    have na := across (mt e.same.symm.normal cy)
    have turn' := (h.normal_turn na t (h.reverse ha) hb).1
    rw [h.transport ha] at turn'
    have bound := h.center_split c p hx hy ha e
    have m := h.merge (u.normal n) hw u.symm (h.reverse hz) (h.reverse hb)
      (by rw [edge_involution]; exact q.normal (across cy)) (by rw [edge_involution]; exact t.normal na) i
    rw [h.transport hz, h.transport hb] at m
    omega
  · -- Two centers two steps apart give a big drop directly.
    have := turn.2 cy n
    have := h.center_turn c p hx hy
    omega

lemma step (x : D) : h.f (s x) ≤ h.f x + 11 := by
  have := h.lip x
  have := rad_small x
  omega

lemma bounded (x : D) : -44 ≤ h.outgoing x ∧ h.outgoing x ≤ 22 := by
  have b (y : D) (e : SameVertex x y) : h.f x - 11 ≤ h.neighborHeight y ∧ h.neighborHeight y ≤ h.f x + 11 := by
    have t := h.step (s y)
    rw [edge_involution] at t
    unfold neighborHeight
    rw [h.eq e]
    have := h.step y
    omega
  have := b (r x) ⟨1, rfl⟩
  have := b (l x) ⟨9, rfl⟩
  have := rad_small x
  have := rad_pos x
  have := rad_pos (s x)
  unfold outgoing flankSum
  omega

def Climbs : Prop := ∀ x, h.f x < 0 → ∃ y, SameVertex x y ∧ h.Up y

lemma drop (c : h.Climbs) (hx : h.Up x) (deep : h.f x < -33) :
    ∃ y, h.Up y ∧ h.outgoing y < h.outgoing x ∧ h.f y ≤ h.f x + 33 := by
  have := h.step x
  have := h.transport hx
  obtain ⟨y, p, hy⟩ := c (s x) (by omega)
  have := h.eq p
  by_cases n : Normal (s x)
  · have := (h.normal_turn n p (h.reverse hx) hy).1
    exact ⟨y, hy, by omega⟩
  · have := h.step y
    obtain ⟨z, q, hz⟩ := c (s y) (by omega)
    have := h.eq q
    have := h.step z

    obtain ⟨w, u, hw⟩ := c (s z) (by omega)
    have := h.eq u
    rcases h.center_drop n (h.reverse hx) p hy q hz u hw with a|a
    · exact ⟨z, hz, by omega⟩
    · exact ⟨w, hw, by omega⟩

/-- A bounded potential with strict drops bounds the depth. -/
lemma depth (c : h.Climbs) (x : D) : -2211 ≤ h.f x := by
  have aux (n : ℕ) (y : D) (hy : h.Up y) (b : h.outgoing y < -44 + n) :
      -33 * n ≤ h.f y := by
    induction n generalizing y with
    | zero => have := h.bounded y; omega
    | succ n ih =>
      by_cases d : h.f y < -33
      · obtain ⟨z, hz, hheight, hdrop⟩ := h.drop c hy d
        have := ih z hz (by omega)
        omega
      · omega
  by_cases d : h.f x < 0
  · obtain ⟨y, p, hy⟩ := c x d
    rw [h.eq p]
    exact aux 67 y hy (by have := h.bounded y; omega)
  · omega

end Height

/-! Now apply the depth bound to negative distance from the root. -/

def cost (x : D) : ℕ := (rad x + rad (s x)).toNat
lemma cost_pos (x : D) : 0 < cost x := by
  have := rad_pos x
  have := rad_pos (s x)
  unfold cost
  omega

inductive Walk (a : D) : D → ℕ → Prop where
  | base {x : D} : SameVertex x a → Walk a x 0
  | step {x y : D} {n : ℕ} : SameVertex x y → Walk a (s y) n → Walk a x (cost y + n)

variable {a : D} {n : ℕ}

lemma Walk.turn (e : SameVertex x y) (w : Walk a y n) : Walk a x n := by
  cases w with
  | base t => exact .base (e.trans t)
  | step t p => exact .step (e.trans t) p

def Reach (a x : D) := ∃ n, Walk a x n

lemma Reach.across (h : Reach a x) : Reach a (s x) := by
  obtain ⟨n, w⟩ := h
  exact ⟨_, Walk.step (n := n) (.refl _) (by rw [edge_involution]; exact w)⟩

def length (a x : D) : ℕ := if h : Reach a x then Nat.find h else 0

lemma shortest (h : Reach a x) : Walk a x (length a x) := by
  rw [length, dite_eq_left h]
  exact Nat.find_spec _

lemma least (p : Walk a x n) : length a x ≤ n := by
  rw [length, dite_eq_left (show Reach a x from ⟨_, p⟩)]
  exact Nat.find_min' _ p

lemma Reach.turn (e : SameVertex x y) (h : Reach a y) : Reach a x := by
  obtain ⟨_, w⟩ := h
  exact ⟨_, w.turn e⟩

lemma length_turn (e : SameVertex x y) : length a x = length a y := by
  by_cases h : Reach a y
  · exact le_antisymm (least ((shortest h).turn e)) (least ((shortest (h.turn e)).turn e.symm))
  · simp [length, h, mt (Reach.turn e.symm) h]

def altitude (a : D) : Height D where
  f x := -length a x
  eq e := by rw [length_turn e]
  lip x := by
    have := rad_pos x
    have := rad_pos (s x)
    by_cases h : Reach a x
    · have b := least (Walk.step (.refl x) (shortest h.across))
      unfold cost at b
      omega
    · have : length a x = 0 := dite_eq_right h
      omega

lemma climbs (a : D) : (altitude a).Climbs := by
  intro x h
  change -(length a x : ℤ) < 0 at h
  have hx : Reach a x := by
    by_contra t
    rw [length, dite_eq_right t] at h
    omega
  have w := shortest hx
  generalize e : length a x = n at w
  cases w with
  | base => omega
  | @step _ y m p w =>
    refine ⟨y, p, le_antisymm ((altitude a).lip y) ?_⟩
    have := least w
    change -(length a y : ℤ) + _ ≤ -(length a (s y) : ℤ)
    rw [← length_turn p]
    unfold cost at e
    omega

lemma finite_vertex (y : D) : Set.Finite {x | SameVertex x y} := by
  apply (Set.finite_range (fun i : Fin 10 ↦ r^[i.val] y)).subset
  intro x (h : SameVertex x y)
  obtain ⟨i, hi, e⟩ := h.symm.index (by decide) (rotate_ten y)
  exact ⟨⟨i, hi⟩, e⟩

lemma finite_ball (a : D) (n : ℕ) : Set.Finite {x | ∃ m < n, Walk a x m} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ((finite_vertex a).union (ih.biUnion (fun z _ ↦ finite_vertex (s z)))).subset ?_
    rintro x ⟨m, hm, w⟩
    cases w with
    | base e => exact Or.inl e
    | @step _ y k e w =>
      have hk : k < n := by have := cost_pos y; omega
      right
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨s y, ⟨_, hk, w⟩, by rw [edge_involution]; exact e⟩

theorem finite_reachable (a : D) :
    Set.Finite {x | Relation.ReflTransGen (fun x y ↦ y = r x ∨ y = s x) a x} := by
  apply (finite_ball a 2212).subset
  intro x p
  have h : Reach a x := by
    change Relation.ReflTransGen _ a x at p
    induction p with
    | refl => exact ⟨_, .base (.refl _)⟩
    | tail _ e ih =>
      rcases e with rfl | rfl
      · exact ih.turn (SameVertex.symm ⟨1, rfl⟩)
      · exact ih.across
  have bound := Height.depth _ (climbs a) x
  change _ ≤ -(length a x : ℤ) at bound
  exact ⟨_, by omega, shortest h⟩

end Triangulation

/-- The finite surface argument, on orbits of darts directly.
Here `r` is a turn, `s` crosses an edge. -/
public theorem finite_orbit {α : Type*} (r s : α → α) (hr : ∀ x, r^[10] x = x)
    (hs : Function.Involutive s) (htri : ∀ x, (r ∘ s)^[3] x = x)
    (hsep : ∀ x, r^[5] x = x ∨ r^[5] (s x) = s x) :
    ∀ x : α, Set.Finite { y | Relation.ReflTransGen (fun x y => y = r x ∨ y = s x) x y } :=
  @Triangulation.finite_reachable α ⟨r, s, hr, hs, htri, hsep⟩

end OAI.Geometry.DiscreteCurvature
