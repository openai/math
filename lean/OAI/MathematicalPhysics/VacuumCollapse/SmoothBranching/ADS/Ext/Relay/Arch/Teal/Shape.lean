module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Venue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Probe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Shape of the arch exposures

ADS rgeo. This is the geometry underlying the arch contact test.
We read off the dust (clearance) from chart labels. At an edge to
be used for an exposure, dust is close to zero; this places us
near one of two label faces. We locate which of the three beams can
contribute an edge to the extent it is not overlaid by another.

This file includes the meridian angle tests. When edges meet,
subject to a simple priority rule (`Lead`), rays cross with controlled
sign. We get positive slopes for the dust. The quantitative estimates
allow tests whose projected velocities are slightly varied from the
reference rays, e.g., actual pencil velocities or trial velocities
that also point into the beam.

Later we use this low geometry to handle exposures and movement
using sleeves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Teal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Probe KArith
open Ultra Set ZoomCalc AxK Geod DSL
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast

variable [Request] [Design] [Block] [Zoom]

/-- Data and properties of the fixed arch. -/
structure Frame (f : Forge K) where
  dw : ℝ
  C : K
  E : K
  strung : f.Strung dw C E
  usable : ∀ i b, f.Usable dw C E i b
  tickets : f.Tickets dw C E
  fold_bound (i) {x} : 2.9 ≤ srad x → f.S ∈ Ioc 0 1 → ∀ v,
    size (difZ (f.folds i) x v) ≤ 4 * size v / f.S

variable {f : Forge K}

/-- Margin for claiming solid cover. This is much wider than the arch
recess width, also on the earlier day (see `Exhibit.price`). -/
def margin (f : Forge K) := f.d ^ s 630

/-- A read in the chart under an eligible metric. -/
structure Pose (F : Frame f) (i : Beam) (g : Background K) (x : K4) (a : Coord K) : Prop where
  season : f.Season F.C F.E g
  reads : f.reads i g x a

/-- A read near either label face, on which the clearance
is not subject to end tapering. -/
structure Edge (F : Frame f) (i : Beam) (g : Background K) (x : K4) (a : Coord K)
    : Prop extends Pose F i g x a where
  board : a.2 ∈ f.board
  thin : |f.dust i g x| ≤ 2 * margin f

namespace Frame
variable (F : Frame f)
include F

theorem tiny : f.Tiny F.dw := F.strung.toTiny

theorem small : 0 < f.d ∧ f.d ≤ 0.5 := F.tiny.dialSeed

end Frame

/-- Slot interval arithmetic on K scalars for a frame,
unfolding a few names for powers. -/
scoped syntax &"teal " term:max (" [" term,* "]")? : tactic
macro_rules
| `(tactic| teal $F $[[$hs,*]]?) =>
  `(tactic| rodprobe +scalar
    (unfold := [Forge.w, Forge.gap, Forge.δ, Forge.tip, Forge.toe,
        Forge.range, Forge.breadth, margin])
    (Frame.small $F) $[[$hs,*]]?)

open Green (card)

namespace Frame
variable (F : Frame f)
include F

theorem margin_pos : 0 < margin f := by teal F

/-! ### Time intervals -/

theorem card_board : card f 1 ⊆ f.board :=
  F.strung.card_mono (by karith : (1:K) ≤ 1.4)

theorem near_board {x y : K} (hx : x ∈ card f 1)
    (hy : |y - x| ≤ 0.1 * f.toe) : y ∈ f.board := by
  have q := abs_le.mp hy
  constructor
  · karith [F.strung.toe_pos, hx.1, q.1]
  · karith [F.strung.toe_pos, hx.2, q.2]

theorem apron {a : Coord K} (ht : a.2 ∈ f.board)
    (h : |a.1 2| ≤ 10 * f.w) : f.apron a :=
  ⟨by teal F [h], F.strung.card_mono (by karith : (1.4:K) ≤ 5/2) ht⟩

/-! ### Border

On either half (positive or negative label), the border has the
sign of the corresponding linear face-depth and its magnitude
dominates the latter.
-/

private theorem border_half {u v : K} (hu : f.w ≤ u) :
    v ∈ Icc (min 0 (u*v/f.w)) (max 0 (u*v/f.w)) := by
  rcases le_total v 0 with h | h
  · exact ⟨min_le_of_right_le ((div_le_iff₀ F.strung.w_pos).mpr (by karith [hu * h])),
      le_max_of_le_left h⟩
  · exact ⟨min_le_of_left_le h,
      le_max_of_le_right ((le_div_iff₀ F.strung.w_pos).mpr (by karith [hu * h]))⟩

private theorem border_compare (i : Beam) {z : K} (hz : 0 ≤ z) :
    f.w - z ∈ Icc (min 0 (f.border i z)) (max 0 (f.border i z)) :=
  F.border_half (by karith [hz, (F.strung.bottom i.copy).2])

private theorem border_compare_lower (i : Beam) {z : K} (hz : z ≤ 0) :
    z - f.bottom i.copy ∈ Icc (min 0 (f.border i z)) (max 0 (f.border i z)) := by
  rw [Forge.border, mul_comm]
  exact F.border_half (by karith [hz])

variable {i : Beam} {g : Background K} {x : K4} {a : Coord K}

theorem border_bounds {z : K} (h : -f.w ≤ f.border i z) : |z| ≤ 3*f.w := by
  rcases le_total 0 z with hz | hz
  · teal F [h, hz, (F.border_compare i hz).1]
  · teal F [h, hz, (F.strung.bottom i.copy).1, (F.border_compare_lower i hz).1]

theorem pose (hg : f.Season F.C F.E g) (h : -f.w ≤ f.dust i g x) :
    ∃ a, Pose F i g x a := by
  obtain ⟨a, ha, -⟩ := (F.tickets.plain hg).off_min F.tiny (le_trans (by teal F) h)
  exact ⟨a, hg, ha⟩

end Frame

variable {F : Frame f} {i : Beam} {g : Background K} {x : K4} {a : Coord K}

namespace Pose
variable (P : Pose F i g x a)
include P

theorem runs : f.runs a := P.reads.1

theorem span : a.2 ∈ f.span := F.strung.runway_span P.runs.2

theorem breadth : |a.1 2| ≤ f.breadth := by teal F [P.runs.1]

theorem needle : f.Needle i.copy (a.1 2) a.2 :=
  F.strung.needle P.breadth P.span

theorem flight : f.Flight i.copy i.south g a :=
  (F.usable ..).flight P.season P.runs

theorem plain : f.Plain i g := F.tickets.plain P.season

theorem merid :
    HolAt (f.folds i) x ∧
    size (f.folds i x - f.lineSpot i.copy (a.1 2) a.2) ≤ f.d^s 647 ∧
    size (difZ (f.folds i) x (f.lineVelAt i g a) - f.lineVel i.copy (a.1 2) a.2) ≤
      f.d^s 647 := by
  rw [← P.reads.2]
  exact P.plain.merid P.runs

theorem compare {j g' b} (Q : Pose F j g' x b) :
    i.south = j.south ∧ f.Skew i.copy j.copy (a.1 2) (b.1 2) a.2 b.2 :=
  F.tickets.compare P.season Q.season P.reads Q.reads

end Pose

/-! ### Clearance equals border -/

theorem Pose.dust_eq (P : Pose F i g x a) (ht : a.2 ∈ f.board)
    (h : -f.w ≤ f.dust i g x ∨ -f.w ≤ f.border i (a.1 2)) :
    f.dust i g x = f.border i (a.1 2) := by
  rcases h with h | h
  · exact P.plain.frame F.tiny P.reads ht (le_trans (by teal F) h)
  · exact P.plain.depth F.tiny P.reads ht (le_trans (by teal F) h)

namespace Edge
variable (P : Edge F i g x a)
include P

theorem alive : -f.w ≤ f.dust i g x := by teal F [P.thin]

theorem border_eq : f.border i (a.1 2) = f.dust i g x :=
  (P.dust_eq P.board (.inl P.alive)).symm

theorem near : |a.1 2| ≤ 3*f.w :=
  F.border_bounds (P.border_eq ▸ P.alive)

theorem apron : f.apron a :=
  F.apron P.board (by teal F [P.near])

theorem upper (h : 0 ≤ a.1 2) : |f.w - a.1 2| ≤ 2 * margin f := by
  have q := F.border_compare i h
  rw [P.border_eq] at q
  teal F [q, P.thin]

theorem lower (h : a.1 2 ≤ 0) : |a.1 2 - f.bottom i.copy| ≤ 2 * margin f := by
  have q := F.border_compare_lower i h
  rw [P.border_eq] at q
  teal F [q, P.thin]

theorem upper_far (h : 0 ≤ a.1 2) : 0.99 * f.w ≤ a.1 2 := by
  teal F [P.upper h]

theorem lower_far (h : a.1 2 ≤ 0) : a.1 2 ≤ -0.99 * f.w := by
  teal F [P.lower h, (F.strung.bottom i.copy).2]

theorem outer : 0.99 * f.w ≤ |a.1 2| := by
  rcases le_total 0 (a.1 2) with h | h
  · exact (P.upper_far h).trans (le_abs_self _)
  · rw [abs_of_nonpos h]
    karith [P.lower_far h]

end Edge

/-! ### Against a slot not already owning a deep lease. -/
namespace Edge
variable (P : Edge F i g x a)
include P

section
variable {j : Beam} {g' : Background K} {b : Coord K} (Q : Pose F j g' x b)
include Q

theorem alongside (h : 0 ≤ a.1 2) : 0 ≤ b.1 2 := by
  teal F [P.upper_far h, (P.compare Q).2.dist]

/-- At the upper edge of P, the label of Q cannot be significantly
lower: otherwise it is well inside Q. And when the *other* beam
is A, we cannot be at P's lower edge (it's well inside A). -/
theorem not_inside (ht : b.2 ∈ f.board) (hq : f.dust j g' x ≤ 2 * margin f) :
    (0 ≤ a.1 2 → a.1 2 ≤ b.1 2 + f.gap) ∧
      (i.copy ≠ .a → j.copy = .a → 0 ≤ a.1 2) := by
  have h : max 0 (f.border j (b.1 2)) ≤ 2 * margin f := by
    refine max_le (mul_nonneg (by karith) F.margin_pos.le) ?_
    rcases le_total (-f.w) (f.border j (b.1 2)) with r | r
    · exact (Q.dust_eq ht (.inr r)) ▸ hq
    · exact r.trans (by teal F)
  constructor
  · intro u
    have v := (F.border_compare j (P.alongside Q u)).2.trans h
    karith [v, (abs_le.mp (P.upper u)).1, show 4 * margin f ≤ f.gap by teal F]
  · intro hi hj
    by_contra! u
    have eq : f.bottom i.copy = -f.w := by
      generalize i.copy = k at hi ⊢
      cases k
      · contradiction
      all_goals rfl
    have near := P.lower u.le
    rw [eq] at near
    have vb : -1.1*f.w ≤ b.1 2 ∧ b.1 2 ≤ 0 := by
      teal F [near, (P.compare Q).2.dist]
    have v := (F.border_compare_lower j vb.2).2.trans h
    rw [hj, Forge.bottom] at v
    karith [vb.1, v, show 2 * margin f < 0.15*f.w by teal F]

end

section

variable [GenericTheory]
open ZoomCalc.Cart

/-- Starting near a face, reach into any other copy on the same side.
All three needles at these labels are close enough that `tickets.enter`
gives us chart reads. -/
theorem reach (ht : a.2 ∈ card f 1) (k : Copy) :
    ∃ b, Pose F ⟨k, i.south⟩ g x b ∧ b.2 ∈ f.board := by
  have tri {u v y s t : Spot K} {r z}
      (h : size (u - s - t) ≤ r) (l : size (v - s - t) ≤ r) (p : size (y - u) ≤ z) :
      size (v - y) ≤ r + r + z := by
    rw [show v - y = (v - s - t) + -(u - s - t) + -(y - u) by abel]
    exact (size_add_le ..).trans (add_le_add
      ((size_add_le ..).trans (add_le_add l ((size_neg _).le.trans h)))
      ((size_neg _).le.trans p))
  let j : Beam := ⟨k, i.south⟩
  have near : size (f.lineSpot k (a.1 2) a.2 - f.folds i x) ≤ f.d^s 619 :=
    (tri P.needle.offset (F.strung.needle (k := k) P.breadth P.span).offset P.merid.2.1).trans
      (by teal F [P.near])
  have eq : f.folds i = f.folds j := by unfold Forge.folds; rfl
  rw [eq] at near
  obtain ⟨b, hb, l⟩ := F.tickets.enter (i := j) (x := a.1 2) (t := a.2) P.season P.apron near
  exact ⟨b, ⟨P.season, hb⟩, F.near_board ht (by teal F [l])⟩

end
end Edge

/-- Qualification needed when comparing to a later copy.
The asymmetric condition on D rules out the false D/E crossing,
hidden by A. It persists moving toward positive times, useful
when we handle the visa test. -/
def Lead (f : Forge K) (i : Beam) (a : Coord K) : Prop :=
  i.copy = .d → 0 ≤ a.1 2 ∧ -1.5 * f.tip ≤ a.2

structure Period (f : Forge K) (i : Beam) (a : Coord K) : Prop where
  lead : Lead f i a
  morning : i.copy = .a → 0 ≤ a.1 2 → a.2 ≤ f.tip
  noon : i.copy = .d → a.2 ≤ 0.83
  evening : i.copy = .e → 0.8 ≤ a.2

namespace Edge
variable [GenericTheory] (P : Edge F i g x a)
include P

theorem lead (ht : a.2 ∈ card f 1)
    (h : i.copy = .d → f.dust ⟨.a, i.south⟩ g x ≤ 2 * margin f) :
    Lead f i a := by
  intro eq
  obtain ⟨b, Q, t⟩ := P.reach ht .a
  obtain ⟨z, w⟩ := P.not_inside Q t (h eq)
  have u := w (by rw [eq]; decide) rfl
  have S := (Q.compare P.toPose).2
  have l : -f.tip < b.2 := lt_of_not_ge fun e =>
    ((S.ad rfl eq).1 e).not_ge (z u)
  exact ⟨u, by teal F [S.dist, l.le]⟩

theorem period (ht : a.2 ∈ card f 1)
    (h : ∀ j, f.dust j g x ≤ 2 * margin f) : Period f i a := by
  have L := P.lead ht (fun _ => h _)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro eq u
    obtain ⟨b, Q, t⟩ := P.reach ht .d
    have z := (P.not_inside Q t (h _)).1 u
    exact (lt_of_not_ge fun e => (((P.compare Q).2.ad eq rfl).2.1 e).not_ge z).le
  · intro eq
    obtain ⟨b, Q, t⟩ := P.reach ht .e
    have z := (P.not_inside Q t (h _)).1 (L eq).1
    exact (lt_of_not_ge fun e =>
      (((P.compare Q).2.de eq rfl).2.1 (.inr e)).not_ge z).le
  · intro eq
    -- Past the turn in order to break free of A.
    have rise : 0 ≤ a.1 2 ∧ f.tip ≤ a.2 := by
      obtain ⟨b, Q, t⟩ := P.reach ht .a
      obtain ⟨z, w⟩ := P.not_inside Q t (h _)
      have u := w (by rw [eq]; decide) rfl
      have S := (Q.compare P.toPose).2
      have l : 2*f.tip < b.2 := lt_of_not_ge fun e =>
        ((S.ae rfl eq).1 e).not_ge (z u)
      exact ⟨u, by teal F [S.dist, l.le]⟩
    obtain ⟨b, Q, t⟩ := P.reach ht .d
    have z := (P.not_inside Q t (h _)).1 rise.1
    have S := (Q.compare P.toPose).2
    have start : -2*f.tip ≤ b.2 := by teal F [S.dist, rise.2]
    have l : 0.81 < b.2 := lt_of_not_ge fun e => ((S.de rfl eq).1 start e).not_ge z
    teal F [S.dist, l.le]

end Edge

/-! ### Exposure meetings -/

def Earlier (i j : Beam) : Prop :=
  (i.copy = .a ∧ j.copy = .d) ∨
  (i.copy = .a ∧ j.copy = .e) ∨
  (i.copy = .d ∧ j.copy = .e)

/-- Reference velocity in the meridian plane. -/
abbrev vel (f : Forge K) (i : Beam) (a : Coord K) := f.lineVel i.copy (a.1 2) a.2

/-- Reference label direction in the meridian plane. -/
abbrev dir (f : Forge K) (i : Beam) (a : Coord K) := f.lineDir i.copy (a.1 2) a.2

/-- Meeting at upper edges, after one hinge but before the other,
with strictly oriented crossing. -/
structure Knot (f : Forge K) (i j : Beam) (a b : Coord K) : Prop where
  left : 0 ≤ a.1 2
  right : 0 ≤ b.1 2
  past : i.copy.hinge + 0.01 < a.2
  before : b.2 < j.copy.hinge - 0.01
  angle : f.gap ≤ Forge.cross (vel f i a) (vel f j b)

theorem Edge.knot (P : Edge F i g x a) {j g' b} (Q : Edge F j g' x b)
    (h : Earlier i j) (L : Lead f i a) : Knot f i j a b := by
  obtain ⟨Qle, QA⟩ := Q.not_inside P.toPose P.board (abs_le.mp P.thin).2
  have v : 0 ≤ b.1 2 := by
    rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, _⟩
    · exact QA (by rw [hj]; decide) hi
    · exact QA (by rw [hj]; decide) hi
    · exact P.alongside Q.toPose (L hi).1
  have u := Q.alongside P.toPose v
  have R := Qle v
  have T := (P.not_inside Q.toPose Q.board (abs_le.mp Q.thin).2).1 u
  have close : |a.1 2 - b.1 2| ≤ f.gap := abs_le.mpr ⟨by karith [R], by karith [T]⟩
  have S := (P.compare Q.toPose).2
  -- Use both clearances to localize time and to get the crossing sign.
  rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
  · obtain ⟨early, late, angle⟩ := S.ad hi hj
    have lo := lt_of_not_ge fun e => (early e).not_ge R
    have up := lt_of_not_ge fun e => (late e).not_ge T
    refine ⟨u, v, ?_, ?_, angle close⟩
    · rw [hi, Copy.hinge]
      teal F [lo.le]
    · rw [hj, Copy.hinge]
      teal F [S.dist, up.le]
  · obtain ⟨early, late, angle⟩ := S.ae hi hj
    have lo := lt_of_not_ge fun e => (early e).not_ge R
    have up := lt_of_not_ge fun e => (late e).not_ge T
    refine ⟨u, v, ?_, ?_, angle close⟩
    · rw [hi, Copy.hinge]
      teal F [lo.le]
    · rw [hj, Copy.hinge]
      teal F [S.dist, up.le]
  · obtain ⟨early, late, -, angle⟩ := S.de hi hj
    have start : -2*f.tip ≤ a.2 := by teal F [(L hi).2]
    have lo := lt_of_not_ge fun e => (early start e).not_ge R
    have up := lt_of_not_ge fun e => (late (.inr e)).not_ge T
    refine ⟨u, v, ?_, ?_, angle close (by karith [lo])⟩
    · rw [hi, Copy.hinge]
      karith [lo]
    · rw [hj, Copy.hinge]
      teal F [S.dist, up.le]

/-! ### Rough velocity bounds -/

namespace Pose
variable (P : Pose F i g x a)
include P

theorem sinh_le : |Round.sinh a.2| ≤ 3 := by
  have N := P.needle
  have e : ExpOK 2 := by simpa only [map_ofNat] using ExpOK.real 2
  refine le_trans (b := Round.cosh a.2) (abs_le.mpr ?_) ?_
  · have t := abs_le.mp N.time
    unfold Round.cosh Round.sinh
    exact ⟨by karith [K.exp_nonneg (e.of_le (show a.2 ≤ 2 by karith [t.2]))],
      by karith [K.exp_nonneg (e.of_le (show -a.2 ≤ 2 by karith [t.1]))]⟩
  · karith [N.r_range.1, (abs_le.mp N.r).2]

theorem vel_y : |(vel f i a).1| ≤ 2 := by
  have c : |crown| ≤ 1 := by unfold crown pitch pitchWith; teal F
  change |f.Y' _ _| ≤ 2
  teal F [P.needle.y', c]

theorem vel_r : |(vel f i a).2| ≤ 1 := by
  change |f.R' _ _| ≤ 1
  teal F [P.needle.r', P.sinh_le]

end Pose

omit [Request] [Design] [Block] in
theorem splitSpot [GenericTheory] {x y : Spot K} {r} (h : size (x-y) ≤ r) :
    |x.1-y.1| ≤ r ∧ |x.2-y.2| ≤ r :=
  ⟨((Cart.size_k _).symm.le.trans (BigZ.size_fst_le _)).trans h,
    ((Cart.size_k _).symm.le.trans (BigZ.size_snd_le _)).trans h⟩

open Forge (cross)

theorem Pose.det [GenericTheory] (P : Pose F i g x a) :
    cross (vel f i a) (dir f i a) ∈ Icc (f.d^s 611) 10 := by
  refine ⟨P.needle.det, ?_⟩
  unfold Forge.cross
  have h : |(dir f i a).1 - 0| ≤ 1e-7 ∧ |(dir f i a).2 - Round.sinh a.2| ≤ 1e-7 :=
    splitSpot P.needle.dir
  teal F [h.1, h.2, P.sinh_le, P.vel_y, P.vel_r]

/-! ### Scale estimates -/

namespace Frame
variable (F : Frame f)
include F

theorem scale_S : f.S ∈ Icc (f.d ^ s 401) (f.d ^ s 399) := by
  obtain ⟨e, h, p, a, d, -, s⟩ := F.strung.dial
  have H : KSolve.Dial f.d e := ⟨a, p, h, d.symm, F.small.2⟩
  rw [s, sub_eq_add_neg, H.add, H.neg]
  rodprobe +scalar H

end Frame

/-! ### More about the meridian projection -/

namespace Pose
variable (P : Pose F i g x a)
include P

theorem radius : |srad x - 3| ≤ 0.002 := by
  rw [← P.reads.2]
  exact P.flight.radius

theorem dif_proj {v} (hv : size v ≤ 100) :
    size (difZ (f.folds i) x v) ≤ (f.d^s 500)⁻¹ := by
  exact (F.fold_bound i (by teal F [P.radius]) (by teal F [F.scale_S]) v).trans
    (by teal F [hv, F.scale_S])

end Pose

/-! ### Crossing and quantitative inward tests -/

/-- In a walk with speed `n` in line time, the speed is
outward except possibly very near the hinge. -/
structure Sense (i : Beam) (t n : K) : Prop where
  range : |n| ∈ Icc (0.01 : K) 2
  forward : i.copy.hinge + 0.01 < t → 0 < n
  backward : t < i.copy.hinge - 0.01 → n < 0

/-- Test velocity: in meridian projection close to ray velocity
with outward orientation. -/
structure Course (f : Forge K) (i : Beam) (x : K4) (a : Coord K) (τ : K4) (n : K)
    : Prop extends Sense i a.2 n where
  speed : size τ ≤ 20 * |n|
  near : size (difZ (f.folds i) x τ - n • vel f i a) ≤ f.d^s 627

theorem Course.small {τ n} (h : Course f i x a τ n) : size τ ≤ 100 := by
  karith [h.speed, h.range.2]

private def jac (f : Forge K) (i : Beam) (a : Coord K) :=
  (f.w + f.bottom i.copy - 2 * (a.1 2)) / f.w

namespace Edge
variable (P : Edge F i g x a)
include P

private theorem sign_upper (h : 0 ≤ a.1 2) : jac f i a ≤ -1 := by
  unfold jac
  teal F [P.upper_far h, F.strung.bottom i.copy]

private theorem sign_lower (h : a.1 2 ≤ 0) : 1 ≤ jac f i a := by
  unfold jac
  teal F [P.lower_far h, F.strung.bottom i.copy]

private theorem gradient (τ) :
    difZ (f.dust i g) x τ = jac f i a * (f.latch i g a ⬝ᵥ τ) :=
  P.plain.gradient P.reads (by teal F [P.thin]) P.board

variable [GenericTheory] {τ : K4}

/-- Up to a tiny error, the slope is given by the transverse
coefficient of the projected velocity in the reference frame. -/
private theorem transverse (hτ : size τ ≤ 100) :
    ∃ e, |e| ≤ f.d^s 647 ∧
      difZ (f.dust i g) x τ =
        jac f i a * ((e + cross (vel f i a) (difZ (f.folds i) x τ)) /
          cross (vel f i a) (dir f i a)) := by
  let V := vel f i a
  let d := cross V (dir f i a)
  let c := cross V (difZ (f.folds i) x τ)
  let r := f.latch i g a ⬝ᵥ τ
  have pos : 0 < d := lt_of_lt_of_le (by teal F) P.det.1
  refine ⟨d*r-c, P.plain.orient P.reads hτ, ?_⟩
  rw [P.gradient]
  change _ * r = _ * ((d*r-c+c)/d)
  rw [sub_add_cancel, mul_div_cancel_left₀ _ pos.ne']

theorem inward_upper (hτ : size τ ≤ 100) (h : 0 ≤ a.1 2)
    (hcross : cross (vel f i a) (difZ (f.folds i) x τ) ≤ -(f.d^s 623)) :
    f.d^s 624 ≤ difZ (f.dust i g) x τ := by
  obtain ⟨e, he, eq⟩ := P.transverse hτ
  rw [eq]
  teal F [P.sign_upper h, P.det, hcross, he]

theorem inward_lower (hτ : size τ ≤ 100) (h : a.1 2 ≤ 0)
    (hcross : f.d^s 623 ≤ cross (vel f i a) (difZ (f.folds i) x τ)) :
    f.d^s 624 ≤ difZ (f.dust i g) x τ := by
  obtain ⟨e, he, eq⟩ := P.transverse hτ
  rw [eq]
  teal F [P.sign_lower h, P.det, hcross, he]

private theorem cross_bound {v : Spot K} {z : K} (h : size v ≤ z) :
    |cross (vel f i a) v| ≤ z + 2*z := by
  rw [BigZ.size_prod, Cart.size_k, Cart.size_k, max_le_iff] at h
  unfold Forge.cross
  apply (abs_sub ..).trans
  rw [abs_mul, abs_mul]
  exact add_le_add
    ((mul_le_mul P.vel_r h.1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    (mul_le_mul P.vel_y h.2 (abs_nonneg _) (by karith))

theorem slope_bound (hτ : size τ ≤ 100) :
    |difZ (f.dust i g) x τ| ≤ (f.d^s 612)⁻¹ := by
  have j : |jac f i a| ≤ 10 := by unfold jac; teal F [P.near, F.strung.bottom i.copy]
  obtain ⟨e, he, eq⟩ := P.transverse hτ
  rw [eq]
  teal F [P.det, P.cross_bound (P.dif_proj hτ), j, he]

private theorem inward_test {j b n} (same : i.south = j.south)
    (h : 0 ≤ a.1 2)
    (test : Course f j x b τ n)
    (sign : n * cross (vel f i a) (vel f j b) ≤ -0.01 * f.gap) :
    f.d^s 624 ≤ difZ (f.dust i g) x τ := by
  apply P.inward_upper test.small h
  rw [show f.folds i = f.folds j by unfold Forge.folds; rw [same]]
  have id (v u w : Spot K) :
      cross v u = cross v (u - n • w) + n * cross v w := by
    simp only [Forge.cross, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    karith
  rw [id _ _ (vel f j b)]
  teal F [P.cross_bound test.near, sign]

variable {j : Beam} {g' : Background K} {b : Coord K} {n : K}

/-- Contact with a later beam: its test (backward) heads into ours. -/
theorem inward_from_later (Q : Edge F j g' x b) (h : Earlier i j)
    (L : Lead f i a) (test : Course f j x b τ n) :
    f.d^s 624 ≤ difZ (f.dust i g) x τ := by
  have k := P.knot Q h L
  have nn : n ≤ -0.01 := by
    have m := test.range.1
    rw [abs_of_neg (test.backward k.before)] at m
    exact le_neg.mpr m
  exact P.inward_test (P.compare Q.toPose).1 k.left test (by teal F [k.angle, nn])

/-- Contact with an earlier beam: its test (forward) heads into ours. -/
theorem inward_from_earlier (Q : Edge F j g' x b) (h : Earlier j i)
    (L : Lead f j b) (test : Course f j x b τ n) :
    f.d^s 624 ≤ difZ (f.dust i g) x τ := by
  have k := Q.knot P h L
  have m := test.range.1
  rw [abs_of_pos (test.forward k.past)] at m
  apply P.inward_test (P.compare Q.toPose).1 k.right test
  have id (v w : Spot K) : cross v w = -cross w v := by
    unfold Forge.cross
    karith
  rw [id]
  teal F [k.angle, m]

end Edge

/-! ### Producing tests -/

open ZoomCalc.Cart

omit [Request] [Design] [Block] in
private theorem Sense.choose (i : Beam) (t : K) :
    ∃ n, |n| = 0.01 ∧ Sense i t n := by
  have ep : (0 : K) < 0.01 := by karith
  have l : (0.01 : K) ≤ 2 := by karith
  rcases le_total i.copy.hinge t with h | h
  · refine ⟨0.01, abs_of_pos ep,
      by rw [abs_of_pos ep]; exact ⟨le_rfl, l⟩, fun _ => ep, fun g => by karith [g, h]⟩
  · refine ⟨-0.01, (abs_neg _).trans (abs_of_pos ep),
      by rw [abs_neg, abs_of_pos ep]; exact ⟨le_rfl, l⟩, fun g => by karith [g, h],
      fun _ => neg_lt_zero.mpr ep⟩

namespace Pose
variable [ArcTheory] (P : Pose F i g x a)
include P

omit [ArcTheory] in
theorem hol : HolAt (f.lineAt i g) a := P.flight.hol.fst.fst

theorem velocity : difZ (f.lineAt i g) a (0, 1) = f.lineVelAt i g a :=
  let holFly : HolAt (f.fly i.copy i.south g) a := P.flight.hol.fst
  (holFly.hasDifZ _).fst.difZ.trans P.flight.time

private theorem latch_time : f.latch i g a ⬝ᵥ f.lineVelAt i g a = 0 := by
  rw [← P.velocity, P.plain.latch P.runs]
  rfl

variable [GenericTheory]

private theorem latch_trial :
    ∃ u, size u ≤ 1 ∧ f.latch i g a ⬝ᵥ u = f.d ^ s 612 := by
  let e : Coord K := (Pi.single 2 1, 0)
  have el : size e ≤ 1 := by
    unfold e
    rw [BigZ.size_prod, BigZ.size_single, size_k, size_zero, abs_one]
    exact max_le le_rfl zero_le_one
  refine ⟨(f.d ^ s 612) • difZ (f.lineAt i g) a e, ?_, ?_⟩
  · rw [size_smul]
    have h : size (difZ (f.lineAt i g) a e) ≤ (f.d ^ s 612)⁻¹ := by
      unfold Forge.lineAt
      change size (difZ (fun b => (f.pass i.copy i.south g b).1.1) a e) ≤ _
      rw [(P.flight.hol.hasDifZ e).fst.fst.difZ]
      exact (BigZ.size_fst_le _).trans ((BigZ.size_fst_le _).trans (P.flight.first e el))
    teal F [h]
  · rw [dotProduct_smul, P.plain.latch P.runs, smul_eq_mul]
    exact mul_one _

private theorem perturbed {n} (h : Sense i a.2 n) {u : K4} (hu : size u ≤ 1)
    {z} (hz : |z| ≤ f.d ^ s 629) :
    Course f i x a (n • f.lineVelAt i g a + z • u) n := by
  have m := P.merid.1
  refine ⟨h, ?_, ?_⟩
  · apply (size_add_le ..).trans
    rw [size_smul, size_smul]
    have l : |z| * size u ≤ |n| := by teal F [hu, hz, h.range]
    have v : size (f.lineVelAt i g a) ≤ 11 := P.flight.speed
    apply (add_le_add (mul_le_mul_of_nonneg_left v (abs_nonneg n)) l).trans
    karith [abs_nonneg n]
  · rw [m.difZ_dir_add, m.difZ_dir_smul, m.difZ_dir_smul, add_sub_right_comm, ← smul_sub]
    apply (size_add_le ..).trans
    rw [size_smul, size_smul]
    have v : size (difZ (f.folds i) x (f.lineVelAt i g a) - vel f i a) ≤ f.d ^ s 647 :=
      P.merid.2.2
    teal F [v, h.range, hz, P.dif_proj (hu.trans (by karith))]

theorem course {n} (h : Sense i a.2 n) :
    Course f i x a (n • f.lineVelAt i g a) n := by
  have q := P.perturbed h (u := 0) (z := 0)
    (by rw [size_zero]; exact zero_le_one) (by teal F)
  rwa [smul_zero, add_zero] at q

end Pose

/-- The corner test: a test velocity strictly clearing our own edge. -/
theorem Edge.trial [ArcTheory] [GenericTheory] (P : Edge F i g x a) :
    ∃ τ n, Course f i x a τ n ∧ size τ ≤ 1 ∧ margin f ≤ difZ (f.dust i g) x τ := by
  obtain ⟨n, hn, sense⟩ := Sense.choose i a.2
  obtain ⟨u, hu, latch⟩ := P.latch_trial
  -- Perturb with the sign of the slope, i.e. toward the inside of the beam.
  obtain ⟨z, hz, h⟩ : ∃ z, |z| ≤ f.d ^ s 629 ∧
      margin f ≤ jac f i a * (z * f.d ^ s 612) := by
    rcases le_total 0 (a.1 2) with face | face
    · exact ⟨-(f.d ^ s 629), by teal F [P.sign_upper face]⟩
    · exact ⟨f.d ^ s 629, by teal F [P.sign_lower face]⟩
  have q := P.perturbed sense hu hz
  refine ⟨_, n, q, ?_, ?_⟩
  · exact q.speed.trans (by rw [hn]; karith)
  · rw [P.gradient, dotProduct_add, dotProduct_smul, P.latch_time,
        smul_zero, zero_add, dotProduct_smul, latch]
    exact h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Teal
