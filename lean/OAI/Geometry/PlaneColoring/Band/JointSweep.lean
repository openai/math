module

public import OAI.Geometry.PlaneColoring.Band.Link
public import OAI.Geometry.PlaneColoring.Angular.IntervalInterpolation
public import OAI.Geometry.PlaneColoring.Angular.GapCells

/-!
# Joint shifted serial sweep for edges

Similar to the serial sweep of `Angular`, but at each angle, also read
the ray at shift +1 (in the edge frame), coupling two Pair constraints
to one reachable arc. Key keeps raw tones of both rays and two cell
coordinates.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band
open Book Pipes Angular SIMD

structure JKey where
  ys : Tone × Tone
  zs : Tone × Tone
  zone : SlotId
  gap : SlotId
deriving DecidableEq, Repr, Inhabited, Codec

namespace Joint

variable {H : Cover} {s : Score H} {d : Tree}
variable (A : Atlas) (p : PreferredFrames d s) (w : RayId → Wants)

def jsig (y : RayId) (side : Bool) : Tone × Tone :=
  (tone ((A.ray y).q false) side, tone ((A.ray y).q true) side)

def jkey (y z : RayId) (g : GapI) (side : Bool) : JKey :=
  ⟨jsig A y side, jsig A z side, cell (A.ray y).d side, cell g side⟩

structure Arc where
  y : RayId
  z : RayId
  /-- gap from anchor to y -/
  g : GapI

def Arc.seed (r : Arc) : Bool := r.g == 0

def key (r : Arc) : Bool → JKey := jkey A r.y r.z r.g

def arc (e : Edge s) (a b : Ang) : Arc :=
  ⟨A.rid e b, A.rid e (shift e.f b 1), diff e.f a b⟩

def Ok (k : Link) (x : RayId) (r : Arc) : Prop :=
  ∃ e a b, Linked A p w e k ∧ A.rid e a = x ∧ arc A e a b = r

abbrev JReach (k : Link) (x : RayId) : Bool → JKey → Prop :=
  Reach (Ok A p w k x) Arc.seed (key A)

abbrev jμ (k : Link) (x : RayId) : Bool → JKey → Nat :=
  μ (Ok A p w k x) Arc.seed (key A)

/-- Joint arc (gap from anchor to `y` is `g`, from `y` to `z` is +60°). -/
def JointArc (k : Link) (x y z : RayId) (g : GapI) : Prop :=
  Ok A p w k x ⟨y, z, g⟩

theorem expand (k : Link) (x : RayId) (fwd : Bool) (state : JKey) :
    JReach A p w k x fwd state →
    ∃ y z g,
      JointArc A p w k x y z g ∧
      jkey A y z g fwd = state ∧
      (g ≠ 0 →
        jμ A p w k x fwd (jkey A y z g (!fwd)) < jμ A p w k x fwd state ∧
        JReach A p w k x fwd (jkey A y z g (!fwd))) := by
  intro h
  obtain ⟨⟨y, z, g⟩, hr, he, h⟩ := h.descend
  refine ⟨y, z, g, hr, he, fun hn => ?_⟩
  exact (h.resolve_left (by simpa [Joint.Arc.seed])).symm

variable [Sound] [Census s] [A.Correct] [A.Good s]

section

variable [SweepHypotheses s]

theorem sig_regular (e : Edge s) (j : SlotId) :
    RegularKey s e.f.rev (fun b => jsig A (A.rid e (shift e.f b j))) := by
  have h (r : Bool) :
      RegularKey s e.f.rev (fun b side => signed ((e.v r).pipe (shift e.f b j)) side) := by
    simpa only [shift, Frame.sgn, GI.rev_frame, e.rev, Bool.xor_self, Bool.xor_false] using!
      SweepHypotheses.regular e.f.rev (e.v r) j
  unfold jsig
  simp only [Atlas.ray_rid, Edge.q_ray]
  exact ((h false).map Signed.tone).pair ((h true).map Signed.tone)

theorem regular (e : Edge s) (a : Ang) :
    RegularKey s e.f.rev (fun b side => key A (arc A e a b) side) := by
  simp only [key, arc, jkey, Atlas.ray_rid]
  have sig0 := sig_regular A e 0
  simp only [shift_zero] at sig0
  exact (sig0.pair ((sig_regular A e 1).pair
    ((regular_cell s e.f e.a).pair (regular_cell s e.f a)))).map
    (fun v => JKey.mk v.1 v.2.1 v.2.2.1 v.2.2.2)

variable {A p w} in
theorem Ok.reach {k : Link} {x : RayId} {r : Arc} (h : Ok A p w k x r) (fwd side : Bool) :
    JReach A p w k x fwd (key A r side) := by
  obtain ⟨e,a,b,h,rfl,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := go_exists e.f a b
  refine Reach.of_walk (fun u => arc A e a (go e.f a u))
    ((regular A e a).interpolating a) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_ ht fwd side
  · exact fun _ _ => ⟨_,_,_,h,rfl,rfl⟩
  · simp [go_zero, Arc.seed, arc, diff_self]
  · rw [go_zero, go_six]

end

local notation "Pair" => Setup.Pair (edgeSetup A p w)

variable {A p w} in
theorem Ok.pairs {k : Link} {x : RayId} {r : Arc} (h : Ok A p w k x r) :
    Pair k x r.g r.y ∧ Pair k x (addCode r.g 2) r.z ∧ Pair k r.z 10 r.y := by
  obtain ⟨e,a,b,h,rfl,rfl⟩ := h
  have one : (1 : SlotId).valid := rfl
  let c := shift e.f b 1
  have hc : diff e.f a c = addCode (diff e.f a b) 2 := diff_shift _ _ _ one
  have cb : diff e.f c b = 10 := by
    have hy : diff e.f b c = 2 := (diff_exact _ _ _ one).mpr rfl
    rw [diff_swap, hy]
    rfl
  simp only [arc]
  exact ⟨h.pair a b,
    edge_pair_iff.mpr ⟨e, a, c, h, rfl, hc, rfl⟩,
    edge_pair_iff.mpr ⟨e, c, b, h, rfl, cb, rfl⟩⟩

theorem pairs (k : Link) (x y z : RayId) (g : GapI) :
    JointArc A p w k x y z g →
    Pair k x g y ∧ Pair k x (addCode g 2) z ∧ Pair k z 10 y :=
  fun h => Ok.pairs h

/-!
Consider the joint sweep around an edge whose ray at one "anchor" angle
has symbol `x`. In the convoy filter, the proof computes a cut: some set
of states claimed to include every state reachable forwards from an
anchor arc, but not to include even one of their source states. This
contradicts reachability back to the start.
-/

theorem start [SweepHypotheses s] (k : Link) (x : RayId) :
    (edgeSetup A p w).Sym k x →
    ∃ z, JointArc A p w k x x z 0 ∧ JReach A p w k x true (jkey A x z 0 false) := by
  rw [edge_sym_iff]
  rintro ⟨e,a,h,rfl⟩
  have ho : Ok A p w k (A.rid e a) (arc A e a a) := ⟨_,_,_,h,rfl,rfl⟩
  rw [arc, diff_self] at ho
  exact ⟨_,ho,ho.reach _ _⟩

variable [SweepHypotheses s]

theorem pair_jl (k : Link) (x : RayId) (g : GapI) (y : RayId) :
    Pair k x g y →
    ∃ z, JointArc A p w k x y z g ∧
      JReach A p w k x false (jkey A y z g true) ∧
      JReach A p w k x true (jkey A y z g false) := by
  rw [edge_pair_iff]
  rintro ⟨e,a,b,h,rfl,rfl,rfl⟩
  have ho : Ok A p w k (A.rid e a) (arc A e a b) := ⟨_,_,_,h,rfl,rfl⟩
  exact ⟨_, ho, ho.reach _ _, ho.reach _ _⟩

theorem pair_jr (k : Link) (x : RayId) (g : GapI) (z : RayId) :
    Pair k x g z →
    ∃ y, addCode (addCode g 10) 2 = g ∧ JointArc A p w k x y z (addCode g 10) ∧
      JReach A p w k x false (jkey A y z (addCode g 10) true) ∧
      JReach A p w k x true (jkey A y z (addCode g 10) false) := by
  rw [edge_pair_iff]
  rintro ⟨e,a,c,h,rfl,hg,rfl⟩
  let b := shift e.f c 5
  have five : (5 : SlotId).valid := rfl
  have ho : Ok A p w k (A.rid e a) ⟨A.rid e b, A.rid e c, addCode g 10⟩ := by
    refine ⟨_, a, b, h, rfl, ?_⟩
    rw [arc, Arc.mk.injEq]
    refine ⟨rfl, ?_, ?_⟩
    · rw [shift_shift _ _ five (by rfl), show SlotId.plus 5 1 = 0 from rfl, shift_zero]
    · rw [← hg]
      exact diff_shift _ _ _ five
  refine ⟨_, ?_, ho, ho.reach _ _, ho.reach _ _⟩
  have cancel (d : GapI) : d.valid → addCode (addCode d 10) 2 = d := by revert d; decide
  apply cancel
  rw [← hg]
  apply diff_valid

def jroot (d : Tree) (k : Link) : Link :=
  ⟨k.sp, .root d (k.sp.ty false), .root d (k.sp.ty true), .any⟩

theorem jreach_root [d.Good] (k : Link) (x : RayId) (fwd : Bool) (state : JKey) :
    JReach A p w k x fwd state → JReach A p w (jroot d k) x fwd state := by
  intro h₀
  obtain ⟨r,hr,rfl,_⟩ := h₀.descend
  apply Ok.reach
  obtain ⟨e,a,b,h,rfl,rfl⟩ := hr
  refine ⟨e,a,b,⟨h.sp,?_,meets_any ..⟩, rfl,rfl⟩
  intro i
  have hd := p.docks_root (e.v i)
  rw [Edge.ty, h.sp] at hd
  cases i <;> exact hd

end Joint
end OAI.Geometry.PlaneColoring.Band
