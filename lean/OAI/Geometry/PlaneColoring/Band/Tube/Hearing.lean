module

public import OAI.Geometry.PlaneColoring.Band.Tube
public import OAI.Geometry.PlaneColoring.Band.Square.Bar

/-!
# Tube sweep: projection to bars and hearing

Given an occurrence of a shot in the tube, we can project it to
each of the bars of the square, obtaining a specified ray. More
precisely, we compute, from the zone and bar, what the gap of this
ray is, and we relate its pipes back to those of the shot.

Conversely, given a pair of rays appearing in an edge word, we can
hear both rays from some square scene and bar: we anchor on the
second ray; the first must come from some shot (provided all four
corners are reached). Moreover we can match up the ports.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.Tube
open Pipes Book Angular SIMD

variable {H : Cover} {s : Score H} {d : Tree}

variable (A : Atlas) (p : PreferredFrames d s) (w : RayId → Wants) (n : CanonicalCosets)

/-- Transport the ray's pipe at endpoint `r` into corner coordinates. -/
def projectPipe (t : BarId) (r : Bool) (y : RayId) : Q :=
  ((A.bar t).g r).inv.q ((A.ray y).q r)

def offset (i : Ix) (j : Bool) (z : Zone) : GapI :=
  let g := if j then z.db else z.da
  if ixBit i j then g.opp else g

/-- From the bar and the zone of the shot, compute the gap of the projected ray. -/
def projectGap (t : BarId) (z : Zone) : GapI :=
  let b := A.bar t
  (b.g false).gap (offset (b.ix false) b.j z)

structure Projects (t : BarId) (x : Shot) (y : RayId) : Prop where
  valid : y.ult A.nr
  sp : (A.ray y).sp = Square.spine A t
  gap : (A.ray y).d = projectGap A t x.z
  pipe (r : Bool) : x.q ((A.bar t).ix r) = projectPipe A t r y

namespace Config
variable {A p} (c : Config A p)

private lemma opp (f : GI) (a b : Ang) : diff f (a + 3) b = (diff f a b).opp := by
  have h : f.frame.sgn (6 : Gap) = 6 := by unfold Frame.sgn; split <;> decide
  rw [diff, Pipes.gap_three_add, Frame.sgn_add, h, gapI_add_six]
  rfl

lemma offset_eq (i : Ix) (j : Bool) (a : Ang) :
    offset i j (c.shot a).z = diff c.z.f (c.z.dir i j) a := by
  unfold offset Place.dir
  cases h : ixBit i j <;> cases j <;> first | rfl | exact (opp ..).symm

variable [Sound]

private lemma inv (v v' : View s) : (v.delta v').inv = v'.delta v := by
  apply Sound.frame_inj (Sound.valid_inv _) (View.valid_delta ..)
  simp [View.frame_delta]

variable [Census s] [A.Correct] [A.Good s]

lemma projects (a : Ang) {t : BarId} {e : Edge s} (h : Incident A c.m t e) :
    Projects A t (c.shot a) (A.rid e a) where
  valid := Atlas.rid_ult ..
  sp := by rw [Atlas.ray_rid]; exact Square.sp_eq h
  gap := by
    let i := (A.bar t).ix false
    have h₁ := h.bar_side false
    have hd : (c.view i).delta (e.v false) = (A.bar t).g false := h₁.delta
    rw [projectGap, offset_eq, ← c.gap _ _ i, ← hd, View.gap_delta, Atlas.ray_rid]
    change (e.ray a).gap false = _
    rw [Edge.gap_ray, show e.angle false = _ from h₁.angle]
  pipe r := by
    let i := (A.bar t).ix r
    have h₁ := h.bar_side r
    have hd : (c.view i).delta (e.v r) = (A.bar t).g r := h₁.delta
    rw [c.pipe, projectPipe, Atlas.ray_rid, Edge.q_ray, ← hd, inv]
    exact (View.pipe_delta _ _ h₁.view_x.symm a).symm

end Config

def atPort (t : BarId) (r : Bool) (k : Scene) : Port :=
  k.port ((A.bar t).ix r)

variable [Sound] [Census s]

def Vote (t : BarId) (k : Scene) (y : RayId) : Prop :=
  ∃ x, Projects A t x y ∧ (sweep A p).Sym k x

lemma vote (t : BarId) (k : Scene) (y : RayId) :
    Vote A p t k y →
    ∃ x : Shot,
      y.ult A.nr ∧
      (A.ray y).sp = Square.spine A t ∧
      (A.ray y).d = projectGap A t x.z ∧
      x.q ((A.bar t).ix false) = projectPipe A t false y ∧
      x.q ((A.bar t).ix true) = projectPipe A t true y ∧
      (sweep A p).Sym k x := by
  rintro ⟨x,h,hx⟩
  exact ⟨x, h.valid, h.sp, h.gap, h.pipe _, h.pipe _, hx⟩

variable [A.Correct] [A.Good s] [d.Good] [CanonicalCosets.Good d n]

lemma Config.links (c : Config A p) (want : Bool)
    {t : BarId} {e : Edge s} (h : Incident A c.m t e) :
    (∀ r, Linked A p w e (Square.toHalf d n A t r (atPort A t r c.k))) ∧
    Linked A p w e (Square.toJoint d n A w t false want
      (atPort A t false c.k) (atPort A t true c.k)) := by
  have hd (r : Bool) :
      p.docks (e.v r) (Square.across d n (A.bar t) r (atPort A t r c.k)) :=
    (h.docks_edge r (c.docks _)).normalized n
  have half (r : Bool) : Linked A p w e (Square.toHalf d n A t r (atPort A t r c.k)) := by
    refine ⟨Square.sp_eq h, fun r' => ?_, meets_any ..⟩
    have hroot := Square.docks_root p h r'
    cases r <;> cases r'
    · exact hd _
    · exact hroot
    · exact hroot
    · exact hd _
  refine ⟨half, ?_⟩
  refine ⟨Square.sp_eq h, fun r => ?_, ?_⟩
  · cases r <;> exact hd _
  · change Meets A w e (Square.gate w (A.bar t).y want)
    rw [← h.rid]
    exact Square.meets_gate ..

lemma bar (k : Scene) (x : Shot) (t : BarId) (want : Bool) :
    (sweep A p).Sym k x →
    ∃ y : RayId, t.ult A.nb → k.sq = (A.bar t).sq →
      y.ult A.nr ∧
      (A.ray y).sp = Square.spine A t ∧
      (A.ray y).d = projectGap A t x.z ∧
      x.q ((A.bar t).ix false) = projectPipe A t false y ∧
      x.q ((A.bar t).ix true) = projectPipe A t true y ∧
      (edgeSetup A p w).Sym (Square.toHalf d n A t false (atPort A t false k)) y ∧
      (edgeSetup A p w).Sym (Square.toHalf d n A t true (atPort A t true k)) y ∧
      (edgeSetup A p w).Sym (Square.toJoint d n A w t false want
        (atPort A t false k) (atPort A t true k)) y := by
  intro hx
  by_cases hv : t.ult A.nb ∧ k.sq = (A.bar t).sq
  swap; · exact ⟨0, fun ht hs => (hv ⟨ht,hs⟩).elim⟩
  obtain ⟨c,a,rfl,rfl⟩ := hx
  change Config A p at c
  obtain ⟨e,h⟩ := exists_incident c.m hv.1 hv.2.symm
  have hy := c.projects a h
  obtain ⟨half,joint⟩ := Config.links A p w n c want h
  exact ⟨A.rid e a, fun _ _ => ⟨hy.valid, hy.sp, hy.gap, hy.pipe _, hy.pipe _,
    (half _).sym _, (half _).sym _, joint.sym _⟩⟩

omit [Sound] in
private lemma ix_injective (b : Bar) : Function.Injective b.ix := by
  have ne : ∀ i j, i ≠ otherIx i j := by decide
  intro r r' h
  cases r <;> cases r' <;> try rfl
  all_goals
    exfalso
    cases ho : b.o.r <;> simp [Bar.ix, ho] at h <;>
      first | exact ne _ _ h | exact ne _ _ h.symm

lemma hearing (k : Link) (y : RayId) (δ : GapI) (x : RayId) (e : Epoch) :
    (edgeSetup A p w).Pair k y δ x →
    ∃ (t : BarId) (c : Scene),
      t.ult A.nb ∧
      (A.bar t).o.r = false ∧
      (A.bar t).y = x ∧
      c.sq = (A.bar t).sq ∧
      Square.Full A p n e c ∧
      (d.front e (k.port false).i →
        Square.into d n (A.bar t) false (k.port false) = atPort A t false c) ∧
      (d.front e (k.port true).i →
        Square.into d n (A.bar t) true (k.port true) = atPort A t true c) ∧
      (form A c.sq → Vote A p t c y) := by
  rw [edge_pair_iff]
  rintro ⟨g,a,b,hk,rfl,rfl,rfl⟩
  obtain ⟨t,hx,hr,z,m,h,_⟩ := ray_incident A g false b
  have hu := (Atlas.Correct.bar_spec h.ult).sq
  obtain ⟨f,real,full,hf⟩ := Square.fill (p := p) (c := n) (e := e) hu m
    (fun i q => ∀ r, (A.bar t).ix r = i → d.front e (k.port r).i →
      Square.into d n (A.bar t) r (k.port r) = q) (by
      intro i hi
      by_cases ho : ∃ r, (A.bar t).ix r = i ∧ d.front e (k.port r).i
      · obtain ⟨r,rfl,hfront⟩ := ho
        refine ⟨_, ?_, Square.touch_into h (hk.docks r) hfront⟩
        intro r' he _
        rw [ix_injective _ he]
      · obtain ⟨q,hq⟩ := Square.exists_touch A p n e m i hi
        exact ⟨q, fun r h1 h2 => (ho ⟨r,h1,h2⟩).elim, hq⟩)
  let c := Scene.tabulate (A.bar t).sq f
  have port (r : Bool) (hfront : d.front e (k.port r).i) :
      Square.into d n (A.bar t) r (k.port r) = atPort A t r c := by
    simpa only [atPort, c, Scene.port_tabulate] using hf _ (h.reached r) r rfl hfront
  refine ⟨t, c, h.ult, hr, hx, rfl, full, port _, port _, fun ok => ?_⟩
  let cfg : Config A p := ⟨c, ok, z, m, real⟩
  exact ⟨cfg.shot a, cfg.projects a h, cfg, a, rfl, rfl⟩

end OAI.Geometry.PlaneColoring.Band.Tube
