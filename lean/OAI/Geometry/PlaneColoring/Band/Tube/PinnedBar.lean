module

public import OAI.Geometry.PlaneColoring.Band.Tube.Hearing

/-!
# Tube projection to a pinned bar

A deterministic version of the bar rule. In addition to
recovering the projected ray, consider it relative to the
**other** axis: this also yields a ray pair with one ray pinned.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.Tube
open Pipes Book Angular SIMD

variable {H : Cover} {s : Score H} {d : Tree}
variable (A : Atlas) (p : PreferredFrames d s) (w : RayId → Wants) (n : CanonicalCosets)

/-- Get the pipe at a bar endpoint, via the corner's pipe. -/
def pushPipe (t : BarId) (r : Bool) (x : Shot) : Q :=
  ((A.bar t).g r).q (x.q ((A.bar t).ix r))

def projected (t : BarId) (x : Shot) : Ray :=
  ⟨Square.spine A t, projectGap A t x.z, pushPipe A t false x, pushPipe A t true x⟩

/-- Gap from the pinned ray of a bar to the zone, as seen in side 0 coordinates. -/
def pinnedGap (t : BarId) (z : Zone) : GapI :=
  let b := A.bar t
  (b.g false).gap (offset b.i (!b.j) z)

variable [Sound]

namespace Config

variable {A p} (c : Config A p) (a : Ang)
variable [Census s] [A.Correct] {t : BarId} {e : Edge s}

lemma pin_gap (h : Incident A c.m t e) :
    (e.v false).gap (c.z.dir (A.bar t).i (!(A.bar t).j)) a =
      pinnedGap A t (c.shot a).z := by
  let i := (A.bar t).ix false
  have hd : (c.view i).delta (e.v false) = (A.bar t).g false :=
    (h.bar_side false).delta
  unfold pinnedGap
  dsimp only
  rw [offset_eq, ← c.gap _ _ i, ← hd, View.gap_delta]

lemma ray_shot [A.Good s] (h : Incident A c.m t e) :
    A.ray (A.rid e a) = projected A t (c.shot a) := by
  have hp (r : Bool) :
      (A.ray (A.rid e a)).q r = pushPipe A t r (c.shot a) := by
    have hd : (c.view ((A.bar t).ix r)).delta (e.v r) = (A.bar t).g r :=
      (h.bar_side r).delta
    rw [Atlas.ray_rid, Edge.q_ray, pushPipe, c.pipe, ← hd, View.pipe_delta]
    exact (h.bar_side r).view_x
  have hx := c.projects a h
  rw [projected, ← hp, ← hp, ← hx.sp, ← hx.gap]
  rfl

end Config

variable [Census s] [A.Correct] [A.Good s] [d.Good] [CanonicalCosets.Good d n]

/-- A trial link. Each endpoint can be included or not independently;
the other endpoint information is replaced with a root. -/
def testLink (d : Tree) (n : CanonicalCosets) (A : Atlas) (w : RayId → Wants)
    (t : BarId) (left right want : Bool) (a b : Port) : Link :=
  let sp := Square.spine A t
  ⟨sp,
    if left then Square.across d n (A.bar t) false a else .root d (sp.ty false),
    if right then Square.across d n (A.bar t) true b else .root d (sp.ty true),
    Square.gate w (A.bar t).y want⟩

lemma pinned (k : Scene) (x : Shot) (t : BarId) (y : RayId) (left right want : Bool) :
    (sweep A p).Sym k x →
    t.ult A.nb → k.sq = (A.bar t).sq →
    y.ult A.nr → A.ray y = projected A t x →
    (edgeSetup A p w).Pair
      (testLink d n A w t left right want (atPort A t false k) (atPort A t true k))
      (A.bar t).y (pinnedGap A t x.z) y := by
  rintro ⟨c, a, rfl, rfl⟩ ht hs hv hy
  change Config A p at c
  obtain ⟨e,h⟩ := exists_incident c.m ht hs.symm
  have rid : A.rid e a = y :=
    Atlas.Correct.ray_inj (Atlas.rid_ult ..) hv ((c.ray_shot a h).trans hy.symm)
  have joint := (Config.links A p w n c want h).2
  refine edge_pair_iff.mpr ⟨e, _, a, ?_, h.rid, c.pin_gap a h, rid⟩
  refine ⟨joint.sp, fun r => ?_, joint.meets⟩
  have hd := Square.docks_root p h r
  cases r
  · cases left
    · exact hd
    · exact joint.docks false
  · cases right
    · exact hd
    · exact joint.docks true

end OAI.Geometry.PlaneColoring.Band.Tube
