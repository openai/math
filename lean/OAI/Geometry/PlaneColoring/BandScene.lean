module

public import OAI.Geometry.PlaneColoring.Band.Link

/-!
# Scenes

A scene specifies ports at all reached corners of an atlas square.
A port may be at any depth of the tree; root ports can be used where
no condition is desired. Ports can vary independently, even on
degenerate squares.

Scenes communicate with link constraints through the bar incidences.
Every realized square realizes a physical edge at each of its bars.
Conversely every ray observed at an edge occurs via such a bar.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring
open Book Pipes SIMD

namespace Book.Bar

/-- Corner at endpoint `r`. -/
def ix (b : Bar) (r : Bool) : Ix :=
  if r == b.o.r then b.i else otherIx b.i b.j

/-- Map from square corner frame to spine endpoint frame. -/
def g (b : Bar) (r : Bool) : GI :=
  if r == b.o.r then b.o.g else b.far.g

end Book.Bar
namespace Band

variable {H : Cover} {s : Score H} {d : Tree}

structure Scene where
  sq : SqId
  h0 : Port
  h1 : Port
  h2 : Port
  h3 : Port
deriving Repr, Inhabited, DecidableEq, Codec

namespace Scene

def port (c : Scene) (i : Ix) : Port :=
  if i == 0 then c.h0 else if i == 1 then c.h1 else if i == 2 then c.h2 else c.h3

def tabulate (sq : SqId) (p : Ix → Port) : Scene :=
  ⟨sq, p 0, p 1, p 2, p 3⟩

@[simp] lemma sq_tabulate (sq : SqId) (p : Ix → Port) :
    (tabulate sq p).sq = sq := rfl

@[simp] lemma port_tabulate (sq : SqId) (p : Ix → Port) (i : Ix) :
    (tabulate sq p).port i = p i := by
  have : ∀ i : Ix, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases this i with rfl|rfl|rfl|rfl <;> rfl

@[simp] lemma tabulate_port (c : Scene) : tabulate c.sq c.port = c := rfl

def barPort (c : Scene) (b : Bar) (r : Bool) : Port :=
  (c.port (b.ix r)).compose (b.g r).inv

def barLink (A : Atlas) (c : Scene) (t : BarId) (gate : Gate) : Link :=
  let b := A.bar t
  ⟨(A.ray b.y).sp, c.barPort b false, c.barPort b true, gate⟩

@[simp] lemma port_barLink (A : Atlas) (c : Scene) (t : BarId) (gate : Gate) (r : Bool) :
    (barLink A c t gate).port r = c.barPort (A.bar t) r := by
  cases r <;> rfl

end Scene

variable (A : Atlas) (p : PreferredFrames d s)

structure Realized (c : Scene) {z : Place} (m : Match s z (A.square c.sq)) : Prop where
  ult : c.sq.ult A.ns
  docks (i : Ix) (hi : ((A.square c.sq).corner i).reached) : p.docks (m.view i hi) (c.port i)
  dummy (i : Ix) (hi : ¬ ((A.square c.sq).corner i).reached) : c.port i = default

def Played (c : Scene) : Prop :=
  ∃ z, ∃ m : Match s z (A.square c.sq), Realized A p c m

variable {A p} {sq : SqId} {z : Place} {c : Scene}

lemma Realized.played {m : Match s z (A.square c.sq)}
    (h : Realized A p c m) : Played A p c := ⟨z, m, h⟩

lemma exists_realized (hsq : sq.ult A.ns) (m : Match s z (A.square sq))
    (P : Ix → Port → Prop)
    (hs : ∀ i, ∀ hi : ((A.square sq).corner i).reached,
      ∃ b, P i b ∧ p.docks (m.view i hi) b) :
    ∃ f : Ix → Port, Realized A p (.tabulate sq f) m ∧
      ∀ i, ((A.square sq).corner i).reached → P i (f i) := by
  let f : Ix → Port := fun i =>
    if hi : ((A.square sq).corner i).reached then (hs i hi).choose else default
  have hf (i : Ix) (hi : ((A.square sq).corner i).reached) :
      P i (f i) ∧ p.docks (m.view i hi) (f i) := by
    simp only [f, dite_eq_left hi]
    exact (hs i hi).choose_spec
  refine ⟨f, ⟨hsq, fun i hi => ?_, fun i hi => ?_⟩, fun i hi => (hf i hi).1⟩
  · rw [Scene.port_tabulate]
    exact (hf i hi).2
  · rw [Scene.port_tabulate]
    exact dite_eq_right hi

/-- Incidence of a particular physical edge with a particular realized square. -/
structure Incident (A : Atlas) (m : Match s z (A.square sq)) (t : BarId) (e : Edge s) : Prop where
  ult : t.ult A.nb
  sq_eq : (A.bar t).sq = sq
  bar : BarMatch m e (A.bar t).i (A.bar t).j (A.bar t).o

variable [Sound] [Census s] [A.Correct] {t : BarId}

lemma exists_incident (m : Match s z (A.square sq))
    (ht : t.ult A.nb) (hsq : (A.bar t).sq = sq) : ∃ e, Incident A m t e := by
  subst sq
  obtain ⟨e, h⟩ := A.match_bar ht m
  exact ⟨e, ht, rfl, h⟩

namespace Incident

variable {m : Match s z (A.square sq)} {e : Edge s} (h : Incident A m t e)
include h

lemma ray :
    A.ray (A.bar t).y = e.ray (z.dir (A.bar t).i (!(A.bar t).j)) := by
  rcases h with ⟨ht, rfl, hb⟩
  exact A.match_ray ht hb

lemma rid [A.Good s] :
    A.rid e (z.dir (A.bar t).i (!(A.bar t).j)) = (A.bar t).y :=
  (A.rid_eq ..).mpr ⟨(Atlas.Correct.bar_spec h.ult).y, h.ray⟩

lemma bar_side (r : Bool) :
    BarMatch m e ((A.bar t).ix r) (A.bar t).j ⟨r, (A.bar t).g r⟩ := by
  rcases h with ⟨ht, rfl, hb⟩
  simp only [Bar.ix, Bar.g, beq_iff_eq]
  split
  · subst r
    exact hb
  · rename_i hr
    have aux : ∀ r b : Bool, r ≠ b → r = !b := by decide
    have := aux _ _ hr
    rw [(Atlas.Correct.bar_spec ht).far, this]
    exact hb.other

lemma reached (r : Bool) : ((A.square sq).corner ((A.bar t).ix r)).reached :=
  (h.bar_side r).reached

lemma docks_edge (r : Bool) {b : Port}
    (hb : p.docks (m.view ((A.bar t).ix r) (h.reached r)) b) :
    p.docks (e.v r) (b.compose ((A.bar t).g r).inv) := by
  simpa only [(h.bar_side r).delta] using hb.compose_inv (h.bar_side r).view_x

lemma docks_corner (r : Bool) {b : Port} (hb : p.docks (e.v r) b) :
    p.docks (m.view ((A.bar t).ix r) (h.reached r)) (b.compose ((A.bar t).g r)) := by
  simpa only [(h.bar_side r).delta] using hb.compose (h.bar_side r).view_x

end Incident

lemma Realized.linked {m : Match s z (A.square c.sq)} (h : Realized A p c m)
    {e} (hi : Incident A m t e) {w g} (hg : Meets A w e g) :
    Linked A p w e (c.barLink A t g) where
  sp := (congrArg Ray.sp hi.ray).symm
  docks r := by
    rw [Scene.port_barLink]
    exact hi.docks_edge r (h.docks ..)
  meets := hg

lemma ray_incident (A : Atlas) [A.Correct] [A.Good s] (e : Edge s) (r : Bool) (a : Ang) :
    ∃ t, (A.bar t).y = A.rid e a ∧ (A.bar t).o.r = r ∧
      ∃ z, ∃ m : Match s z (A.square (A.bar t).sq),
        Incident A m t e ∧ z.dir (A.bar t).i (!(A.bar t).j) = a := by
  obtain ⟨t, ht, hr, _, z, m, hb, rfl⟩ := A.ray_bar e r a
  have hi : Incident A m t e := ⟨ht, rfl, hb⟩
  exact ⟨t, hi.rid.symm, hr, z, m, hi, rfl⟩

end Band
end OAI.Geometry.PlaneColoring
