module

public import OAI.Geometry.PlaneColoring.Band.Square.Bar

/-!
# Transport at a corner

A *turn* records, for all occurrences of a ray at an endpoint,
an alternative bar at that corner (perhaps the other edge of the
square, perhaps just another orientation). When the destination spine,
side and transport are fixed across those occurrences, we may already
be able to rule out that endpoint independently of the occurrence;
sometimes even the destination ray is fixed.

Here we give the rules to justify such shorthand. Each advertised
turn is checked against the atlas. This lets the proof factor through
ports on the destination edge before enumerating squares.

There is no assumption here that the table of turns is complete.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.Square
open Book Pipes Angular SIMD

abbrev TurnId := BitVec 24

structure Turn where
  y : RayId
  r : Bool
  toSpine : Spine
  toSide : Bool
  g : GI
  fixed : Bool
  z : RayId
  offset : BitVec 24
deriving Inhabited, Codec

structure Step where
  bar : BarId
  y : RayId
deriving Inhabited, Codec

def Turn.fromSide (e : Turn) (y : RayId) (r : Bool) : Prop :=
  e.y = y ∧ e.r = r

def Turn.destination (d : Tree) (c : CanonicalCosets) (e : Turn) (b : Port) : Link :=
  half d e.toSpine e.toSide (canon d c (b.compose e.g))

structure Turns where
  size : TurnId
  turns : Table Turn
  pos : Table (BitVec 6)
  steps : Table Step

def Turns.turn (T : Turns) (j : TurnId) : Turn :=
  T.turns.row j.toNat

def Turns.step (T : Turns) (j : TurnId) (t : BarId) : Step :=
  T.steps.row ((T.turn j).offset + (T.pos.row t.toNat).setWidth 24).toNat

def Step.Valid (A : Atlas) (t : BarId) (e : Turn) (s : Step) : Prop :=
  s.bar.ult A.nb ∧
  s.y = (A.bar s.bar).y ∧
  (A.bar s.bar).sq = (A.bar t).sq ∧
  (A.bar s.bar).ix e.toSide = (A.bar t).ix e.r ∧
  e.toSpine = spine A s.bar ∧
  e.g = ((A.bar t).g e.r).comp ((A.bar s.bar).g e.toSide).inv ∧
  (e.fixed → e.z = s.y)

def Turns.Ok (A : Atlas) (T : Turns) (j : TurnId) (t : BarId) : Prop :=
  j.ult T.size → t.ult A.nb →
    (T.turn j).fromSide (A.bar t).y (A.bar t).o.r →
    (T.step j t).Valid A t (T.turn j)

variable {H : Cover} {s : Score H} {d : Tree}
variable (A : Atlas) (p : PreferredFrames d s) (w : RayId → Wants) (c : CanonicalCosets)

/-- An occurrence of y by way of t, with endpoint port b transported to
the corner. -/
def Through (y : RayId) (r : Bool) (b : Port) (t : BarId) : Prop :=
  t.ult A.nb ∧ (A.bar t).o.r = r ∧ (A.bar t).y = y ∧
  ∃ (z : Place) (m : Match s z (A.square (A.bar t).sq)), ∃ h,
    p.docks (m.view ((A.bar t).ix r) h) (b.compose ((A.bar t).g r))

variable [Sound] [Census s] [A.Correct] [A.Good s] [d.Good] [CanonicalCosets.Good d c]

lemma edge_through (k y e r) :
    (edgeSetup A p w).Sym k y →
      ∃ t : BarId, t.ult A.nb ∧ (A.bar t).o.r = r ∧ (A.bar t).y = y ∧
        Through A p y r (k.port r) t ∧ Any A s (A.bar t).sq ∧
        (d.front e (k.port r).i →
          One A p c e (A.bar t).sq ((A.bar t).ix r) (into d c (A.bar t) r (k.port r))) := by
  intro h
  obtain ⟨g, a, hk, rfl⟩ := edge_sym_iff.mp h
  obtain ⟨t, hy, hr, z, m, hi, -⟩ := ray_incident A g r a
  have hu := (Atlas.Correct.bar_spec hi.ult).sq
  exact ⟨t, hi.ult, hr, hy,
    ⟨hi.ult, hr, hy, z, m, _, hi.docks_corner r (hk.docks r)⟩, ⟨z, m, hu⟩,
    fun hf => ⟨z, m, hu, touch_into hi (hk.docks r) hf⟩⟩

private lemma compose (b : Port) (g h : GI) :
    (b.compose g).compose h = b.compose (g.comp h) := by
  have e : (b.g.comp g).comp h = b.g.comp (g.comp h) :=
    Sound.frame_inj (Sound.valid_comp ..) (Sound.valid_comp ..) (by simp [mul_assoc])
  simp [Port.compose, e]

/-- Follow the turn using the atlas occurrence. -/
private lemma follow {y r b t} (h : Through A p y r b t)
    {e : Turn} {x : Step} (hr : e.r = r) (hv : x.Valid A t e) :
    (edgeSetup A p w).Sym (e.destination d c b) x.y := by
  subst r
  obtain ⟨_, _, _, z, m, reach, hd⟩ := h
  obtain ⟨ht, hy, hu, hi, hsp, hg, _⟩ := hv
  obtain ⟨g, h⟩ := exists_incident m ht hu
  have dock : p.docks (g.v e.toSide) (canon d c (b.compose e.g)) := by
    rw [hg, ← compose]
    apply PreferredFrames.docks.normalized
    apply h.docks_edge
    simp only [hi]
    exact hd

  rw [hy, Turn.destination, hsp]
  refine edge_sym_iff.mpr ⟨g, _, ⟨sp_eq h, ?_, meets_any ..⟩, h.rid⟩
  intro r'
  have root := docks_root p h r'
  generalize e.toSide = r at dock ⊢
  cases r <;> cases r'
  · exact dock
  · exact root
  · exact root
  · exact dock

lemma turn_through (T : Turns) (ok : ∀ j t, T.Ok A j t) (y r b t) (j : TurnId) :
    Through A p y r b t →
    j.ult T.size → (T.turn j).fromSide y r →
      (edgeSetup A p w).Has ((T.turn j).destination d c b) ∧
      ((T.turn j).fixed →
        (edgeSetup A p w).Sym ((T.turn j).destination d c b) (T.turn j).z) ∧
      (edgeSetup A p w).Sym ((T.turn j).destination d c b) (T.step j t).y := by
  intro h hj hf
  have hv := ok j t hj h.1 (by rw [h.2.1, h.2.2.1]; exact hf)
  have target := follow A p w c h hf.2 hv
  refine ⟨?_, ?_, target⟩
  · obtain ⟨g, _, hk, _⟩ := edge_sym_iff.mp target
    exact hk.has
  · intro he
    rwa [hv.2.2.2.2.2.2 he]

end OAI.Geometry.PlaneColoring.Band.Square
