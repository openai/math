module

public import OAI.Geometry.PlaneColoring.Band.Square

/-!
# Bar constraints

Projection from squares with prescribed corners yields corresponding
constraints on realized links. In the opposite direction, observation
of a ray at a realized link gives one of its listed occurrences. Port
transports are canonicalized in both directions.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.Square
open Book Pipes Angular

def into (d : Tree) (c : CanonicalCosets) (b : Bar) (r : Bool) (a : Port) : Port :=
  canon d c (a.compose (b.g r))

def across (d : Tree) (c : CanonicalCosets) (b : Bar) (r : Bool) (a : Port) : Port :=
  canon d c (a.compose (b.g r).inv)

def spine (A : Atlas) (t : BarId) : Spine :=
  (A.ray (A.bar t).y).sp

def unconditional (d : Tree) (sp : Spine) : Link :=
  ⟨sp, .root d (sp.ty false), .root d (sp.ty true), .any⟩

def half (d : Tree) (sp : Spine) (r : Bool) (a : Port) : Link :=
  ⟨sp, if r then .root d (sp.ty false) else a, if r then a else .root d (sp.ty true), .any⟩

def toHalf (d : Tree) (c : CanonicalCosets) (A : Atlas) (t : BarId) (r : Bool) (a : Port) : Link :=
  half d (spine A t) r (across d c (A.bar t) r a)

def gate (w : RayId → Wants) (y : RayId) (want : Bool) : Gate :=
  if want && wantsBit (w y) 0 then ⟨1, 0⟩ else .any

def toJoint (d : Tree) (c : CanonicalCosets) (A : Atlas) (w : RayId → Wants)
    (t : BarId) (r : Bool) (want : Bool) (a b : Port) : Link :=
  ⟨spine A t, across d c (A.bar t) false (if r then b else a),
    across d c (A.bar t) true (if r then a else b), gate w (A.bar t).y want⟩

variable {H : Cover} {s : Score H} {d : Tree}
variable (A : Atlas) (p : PreferredFrames d s) (w : RayId → Wants) (c : CanonicalCosets)

lemma meets_gate (g : Edge s) (a : Ang) (want : Bool) :
    Meets A w g (gate w (A.rid g a) want) := by
  unfold gate
  split
  · rename_i h
    have aux : ∀ i : Wish, wantsBit 1 i → i = 0 := by decide
    constructor
    · intro i hi
      rw [aux i hi]
      exact ⟨a, (Bool.and_eq_true ..).mp h |>.2⟩
    · simp [wantsBit]
  · exact meets_any ..

variable [Sound] [Census s] [A.Correct] [d.Good] [CanonicalCosets.Good d c]

section Aux
variable {A p c} {u : SqId} {z : Place} {t : BarId} {m : Match s z (A.square u)}
variable {g : Edge s} (h : Incident A m t g) {r : Bool} {e : Epoch} {a : Port}
include h

lemma sp_eq : g.sp = spine A t :=
  (congrArg Ray.sp h.ray).symm

lemma docks_across (ha : Touch A p c e m ((A.bar t).ix r) a) :
    p.docks (g.v r) (across d c (A.bar t) r a) := by
  obtain ⟨_, hd, -⟩ := ha
  exact (h.docks_edge r hd).normalized c

lemma touch_into (hd : p.docks (g.v r) a) (hf : d.front e a.i) :
    Touch A p c e m ((A.bar t).ix r) (into d c (A.bar t) r a) :=
  ⟨h.reached r, (h.docks_corner r hd).normalized c, hf, (h.docks_corner r hd).idem c⟩

variable (p) in
lemma docks_root (r : Bool) : p.docks (g.v r) (.root d ((spine A t).ty r)) := by
  rw [← sp_eq h, ← Edge.ty]
  exact p.docks_root _

end Aux

variable [A.Good s]

lemma any_bar (u t) :
    Any A s u → t.ult A.nb → (A.bar t).sq = u →
      (edgeSetup A p w).Sym (unconditional d (spine A t)) (A.bar t).y := by
  rintro ⟨z, m, -⟩ ht hs
  obtain ⟨g, h⟩ := exists_incident m ht hs
  refine edge_sym_iff.mpr ⟨g, _, ⟨sp_eq h, ?_, meets_any ..⟩, h.rid⟩
  intro r
  have := docks_root p h r
  cases r <;> exact this

lemma one_bar (e u i a) (t : BarId) (r : Bool) :
    One A p c e u i a → t.ult A.nb → (A.bar t).sq = u → (A.bar t).ix r = i →
      (edgeSetup A p w).Sym (toHalf d c A t r a) (A.bar t).y := by
  rintro ⟨z, m, _, ha⟩ ht hs rfl
  obtain ⟨g, h⟩ := exists_incident m ht hs
  refine edge_sym_iff.mpr ⟨g, _, ⟨sp_eq h, ?_, meets_any ..⟩, h.rid⟩
  intro r'
  have h₁ := docks_across h ha
  have h₂ := docks_root p h r'
  cases r <;> cases r'
  · exact h₁
  · exact h₂
  · exact h₂
  · exact h₁

omit [A.Good s] in
/-- Round trip for use in whitelist joins. -/
lemma one_inverse (e u i a) (t : BarId) (r : Bool) :
    One A p c e u i a → t.ult A.nb → (A.bar t).sq = u → (A.bar t).ix r = i →
      d.front e ((toHalf d c A t r a).port r).i ∧
      into d c (A.bar t) r (canon d c ((toHalf d c A t r a).port r)) = a := by
  rintro ⟨z, m, _, ha⟩ ht hs rfl
  rw [show (toHalf d c A t r a).port r = across d c (A.bar t) r a by cases r <;> rfl]
  obtain ⟨g, h⟩ := exists_incident m ht hs
  have hd := h.docks_corner r ((docks_across h ha).normalized c)
  obtain ⟨_, ha, hf, hc⟩ := ha
  exact ⟨hf, (hd.unique c ha rfl).trans hc⟩

lemma two_bar (e u i a j b) (t : BarId) (r want : Bool) :
    Two A p c e u i a j b → t.ult A.nb → (A.bar t).sq = u →
      (A.bar t).ix r = i → (A.bar t).ix (!r) = j →
      (edgeSetup A p w).Sym (toJoint d c A w t r want a b) (A.bar t).y := by
  rintro ⟨z, m, _, ha, hb, -⟩ ht hs rfl rfl
  obtain ⟨g, h⟩ := exists_incident m ht hs
  refine edge_sym_iff.mpr ⟨g, _, ⟨sp_eq h, ?_, ?_⟩, h.rid⟩
  · intro r'
    have h₁ := docks_across h ha
    have h₂ := docks_across h hb
    cases r <;> cases r'
    · exact h₁
    · exact h₂
    · exact h₂
    · exact h₁
  · change Meets A w g (gate w (A.bar t).y want)
    rw [← h.rid]
    exact meets_gate ..

omit [d.Good] in
lemma edge_any (k y) :
    (edgeSetup A p w).Sym k y →
      ∃ t : BarId, t.ult A.nb ∧ (A.bar t).o.r = false ∧ (A.bar t).y = y ∧
        Any A s (A.bar t).sq := by
  intro h
  obtain ⟨g, a, _, rfl⟩ := edge_sym_iff.mp h
  obtain ⟨t, hy, hr, z, m, hi, -⟩ := ray_incident A g false a
  exact ⟨t, hi.ult, hr, hy, z, m, (Atlas.Correct.bar_spec hi.ult).sq⟩

lemma edge_one (k y e r) :
    (edgeSetup A p w).Sym k y →
      ∃ t : BarId, t.ult A.nb ∧ (A.bar t).o.r = false ∧ (A.bar t).y = y ∧
        (d.front e (k.port r).i →
          One A p c e (A.bar t).sq ((A.bar t).ix r) (into d c (A.bar t) r (k.port r))) := by
  intro h
  obtain ⟨g, a, hk, rfl⟩ := edge_sym_iff.mp h
  obtain ⟨t, hy, hr, z, m, hi, -⟩ := ray_incident A g false a
  exact ⟨t, hi.ult, hr, hy, fun hf =>
    ⟨z, m, (Atlas.Correct.bar_spec hi.ult).sq, touch_into hi (hk.docks r) hf⟩⟩

lemma edge_two (k y e) :
    (edgeSetup A p w).Sym k y →
      ∃ t : BarId, t.ult A.nb ∧ (A.bar t).o.r = false ∧ (A.bar t).y = y ∧
        (d.front e k.p0.i → d.front e k.p1.i →
          Two A p c e (A.bar t).sq
            ((A.bar t).ix false) (into d c (A.bar t) false k.p0)
            ((A.bar t).ix true) (into d c (A.bar t) true k.p1)) := by
  intro h
  obtain ⟨g, a, hk, rfl⟩ := edge_sym_iff.mp h
  obtain ⟨t, hy, hr, z, m, hi, -⟩ := ray_incident A g false a
  refine ⟨t, hi.ult, hr, hy, fun h₀ h₁ =>
    ⟨z, m, (Atlas.Correct.bar_spec hi.ult).sq, touch_into hi (hk.docks false) h₀,
      touch_into hi (hk.docks true) h₁, fun he => False.elim ?_⟩⟩
  have aux : ∀ i j, i ≠ otherIx i j := by decide
  simp [Bar.ix, hr, aux] at he

end OAI.Geometry.PlaneColoring.Band.Square
