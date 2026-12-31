module

public import OAI.Geometry.PlaneColoring.Book.Atlas.Coverage
public import OAI.Geometry.PlaneColoring.Band.ContextTree
public import OAI.Geometry.PlaneColoring.Angular.Setup

/-!
# Contexts for an active edge

Angular setup reading ray ids. Its key, `Link`, allows arbitrary contexts
at both ends of the edge. Choosing root contexts on one side or both models
half or unconditional constraints. An optional gate records additional
information about the set of rays displayed by an edge.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band
open Book Pipes Angular SIMD

variable {H : Cover} {s : Score H} {d : Tree}

structure Port where
  i : Ctx
  g : GI
deriving Repr, Inhabited, DecidableEq, Codec

def Port.root (d : Tree) (t : Ty) : Port := ⟨d.root t, 0⟩

def Port.compose (b : Port) (g : GI) : Port := ⟨b.i, b.g.comp g⟩

/-- Condition allowing projection from a port `b` to a coarser port `a`. -/
def Port.over (a : Port) (d : Tree) (b : Port) : Prop :=
  d.anc a.i b.i ∧ a.g.valid ∧ d.K a.i (a.g.comp b.g.inv)

namespace PreferredFrames
open Sound Tree.Good

/-- The port's map takes the given view to a fitting frame. -/
def docks (p : PreferredFrames d s) (v : View s) (b : Port) : Prop :=
  ∃ u, v.x = u.x ∧ p.fits u b.i ∧ v.delta u = b.g

namespace docks
variable {p : PreferredFrames d s} {v : View s} {a b : Port} (h : p.docks v b)
include h

lemma anc : d.anc b.i (p.ctx v) := by
  obtain ⟨u, hx, hf, _⟩ := h
  rw [p.ctx_eq hx]
  exact hf.1

lemma valid [d.Good] : d.valid b.i := anc_valid h.anc

lemma ty [d.Good] : d.ty b.i = v.ty := (anc_ty h.anc).trans (p.ty v)

variable [Sound]

lemma stab : b.g.stab v.ty := by
  obtain ⟨u, hx, _, he⟩ := h
  rw [← he]
  exact View.stab_delta _ _ hx

lemma gvalid : b.g.valid := (stab_iff.mp h.stab).1

lemma compose {v' : View s} (e : v'.x = v.x) :
    p.docks v' (b.compose (v'.delta v)) := by
  obtain ⟨u, hx, hf, he⟩ := h
  refine ⟨u, e.trans hx, hf, ?_⟩
  apply frame_inj (View.valid_delta ..) (valid_comp ..)
  simp [← he, View.frame_delta, mul_assoc]

lemma compose_inv {v' : View s} (e : v.x = v'.x) :
    p.docks v' (b.compose (v.delta v').inv) := by
  have eq : (v.delta v').inv = v'.delta v :=
    frame_inj (valid_inv _) (View.valid_delta ..) (by simp [View.frame_delta])
  rw [eq]
  exact h.compose e.symm

/-- The fitting view. -/
def dst : View s := v.turn b.g h.stab

lemma dst_x : h.dst.x = v.x := rfl

lemma dst_delta : v.delta h.dst = b.g := View.delta_turn ..

lemma fit : p.fits h.dst b.i := by
  obtain ⟨u, hx, hf, he⟩ := id h
  have eq : h.dst = u := View.ext _ _ hx (by
    apply frame_inj (View.valid ..) (View.valid ..)
    simp [dst, ← he, View.frame_delta])
  rwa [eq]

variable [d.Good]

lemma lower (ha : a.over d b) : p.docks v a := by
  have f := h.fit.ancestor ha.1
  have k := ha.2.2
  refine ⟨_, by rfl, f.turn k, ?_⟩
  apply frame_inj (View.valid_delta ..) ha.2.1
  simp [dst, View.frame_delta, mul_assoc]

/-- Two ports fitting the same view are related whenever the contexts
are related. -/
lemma over (ha : p.docks v a) (hab : d.anc a.i b.i) : a.over d b := by
  refine ⟨hab, ha.gvalid, ?_⟩
  have x := ha.fit.2
  have y := (h.fit.ancestor hab).2
  rw [p.view_eq h.dst_x] at y
  rw [p.view_eq ha.dst_x] at x
  have eq : a.g.comp b.g.inv =
      ((p.view v).delta ha.dst).comp ((p.view v).delta h.dst).inv := by
    apply frame_inj (valid_comp ..) (valid_comp ..)
    simp [dst, View.frame_delta, mul_assoc]
  rw [eq]
  exact K_comp ha.valid x (K_inv ha.valid y)

lemma front_over {e : Epoch} (hb : d.front e b.i)
    (ha : p.docks v a) (he : d.birth a.i ≤ e) : a.over d b :=
  h.over ha (front_mono ha.anc h.anc hb he)

end docks

variable [Sound] [d.Good] (p : PreferredFrames d s)

lemma docks_root (v : View s) : p.docks v (Port.root d v.ty) :=
  ⟨v, rfl, p.fits_root v, frame_inj (View.valid_delta ..) GI.valid_zero
    (by rw [View.frame_delta, mul_inv_cancel]; exact frame_zero.symm)⟩

lemma docks_front (v : View s) (e : Epoch) :
    ∃ b, p.docks v b ∧ d.front e b.i := by
  obtain ⟨i, hf, ha⟩ := front_anc (p.valid v) (p.leaf v) e
  exact ⟨⟨i, _⟩, ⟨p.view v, (p.view_x v).symm, p.fits_view v ha, rfl⟩, hf⟩

end PreferredFrames

abbrev CanonicalCosets := Table GI

/-- Normalize a port's transform by the subgroup indicated by its context. -/
def canon (d : Tree) (c : CanonicalCosets) (b : Port) : Port :=
  ⟨b.i, c.row ((d.get b.i).grp ++ b.g).toNat⟩

class CanonicalCosets.Good (d : Tree) (c : CanonicalCosets) : Prop where
  change {b} : d.valid b.i → b.g.stab (d.ty b.i) →
    ((canon d c b).g).valid ∧ d.K b.i ((canon d c b).g.comp b.g.inv) ∧
    canon d c (canon d c b) = canon d c b
  unique {a b} : a.i = b.i → d.valid a.i → a.g.stab (d.ty a.i) → b.g.stab (d.ty b.i) →
    d.K a.i (a.g.comp b.g.inv) → canon d c a = canon d c b

namespace PreferredFrames

variable [Sound] [d.Good] (c : CanonicalCosets) [CanonicalCosets.Good d c]
variable {p : PreferredFrames d s} {v : View s} {b : Port}

lemma docks.normalized (h : p.docks v b) : p.docks v (canon d c b) := by
  have h' := CanonicalCosets.Good.change (c := c) h.valid (by rw [h.ty]; exact h.stab)
  exact h.lower ⟨Tree.Good.anc_refl h.valid, h'.1, h'.2.1⟩

lemma docks.idem (h : p.docks v b) : canon d c (canon d c b) = canon d c b :=
  (CanonicalCosets.Good.change h.valid (by rw [h.ty]; exact h.stab)).2.2

lemma docks.unique {a} (ha : p.docks v a) (hb : p.docks v b) (hi : a.i = b.i) :
    canon d c a = canon d c b := by
  have hAnc : d.anc a.i b.i := hi ▸ Tree.Good.anc_refl ha.valid
  exact CanonicalCosets.Good.unique hi ha.valid
    (by rw [ha.ty]; exact ha.stab)
    (by rw [hb.ty]; exact hb.stab)
    (hb.over ha hAnc).2.2

lemma normal_front (p : PreferredFrames d s) (v : View s) (e : Epoch) :
    ∃ b, p.docks v b ∧ d.front e b.i ∧ canon d c b = b := by
  obtain ⟨b, hb, hf⟩ := p.docks_front v e
  exact ⟨_, hb.normalized c, hf, hb.idem c⟩

end PreferredFrames

abbrev Wants := BitVec 16
abbrev Wish := BitVec 4
def wantsBit (m : Wants) (i : Wish) : Bool := m.getLsbD i.toNat

structure Gate where
  pos : Wants
  neg : Wants
deriving Repr, Inhabited, DecidableEq, Codec

def Gate.any : Gate := ⟨0, 0⟩

structure Link where
  sp : Spine
  p0 : Port
  p1 : Port
  gate : Gate
deriving Repr, Inhabited, DecidableEq, Codec

def Link.port (k : Link) (r : Bool) : Port := if r then k.p1 else k.p0

variable (A : Atlas) (p : PreferredFrames d s) (w : RayId → Wants)

/-- Edge meets the gate. -/
def Meets (e : Edge s) (g : Gate) : Prop :=
  (∀ i, wantsBit g.pos i → ∃ a, wantsBit (w (A.rid e a)) i) ∧
  (∀ i, wantsBit g.neg i → ∀ a, ¬wantsBit (w (A.rid e a)) i)

lemma meets_any (e : Edge s) : Meets A w e .any := by
  simp [Meets, wantsBit, Gate.any]

structure Linked (e : Edge s) (k : Link) : Prop where
  sp : e.sp = k.sp
  docks (r : Bool) : p.docks (e.v r) (k.port r)
  meets : Meets A w e k.gate

structure EdgeConfig where
  e : Edge s
  k : Link
  linked : Linked A p w e k

structure EdgeMark where
  wish : Bool
  i : Wish
  r : Bool
  mark : Mark
deriving Repr, Inhabited, DecidableEq, Codec

def portPipe (k : Link) (r : Bool) (y : RayId) : Q :=
  (k.port r).g.q ((A.ray y).q r)

def edgeSlot (r : Bool) : EndId := if r then 1 else 0

def edgeSide (j : EndId) : Bool := j == 1

def edgeParams (d : Tree) : Params Link RayId EdgeMark where
  used _ j := j.ult 2
  ty k j := k.sp.ty (edgeSide j)
  rev k j := (k.port (edgeSide j)).g.rev
  pipe k j := portPipe A k (edgeSide j)
  useA _ := true
  zone _ y := ⟨(A.ray y).d, 0⟩
  mark k m := if m.wish then wantsBit k.gate.pos m.i
              else d.mark (k.port m.r).i m.mark
  twice _ m := !m.wish && d.twice m.mark
  hit k m y := if m.wish then wantsBit (w y) m.i
               else d.hit m.mark (portPipe A k m.r y)

variable [Sound] [Census s] [A.Correct] [A.Good s]

variable {A p w} in
lemma Linked.pipe {e : Edge s} {k : Link} (h : Linked A p w e k) (r : Bool) (a : Ang) :
    portPipe A k r (A.rid e a) = (h.docks r).dst.pipe a := by
  rw [portPipe, Atlas.ray_rid, Edge.q_ray, PreferredFrames.docks.dst, View.pipe_turn]

def edgeSetup : Setup s Link RayId EdgeMark where
  toParams := edgeParams A w d
  Config := EdgeConfig A p w
  key c := c.k
  view c j := (c.linked.docks (edgeSide j)).dst
  ambient c := c.e.f
  pinA c := c.e.a
  read c := A.rid c.e
  ty_ok c j _ := by
    change c.k.sp.ty _ = (c.e.v (edgeSide j)).ty
    rw [Edge.ty, c.linked.sp]
  rev_ok c j _ := by
    rw [PreferredFrames.docks.dst, View.f_turn, ← GI.rev_frame, Sound.frame_comp]
    simp [Edge.rev, edgeParams]
  pipe_ok c j a _ := c.linked.pipe _ _
  pins_ok _ h := by cases h
  zone_ok c a := by simp [edgeParams, Atlas.ray_rid]; rfl
  mark_ok c m := by
    by_cases h : m.wish = true
    · simpa [edgeParams, h] using c.linked.meets.1 m.i
    · simp [edgeParams, h, c.linked.pipe]
      intro hm
      obtain ⟨a, b, ha, hb, ne⟩ := (c.linked.docks m.r).fit.mark hm
      exact ⟨a, ha, fun ht => ⟨b, (ne ht).symm, hb⟩⟩

variable {A p w} {e : Edge s} {k : Link}

lemma Linked.has (h : Linked A p w e k) : (edgeSetup A p w).Has k :=
  ⟨⟨e, k, h⟩, rfl⟩

lemma Linked.sym (h : Linked A p w e k) (a : Ang) :
    (edgeSetup A p w).Sym k (A.rid e a) :=
  ⟨⟨e, k, h⟩, a, rfl, rfl⟩

lemma Linked.pair (h : Linked A p w e k) (a b : Ang) :
    (edgeSetup A p w).Pair k (A.rid e a) ((e.v false).gap a b) (A.rid e b) :=
  ⟨⟨e, k, h⟩, a, b, rfl, rfl, rfl, rfl⟩

lemma edge_has_iff :
    (edgeSetup A p w).Has k ↔ ∃ e, Linked A p w e k := by
  constructor
  · rintro ⟨⟨e, k', h⟩, rfl⟩; exact ⟨e, h⟩
  · rintro ⟨e, h⟩; exact h.has

lemma edge_sym_iff {x} :
    (edgeSetup A p w).Sym k x ↔ ∃ e a, Linked A p w e k ∧ A.rid e a = x := by
  constructor
  · rintro ⟨⟨e, k', h⟩, a, rfl, rfl⟩; exact ⟨e, a, h, rfl⟩
  · rintro ⟨e, a, h, rfl⟩; exact h.sym a

lemma edge_pair_iff {x g y} :
    (edgeSetup A p w).Pair k x g y ↔
      ∃ e a b, Linked A p w e k ∧ A.rid e a = x ∧ (e.v false).gap a b = g ∧ A.rid e b = y := by
  constructor
  · rintro ⟨⟨e, k', h⟩, a, b, rfl, rfl, rfl, rfl⟩; exact ⟨e, a, b, h, rfl, rfl, rfl⟩
  · rintro ⟨e, a, b, h, rfl, rfl, rfl⟩; exact h.pair a b

end OAI.Geometry.PlaneColoring.Band
