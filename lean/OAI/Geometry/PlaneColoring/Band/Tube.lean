module

public import OAI.Geometry.PlaneColoring.Band.Square
public import OAI.Geometry.PlaneColoring.Band.PreferredFrames.Node
public import OAI.Geometry.PlaneColoring.Angular.AdjacentCellEscape

/-!
# Tube sweep

This is the angular word on all four corners in a realized scene,
when all four corners are reached. Its letters (shots) consist of
pipes in the four corner frames and zone with respect to the two
pins (axis directions) in the square frame.

Here we define the setup and derive some basic rules.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.Tube
open Pipes Book Angular SIMD

variable {H : Cover} {s : Score H} {d : Tree}

structure Shot where
  z : Zone
  q0 : Q
  q1 : Q
  q2 : Q
  q3 : Q
deriving Repr, DecidableEq, Inhabited, Codec

def Shot.q (x : Shot) (i : Ix) : Q :=
  if i == 0 then x.q0 else if i == 1 then x.q1 else if i == 2 then x.q2 else x.q3

def MarkValid (d : Tree) (b : Port) (m : Mark) : Bool := d.mark b.i m
def MarkHit (d : Tree) (b : Port) (m : Mark) (q : Q) : Bool := d.hit m (b.g.q q)

variable (A : Atlas) (p : PreferredFrames d s)

def form (u : SqId) : Bool :=
  let sq := A.square u
  sq.c0.reached && sq.c1.reached && sq.c2.reached && sq.c3.reached

def parameters (d : Tree) : Params Scene Shot (Ix × Mark) where
  used _ _ := true
  ty k i := ((A.square k.sq).corner i).ty
  rev _ _ := false
  pipe _ i x := x.q i
  useA _ := true
  useB _ := true
  pins k := (A.square k.sq).d
  zone _ x := x.z
  mark k m := MarkValid d (k.port m.1) m.2
  hit k m x := MarkHit d (k.port m.1) m.2 (x.q m.1)
  twice _ m := d.twice m.2

structure Config where
  k : Scene
  ok : form A k.sq
  z : Place
  m : Match s z (A.square k.sq)
  realized : Realized A p k m

private lemma ix_cases : ∀ i : Ix, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

namespace Config

variable {A p} (c : Config A p)

lemma reached (i : Ix) : ((A.square c.k.sq).corner i).reached := by
  have h := c.ok
  simp only [form, Bool.and_eq_true] at h
  rcases ix_cases i with rfl|rfl|rfl|rfl
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

def view (i : Ix) : View s := c.m.view i (c.reached i)

lemma docks (i : Ix) : p.docks (c.view i) (c.k.port i) := c.realized.docks ..

def shot (a : Ang) : Shot :=
  ⟨⟨diff c.z.f c.z.a a, diff c.z.f c.z.b a⟩,
    (c.view 0).pipe a, (c.view 1).pipe a, (c.view 2).pipe a, (c.view 3).pipe a⟩

lemma pipe (a : Ang) (i : Ix) : (c.shot a).q i = (c.view i).pipe a := by
  rcases ix_cases i with rfl|rfl|rfl|rfl <;> rfl

variable [Sound]

lemma rev (i : Ix) : (c.view i).f.rev = c.z.f.rev := c.m.rev ..

lemma gap (a b : Ang) (i : Ix) : (c.view i).gap a b = diff c.z.f a b := by
  simp only [View.gap, Frame.sgn, GI.rev_frame, diff, c.rev]
  rfl

variable [Census s]

lemma via (a : Ang) (i : Ix) :
    (c.k.port i).g.q ((c.shot a).q i) = (c.docks i).dst.pipe a := by
  rw [c.pipe, PreferredFrames.docks.dst, View.pipe_turn]

end Config

variable [Sound] [Census s]

def sweep : Setup s Scene Shot (Ix × Mark) where
  toParams := parameters A d
  Config := Config A p
  key c := c.k
  view c := c.view
  ambient c := c.z.f
  pinA c := c.z.a
  pinB c := c.z.b
  read c := c.shot
  ty_ok c i _ := (c.m.ty ..).symm
  rev_ok c i _ := by rw [c.rev, Bool.xor_self]; rfl
  pipe_ok c i a _ := c.pipe a i
  pins_ok c _ := ⟨rfl, c.m.gap⟩
  zone_ok _ _ := rfl
  mark_ok c := by
    rintro ⟨i,m⟩ hm
    obtain ⟨a,b,ha,hb,hne⟩ := (c.docks i).fit.mark hm
    simp only [parameters, MarkHit, c.via]
    exact ⟨a, ha, fun ht => ⟨b, (hne ht).symm, hb⟩⟩

lemma enter (n : CanonicalCosets) (e : Epoch) (k : Scene) :
    Square.Full A p n e k →
    form A k.sq →
    (sweep A p).Has k := by
  rintro ⟨⟨z,m,hr⟩,_⟩ ok
  exact ⟨⟨k,ok,z,m,hr⟩, rfl⟩

lemma node [d.Good] (k : Scene) (x : Shot) (δ : GapI) (y : Shot) (i : Ix) :
    (sweep A p).Pair k x δ y →
    p.node.Pair (k.port i).i ((k.port i).g.q (x.q i)) ((k.port i).g.gap δ)
      ((k.port i).g.q (y.q i)) := by
  rintro ⟨c,a,b,rfl,rfl,rfl,rfl⟩
  change Config A p at c
  refine PreferredFrames.node_pair.mpr ⟨_, a, b, (c.docks i).fit, (c.via a i).symm, ?_, (c.via b i).symm⟩
  rw [PreferredFrames.docks.dst, View.gap_turn, c.gap]
  rfl

def sig (_ : Scene) (x : Shot) (side : Bool) : Mask × Mask × Mask × Mask :=
  (x.q0.letter side, x.q1.letter side, x.q2.letter side, x.q3.letter side)

lemma sigRegular [SweepHypotheses s] : (sweep A p).SigRegular sig := by
  intro c
  change Config A p at c
  have h (i : Ix) := (regular_single _ (c.rev i)).map Signed.letter
  exact (h 0).pair ((h 1).pair ((h 2).pair (h 3)))

/-- Coverage demands on the word: a zone (if `cell`), optionally
at a specified gap from the reference occurrence; or a mark at
one of the four ports. -/
structure Need where
  cell : Bool
  i : Ix
  m : Mark
  z : Zone
  d : GapI
deriving Repr, DecidableEq, Inhabited, Codec

def validHas (d : Tree) (k : Scene) (r : Need) : Bool :=
  if r.cell then (parameters A d).validZone k r.z
  else MarkValid d (k.port r.i) r.m

def validSym (d : Tree) (k : Scene) (x : Shot) (r : Need) : Bool :=
  validHas A d k r && (!r.cell || (parameters A d).compat k x.z r.d r.z)

def hit (d : Tree) (k : Scene) (r : Need) (y : Shot) : Bool :=
  if r.cell then y.z == r.z else MarkHit d (k.port r.i) r.m (y.q r.i)

lemma has_need (k : Scene) (r : Need) :
    (sweep A p).Has k →
    ∃ y,
      (sweep A p).Sym k y ∧
      (validHas A d k r → hit d k r y) := by
  rintro ⟨c,rfl⟩
  by_cases hv : validHas A d ((sweep A p).key c) r
  · cases hc : r.cell
    · simp [validHas, hc] at hv
      obtain ⟨b,h,_⟩ := (sweep A p).mark_ok c (r.i,r.m) hv
      exact ⟨_, ⟨c,b,rfl,rfl⟩, fun _ => by simp [hit, hc]; exact h⟩
    · simp [validHas, hc] at hv
      obtain ⟨b,h⟩ := (sweep A p).exists_zone c r.z hv
      exact ⟨_, ⟨c,b,rfl,rfl⟩, fun _ => by simp [hit, hc]; exact h⟩
  · exact ⟨_, ⟨c,0,rfl,rfl⟩, fun h => (hv h).elim⟩

lemma sym_need (k : Scene) (x : Shot) (r : Need) :
    (sweep A p).Sym k x →
    ∃ y δ,
      (sweep A p).Pair k x δ y ∧
      (validSym A d k x r → hit d k r y ∧ (r.cell → δ = r.d)) := by
  rintro ⟨c,a,rfl,rfl⟩
  by_cases hv : validSym A d ((sweep A p).key c) ((sweep A p).read c a) r
  · cases hc : r.cell
    · simp [validSym, validHas, hc] at hv
      obtain ⟨b,h,_⟩ := (sweep A p).mark_ok c (r.i,r.m) hv
      exact ⟨_, _, ⟨c,a,b,rfl,rfl,rfl,rfl⟩, fun _ => by simp [hit, hc]; exact h⟩
    · simp [validSym, validHas, hc] at hv
      obtain ⟨b,hg,h⟩ := (sweep A p).aim c a hv.1 hv.2
      exact ⟨_, _, ⟨c,a,b,rfl,rfl,hg,rfl⟩, fun _ => by simp [hit, hc]; exact h⟩
  · exact ⟨_, _, ⟨c,a,a,rfl,rfl,rfl,rfl⟩, fun h => (hv h).elim⟩

end OAI.Geometry.PlaneColoring.Band.Tube
