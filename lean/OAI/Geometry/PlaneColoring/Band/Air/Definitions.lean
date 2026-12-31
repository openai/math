module
public import OAI.Geometry.PlaneColoring.Band.Square
public import OAI.Geometry.PlaneColoring.Band.PreferredFrames.Node
public import OAI.Geometry.PlaneColoring.Band.Air.Faces
public import OAI.Geometry.PlaneColoring.Band.Air.TipDistance

/-!
# Air constraints

We project the geometric constraints on arms to a smaller set of variables. Scene
and link consistency impose further conditions on these projections.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.Air
open Book Pipes

/-- Bows are stored canonically under exchange. -/
def ordered (x : Pair) : Bool :=
  x.d.ult 7 && ((x.d != 0 && x.d != 6) || !(x.q.ult x.p))

def bow (x : Pair) : Pair :=
  if ordered x then x else x.swap

lemma ordered_gap {x : Pair} (h : ordered x) : x.d ≤ 6 := by
  have h7 : x.d.ult 7 := (Bool.and_eq_true_iff.mp h).1
  apply (by decide : ∀ d : GapI, d.ult 7 → d ≤ 6) _ h7

lemma bow_spec (x : Pair) : bow x = x ∨ bow x = x.swap := by
  unfold bow
  split <;> simp

private lemma ordered_swap (x : Pair) (hv : x.d.valid) (h : ¬ ordered x) :
    ordered x.swap := by
  simp only [ordered, Pair.swap] at h ⊢
  have asy : x.q.ult x.p → !(x.p.ult x.q) := by
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, BitVec.ult_iff_toNat_lt]; omega
  exact (by decide : ∀ (d : GapI) (b c : Bool), d.valid → (b → !c) →
    ¬(d.ult 7 && ((d != 0 && d != 6) || !b)) →
    (d.flip.ult 7 && ((d.flip != 0 && d.flip != 6) || !c))) _ _ _ hv asy h

lemma ordered_bow (x : Pair) (hv : x.d.valid) : ordered (bow x) := by
  unfold bow
  split
  · assumption
  · exact ordered_swap _ hv ‹_›

lemma bow_swap (x : Pair) (hv : x.d.valid) : bow x.swap = bow x := by
  unfold bow
  by_cases h : ordered x
  · rw [ite_eq_left h]
    split
    · rename_i hh
      rcases x with ⟨p,d,q⟩
      have tie := (by decide : ∀ (d : GapI) (b c : Bool), d.valid →
        (d.ult 7 && ((d != 0 && d != 6) || !b)) →
        (d.flip.ult 7 && ((d.flip != 0 && d.flip != 6) || !c)) →
        d.flip=d ∧ ¬b ∧ ¬c) d (q.ult p) (p.ult q) hv h hh
      simp only [BitVec.ult_iff_toNat_lt] at tie
      have : p=q := BitVec.eq_of_toNat_eq (by omega)
      subst q
      exact congrArg (Pair.mk p · p) tie.1
    · exact congrArg (Pair.mk x.p · x.q)
        ((by decide : ∀ d : GapI, d.valid → d.flip.flip = d) _ hv)
  · rw [ite_eq_right h, ite_eq_left (ordered_swap _ hv h)]

/-- Bow computed at corner u after the specified frame change g. -/
def here (z : Square) (u : Ix) (g : GI) : Pair :=
  bow ((z.pair u).turn g)

def crowned (z : Square) (u : Ix) : Bool :=
  (z.corner u).reached && (z.corner u).ty.crown

def eligible (z : Square) (u : Ix) : Bool :=
  crowned z u && (z.corner u).p.on && (z.corner u).q.on

def side (u : Ix) : Ix := otherIx u false
def opp (u : Ix) : Ix := otherIx (otherIx u false) true

/-- Delta of frames: u to v. -/
def across (z : Square) (u v : Ix) : GI :=
  (z.corner v).g.inv.comp (z.corner u).g

/-- Test for Face, assuming eligible at u. -/
def face (z : Square) (u : Ix) : Bool :=
  z.gap u != 0 && z.gap u != 6 && eligible z (opp u) &&
    faces (z.corner u).ty (z.corner (opp u)).ty (across z u (opp u))

/-- Test for Step or Face. -/
def spot (z : Square) (u : Ix) : Bool :=
  if z.gap u == 0 then crowned z (side u) else face z u

def target (z : Square) (u : Ix) : Ix :=
  if z.gap u == 0 then side u else opp u

/-- Far port (at v) relative to new frame g at u. -/
def far (z : Square) (u v : Ix) (g : GI) (r : Port) : Port :=
  r.compose ((across z u v).comp g.inv)

/-- Conversely, given the relative far frame delta h, the change needed at v. -/
def farFrame (z : Square) (u v : Ix) (g h : GI) : GI :=
  h.comp (g.comp (across z u v).inv)

/-- Map between two far frames, given ports relative to common frame. -/
def relate (q r : Port) : Port := r.compose q.g.inv

def rotate (k : GI) (q : Port) : Port := ⟨q.i, k.comp q.g⟩

/-- When to project between distinct corners of a square:
step along the first edge, or take a diagonal when the
local directions are not coincident. -/
def linked (z : Square) (u v : Ix) : Bool :=
  crowned z u && crowned z v &&
    (v == side u || (v == opp u && z.gap u != 0))

def castBow (z : Square) (u v : Ix) (g : GI) : Pair :=
  if v == side u then ⟨g.q (z.corner u).p, 0, g.q (z.corner u).p⟩
  else here z u g

variable {H : Cover} {s : Score H} {d : Tree}

variable (p : PreferredFrames d s)

/-- One-sided record. The tip is after two steps except for coincident
directions (one step). It has a fitted crown, too; q gives its context
and frame delta. -/
def Jet (i : Ctx) (x : Pair) (q : Port) : Prop :=
  ordered x ∧
    ∃ (v : View s) (a b : Ang) (w : View s),
      p.fits v i ∧ v.ty.crown ∧ v.pair a b = x ∧
      w.x = tip v.x a b ∧ p.fits w q.i ∧ w.ty.crown ∧ v.delta w = q.g

/-- Facing pair of fitted crowns at the current frontier. -/
def Sight (e : Epoch) (i : Ctx) (q : Port) (k : Span) : Prop :=
  d.front e i ∧ d.front e q.i ∧ k ≠ 3 ∧
    ∃ v w, p.fits v i ∧ p.fits w q.i ∧ v.delta w = q.g ∧
      H.Facing v.x w.x ∧ span v.x w.x = k

/-- Joint angles and distance class, without requiring far data. -/
def Breeze (i : Ctx) (x y : Pair) (k : Span) : Prop :=
  ordered x ∧ ordered y ∧
    ∃ (v : View s) (a b c d : Ang), p.fits v i ∧ v.pair a b = x ∧ v.pair c d = y ∧
      span (tip v.x a b) (tip v.x c d) = k

variable [d.Good]

/-- Bow answering a mark challenge. -/
def Draw (i : Ctx) (m n : Mark) (x : Pair) : Prop :=
  p.node.Pair i x.p x.d x.q ∧ ordered x ∧ (m = n → x.d = 0) ∧
    ((d.hit m x.p ∧ d.hit n x.q) ∨ (d.hit n x.p ∧ d.hit m x.q))

/-- Supports on a square. Intermediate form used by sight and flight,
asking in particular for near node pair. -/
def Post (A : Atlas) (p : PreferredFrames d s) (c : CanonicalCosets) (e : Epoch)
    (i : Ctx) (z : SqId) (u : Ix) (g : GI) : Prop :=
  eligible (A.square z) u ∧ d.ty i = ((A.square z).corner u).ty ∧ g.stab (d.ty i) ∧
    p.node.Pair i (here (A.square z) u g).p (here (A.square z) u g).d (here (A.square z) u g).q ∧
    Square.One A p c e z u (canon d c ⟨i,g⟩)

/-- At an eligible square corner, including spot data if present.
This is factored out of the jet challenge for proof efficiency. -/
def Flight (A : Atlas) (p : PreferredFrames d s) (c : CanonicalCosets) (e : Epoch)
    (i : Ctx) (x : Pair) (away : Bool) (q : Port) : Prop :=
    ∃ z u g r, Post A p c e i z u g ∧ x = here (A.square z) u g ∧
      away = spot (A.square z) u ∧
      (away = true →
        q = far (A.square z) u (target (A.square z) u) g r ∧
        Square.Two A p c e z u (canon d c ⟨i,g⟩) (target (A.square z) u) r)

end OAI.Geometry.PlaneColoring.Band.Air
