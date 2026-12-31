module

public import OAI.NumberTheory.Langlands.BlochKato.Assay.Book
public import OAI.NumberTheory.Langlands.BlochKato.SR.Edit
public import OAI.NumberTheory.Langlands.Reel.AxisInk

/-!
# Wordwise rendering of edits

Script by intended profile (characterizing it). `Venue.Reliable` here
records the properties asked of these constructions at a venue.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K}
    {T : Screen B S} {a : T.R}

namespace Screen

open Analysis.Langlands

variable (T : Screen B S) (i : T.I)

abbrev Gr := B.C.G (T.k i)
abbrev Label := B.C.A (T.k i)
abbrev surface := B.C.surface S (T.k i)
abbrev record := B.C.record (T.k i)
abbrev blur := B.C.blur (T.k i)
abbrev mark {p} := B.C.mark (T.k i) p
abbrev leg {p} := B.C.leg (p := p) (T.k i)

/-- Writing one relative brush. -/
def ink {A : Lab finiteKit} (f : Age B.C.base.G) (t : T.Label i → Tone A) :
    Script (T.surface i).D A :=
  Classical.epsilon fun s =>
    s.relOnly = s ∧ ∀ z, s.rel z = f (T.blur i z) • t (T.record i z)

/-- Remote rig when working with register `a`. -/
def house (o : Bool) (a : T.R) :=
  (T.view o i).remote.tens (T.refs o i)
    (0 : (T.view o i).remote.Refs (markers B (T.k i) a).lab)

end Screen


namespace Render

variable (r : Render a)

abbrev E := T.view r.o

variable (i : T.I)

/-- Full-width brush. -/
abbrev Broad := T.Label i → Tone (r.full i).lab

/-- Append unused array, also for signed tones on public register. -/
def spread (t : T.Label i → Tone (T.reg i a).lab) : r.Broad i :=
  fun g => (t g).product (0 : Tone (r.array i).lab)

/-- Select one meter. -/
def take (d : r.Tag) (x : r.full i) : T.plus i a :=
  (x.1, fun j => x.2 (d,j))

/-- Pull, only for nonnegative tones. -/
def tint (d : r.Tag) (t : T.Label i → Tone (T.plus i a).lab) : r.Broad i :=
  fun g => Tone.pull (r.take i d) (t g)

/-- Brush of an axis ticket. -/
def axis (b : Bool) : r.A.s.Ticket r.N → r.Broad i
| .inl j => r.tint i (r.stake b j) (r.A.stake (r.o ^^ b) a i)
| .inr false => 0
| .inr true => if b then 0 else r.spread i (r.q.axis i)

/-- Brush of a relative slot. -/
def leg : Option r.q.Id → r.Broad i
| none => r.spread i (r.q.rel i)
| some j => r.tint i (r.priv j) (r.q.priv j i)

/-- The pad to feed to the assay engine. -/
def pad : Assay.Pad (r.E i).remote (r.full i).lab r.L where
  rel := ∑ j, T.ink i (r.q.slotAge j) (r.leg i j)
  axis b k := B.C.axisInk S (T.k i) b r.A.p (r.axis i b k)
  rig := (r.E i).remote.tens (A' := (r.array i).lab) (T.house i r.o a) 0

abbrev plan := (r.pad i).plan

/-- Intercept. -/
def price : ℝ := (r.E i).cost (r.plan i)

/-- Meter-flat tangent space. -/
abbrev V := EuclideanSpace ℝ r.Tag

/-- Assay data for point y in the pre-meter register. -/
def map (y : T.W i a) :
    Assay.Chart (r.E i).X (r.full i).lab r.V where
  Y := (T.reg i a).lab
  Z := (r.array i).lab
  e := Gate.refl _
  y := y
  z x := T.chart i r.kit (r.cov x.ofLp)

/-- The plan has the intended scripts and scenes for the assay. -/
structure Sound : Prop where
  pt (i y x) : (r.map i y).pt x = r.ins i y x.ofLp
  valid (i : T.I) : (r.plan i).Valid
  rel (i z) : (r.pad i).rel.rel z =
    ∑ j, r.q.slotAge j (T.blur i z) • r.leg i j (T.record i z)
  anchor (i b k z) : ((r.pad i).axis b k).axis b r.A.p z =
    r.axis i b k (T.mark i z)
  away (i b k p) : p ≠ r.A.p → ((r.pad i).axis b k).axis b p = 0
  fits (c : Assay.Scene) : r.A.p ∈ c.primes →
    (∀ j z, z ∉ c.band B.C.base.G → r.q.slotAge j z = 0) →
    ∃ C, ∀ i, c.Fits C (r.pad i)
      ({ rel := 0, axis := fun _ => 0 } : Assay.Logbook _ _ r.V)

end Render

namespace Venue

abbrev render (A : Venue T) (o : Bool) (q : Edit T a) (N : ℕ+)
    (extra : Padding T.top := Padding.none _) : Render a :=
  ⟨A, o, q, N, extra⟩

def Reliable (A : Venue T) : Prop :=
  ∀ {a : T.R} (q : Edit T a), q.Valid → ∀ o N extra, (A.render o q N extra).Sound

/-- Price certificate on every render. -/
def Guarantees (A : Venue T) (o : Bool) (q : Edit T a) (χ : ℝ) : Prop :=
  ∀ N extra i, χ ≤ (A.render o q N extra).price i

end Venue

end OAI.NumberTheory.Langlands.BlochKato.SR
