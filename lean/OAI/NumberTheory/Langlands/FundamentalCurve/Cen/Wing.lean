module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Defs

/-!
# One-arm systems and opposite cuts

A wing consists of joint conditions involving one slot and a room of spectators.
Each atom is either a cut on the room (mask), or a diagonal pointing from the
slot toward some spectator (with an optional mask as background alternative).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}

structure Request (s : Sample p G) (T : Room R) where
  /-- Opposite endpoint. -/
  tip : Guest s T
  /-- Profile into the tip. -/
  P : LProfile G
  /-- Factors on which the mask lives, disjoint from tip. -/
  V : Room R
  a : V.Emb T
  sep : tip.port.Disjoint a
  mask : Trace V

inductive Atom (s : Sample p G) (T : Room R) where
  | off (L : Trace T)
  | ask (r : Request s T)

structure Wing (s : Sample p G) (T : Room R) where
  atoms : Finset (Atom s T)

variable {T U : Room R}

abbrev Request.side (r : Request s T) : T.space.Cut :=
  cyl r.a r.mask.val

/-- Deployed condition as a cut on any larger room. -/
def Atom.eval (r : Atom s T) (a : T.Emb U) (g : Guest s U) : U.space.Cut :=
  match r with
  | off L => cyl a L.val
  | ask e => bond g (e.tip.map a) e.P ⊔ cyl a e.side

def Wing.eval (W : Wing s T) (a : T.Emb U) (g : Guest s U) : U.space.Cut :=
  W.atoms.inf fun r => r.eval a g

def Atom.cut (r : Atom s T) (x : Slot s) : (T.pair x.room).space.Cut :=
  r.eval (.inl ..) (rear T x)

def Wing.cut (W : Wing s T) (x : Slot s) : (T.pair x.room).space.Cut :=
  W.eval (.inl ..) (rear T x)

/-- The opposite cut on the room: substituting at each tip a kernel constraint
using the profile translated by the query point z. -/
def Atom.opp (r : Atom s T) (z : TimeGroup G) : T.space.Cut :=
  match r with
  | off L => L.val
  | ask e => cyl e.tip.port (e.tip.x.kernel (e.P.right z)) ⊔ e.side

def Wing.opp (W : Wing s T) (z : TimeGroup G) : T.space.Cut :=
  W.atoms.inf fun r => r.opp z

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
