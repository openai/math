module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Wing

/-!
# Volumes of joint conditions with background — input data

As in P2, `fc:alignment:vol`. Active vertices indexed by a finite linear order.
* A room T of neutral spectators and one cut on them.
* At each active vertex a wing of conditions to spectators (and possibly more
  spectator-only cuts).
* A symmetric profile array P for all edges of active vertices.
* At each active edge a set of additional challenges, each a profile Q and
  alternative spectator cut. The challenge profile actually imposed is P+Q.

Legality: T has individually neutral factors. All spectator cuts have finite degree.

Degree-of-freedom convention: rank divided by tape multiplier at **active** vertices
only.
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

/-- Edge orientation is smaller → larger vertex. -/
abbrev Link (I : Type) [LinearOrder I] := {ij : I × I // ij.1 < ij.2}

variable {I : Type} [LinearOrder I]

/-- Fill out the reverse edges. -/
def mirror (P : Link I → LProfile G) (i j : I) : LProfile G :=
  if h : i < j then P ⟨(i,j), h⟩
  else if h' : j < i then (P ⟨(j,i), h'⟩).rev
  else 0

structure Pattern (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (T : Room R) where
  Q : LProfile G
  mask : Trace T

structure Venue (s : Sample p G) (T : Room R) (I : Type) [LinearOrder I] where
  mask : Trace T
  wing : I → Wing s T
  rim : Link I → Finset (Pattern G T)

/-- No wing or rim constraints. -/
def bare (s : Sample p G) {T : Room R} (I : Type) [LinearOrder I]
    (B : Trace T) : Venue s T I :=
  ⟨B, fun _ => ⟨∅⟩, fun _ => ∅⟩

variable {T U : Room R}

def rimCut (a : T.Emb U) (g h : Guest s U)
    (E : Finset (Pattern G T)) (P : LProfile G) : U.space.Cut :=
  bond g h P ⊓
    E.inf (fun q => bond g h (P + q.Q) ⊔ cyl a q.mask.val)

variable [Fintype I]

/-- All challenges deployed in a room U. -/
def Venue.eval (B : Venue s T I) (a : T.Emb U) (g : I → Guest s U)
    (P : Link I → LProfile G) : U.space.Cut :=
  cyl a B.mask.val ⊓
  Finset.univ.inf (fun i => (B.wing i).eval a (g i)) ⊓
  Finset.univ.inf (fun e : Link I =>
    rimCut a (g e.1.1) (g e.1.2) (B.rim e) (P e))

/-- Exact room made of spectator room and remaining guests. -/
structure Staged (a : T.Emb U) (g : I → Guest s U) : Prop where
  sep (i) : a.Disjoint (g i).port
  dis {i j} : i ≠ j → (g i).port.Disjoint (g j).port
  spans (b : U.pos) : (∃ t, a t = b) ∨ ∃ i, (g i).port () = b

/-- Physical room rearrangements yield the same volume; thus we can use any. -/
structure Scene (T : Room R) (x : I → Slot s) where
  U : Room R
  a : T.Emb U
  g : I → Guest s U
  staged : Staged a g
  slots (i) : (g i).x = x i

open Classical in
/-- Actual-slot coordinates. -/
def Venue.rank (B : Venue s T I) (x : I → Slot s) (P : Link I → LProfile G) : ℝ :=
  if h : Nonempty (Scene T x) then
    let sc := Classical.choice h
    rk (B.eval sc.a sc.g P) / ∏ i, (x i).mu
  else 0

/-- Width expansion in effective coordinates. -/
abbrev actual (k : I → ℝ) (P : Link I → LProfile G) : I → ℝ :=
  k + VTape.cost Finset.univ (mirror P)

/-- Effective widths k: at vertex i the actual width is
kᵢ + ∑ⱼ ν(Pᵢⱼ). Volume zero if any actual width is nonpositive. -/
def Venue.volume (B : Venue s T I) (M : I → Source s)
    (k : I → ℝ) (P : Link I → LProfile G) : ℝ :=
  B.rank (fun i => ⟨M i, actual k P i⟩) P

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
