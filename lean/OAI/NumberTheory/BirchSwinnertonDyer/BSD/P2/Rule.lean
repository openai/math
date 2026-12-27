module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistGeometry


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open SharedCat

/-- Seam eligible as an edge (a compactness condition, in particular
uniform for families). -/
class Edges (S : Type*) where
  edge : S → Prop

/-- Triangle test on three real axes: seams ij, ik guarded by jk. -/
class Triangles (S : Type*) where
  triangle : S → S → S → Prop

/-- Tests for two real axes. In each case the LAST argument is the proposed
guard. The orientation of seams is i→j. -/
class GuardSite (P S : Type*) where
  /-- Local costs: seam ij and pin i guarded by pin j. -/
  costPin : S → P → P → Prop
  /-- Local costs: edges ij guarded by pin j. -/
  costEdges : S → S → P → Prop
  /-- Triangle: anchors i,j covered by edge ij. -/
  covers : P → P → S → Prop
  /-- Triangle: edge ij, anchor i guarded by anchor j. -/
  side : S → P → P → Prop

export Edges (edge)
export GuardSite (costPin costEdges covers side)

variable {I P S : Type*}
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Apart S]
variable [Edges S] [GuardSite P S]

/-- Basic rules on two axes in the compact stage. -/
inductive CompactRule :
    Cut (Twist I P S) → Cut (Twist I P S) → Cut (Twist I P S) → Prop where
  | costPin {i j : I} (h : i ≠ j) {s : Cut S} {p q : Cut P}
      (hs : edge s.val) (test : costPin s.val p.val q.val) :
      CompactRule (seamCut i j s) (unaryCut i p) (unaryCut j q)
  | costEdges {i j : I} (h : i ≠ j) {s t : Cut S} {p : Cut P}
      (hs : edge s.val) (ht : edge t.val) (ha : apart s.val t.val)
      (test : costEdges s.val t.val p.val) :
      CompactRule (seamCut i j s) (seamCut i j t) (unaryCut j p)
  | covers {i j : I} (h : i ≠ j) {p q : Cut P} {s : Cut S}
      (hs : edge s.val) (test : covers p.val q.val s.val) :
      CompactRule (unaryCut i p) (unaryCut j q) (seamCut i j s)
  | side {i j : I} (h : i ≠ j) {s : Cut S} {p q : Cut P}
      (hs : edge s.val) (test : side s.val p.val q.val) :
      CompactRule (seamCut i j s) (unaryCut i p) (unaryCut j q)

variable [Triangles S]

/-- Basic rules on two or three axes. The noncompact case here uses a
cost predicate with the same signature as for compact seams; depending
on the application the predicate can be defined in terms of tests for all
compact subcuts at each index. The first two arguments are the cuts, and
the last is the guard. -/
inductive FrameRule :
    Cut (Twist I P S) → Cut (Twist I P S) → Cut (Twist I P S) → Prop where
  | costPin {i j : I} (h : i ≠ j) {s : Cut S} {p q : Cut P}
      (test : costPin s.val p.val q.val) :
      FrameRule (seamCut i j s) (unaryCut i p) (unaryCut j q)
  | costEdges {i j : I} (h : i ≠ j) {s t : Cut S} {p : Cut P}
      (hs : edge s.val) (ht : edge t.val) (ha : apart s.val t.val)
      (test : costEdges s.val t.val p.val) :
      FrameRule (seamCut i j s) (seamCut i j t) (unaryCut j p)
  | covers {i j : I} (h : i ≠ j) {p q : Cut P} {s : Cut S}
      (hs : edge s.val) (test : covers p.val q.val s.val) :
      FrameRule (unaryCut i p) (unaryCut j q) (seamCut i j s)
  | side {i j : I} (h : i ≠ j) {s : Cut S} {p q : Cut P}
      (hs : edge s.val) (test : side s.val p.val q.val) :
      FrameRule (seamCut i j s) (unaryCut i p) (unaryCut j q)
  | triangle {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      {s t u : Cut S} (hs : edge s.val) (ht : edge t.val) (hu : edge u.val)
      (test : Triangles.triangle s.val t.val u.val) :
      FrameRule (seamCut i j s) (seamCut i k t) (seamCut j k u)

theorem CompactRule.frame {a b g : Cut (Twist I P S)} (h : CompactRule a b g) :
    FrameRule a b g := by
  cases h with
  | costPin h _ t => exact .costPin h t
  | costEdges h hs ht ha t => exact .costEdges h hs ht ha t
  | covers h hs t => exact .covers h hs t
  | side h hs t => exact .side h hs t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
