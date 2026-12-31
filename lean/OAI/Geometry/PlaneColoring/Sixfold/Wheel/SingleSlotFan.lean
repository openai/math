module

public import OAI.Geometry.PlaneColoring.Sixfold.WheelCompleteness
public import OAI.Geometry.PlaneColoring.Fan.Model.Guarantee

/-!
# Single-slot Fan at a sixfold center; base semantic predicates

In geometry proofs on the Fan we will build the derived World using
definitionally the center of observations (the position indexed by
`rootV`).
-/

open OAI.Tactic

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold

namespace Wheel

open FiniteModel Fan Words

structure Trial (l : Lot) (i : Ix) where
  H : Cover
  [good : H.Good]
  m : Model H (stage l i)
  full : H.M (m.point () rootV) = Finset.univ
  proj : Palette → Palette
  law (p : Palette) : H.Letter (m.point () rootV) p →
    proj p ⊆ p ∧ IsMin H (m.point () rootV) (proj p)

attribute [instance] Trial.good

namespace Trial

variable {l : Lot} {i : Ix} (T : Trial l i)

abbrev x := T.m.point () rootV
abbrev f : Frame T.H l := T.m.frame ()

def world : World where
  H := T.H
  x := T.x
  full := T.full
  proj := T.proj
  law := T.law

def atLetter (d : D) (t : Bool) := T.proj (T.f.sample T.x d t)

def possible (d : D) (t : Bool) (p : Palette) : Prop :=
  ∃ q, Cluster T.H T.x (T.f.angle d) t q ∧ T.proj q = p

def data : Data (stage l i) where
  toSig := T.m.sig
  eligible _ p := palette p ∈ T.world.letters
  res _ p := palette p ∈ T.world.r
  pick _ d t p := T.atLetter d t = palette p
  here _ d t c := color c ∈ T.atLetter d t
  may _ d t p := T.possible d t (palette p)
  unanimous _ d t c := ∀ p, T.possible d t p → color c ∈ p
  ord _ j := T.world.ord (T.f.phase j).α
  reg _ j := ∃ v, T.world.plot (T.f.phase j).α v
