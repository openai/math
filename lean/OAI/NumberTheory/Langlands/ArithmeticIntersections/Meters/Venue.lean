module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Booth
public import OAI.NumberTheory.Langlands.Base.Transport

/-!
# A venue for realization
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

open Node
variable [Full B.R] [HaveSun]
variable {E : Finset Nat.Primes} {d : Press B}

structure Venue (b : Booth d E) where
  R : Arith
  [full : Full R]
  m : Map B.R R
  sol : b.problem.Solution m

namespace Press
variable (d : Press B)

abbrev lamp {p : E} (j : (d.raw E).Ix p) := d.lit j.m j.n j.ω

def draft (p : E) {s : (d.raw E).stack} (x : Gleam p s) : (d.raw E).Draft p s :=
  fun j => x (d.lamp j)

end Press

namespace Booth
variable (b : Booth d E)

def take (p : E) {s : (d.raw E).stack} (x : Gleam p s) := b.W.take p s (d.draft p x)

end Booth

namespace Venue

attribute [instance] full

variable {b : Booth d E} (v : Venue b)

abbrev home := B.push v.m

instance : Full v.home.R := v.full

structure Spacious : Prop where
  covers (p A) (x : b.W.T p A) : v.sol.Covers p x
  realizes {s X c} (h : b.req.cap s X c) : v.sol.Realizes X c


variable [VerticalSystem]

structure Valid (S : Story.Schedule) : Prop where
  booth : b.Valid S
  strong : v.m.Strong
  trimmed : Trimmed v.R
  scripts (p : E) (s : (d.raw E).stack) (x : Scripts p s) :
    v.sol.Covers p (b.take p (Scripts.project x))
  ticket (s : (d.raw E).stack) (g : Grant s) (hl : g.Listed) (c)
      (h : b.req.cap s (b.ray s (d.path E g) c) c) :
    v.sol.Realizes (b.ray s (d.path E g) c) c

end Venue
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
