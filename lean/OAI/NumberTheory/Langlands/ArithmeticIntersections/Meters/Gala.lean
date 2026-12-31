module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Venue.Dial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Console.Relay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Install
public import OAI.NumberTheory.Langlands.Base.Good

/-!
# Core arithmetic-realization API for assembly
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

section
variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Node
variable [Full B.R] [HaveSun]
variable {E : Finset Nat.Primes}

open Reel

omit [HaveSun] in
structure Conservatory.Hosts (c : Conservatory B) (T : PlaceTower)
    (a : Archive B) : Prop where
  valid : a.Valid
  install (p) (s) : a p = Reel.install ((c.X s).I p)
  levels (s) : (c.X s).T = T

/-- A measured event. -/
structure Gala (B : Base) (E : Finset Nat.Primes) [SlopeTensor B.R]
    [∀ v : B.ground, v.val.Central] [Full B.R] where
  d : Press B
  b : Booth d E
  v : Venue b
  t : v.Tour

variable {d : Press B}

/-- A measured event over the specified world. -/
structure Soiree (d : Press B) (E : Finset Nat.Primes)
    {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law] (W : World (d.raw E) L) where
  deal : Contract d E W
  v : Venue deal.booth
  t : v.Tour

abbrev Soiree.gala {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law]
    {W : World (d.raw E) L} (y : Soiree d E W) : Gala B E := ⟨_, _, y.v, y.t⟩

namespace Gala
variable [VerticalSystem] (g : Gala B E)

abbrev A := g.v.home
abbrev dial := g.t.dial

structure Valid (S : Story.Schedule) (T : PlaceTower) (a : Archive B) : Prop where
  host : g.d.c.Hosts T a
  venue : g.v.Valid S
  regular : g.A.Regular
  broadcasts : g.dial.Broadcasting E T S

/-- No size bound on the problem; all point and flag requests realized. -/
structure FullHouse : Prop where
  all : g.v.Spacious
  owns (p : E) (s : Stock g.d.U) (x : Gleam p s) (hx : Affordable g.d.U x) (a) :
    g.dial.Recorded x a ↔ (g.v.sol.loc p).has (g.b.take p x) a

end Gala

end

open Reel

structure Staff (B : Base) : Prop where
  ordinary : B.Ordinary
  separation : ∃ _ : LengthComplete B.R.N, Separating B.R.N

lemma Staff.of_valid (A : Base) [A.Valid] : Staff A := by
  obtain ⟨D,h⟩ := Base.Valid.exists_good (B := A)
  have := h.separatesAbove.complete
  exact ⟨A.ordinary, this, A.separating⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
