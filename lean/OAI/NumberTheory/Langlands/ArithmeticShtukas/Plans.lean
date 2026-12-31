module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Chart
public import OAI.NumberTheory.Langlands.Geometry

/-!
# Requests of regular locations

Only the following kinds of requests are needed to control horizontal
travel.

* Absolute (`AbsPlan`): one clearing split prime, its log giving an
  open upper bound on all clock times; and optionally one or two other
  donors. One fold per donor, except a possible adjacent swap.
* Long (`LongPlan`): high turns tend to infinity, earlier colors and
  clocks can vary, and simultaneous commitments are allowed to two
  donors when one splits. Restricted to folds in original order
  restoring every letter.

Thus recutting may use arbitrarily large clock ranges with fixed locations
and lags; accelerating and comparing specializations uses the long version.
In both cases the plan fixes a **reference vector** `r` against which to
measure mass (accuracy size); falling costs are accounted for in the
charge via square root of reference volume.

Nothing need be simultaneously solved for *all* colors: the plan specifies
a geometry, not a deck. We can amalgamate solutions over finite configurations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable (g : Config F) (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  (I : Type)

/-- Plentiful evaluation choices for the given compact group.
The splitter action can be prescribed away from finitely many primes. -/
class HasDonors (g : Config F) (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [Evaluators K] : Prop where
  «exists» (g K) (σ : Gal(g.E/ℚ)) (S : Finset Nat.Primes) (B : ℝ) :
    ∃ d : Donor K, d.p ∉ S ∧ B < d.P ∧ g.frob d.F = σ

/-- A donor appearing in a regular plan. -/
@[ext] structure Visit where
  d : Donor K
  l : Fold g.d.Leg
  r : Fold g.d.Leg

/-- Core geometry of an absolute regular clearing. -/
@[ext] structure Vista where
  /-- Reference vector, usually the lag at a distinguished station. -/
  r : g.d.Leg → ℝ
  /-- Clearing donor. -/
  clear : Donor K

/-- Absolute palette solver request. -/
@[ext] structure AbsPlan where
  vista : Vista g K
  extra : List (Visit g K)

/-- A donor and assigned high lags for long geometry. -/
@[ext] structure LongVisit where
  d : Donor K
  k : I → g.d.High → ℤ

/-- Long regular palette request. -/
@[ext] structure LongPlan where
  r : I → g.d.Leg → ℝ
  visits : List (LongVisit g K I)

variable {K I}

/-- Acting trivially on the splitter (used outside the exceptional set). -/
def Config.SplitAt (d : Donor K) : Prop :=
  g.frob d.F = 1

variable {g}

namespace Visit

/-- Single chamber. -/
def one (d : Donor K) (f : Fold g.d.Leg) : Visit g K :=
  ⟨d, f, f⟩

/-- In original order. -/
def high (d : Donor K) (k : g.d.High → ℤ) : Visit g K :=
  one d (g.d.highFold k)

structure OK (v : Visit g K) : Prop where
  good : v.d.p ∉ g.S₀
  left : g.d.Alcove v.l
  right : g.d.Alcove v.r
  wall : v.l = v.r ∨ v.l.Wall v.r

def Fits (v : Visit g K) (t : g.clock.Color) : Prop :=
  g.clock.Chamber v.d.p v.l t ∨ g.clock.Chamber v.d.p v.r t

end Visit

namespace Vista

variable (a : Vista g K)

/-- Upper bound: clearing period. -/
def B : ℝ := a.clear.P

def visit : Visit g K := .high a.clear 0

structure OK : Prop where
  good : a.clear.p ∉ g.S₀
  split : g.SplitAt a.clear

structure Fits (t : g.clock.Color) : Prop where
  range : g.d.Range g.clock a.B t
  rat : g.clock.RatLen t

def plain : AbsPlan g K := ⟨a, []⟩

end Vista

namespace AbsPlan

variable (p : AbsPlan g K)

def visits : List (Visit g K) := p.vista.visit :: p.extra

structure OK : Prop where
  vista : p.vista.OK
  extra : ∀ v ∈ p.extra, v.OK
  distinct : p.visits.Pairwise (fun x y => x.d.p ≠ y.d.p)
  few : p.extra.length ≤ 2
  wall : ∀ v ∈ p.extra, v.l ≠ v.r → p.extra = [v]

structure Fits (t : g.clock.Color) : Prop where
  vista : p.vista.Fits t
  extra : ∀ v ∈ p.extra, v.Fits t

def Color (u : UFrame I) (t : I → g.clock.Color) : Prop :=
  ∃ c, p.Fits c ∧ ∀ᶠ i in u.f, t i = c

end AbsPlan

namespace LongVisit

variable (v : LongVisit g K I)

def fold (i : I) := g.d.highFold (v.k i)
def lag (i : I) := g.d.highLag v.d.p (v.k i)

structure OK (u : UFrame I) : Prop where
  good : v.d.p ∉ g.S₀
  tendsto : ∀ j, Tendsto (fun i => v.k i j) u.f atTop
  mono : ∀ᶠ i in u.f, Monotone (v.k i)
  restores : ∀ᶠ i in u.f, g.Fixes (v.d.frobs (v.k i))

def Color (u : UFrame I) (t : I → g.clock.Color) : Prop :=
  ∃ c, g.d.Range g.clock v.d.P c ∧
    Tendsto (fun i => g.clock.fold v.d.p (v.fold i) (t i)) u.f (𝓝 c)

end LongVisit

namespace LongPlan

variable (p : LongPlan g K I)

structure OK (u : UFrame I) : Prop where
  visits : ∀ v ∈ p.visits, v.OK u
  ne : p.visits ≠ []
  few : p.visits.length ≤ 2
  distinct : p.visits.Pairwise (fun x y => x.d.p ≠ y.d.p)
  split : p.visits.length ≤ 1 ∨ ∃ v ∈ p.visits, g.SplitAt v.d
  ref : ∀ v ∈ p.visits, ∃ s, Tendsto (p.r - v.lag) u.f (𝓝 s)

def Color (u : UFrame I) (t : I → g.clock.Color) : Prop :=
  ∀ v ∈ p.visits, v.Color u t

end LongPlan

end OAI.NumberTheory.Langlands.ArithmeticShtukas
