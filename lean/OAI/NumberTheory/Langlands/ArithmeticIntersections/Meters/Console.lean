module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lantern
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stack.GermSG
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RowCost
public import OAI.NumberTheory.Langlands.PlaceTower
public import OAI.NumberTheory.Langlands.Base.Sector
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs

/-!
# Control console for assembly

The eventual display is through the assigned sensor bundles. Each
evaluation comes with a spot filter, and some point arrays are seen
at this evaluation (`shows`). The filter allows, in particular,
sector-sensitive tests over each finite level of the place tower.

This is a useful substructure of what the construction gives from
realizing a suitable Q Problem. Jensen uses more (e.g. old rows),
but the algebraic stage checks use only this console.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Filter Measurements Lantern Arith
open scoped SG _root_.Topology

abbrev Stock (U : UFrame ℕ) := Stack.sg U Bank

/-- One console suffices for all `E`-stages in a given realization.
Outside E no conditions are imposed. -/
structure Console [HaveSys] (U : UFrame ℕ) (B : Base) where
  rig : Regs (Stock U) B.R
  f {p : Nat.Primes} : (B.prime p).Eval → Filter (Lantern p)
  shows {p : Nat.Primes} (e : (B.prime p).Eval) {s : Stock U} :
    Gleam p s → e.system (rig.row s) → Prop

namespace Console

variable [HaveSun] {U : UFrame ℕ} {B : Base} (d : Console U B)

structure Channel (T : PlaceTower) {p : Nat.Primes} (e : (B.prime p).Eval) : Prop where
  ne : (d.f e).NeBot
  sky : d.f e ≤ Lantern.sky U p
  level (m : ℕ) (v : AbovePrime (T.K m) p)
      (h : B.sector p e (T.K m) = v.val) :
    ∀ᶠ j in d.f e, ∀ᶠ s in haze.f,
      ∀ x, j.ear.e s ((T.K m).emb x) = (T.emb p m v) x
  base (s) : d.shows e (Gleam.base p s) 0

  congr {s : Stock U} {x y : Gleam p s} {a}
      (h : d.shows e x a) (eq : ∀ᶠ j in d.f e, x j = y j) :
    d.shows e y a
  length {s : Stock U} {x y : Gleam p s} {a b}
      (h : d.shows e x a) (k : d.shows e y b) :
    Tendsto (fun j => dist (x j) (y j)) (d.f e) (𝓝 (dist a b))
  snow {s : Stock U} {x y : Gleam p s} {a b}
      (h : d.shows e x a) (k : d.shows e y b)
      (hs : ∀ᶠ j in d.f e, Snow (x j) (y j)) :
    Snow a b
  couple {s t : Stock U} {x : Gleam p s} {y : Gleam p t} {a b}
      (h : d.shows e x a) (k : d.shows e y b) :
    d.shows e (s := s ⋄₉ t)
      (fun j => j.couple (x j) (y j))
      (e.system.act (d.rig.mulIso _ _) (e.system.mul a b))
  wire {s t : Stock U} {x : Gleam p s} {a}
      (h : d.shows e x a) (g : GA s t) (y : Gleam p t)
      (hw : ∀ᶠ j in d.f e, ∃ g', Stack.Shows j.n g g' ∧ j.wire g' (x j) = y j) :
    d.shows e y (e.system.act (d.rig.iso g) a)

/-- Point in the local system captured by an array. -/
structure Recorded {p : Nat.Primes} {s : Stock U} (x : Gleam p s)
    (a : (B.prime p).system (d.rig.row s)) : Prop where
  good : (B.prime p).sections.Good a
  seen (e) : d.shows e x ((B.prime p).sections.rep a e)


variable [Full B.R]

/-- Flag specializing exactly to the path, including all positive dilations. -/
def Projected (E : Finset Nat.Primes) {s : Stock U} (g : Grant s)
    (x : B.R.generic (d.rig.row s)) : Prop :=
  ∀ ⦃p⦄, p ∈ E → ∀ t : ℝ, 0 ≤ t →
    d.Recorded (g.glimpse p t) ((B.prime p).canSun (dilate t x))

variable [VerticalSystem]

/-- Valid console. -/
structure Valid (E : Finset Nat.Primes) (T : PlaceTower) (sch : Story.Schedule) : Prop where
  channel {p} (hp : p ∈ E) (e : (B.prime p).Eval) : d.Channel T e
  record {p} (hp : p ∈ E) {s : Stock U} {x : Gleam p s} (hx : Affordable U x) :
    ∃ a, d.Recorded x a
  flag {s : Stock U} {g : Grant s} {v b}
      (hs : g.Sailed E U.f v) (hp : g.Paid E sch U.f b) (hl : g.Listed) :
    ∃ x, d.Projected E g x ∧ B.R.rowCost x ≤ (b : EReal)

end Console
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
