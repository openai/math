module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Grant.Sailed.SailSky
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Ready.Lamp

/-!
# Recall raw values of flags at full-house nodes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Reel Node Filter
open scoped Ac PF.PrimeCentral _root_.Topology
variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]
variable {E : Finset Nat.Primes}

namespace Gala
variable {g : Gala B E}
variable {S : Story.Schedule} {T : PlaceTower} {a : Archive B}
variable {p : E} {s : Stock g.d.U}

/-- y is a node measurement of precisely the gleam x. -/
def Recall (g : Gala B E) (p : E) {s : Stock g.d.U} (x : Gleam p s) (y) :=
  (g.d.raw E).Eligible (g.d.draft p x) ∧
  (g.v.sol.loc p).has (g.b.take p x) y

lemma Valid.recall (hg : g.Valid S T a) (h : g.FullHouse)
    {x : Gleam p s} (hx : Affordable g.d.U x) {y}
    (hy : g.dial.Recorded x y) : g.Recall p x y :=
  ⟨hg.venue.booth.press.ready.eligible hx (.of_forall fun _ => rfl),
    (h.owns p s x hx y).mp hy⟩

lemma Valid.recall_flag (hg : g.Valid S T a) (h : g.FullHouse)
    {z : Grant s} {v} (hz : z.Sailed E g.d.U.f v) (hl : z.Listed)
    {y} (hy : g.dial.Projected E z y) (p : E) {t : ℝ} (ht : 0 ≤ t) :
    g.Recall p (z.glimpse p t) ((g.A.prime p).canSun (dilate t y)) :=
  hg.recall h (hz.affordable hl p.2 ht) (hy p.2 t ht)

end Gala

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
