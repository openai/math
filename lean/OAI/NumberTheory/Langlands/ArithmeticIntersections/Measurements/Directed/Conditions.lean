module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Mix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.SingularScroll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.World
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Decks at the kernel-to-arithmetic interface

An opposition theorem feeds into arithmetic extraction, which returns decks
ready for building the full price system.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open MeasureTheory
open Arith
open Tensor (Format)

open Pricing (Gap)

variable {R : Arith} [Coherent R] [BandAPI R]

/-- Opposition on generic arithmetic decks. -/
structure OppAPI (W : Set R.Place) : Prop where
  opposed {I H : Type} [Zero H] {t : Timer I} (g : Gap H)
      {b : Deck I (R.boundCat W) H}
      (law : b.Law t (genKit W)) (wire : b.WireLaw t (genKit W) g.d)
      (read : ∀ j, b.obs.read j = genScroll W)
      {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {S : Set E} {put : E → H} (cone : Eucone g.d S put)
      {x y} (hx : x ∈ S) (hy : y ∈ S) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1)
      (star : b.Star t (put x) (put y)) :
    x + y = 0

variable [SlopeTensor R] {W : Set R.Place} [∀ v : W, v.val.Central]

/-- Deck system conditions, after opposition. -/
structure Mix.Conditions {I N : Type} (p : Mix W I N) (t : Timer I)
    (g : Gap (RayStar N)) : Prop where
  law : p.Law t
  gen : p.gen.Law t (genKit W)
  gen_wire : p.gen.WireLaw t (genKit W) g.d
  gen_cone (a : Apt N) : Eucone g.d Set.univ a.star
  gen_read (j) : p.gen.obs.read j = genScroll W
  gen_base : p.gen.obs.base = genScroll W
  loc (v w) : (p.loc v w).Law t (localKit v.val)
  loc_wire (v w) : (p.loc v w).WireLaw t (localKit v.val) g.d
  loc_read (v w j) : ∃ e, (p.loc v w).obs.read j = locScroll v.val e
  loc_base (v w) : (p.loc v w).obs.base = locScroll v.val ((p.world v).eval w)

/-- Conditional on opposition, extract the decks for book prices. -/
def DeckReady (W : Set R.Place) [∀ v : W, v.val.Central] (N : Type) : Prop :=
  OppAPI W → ∃ (I : Type) (p : Mix W I N), ∃ t g, p.Conditions t g

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
