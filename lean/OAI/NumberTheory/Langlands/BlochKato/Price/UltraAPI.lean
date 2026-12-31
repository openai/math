module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Room

/-!
# An ultralimit interface for rooms

Fixed field and set of positions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open Filter Topology
open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I} {J : Type}

namespace Ultra

set_option genInjectivity false in -- no need for injectivity lemmas
/-- Underlying projections. -/
structure Sketch (U : Ultrafilter J) (C : J → Room k s) (D : Base (o k) k s) where
  site (i : s) : (∀ j, ((C j).S i).R) →ₗ[o k] (D.S i).R
  site_surj (i : s) : Function.Surjective (site i)
  site_eq (i) (a b) : site i a = site i b ↔ ∀ᶠ j in U, a j = b j
  mul (i) (a b) : site i (a * b) = site i a * site i b
  obj (i) (a) : (D.S i).Obj (site i a) ↔ ∀ᶠ j in U, ((C j).S i).Obj (a j)
  e (i) :
    site i (fun j => ((C j).S i).e) =
      (D.S i).e
  t (i a b) :
    site i (fun j => ((C j).S i).t (a j) (b j)) =
      (D.S i).t (site i a) (site i b)
  L (i a) :
    site i (fun j => ((C j).S i).L (a j)) =
      (D.S i).L (site i a)
  Rho (i a) :
    site i (fun j => ((C j).S i).Rho (a j)) =
      (D.S i).Rho (site i a)
  A (i a b c) :
    site i (fun j => ((C j).S i).A (a j) (b j) (c j)) =
      (D.S i).A (site i a) (site i b) (site i c)
  B (i a b) :
    site i (fun j => ((C j).S i).B (a j) (b j)) =
      (D.S i).B (site i a) (site i b)
  rep : (∀ j, (C j).V) → D.V → Prop
  repr (v) : ∃ x, rep x v
  lift {x : ∀ j, (C j).V} (p : Finset I) :
    (∀ᶠ j in U, (C j).toPre.Lives p (x j)) →
    (∃ B, ∀ᶠ j in U, (C j).h (x j) ≤ B) → ∃ v, rep x v
  congr {x y v} : rep x v → (∀ᶠ j in U, x j = y j) → rep y v
  eq {x y v w} : rep x v → rep y w → (v = w ↔ ∀ᶠ j in U, x j = y j)
  zero : rep 0 0
  add {x y v w} : rep x v → rep y w → rep (x+y) (v+w)
  smul {x v} : rep x v → ∀ b : k, rep (b • x) (b • v)
  unit : rep (fun j => (C j).u) D.u
  tensor {x y v w} :
    rep x v → rep y w → rep (fun j => (C j).t (x j) (y j)) (D.t v w)
  act {x v} : rep x v → ∀ i a,
    rep (fun j => (C j).act i (a j) (x j)) (D.act i (site i a) v)

set_option genInjectivity false in -- no need for injectivity lemmas
/-- Projections also respect the frames; representatives recognize support. -/
structure Outline (U : Ultrafilter J) (C : J → Room k s) (D : Pre (o k) k s)
    extends Sketch U C D.toBase where
  frame (i) (n) : site i (fun j => ((C j).frame i).c n) = (D.frame i).c n
  lives {x v} : rep x v → ∀ p, (D.Lives p v ↔ ∀ᶠ j in U, (C j).toPre.Lives p (x j))

set_option genInjectivity false in -- no need for injectivity lemmas
/-- The limit room.

* Each site ring is given as an ultraproduct by `site`.
* Coupon space has a partial representation relation. Read
  `rep x v` as "`x` represents v". It respects tensor and the site
  actions. Each limit coupon is representable; to make a coupon,
  it's enough to have eventual control on support and price.
* Recognizers: equality, support, price and width. -/
structure Limit (U : Ultrafilter J) (C : J → Room k s) (D : Room k s)
    extends Outline U C D.toPre where
  price {x v} : rep x v → Tendsto (fun j => (C j).h (x j)) U (𝓝 (D.h v))
  width {p} : Active s p → Tendsto (fun j => (C j).width p) U (𝓝 (D.width p))

end Ultra

class UltraAPI : Prop where
  limit {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I} {J : Type}
    (hs : s.Nonempty) (U : Ultrafilter J) (C : J → Room k s)
    (bound : ∀ a ∈ s, ∀ b ∈ s, ∃ B, ∀ᶠ j in U, (C j).width {a, b} ≤ B) :
    ∃ D, Nonempty (Ultra.Limit U C D)

end OAI.NumberTheory.Langlands.BlochKato.Price
