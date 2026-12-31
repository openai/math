module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.System
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Deck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Bare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.ArithKit

/-!
# Mixing bath calls across placements

Interface between arithmetic extraction of bath calls and final price
construction. Pricing input in addition to these comparisons: Deck.Law,
WireLaw, Junction, Eucone (geometry), identification of vertical base.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open MeasureTheory
open Arith
open Tensor (Format)

open Filter

variable {I N S : Type}

namespace Deck

variable {C : Ac.{0}} [Tensor C] (b : Deck I C (RayStar N))
  (t : Timer I) (k : Kit C)

/-- Always park one extra horizontal index at zero. -/
abbrev parking {X : Type} [Zero X] (p : S → X) (i : Option S) := i.elim 0 p

abbrev park (A B : Rack I C (Option S)) (f : Arr A.obj B.obj)
    (φ : ℝ≥0 → ℝ≥0) (p : S → RayStar N) (z : ℝ) :=
  b.call (A.place φ (parking p)) (B.place φ (parking p)) f z

abbrev row (A B : Rack I C (Option S)) (f : Arr A.obj B.obj)
    (φ : ℝ≥0 → ℝ≥0) (a : S → Apt N) (x : S → ℝ) (z : ℝ) :=
  b.park A B f φ (fun i => (a i).star (x i)) z

/-- Convexity of vanishing locus (fixed colors). -/
structure Joint : Prop where
  convex : ∀ {S : Type} {A B : Rack I C (Option S)} {f}, Safe t k A B f →
    ∀ a, Convex ℝ {x : (S → ℝ) × ℝ | b.row A B f id a x.1 x.2 = 0}

structure Radial : Prop where
  scale : ∀ {S : Type} {A B : Rack I C (Option S)} {f}, Safe t k A B f →
    ∀ (r : ℝ≥0), 0 < r → ∀ p z,
      (b.park A B f id p z = 0 ↔
        b.park A B f (r * ·) (RayStar.dilate r ∘ p) (r * z) = 0)

structure Paintless : Prop where
  paint : ∀ {S : Type} {A B : Rack I C (Option S)} {f}, Safe t k A B f →
    ∀ p z, (b.park A B f id p z = 0 ↔ b.park A B f (fun _ => 0) p z = 0)

end Deck

variable {R : Arith} [SlopeTensor R]

structure Mix (W : Set R.Place) [∀ v : W, v.val.Central] (I N : Type) where
  world (v : W) : World v.val
  gen : Deck I (R.boundCat W) (RayStar N)
  loc (v : W) : world v → Deck I v.val.L (RayStar N)

namespace Mix

variable {W : Set R.Place} [∀ v : W, v.val.Central] [BandAPI R]
  (p : Mix W I N) (t : Timer I)

structure Law : Prop where
  gen : p.gen.Joint t (genKit W)
  loc : ∀ v w, (p.loc v w).Joint t (localKit v.val)
  radial : p.gen.Radial t (genKit W)
  paintless : ∀ v w, (p.loc v w).Paintless t (localKit v.val)
  continuous : ∀ (v : W) A B f, Safe t (localKit v.val) A B f → ∀ z,
    Continuous (fun w => (p.loc v w).call A B f z)

  agree : ∀ {S : Type} {A B : Rack I (R.boundCat W) (Option S)} {f}, Safe t (genKit W) A B f →
    A.Bare → B.Bare → (∀ᶠ i in t.fl, (genKit W).Free (f i)) →
    ∀ v w x z,
      (p.gen.park A B f id x z = 0 ↔
        (p.loc v w).park A B (fun i => atPlace v (f i)) id x z = 0)
  dom : ∀ {S : Type} {A B : Rack I (R.boundCat W) (Option S)} {f}, Safe t (genKit W) A B f →
    ∀ v : W, (∀ᶠ i in t.fl, v.val.HasBound (atPlace v (f i)) 0) →
    ∀ w x z, p.gen.park A B f (fun _ => 0) x z = 0 →
      (p.loc v w).park A B (fun i => atPlace v (f i)) id x z = 0

  pf : ∀ {ι : Type} [Fintype ι] (u : Tour W ι) {S : Type}
      {A B : Rack I (R.boundCat W) (Option S)} {f},
    Safe t (genKit W) A B f →
    ∀ (D : R.Twist) (b : ι → ℝ), (∃ E, 0 ≤ E ∧ D ≤ E) →
      (∀ j, D.Split (u.spot j).val (b j)) →
      (∀ᶠ i in t.fl, Bundle.Budget (A.obj i) (B.obj i) (f i).1 (t.n i • D)) →
    ∀ (a : S → Apt N) (z y : S → ℝ) (x : ι → S → ℝ)
      (r s : ℝ) (q : ∀ j, p.world (u.spot j) → ℝ),
    u.total • z = u.bonus • y + ∑ j, u.wt j • (x j) →
    (∀ j, Integrable (q j) (p.world (u.spot j)).law) →
    u.bonus * s + (∑ j, u.wt j * ∫ w, q j w ∂(p.world (u.spot j)).law) + u.outside D b ≤
      u.total * r →
    (0 < u.bonus → p.gen.row A B f (fun _ => 0) a y s = 0) →
    (∀ j w, (p.loc (u.spot j) w).row A B (fun i => atPlace (u.spot j) (f i))
      id a (x j) (q j w) = 0) →
    p.gen.row A B f (fun _ => u.color) a z r = 0

end Mix

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
