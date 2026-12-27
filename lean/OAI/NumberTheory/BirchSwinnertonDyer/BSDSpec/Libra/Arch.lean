module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Core

/-!
# The archimedean limit tests

How to read, on page quotients,

* spectral projectors onto sectors at infinity (`Shadows`);
* periods of Betti columns (`Soundings`).

In both cases use a `Taper`: an integral insertion accurate on longer
and longer prefixes of the expansion at infinity; pass to the limit.
The predicates for what counts as accurate enter as *parameters* of
these definitions (to be tested on actual expansion coordinates).

Rather than take a limit after fixing a source pole, we give a uniform
estimate on the full source. Restrict back by pole inclusions for the
limit with fixed source.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra

set_option autoImplicit false

open CategoryTheory Laurent SAC Ports Samples

variable {P : Plaza} {L : Alphabet P} {B : Board L ℝ}

/-- A condition on a map between high pages at width `2*k`. -/
abbrev ArchTest (X Y : Span B) :=
  ∀ (k : ℕ) (hx : X.N ≤ 2*k) (hy : Y.N ≤ 2*k), (X.hi hx).Map (Y.hi hy) → Prop

variable {X Y : Span B}

/-- Tame family passing the test (on a tail). -/
structure Taper (test : ArchTest X Y) where
  m : ℕ
  hx (k : Set.Ici m) : X.N ≤ 2*k.val
  hy (k : Set.Ici m) : Y.N ≤ 2*k.val
  f (k : Set.Ici m) : (X.hi (hx k)).Map (Y.hi (hy k))
  passes (k : Set.Ici m) : test k.val (hx k) (hy k) (f k)
  tame : B.Weigh (fun k => lg k.val) (fun _ => 0)
    (fun k => (f k).arch)

/-- Exponentially decaying. -/
def Dims {m : ℕ} {A : Set.Ici m → B.C} {D : B.C}
    (e : ∀ k, A k ⟶ D) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ B.Weigh (fun k => lg k.val) (fun k => -(δ * k.val)) e

/-- Display a clopen sector projector as a real combination of
algebraic scalars. -/
def Projects (a : Atlas) {u} (U : Zone u) {ι : Type} [Fintype ι]
    (r : ι → ℝ) (x : ι → Qbar) : Prop :=
  ∀ g : G, ∑ i, r i • a.j (g.symm (x i)) = {g | U.test g}.indicator 1 g

/-- The taper test on `Lamp` for one clopen sector:
a taper approximating projection onto U on the page tends,
after applying q, to the spectral projector applied to q. -/
def Shadows (a : Atlas) (l : Lamp X) {u} (U : Zone u)
    (test : ArchTest X X) : Prop :=
  Nonempty (Taper test) ∧
  ∀ (t : Taper test) {ι : Type} [Fintype ι] (r : ι → ℝ) (x : ι → Qbar),
    Projects a U r x →
    Dims fun k =>
      (t.f k).arch ≫ (l.q (t.hy k)).arch -
      (l.q (t.hx k)).arch ≫ ∑ i, r i • (l.α (x i)).arch

/-- Complex multiplication on L, using the action of i. -/
def turnOver (a : Atlas) (l : Lamp X) (z : ℂ) : l.L.arch ⟶ l.L.arch :=
  z.re • 𝟙 _ + z.im • (l.α₁ (a.root 4)).arch

/-- The period of Tate². -/
def octave : ℂ := (2 * Real.pi * Complex.I) ^ 2

/-- The taper test on `Lyra` for one Betti column, with period vector p:
a taper approximating insertion of the column on the page tends,
after applying π, to multiplication by the ratio of periods
(after q and shortening). -/
def Soundings (a : Atlas) {l : Lamp X} {ι : Type} (y : Lyra l Y ι)
    (p : ι → ℂ) (test : ArchTest X Y) : Prop :=
  Nonempty (Taper test) ∧
  ∀ (t : Taper test) (i : ι),
    Dims fun k =>
      (t.f k).arch ≫ (y.π (t.hy k) i).arch -
      (l.q (t.hx k)).arch ≫ l.s.arch ≫ turnOver a l (p i / octave)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra
