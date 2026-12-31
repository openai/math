module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Album
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Ferry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Calibration

/-!
# Directed prices with flags: existence target

For measurements:D:prices (see also D:rules).
`HasLibrarian`: strengthens HasPrices by requiring that the generic price
also exists for general flags.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith Filter
open scoped Ac _root_.Topology NNReal

variable {R : Arith} [Compatible R] {W : Set R.Place}
open Tensor (Format)

/-- Given colors in the slope palette, say that they represent
the same flags as supplied by the marked wires. -/
def SameHues (A : Ports (library W)) (c : A.pos → ℝ≥0) : Prop :=
  ∀ i, accent (A.wire i) (A.color i) = hue (bundle (A.wire i)) (c i)

/-- Generic price for arbitrary modelable flags on bundles of bounded slopes.

All formulas use unscaled slopes/flags: multiply these by r in taking
prices, as for elementary pricing. `Good` gives the wire domain.
Wires carry flags (`library`), with tensor product the external sum;
arrows are unchanged (bounded generic arrows). Set colors to 1.
Agreement identifies this price `p` with the elementary generic price `q`
whenever flags are in the slope palette (scalar multiples of slope flags).
`unmask` is just the canonical identification of spaces of flat arrows with
and without the flags (`runs_iff`).

More generally, may use nonnegative color annotation scaling each flag,
as in `Homogeneous`. -/
structure Librarian {N : Type} (r : ℝ) (q : Price (R.boundCat W) (RayStar N))
    (p : Price (library W) (RayStar N)) : Prop where
  book : p.BookLaw Good
  homogeneous : p.Homogeneous Good
  width : p.width = q.width
  heat {X Y} (hx : Good X) (hy : Good Y) (c d : ℝ≥0) (f : Mor X Y) :
    p.Heated r c d f (singLaw (accent X c) (accent Y d) ((album W).strip f).1)
  agree {A B : Ports (library W)} {c d} (hc : SameHues A c) (hd : SameHues B d)
      {L : Type} [Finite L] {F : Format (Book N) L} {s f}
      (hf : Allowed Good A B F s f) :
    p.val A B F s f =
      q.val (((album W).skinless A).recolor c) (((album W).skinless B).recolor d)
        F s (fun i => (album W).unmask A B (f i))

variable [SlopeTensor R]

/-- Price existence target (cf. HasPrices). -/
def HasLibrarian (W : Set R.Place) [∀ v : W, v.val.Central] (N : Type) : Prop :=
  ∀ r : ℝ, 0 < r →
    ∃ (q : System W N) (p : Price (library W) (RayStar N)),
      q.Law r ∧ q.Calibration r ∧ Librarian r q.gen p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio
