module

public import OAI.NumberTheory.BSD.C03.Coord.Defs
public import OAI.NumberTheory.BSD.C03.Lit.Region
public import OAI.NumberTheory.BSD.C03.Place.Bare

/-!
# Places given by budget lines

Taking any region (a nonempty finite union of spots), we define a single bare
place via the line of its indicator budget. Here `HasPlaces` records existence;
we give the chosen place for any instance. The unconditional existence proof
via twisting is separate to lighten import dependencies.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.Coord
open Lit

variable {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω)

public class HasPlaces : Prop where
  exists_place (r : Region Ω) :
    ∃ v : A.BarePlace, v.n = r.budget.degree ∧
      ∀ (t : ℝ) {X} (M : A.Form X),
        v.shift t M = (c.line (t • r.budget)).twist M

variable [c.HasPlaces]

/-- Place for a region. -/
public def here (r : Region Ω) : A.BarePlace :=
  (HasPlaces.exists_place (c := c) r).choose

public theorem n_here (r : Region Ω) : (c.here r).n = r.budget.degree :=
  (HasPlaces.exists_place (c := c) r).choose_spec.1

public theorem shift_here (r : Region Ω) (t : ℝ) {X} (M : A.Form X) :
    (c.here r).shift t M = (c.line (t • r.budget)).twist M :=
  (HasPlaces.exists_place (c := c) r).choose_spec.2 t M

/-- Rational place (at a finite prime or at infinity). -/
public abbrev place (p : Option Nat.Primes) : A.BarePlace :=
  c.here (.rat p)

/-- Place of a subfield. -/
public abbrev loc {F : Amb} [NumberField F] {p : Option Nat.Primes}
    (v : Spot F p) (h : F ≤ Ω) : A.BarePlace :=
  c.here (v.region h)

end OAI.NumberTheory.BSD.AC.Coord
