module

public import OAI.NumberTheory.Langlands.LatticeModifications.VendorTicket
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Action

/-!
# Annual coordinates for movement

Old view to new view-family by junction (on active cuts of global wires).

For any contest:
ordinary kernels match, signed subobject defined over them matches,
and correspondence on entries has the explicit lifted-graph criterion
computing the actual movement through that junction.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open LatticeModifications PIT Emission Supply Dust
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {E : Costumer K}
variable {J : Type} {S : Script} {T : Theme J}
variable {x : Costume E S} {v : x.View}
variable {y : Costume.Yearly E T} {w : ∀ j, (y j).View}


/-- Write active cuts literally as subobjects. -/
abbrev bands (x : Costume E S) (v : x.View) : WireSys K :=
  ((x.a.port v).pull x.wire).sys

/-- Agreement of cuts via a junction. -/
abbrev Chime (x : Costume E S) (v : x.View) (y : Costume.Yearly E T)
    (w : ∀ j, (y j).View) :=
  (bands x v).Junction (fun j => bands (y j) (w j))

variable (Z : Chime x v y w)

/--
Positive piece: kernel.
Signed page: pullback along quotient column map.
Note new expressions retyped to the old tray
(which agrees on a contest, a.e.).
-/
structure Melody (a : S.Record) (b : T.Records) : Prop where
  positive (X : Badges) : X ⊆ a.tray.badges →
    Z.rel (((x.eye v).eval.map ((x.chart a).π X)).ker)
      (fun j => ((((y j).eye (w j)).eval.map
        (((y j).chart {(b j) with tray := a.tray}).π X)).ker))
  signed (c : Cell Badge) : c.Fits a.tray.badges →
    Z.rel (x.blot v a c)
      (fun j => (y j).blot (w j) {b j with tray := a.tray} c)

/-- Match multipliers by lifted graphs in global wires:
both sides deposit to old tray. New multiplier is a fraction,
relation for its graph a priori. -/
abbrev telegram (a : S.Record) (b : T.Records) :
    Correspondence ((x.year v).rod a) ((y.years w).rod b) :=
  fun c d f p h =>
    Z.rel
      (x.range v (x.pair (aid _) (x.lift a a.tray c d f)))
      (fun j => (y j).range (w j)
        ((y j).pair (p j) ((y j).lift (b j) a.tray c d (h j))))

variable {U : UFrame J}
variable [Serre.Available.{0}]

/-- Low movement criterion. -/
structure Sounding (k : Coil (x.year v) U (y.years w)) : Prop where
  melody (a b) : k.day.accepts a b → Melody Z a b
  tests (a b t c d f p h) :
    (k.day.foot a b t).Sail c d f p h ↔ telegram Z a b c d f p h

lemma sounding {g : x.Tour v y w}
    (t : ∀ X (l : (bands x v).pred X) (r : ∀ j, (bands (y j) (w j)).pred X),
      g.wind.Tracks X l r ↔ Z.rel l r)
    (s : g.Permit U)
    (h : g.Printed U) :
    Sounding Z (g.coil U) where
  melody _ _ p :=
    let v := h.accepts_iff.mp p
    ⟨fun x m => (t _ _ _).mp (s.reads v x m),
      fun x m => (t _ _ _).mp (s.signs v x m)⟩
  tests a b p _ _ _ _ _ :=
    ((h.ticket a b p).sail_iff ..).trans (t _ _ _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
