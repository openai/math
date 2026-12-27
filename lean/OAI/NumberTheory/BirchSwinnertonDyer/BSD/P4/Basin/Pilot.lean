module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Sortie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Whorl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Guide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Tuning
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Slip.Latitude
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Frequency
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keel.Voyage.Cruising

/-!
# Concrete axis comparisons

Piloting through arithmetic stars into Reverb. This provides the Guides
and their compatibility. The Ink predicate holds at `whorl`, the specified
column in the Betti recurrence. And any Water column satisfies the edge
formula `Sprinkled`, as predicted by evaluation. Moreover for all local
lattice coefficients we have `Keel` evaluation on raw Laurent recurrence;
here we match the two evaluations as maps of complexes.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite
namespace BSD.P4.Basin
open Common P3.Raw Shore Strict Reverb Splice SharedCat

variable (B : Basin) {S : Finset Nat.Primes} (x : Guarded S)
  {p : Nat.Primes} (hp : p ∈ S)
  {Y Z : Primary} (y : Entry S Y) (z : Entry S Z)

/-- The canonical signal at our sequence of axes. -/
abbrev echoSignal (S : Finset Nat.Primes) :=
  signal (Sheet.base B.toContext) ⟨B.axis, B.mono.le_iff_le⟩ S

/-- The arrow of `enters` at a primary map. -/
abbrev convoy (f : Y ⟶ Z) : B.enter x y ⟶ B.enter x z :=
  (B.enters x).map (X := ⟨Y,y⟩) (Y := ⟨Z,z⟩) ⟨f⟩

open Spiral.Slip

private def piloting (n : ℕ) :
    Axes Pro.const ((B.echoSignal S).score (pane hp y n))
      (((lantern B.R p S).view.obj (B.enter x y)).obj (op n)) where
  G := bay.scope B x hp y n
  B := betti.scope B x hp y n
  L q := (place (.finite q)).scope B x hp y n
  arch := scope_betti B x hp y n
  fin := scope_finite B x hp y n

/-- Axis comparison with Guide coherence. -/
def pilot : Guide (X := Y.obj) (B.echoSignal S) (lantern B.R p S)
    (Coeff.Small.of_good hp y) (B.enter x y) where
  conv := plumb_converges p _
  axes := piloting B x hp y
  squares u := {
    G := bay.scope_precision B x hp y u
    B := betti.scope_precision B x hp y u
    L := fun q => (place (.finite q)).scope_precision B x hp y u
  }

lemma pilot_square (f : Y ⟶ Z) :
    (B.pilot x hp y).Square (B.pilot x hp z) f.hom (B.convoy x y z f) :=
  fun n => {
    G := bay.scope_primary B x hp y z f n
    B := betti.scope_primary B x hp y z f n
    L := fun q => (place (.finite q)).scope_primary B x hp y z f n
  }

lemma pilot_ink (M : Marking Y) (e : Entry S M.E) :
    (B.pilot x hp e).Ink M (B.whorl p M) :=
  fun n => (sunrise B x hp M e n).symm

lemma pilot_sprinkled (s : Springlet (Y.obj.localRep p)) {u}
    (hu : (B.pilot x hp y).Water hp s u) :
    Reflex.Sprinkled B Y s u where
  edge n :=
    Pro.const.map_injective
      ((hu n).trans (sunset B x hp y n s))

/-- Disc comparison at a place not yet punctured. -/
lemma pilot_disc {q : Nat.Primes} (hq : q ∉ S) (i : ℤ) :
    Nonempty ((amp p (Sheet.base B.toContext).W).obj
      (((Y.obj.repS (Coeff.Small.of_good hp y)).unram (Ref.canon ℚ) (ratPlace q)).H i) ≅
        ((Sweep.final _).obj ((B.enter x y).map (reefs B.R p hq))).homology i) :=
  Reverb.disc (paper B) (course B) B.live hp hq (lattice hp y) (Sweep.cone _)
    ((Spiral.Slip.disc q hq).converges p (B.enter x y))
    ((Spiral.Slip.disc q hq).scope B x hp y)
    (fun f => (Spiral.Slip.disc q hq).scope_precision B x hp y f) i

/-! ## Local Laurent recurrence -/

open Keel.Voyage

variable (q : S)

private abbrev pla : Place ℚ := .finite q

private abbrev fleet := (B.pilot x hp y).track

private abbrev wake :=
  (Plumb.port _ (.L q)).mapCone (B.fleet x hp y).t

private abbrev cz := ((B.fleet x hp y).conv.L q).limit.some

private def sample : Decking (voyage B) (pla q) ((rational S).locDial (pla q))
    (LRep.of (lattice hp y)) where
  lane n := (place (pla q)).bearing B x hp y n
  step f := ((B.fleet x hp y).Y.map f).L q
  induced f := congrArg (air _).map ((place (pla q)).bearing_precision B x hp y f).symm
  reid i := ((B.fleet x hp y).Y ⋙ Plumb.port _ (.L q)).map_id (op i)
  trans f g := ((B.fleet x hp y).Y ⋙ Plumb.port _ (.L q)).map_comp f g

private abbrev lt := (LRep.of (lattice hp y)).res ((rational S).locDial (pla q)).hom

private abbrev pilot_turn :
    (B.wake x hp y q).pt ≅ ((voyage B).helm (pla q) p).obj (lt hp y q) :=
  Decking.turn (x := B.sample x hp y q) (t := B.wake x hp y q)
    (B.cz x hp y q)

variable {u : Spread p (Sheet.base B.toContext).W} (π : Pact (B.echoSignal S) u)

/-- Evaluation under this identification agrees on the nose. -/
private theorem pilot_send :
    (π.ev (B.fleet x hp y)).L q ≫ (B.pilot_turn x hp y q).hom =
      (voyage B).send (pla q) u (lt hp y q) :=
  Decking.compare (x := B.sample x hp y q) (t := B.wake x hp y q)
    (B.cz x hp y q) (π.point_L (B.fleet x hp y) q)

/-- Pilot's integral evaluation at a local place extends to an exact
procedure at all local lattices – namely, Keel's Laurent recurrence with
its natural evaluation. -/
def pilot_sortie :
    Sortie u.U (ratPlace q).loc (LRep.of (Y.obj.atPrime q p).toCRep)
      _ ((π.ev (B.pilot x hp y).track).L q) where
  F := (voyage B).helm (pla q) p
  ses h := ((voyage B).localDock (pla q)).ses_cruise _ h
  ev := (voyage B).send (pla q) u
  natural f := (voyage B).naturality_send (pla q) u f
  e := B.pilot_turn x hp y q
  comm := B.pilot_send x hp y q π

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
