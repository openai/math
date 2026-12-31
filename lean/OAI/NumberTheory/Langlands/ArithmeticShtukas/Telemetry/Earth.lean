module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Space

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Lane.Shipping
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Revue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Native
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Move

/-!
# Earth bill

Recognize Lite's complete reimbursement statement when the
Earth charges at one weight are billed through a lane journey.
Same Era stations, same palette decks, same native room,
same arrows by the ribbon identity; use Lite's solvency clause
to bill the composite.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Mountain Emission Lite _root_.CategoryTheory

variable {α : Preamble W}

namespace Lane
variable (L : Lane α U V)

abbrev Workers (d : Bool) :=
  RowAward (α.rCrew _) (reel U V) L.fast.data (α.side d).face g.setup.Space

def voucher (E : Estate W.street) (c : Multiplier) (i) :=
  wages E (L.p i).good (L.w i) α.b (fun _ => c) (L.tape.strip i)

def Fair (E : Estate W.street) (c : Multiplier) (z : g.setup.Space)
    (x : L.Workers false) : Prop :=
  ∀ i, x i eraNative z = L.voucher E c i


abbrev crowd := W.street.D.crowd (W.Rgov.years _) (reel U V) α.b.face L.fast.data

abbrev voice := W.Rgov.hub W.street.D α.b.face L.pad
abbrev voice' := W.Rgov.hub W.street.D α.b.face L.fast

abbrev march := W.street.D.walk (W.Rgov.years _) (stage W.street α.b L.x)
  α.b.face α.b.union L.pad L.fast
abbrev tapeScan := W.street.D.scan (W.Rgov.years _) (reel U V) α.b.face L.fast.data

def Quote (E : Estate W.street) (c : Multiplier) :=
  Lab.Venue.bill U L.crowd.A (A := L.voice') L.tapeScan (L.voucher E c) ∘ L.march.obj

variable {L} {E : Estate W.street} {c : Multiplier} {z : g.setup.Space} {x : L.Workers false}
variable [BareLaw] [Lab.BookLaw] [Theme.GrowLaw]

lemma Fair.paid (h : L.Fair E c z x) (a : L.OK) (years : W.Executed)
    {r} (hr : L.Valid r) (s : Lab.Venue.Solvent U L.crowd.A (L.voucher E c)) :
    L.Quote E c = (L.voyage r).bill x eraNative z := by
  let M := r.route.mail W.street.D (W.Rgov.years _) (reel U V) α.b.face .a
  have m : L.march ≫ L.tapeScan = M :=
    (hr.mail (bareLaw _ _).toBasicLaw
      ((a.hop.seated 0).ground years.rUp α.b.nonempty α.b.sub_union) _).symm
  refine (s.bill_comp (A := L.voice) (B := L.voice') m).trans ?_
  exact congrArg (Lab.Venue.bill U L.crowd.A (A := L.voice) M)
    (show L.voucher E c = fun i => x i eraNative z from funext fun i => (h i).symm)

end Lane

namespace Preamble
open Galley Galley.Brine SSP Arch Supply

variable {E : Estate W.street} {c : Multiplier} {z : g.setup.Space}
variable {p : J → Aero.Pole g W.T.K} {ws : Routes p α.pole I}
variable {Δ : Type} {A : UFrame Δ} {β : W.store.Region} {m : W.store.Move}
variable {hm : Snug (tile W.hall) m}
local notation "L" => α.lane U V A p ws

lemma tour_ok [CableKit] [StandardLaw] (years : W.Executed)
    (h : Repertoire W E α.b c U V ws A β hm) :
    (L).OK :=
  α.lane_ok _ _ _ _ _ (years.sunny.gen le_rfl _).air years.rUp
    (years.gUp le_rfl _) h.ok h.fits

lemma paid [BareLaw] [Lab.BookLaw] [Theme.GrowLaw]
    (years : W.Executed)
    (h : Repertoire W E α.b c U V ws A β hm) (a : (L).OK)
    {r} (hr : (L).Valid r)
    {x} (hx : (L).Fair E c z x) :
    TableWage (D:=W.street) (o:=.direct) E α.b c U V ws A = ((L).voyage r).bill x eraNative z :=
  hx.paid a years hr h.withdraws.solvent

end Preamble
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

