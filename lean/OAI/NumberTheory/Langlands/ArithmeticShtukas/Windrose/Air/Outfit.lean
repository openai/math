module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Airfield
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Broker
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Auction

/-!
# Outfit of the paired era chamber

Given a windrose ration purchase:
  * take as shutter center pin each of the two spark centers,
  * choose actual horizontal fitments there (star finder, mounting),
  * and pads for inducing payrolls.
Any such `Outfit` presents the same purchased ration, as an era deal.
Racketing means we are licensed at these pads.

The broker thus defines the fieldbook: a cabin is booked if issued
and racketed. This definition of bookings does not refer to
any clearance or movement profiles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

open LatticeModifications Pair Illum Emission Supply DG Aero

variable [Serre.Available.{0}] [Db.Law]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {A : Air g K} {e : A.Spool} {M : Type} {w : Coord g}
    {Y X : Galaxy g K} {q p : Pole g K}
    {b : Spark g} {a : Pilot q p} {s : Droit}

set_option backward.isDefEq.lazyProjDelta false

structure Outfit (e : A.Spool) (P : Profile A.gov) (w : Coord g) where
  front : Fitment e w.x P.i
  back : Fitment e w.y P.i
  jx : A.Pad
  jy : A.Pad

variable {P : Profile A.gov}

structure Outfit.Racket (b : Spark g) (a : Pilot q p) (o : Outfit e P w) : Prop where
  pinX : o.front.pin.val = b.hub
  pinY : o.back.pin.val = b.twin.hub
  license : License A.gov b a w P.i o.jx o.jy

namespace Broker

variable (br : A.Broker b a M)

section
variable (r : A.Ration P.i M) (o : Outfit e P w)

/-- Era auction in geometric order X then Y. -/
abbrev showDeal (x y : ℚ) : Deal (o.front.hall x) (o.back.hall y) M :=
  auction r (fun g _ _ => br.pay w g)
    o.front.mount o.front.star.lens (opens o.front.pin)
    o.back.mount o.back.star.lens (opens o.back.pin)

@[instance_reducible]
def cabin : Cabin e M w where
  i := P.i
  jx := o.jx
  jy := o.jy
  lo := P.lo
  front := o.front
  back := o.back
  minDeal := (br.showDeal r o P.lo P.lo).swap

theorem cabin_deal {x y : ℚ} (lx : P.lo ≤ x) (ly : P.lo ≤ y) :
    (br.cabin r o).deal lx ly = (br.showDeal r o x y).swap :=
  -- Spell out the wires to avoid a costly kernel conversion.
  Eq.refl ({
    ker := fun j i ω =>
      (tBraid (o.back.star.lens.wire (a := o.back.scope y) j)
        (o.front.star.lens.wire (a := o.front.scope x) i)).hom.pull
          ((br.showDeal r o x y).ker i j ω)
    mass := fun j i => (br.showDeal r o x y).mass i j
  } : Deal (o.back.hall y) (o.front.hall x) M)

end

/-- Book issued racketed cabins. -/
def book (e : A.Spool) : Fieldbook e M :=
  ⟨fun {w} c => ∃ P r o, br.Issued w P r ∧ o.Racket b a ∧ c = br.cabin r o⟩

end Broker
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air
