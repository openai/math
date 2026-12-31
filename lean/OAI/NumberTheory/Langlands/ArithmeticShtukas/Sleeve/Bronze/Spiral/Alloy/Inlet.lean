module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Alloy
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Apiece
public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Friendly.RollPin
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Turn.Amity

/-! # At any radio query we can read off an X pulse -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open UpperHalfPlane (I)
open Sweep Cache Mountain
variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]
variable {M : Type} [GeneralizedBooleanAlgebra M] [U.CI]
variable {b : Bronze K S A U M}

namespace Bronze.Spiral

namespace Alloy

open Supply PIT DG Probe

variable {a : b.Spiral} {p : b.Socket} (r : a.Alloy p) (w : Width)

abbrev visor := (p.X.ship.flotilla w).bay.skin.p

omit [U.CI] in
lemma strict :
    ((b.h w).X.ι (visor (p := p) w)).h = (p.X.davit w).enter :=
  (p.X.ship.flotilla w).bay.skin.strict_h

omit [U.CI] in
lemma inlay : (b.h w).Inlay (visor (p := p) w) :=
  fun v => ((p.X.ship.flotilla w).seed.obj ((b.h w).tabX v)).property

abbrev packet (u : ℚ) : (b.h w).tX.Packet := r.DX.wave w u

abbrev op (u : ℚ) := a.sOp p r.DX w r.moon u

abbrev friend (u : ℚ) := (r.cart w).Friendly (r.op w u) (r.packet w u)

omit [U.CI] in
include a p in
lemma ticket [Shuttle.TicketLaw] : (b.h w).ex.Gift U b.t.fx b.m b.s :=
  (a.valid p w).gx.choose_spec.gift

lemma amity [Shuttle.TicketLaw] (u) : Nonempty (r.friend w u) :=
  Turn.amity (r.earns w).2.toFit (r.earns w).1.some
    (ticket (a := a) (p := p) w).read (r.packet w u)

variable (u : ℚ)

private lemma wired : (r.cart w).Wired (r.packet w u) := by
  intro v hv
  let bill := b.X.bill w
  change b.t.fx.White (bill.plate _ _).tag.width
  rw [Playbill.plate_width]
  exact hv.1.1

abbrev Piece (f : r.friend w u) :=
  Trolley.Friendly.Apiece (R := (⟨A⟩ : River ι)) f (inlay (p := p) w) (r.DX.Γ w u)

lemma piece (f : r.friend w u) : Nonempty (r.Piece w u f) := by
  let q := p.X.ship.sweet w
  let c := b.X.x.chart U b.X.F b.X.m w
  let : c.U.CI := p.X.ship.ci
  exact Trolley.Friendly.extracts (R := (⟨A⟩ : River ι)) (h := b.h w) (t := r.cart w)
    (n := r.op w u) (p := r.packet w u) (l := q.liner)
    f (inlay (p := p) w) (r.DX.Γ w u) ((q.gauge .direct).atEye (r.packet w u))
    (by rw [strict]; exact (r.DX.rx w u).compare)
    q.liner_bare
    (River.Boat.voucher (F := c) (q.ready .direct) (r.packet w u))
    (r.wired w u)
