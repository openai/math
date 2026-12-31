module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.SoloBox
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Amber

/-!
# Redeeming at a flat booking

When a regional booking has flat terrain, this very appointment can
also be used as a stationary solo appointment. It inherits its Era
weather with its fee correctly priced by its volume, and the voucher
becomes exactly the stationary high-hours claim. (This step does
not ensure stationary viability; those checks come separately.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

section

open LatticeModifications Choreo
open _root_.Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {q : Nat.Primes} {l : S.Scope q} {a : S.QuakeShape}
variable {L : Daylight S} {f : Supply.Face}
variable {I J : Type} {U : UFrame I}

private lemma always {u : Tune l a} {t}
    (k : u.Sky L U f (fun _ => t) t) (V : UFrame J) :
    u.Sky L V f (fun _ => t) t :=
  { k with
    climate := k.climate.toLegal.climate (.of_forall fun _ => rfl)
    fits := .of_forall fun _ => k.fit
    sync := .of_forall fun _ => k.sync.exists.choose_spec }

end

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Gig
open _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  (W : Hanger g)
variable {I J : Type} {U : UFrame I}

/-- Flat stay at a regular booking venue. Its fee and claim do not depend
 on which local schedule metadata is filled in. -/
abbrev auditorium (p : Pass g W.T.K I)
    (hq : p.v.d.p ∉ g.S₀) (sd : g.setup.Strong p.v.d.p)
    (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
    (ask : W.Rgov.script.Request)
    (sched : Schedule g.clock) (δ : g.setup.Leg → ℝ) : Solo.Stay W.toPalace where
  p := p.v.d.p
  strong := sd
  e := p.v.d.eval
  l := W.scope _ hq
  seat := ⟨W.rsys, W.rdress⟩
  turn := W.visitEmb _ hq
  face := x.shape
  ask := ask
  sched := sched
  offset := δ

variable {W} {L : Daylight g.setup}

variable {c : County g W.T.K I} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}
variable {d : Deck U} {m : (W.Rgov.script.theme I).Records}
variable {s : Sign} {j : ℚ}
variable {fc : Col → g.clock.Color}
variable {p : Pass g W.T.K I}
variable {hq : p.v.d.p ∉ g.S₀} {t : AlleyTerrain (W.scope p.v.d hq)}

variable (sd : g.setup.Strong p.v.d.p) (ask : W.Rgov.script.Request)
variable (sched : Schedule g.clock) (δ : g.setup.Leg → ℝ)

variable (w : Window L (W.rSeat c x d m) (p.book W.toPallas hq U x t) s fc j)

include w

lemma Window.flat_sky (level : (p.v.hover x (W.scope _ hq)).base = fun _ => t) (V : UFrame J) :
    ((p.book W.toPallas hq U x t).tune s fc).Sky L V x.shape (fun _ => t) t := by
  have k : ((p.book W.toPallas hq U x t).tune s fc).Sky
      L U x.shape (p.v.hover x (W.scope _ hq)).base t :=
    (Booking.fair w.backs.opens.live w.calm).sky
  rw [level] at k
  exact always k _

lemma Window.flat_claim (offset : δ = p.d)
    (level : (p.v.hover x (W.scope _ hq)).base = fun _ => t)
    {α : (W.rSeat c x d m).Dancer}
    (v : (W.rSeat c x d m).Voucher (p.book W.toPallas hq U x t).toMood s fc j p.hi p.hi α) :
    let R := auditorium W p hq sd x ask sched δ
    let θ := (p.book W.toPallas hq U x t).tune s fc
    Choreo.Claim ((R.role d m).series θ.pair) (R.role d m).buttons
      (Seat.dim g.setup) (θ.high j) (θ.high j) (R.fee t θ j)
      ((R.office t U).bill θ j) ((R.office t U).meeting θ j) α := by
  subst δ
  let z := p.book W.toPallas hq U x t
  intro R θ
  have fee : R.fee t θ j = rate g.clock s fc j := by
    funext q
    change z.office.bill θ j q / z.office.q ^ 2 = _
    have pos : 0 < z.office.q := w.calm.pos
    rw [w.patron.normal q, mul_comm]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ pos.ne')
  have box : z.office = R.office t U := by
    unfold z Pass.book
    rw [level]
    rfl
  rw [fee, ← box]
  exact v

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
