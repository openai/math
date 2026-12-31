module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Training
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Big
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Admit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Glade.Books.GDrive
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Office
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pins
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Till

/-!
# Booking and sale in a generic venue

Put the generic appointment in business. Parallel to regular (WindowR),
rather simpler because the probe for seating and for payments is the same.

1. Actual widths on an exposed excursion, including endorsement.
2. Pay for government program on this lane.
3. Thus exchange and sale as in regular.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Gig
open _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  (W : Hanger g)
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {W} [Vacuum.VacuumKit] {L : Daylight g.setup}
variable [g.ValidBig]
variable (T : Training W L)

namespace Training

include T

variable [W.T.SecantLaws] [RankQuotients.{0}]

open Latitude Clearance Rush Cabaret

section

variable (S : Finset Nat.Primes) (r : Stage g.d.N) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
variable (d : Deck U) (m : ((W.G S r).script.theme I).Records)
variable (s : Sign) (j : ℚ)

variable (fc : Col → g.clock.Color)
variable (a : Glade g W.T.K)
variable (hq : a.d.p ∉ g.S₀) (b : U.Branch V) (k : J → r.Packet → ℤ)
variable (t : AlleyTerrain (W.scope a.d hq))

variable {S r x d m s j fc a hq b k t}
variable (R : GRoom W S r x d m s j) (h : a.Books W.toPallas S r hq x b k t L s fc)

section
include R

omit [g.ValidBig] [W.T.SecantLaws] [RankQuotients] in
public theorem gseated : (W.gSeat S r x d m).Seated where
  keyed := T.gkey S r
  under := R.under
  ok := R.ok
  fueled := W.gFuel U S r x
  age := (T.exec.grow.generic R.subset R.variegated R.under).lights R.ok
  fluid := (T.exec.grow.generic R.subset R.variegated R.under).fluid R.ok

include h

omit [g.ValidBig] in
lemma gbacks :
    (W.gSeat S r x d m).Backs (a.book W.toPallas S r (W.τ r) hq x b k t).office where
  seated := T.gseated R
  opens := ⟨h.works _, Signal.drive_live ..⟩
  encore := by
    have expose := h.hot.exposure h.fresh
    have move := T.exec.seal.drive R.subset expose
    have pre : Tendsto (Excursion.straight g r I a.d).pre U.f (𝓝 1) :=
      tendsto_const_nhds
    intro K Z e w far
    exact
     { fitting := h.fitting.reindex ⟨e.base, e.tendsto⟩
       wide := far.lim
       done := by
         have done := T.exec.seal.probe _ hq move (far.post (stageStep Z))
         rw [← UFrame.Branch.trans_assoc] at done
         exact done
       finale := by
         have ova := (T.exec.sunny.gen R.subset r).gOvation a.d expose.eligible.ok.prime
         have fin := ova.finale expose rfl pre far
         rw [Config.lag_one] at fin
         exact fin }

lemma gwindow :
    Window L (W.gSeat S r x d m)
      (a.book W.toPallas S r (W.τ r) hq x b k t) s fc j :=
  have calm := h.calm T.sheen (W.τ r) d
  ⟨calm, T.gbacks R h,
    Booking.patron W.toAgora calm R.covers R.pos⟩

end

/-! ### Advertising and exchange at any sufficient height -/

abbrev gCard (h : a.Books W.toPallas S r hq x b k t L s fc) : CardG W.toPallas S r I where
  d := a.d
  hd := hq
  hs := h.hot.good
  root := (a.book W.toPallas S r (W.τ r) hq x b k t).n.ref
  speed := (a.book W.toPallas S r (W.τ r) hq x b k t).w s fc
  run := (a.book W.toPallas S r (W.τ r) hq x b k t).run

include R h

lemma startsG {l} (le : a.hi ≤ l) :
    StartsG L (s.pins j) x d.epoch
      ((W.gSeat S r x d m).career s.pair.face) (s.band j l).Wide
      (gCard (W := W) h)
      ((a.book W.toPallas S r (W.τ r) hq x b k t).bill s fc j) :=
  have w := T.gwindow R h
  { lane := h.lane (W.τ r)
    velocity := measured_velocity (velocity j w.calm) rfl
    pay := w.funded T.agency le }

lemma gexchange
    {J' : Type} {V' : UFrame J'} {a' : Glade g W.T.K}
    {hq'} {b' : U.Branch V'} {k' t'}
    (h' : a'.Books W.toPallas S r hq' x b' k' t' L s fc) :
    Exchange (W.gSeat S r x d m)
      (a.book W.toPallas S r (W.τ r) hq x b k t).toMood
      (a'.book W.toPallas S r (W.τ r) hq' x b' k' t').toMood s fc j := by
  intro l le le'
  have w := T.gwindow R h
  exact T.gov.generic R.subset
    w.calm.sky.sub (pin_x j w.calm) (pin_y j w.calm) (w.runs T.shoulder)
    (T.startsG R h le) (T.startsG R h' le')

end

/-! ### Use the window -/

public theorem gvenue : ShowG W L := by
  intro I J U V S r x d m s j fc a hq b k t R h
  exact T.sell ((T.gwindow R h).kiosk (T.gexchange R h h))

public theorem gtransfer : PairG W L := by
  intro I J U V S r x d m s j fc a hq b k t J' V' a' hq' b' k' t' R h h'
    _ _ _ _ v
  exact Exchange.transfer (T.gexchange R h h') R.pos v

end Training

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
