module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Daypath
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Provisions
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Glider
public import OAI.NumberTheory.Langlands.Stock.Inert
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Film

/-!
# Daybreak frequency loading

Accepted calendars can load the morning frequency: every lit pilot
appointment is covered, and at a station paid to the primary booked
terms the payload flies under broker seal.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}

set_option backward.isDefEq.lazyProjDelta false

open Telemetry Anchor Supply Windrose

variable {α : Preamble W} {e : Ephemeris α} {L : Daylight g.setup}
variable {N : ℕ} {x : α.Glow MainIdx} {i : W.Rgov.Pad mainU}

omit [VelocityKit] [Reamp] in
lemma fee_tariff (α : Preamble W) :
    α.fee false 1 = tariff α area := by
  funext t Ω
  unfold Preamble.fee Preamble.rate Gig.rate tariff
  rw [α.speed]
  have hub : α.b.colors (α.flag false).left.val = α.b.center :=
    α.b.colors_hub
  rw [hub]
  rfl

lemma issued
    (h : e.Accepted L) (lit : α.Lit N x (α.seat i))
    {p : Pole g W.T.K} {a : Pilot α.pole p} (v : a.Valid α.b) (l : Listens x a α.b N) :
    (Glider.broker W L α.b a).seal (base α.b a) (profile a x i) (e.pilot x i).k := by
  obtain ⟨t,c⟩ := h.rooted.sky lit.good
  refine ⟨lot_base _ _ v,α.pole.good,t,?_,?_⟩
  · rw [colors a]
    have book := h.rooted.books lit.good c false
    rw [l.pal,l.land] at book
    exact book
  · unfold Glider.marked
    rw [colors a]
    have u := h.seeded.r lit c false 1 one_pos
    unfold Preamble.booking at u
    rw [l.pal] at u
    exact u

abbrev wings (W : Hanger g) (L : Daylight g.setup) (b : Spark g) :
    Brokers (airmass W) b :=
  fun _ _ a => Glider.broker W L b a

lemma timetable [Bear.TransmitLaw] (inert : W.regSky.W.Inert)
    (h : e.Accepted L) :
    Timetable e area (wings W L α.b) := by
  intro d
  obtain ⟨N,fin⟩ := h.quoted.until d
  refine ⟨N,fun x i lit => ⟨?_,?_⟩⟩
  · have re := h.rooted.ready lit false
    have quote' := fin lit false 1 one_pos
    refine ⟨fun e => exposes re inert e.toEcho,re.estate,?_⟩
    dsimp only
    rw [← fee_tariff]
    exact ⟨quote'.fee,quote'.base,quote'.quota,
      fun _ hv => ⟨quote'.left hv,quote'.right hv,((daypath h hv).broadcasts lit).bears⟩⟩
  · intro p a v l _
    exact ⟨rfl,h.rooted.adequate,issued h lit v l⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
