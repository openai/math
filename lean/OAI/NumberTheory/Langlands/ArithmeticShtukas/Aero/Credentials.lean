module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Radio
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Passport
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Sky
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Credentials of a primary seat

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Anchor Emission UV Cuisine Tide PIT Telemetry

set_option backward.isDefEq.lazyProjDelta false

open Windrose

/-- Regular air geometry of a year hanger. -/
abbrev airmass (W : Hanger g) : Windrose.Air g W.T.K :=
  ⟨W.regSky,.direct,W.Rgov.bureau,W.Rgov.buttons⟩

variable {α : Preamble W}
variable {p : Pole g W.T.K}
variable {a : Pilot α.pole p}
variable {x : α.Glow MainIdx}
variable {i : W.Rgov.Pad mainU}
variable {N : ℕ}

lemma listens_lit (l : Listens x a α.b N) (h : a.Pad α.b W.Rgov i) :
    α.Lit N x (α.seat i) := by
  apply Preamble.lit
  refine ⟨l.good,l.late,?_⟩
  rw [l.land,l.pal]
  exact h.apt

/-- A primary profile at a pilot seat.
The two lots of the pilot are read in relative gauge in this pass.
No freedom of filing height: one fixed tariff for all pilots. -/
abbrev profile (a : Pilot α.pole p) (x : α.Glow MainIdx) (i : W.Rgov.Pad mainU) :
    Windrose.Profile W.Rgov := ⟨a.host.extra,i,α.primary x⟩

omit [VelocityKit] [Reamp] in
lemma colors (a : Pilot α.pole p) :
    pigment a.v (base α.b a) = α.b.colors := by
  funext i
  change g.clock.shift (-a.v.r) ((α.b.atTurn a.v.r).colors i) = _
  rw [Spark.atTurn_colors,ClockData.shift_neg_shift]

lemma profile_ready {pr} (pay : α.Adequate pr) (valid : a.Valid α.b)
    (l : Listens x a α.b N) (h : a.Pad α.b W.Rgov i) :
    (profile a x i).Ready pr α.b a (base α.b a) := by
  refine ⟨lot_base _ _ valid,on_host valid,h.apt,h.tempo,rfl,?_,α.pole.split⟩
  rw [colors]
  have h := α.primary_hot pay l.good
  rw [l.pal,l.land] at h
  exact h

abbrev tariff (α : Preamble W) (area : Plaque g.setup → ℝ) : Rates g :=
  fun t Ω =>
    area Ω * g.clock.fee α.b.union α.b.colors (α.origin 1).w ((1 : ℚ) : ℝ)
      (fun i => t i)

omit [VelocityKit] [Reamp] in
lemma stipend_tariff (a : Pilot α.pole p) (area) :
    stipend area α.b a (base α.b a) = tariff α area := by
  funext t Ω
  unfold stipend tariff
  rw [colors a,α.b.colors_hub,α.speed]
  rfl

lemma stamped
    {B : Brokers (airmass W) α.b}
    {k : (booth (airmass W)).Recipe i} {area}
    (fee : (B α.pole p a).area = area)
    (pay : α.Adequate (B α.pole p a).pr)
    (valid : a.Valid α.b) (l : Listens x a α.b N)
    (h : a.Pad α.b W.Rgov i)
    (issued : (B α.pole p a).seal (base α.b a) (profile a x i) k) :
    passport B α.card.g (tariff α area) p a x i k := by
  refine ⟨?_,a.host.extra,α.primary x,⟨profile_ready pay valid l h,issued⟩,rfl⟩
  unfold Air.Broker.pay
  rw [fee,stipend_tariff]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
