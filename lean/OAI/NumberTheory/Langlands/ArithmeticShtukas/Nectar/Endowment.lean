module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Maker
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Invitation
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Gap
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Salon
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Chip
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Brief
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Salary
public import OAI.NumberTheory.Langlands.Dusk
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Festival
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quorum
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shuttles

/-!
# Unary earnings at a rank station

`Endowment` is a local salary law. It gives `Harvest` at
`χ α = P.salary... (Sash.honor α...)` at such a station of
the given appointment. (The width tape is held fixed as α varies.)
χ is the gross reading; `(P.vol : ℂ)⁻¹ • χ` is the WT income,
cf. (`mark:piecewise` and `mark:trace`).
For grants, the latter is linear in the grant weight, and gives XP
credit at chip weights (on a purchased pulse). For *all* holder
classes, the former has a record gap given by a plaque mean.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Nectar

open ArithmeticIntersections Arith LatticeModifications Supply Solo Moray Wall
open scoped Flume Shuttles

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [HaveLocale] [Flume] [Shuttles]

/-- Plaque contribution of α on the coin of v. -/
def hearing (g : Config F) {p : Nat.Primes} (l : g.setup.Scope p) (v : g.setup.FanMap)
    (α : g.HolderClass l) : ℂ :=
  let ρ := (l.setting Unit).wtRep
  (l.trace Unit).mean (l.trace_average Unit).toBalanced (v.coin l)
    (MarkCH.echo ρ (MarkCH.act ρ
      (Corr.transpose ((g.arcCenter l).a.imprint p.val l.ground.k 1)) α))

variable (g : Config F) {W : Palace g.setup} (P : Pulp W)
  (D : Daylight g.setup) (r : Reservoir)

/-- Local output of the salary law, in terms of the gross reading `χ`. -/
structure Harvest
    (M : Pantry (g.arcRise P.l)) (K : Set g.setup.clock.Color)
    (G : Face) (j : ℕ) (a : ℚ)
    {I : Type} {U : UFrame I} (i : P.SeatPad U) (m : Seal.Mode)
    (χ : g.HolderClass P.l → ((P.seat.years I).venue U m G i.data).C.Obj → ℂ) : Prop where
  linear :
    ∃ T : P.l.Weight →ₗ[ℂ] (((P.seat.years I).venue U m G i.data).C.Obj → ℂ),
      (∀ w, T w = (P.vol : ℂ)⁻¹ • χ (g.grant P.l w)) ∧
      (∃ z ∈ G.cone.tube, ∃ C, ∀ w, ‖w‖ ≤ 1 →
        ((P.seat.years I).venue U m G i.data).Funds z C (T w))
  valid {v o} :
    P.Punch D r M K G j v o →
      BP.Valid m (XP.railPath G) ((P.seat.lights o I).gadget U G a i.data m)
  credit {v o} :
    P.Punch D r M K G j v o →
    ∀ {u}, (P.gauge (Filigree.beta (g.arcRise P.l)) G).Lifts u →
      ∃ k, BP.Credit m (XP.railPath G) ((P.seat.lights o I).gadget U G a i.data m)
        (some ((g.arcCenter P.l).ermine.correction
          (fun x => XP.duo (u x) 0) (XP.duo 0 (-1)))) k
        ((P.vol : ℂ)⁻¹ • χ (g.grant P.l (v.chip P.l).val))
  maker {v o} :
    P.Punch D r M K G j v o →
      Exchange.Glacier.Maker (P.seat.lights o I) U G a i.data m
        (g.clock.totalDim / 2) 1
        ((P.vol : ℂ)⁻¹ • χ (g.grant P.l (v.chip P.l).val))
  gap {v o} :
    P.Punch D r M K G j v o →
    m.up → P.Buys D r M K G j →
    ∀ {w : ((P.seat.years I).scene U G i.data).seed.Obj}, Oriel.Ordinary w →
    ∀ {y : ℚ}, 0 ≤ y → ∀ α,
      Oriel.gap (P.seat.years I) U (P.seat.dials I) (fun _ => g.clock.totalDim)
        m G i.data w (XP.brow (P.seat.lights o I) i.data y) (χ α)
        = -((y : ℂ) ^ (g.clock.totalDim / 2) / (g.clock.totalDim / 2).factorial) *
            hearing g P.l v α

variable (c : Census) [WTProgram (P.l.roster Unit)]

/-- Earnings at any covered unary station of the appointment.

The salon can be any one with the given dusk flare.
The era data are local: an enamelled table, a hired sash, a
warranty and a slot serving the emblem.
-/
structure Endowment : Prop where
  harvest {G K j} :
    P.Viable → G ⊆ P.face →
    Cove (g.arcRise P.l) K P.t G j → P.CoversPanel G →
    ∀ (s : Salon (g.arcRise P.l)) (k : Dusk g P.l),
    s.flare = k.flare → s.Stock r → k.flare.Festival r →
    ∀ {a}, a ∈ Set.Ioo 0 (s.pantry.rate D K) →
    ∀ {floor : ℕ} {B : (P.l.twilight floor).Tables}, B.Enamel c →
    ∀ {S : Sash g P.l floor}, S.Hired c →
    ∀ (w : P.act.Warranty W.shop P.l (W.fleet P.p))
      (o : w.tape.Slot (W.fleet P.p)), o.Serves (c.emblem P.l) →
    ∀ {I J : Type} {U : UFrame I} {V : UFrame J}
      {b : U.Branch V} {x : J → ℝ}, b.Far x →
    ∀ {i : P.SeatPad U}, (P.patch I).Fits ⊤ G P.face i →
    ∀ m : Seal.Mode,
      Harvest g P D r s.pantry K G j a i m
        (fun α => P.salary w.polished (S.honor α m o) G b x i)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Nectar
