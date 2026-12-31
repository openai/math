module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nectar.Endowment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Meter

/-!
# Absolutely stationary readings

This is just an interface to `Endowment.harvest`, specializing to
`W.absolutely` and meter widths. The reading is a regular claim
(definitionally; cf. `Hanger.absolutely_salary`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Nectar

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Emission Couture Lab
open Solo Moray Wall
open scoped Flume Shuttles

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [HaveLocale] [Flume] [Shuttles] [Brew] [Blend]
  {W : Hanger g}
  {d : Donor W.T.K} {hd : d.p ∉ g.S₀} {sd : g.setup.Strong d.p}
  {p : AbsPlan g W.T.K} {v : Visit g W.T.K} {B : Face}
  {X : Col → g.clock.Color} {y : ℕ → g.setup.QuakeShape} {t : Terrain (W.scope d hd) y}

local notation "P" => W.absolutely d hd sd p v B X t

theorem Endowment.absolutely
    {D : Daylight g.setup} {r : Reservoir} {c : Census}
    [WTProgram ((P).l.roster Unit)]
    (h : Endowment g P D r c)
    {G K j} :
    (P).Viable → G ⊆ B →
    Cove (g.arcRise (P).l) K t G j → (P).CoversPanel G →
    ∀ (s : Salon (g.arcRise (P).l)) (k : Dusk g (P).l),
    s.flare = k.flare → s.Stock r → k.flare.Festival r →
    ∀ {a}, a ∈ Set.Ioo 0 (s.pantry.rate D K) →
    ∀ {floor : ℕ} {b : ((P).l.twilight floor).Tables}, b.Enamel c →
    ∀ {S : Sash g (P).l floor}, S.Hired c →
    ∀ (w : (P).act.Warranty W.shop (P).l (W.fleet d.p))
      (o : w.tape.Slot (W.fleet d.p)), o.Serves (c.emblem (P).l) →
    ∀ {I : Type} {U : UFrame I} (n : I → Multiplier)
      {i : (P).SeatPad U}, ((P).patch I).Fits ⊤ G B i →
    ∀ m : Seal.Mode,
      Harvest g P D r s.pantry K G j a i m
        (fun α => (W.Q d hd).rClaim (W.rHitch d hd) (S.honor α m o)
          n G B (fun _ => t) i) := by
  intro vi sub cove panel s k eq st fst a ha floor b ben S hir w o serv I U n i fit m
  exact h.harvest vi sub cove panel s k eq st fst ha ben hir w o serv
    (Hanger.meter_far U n) fit m

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Nectar
