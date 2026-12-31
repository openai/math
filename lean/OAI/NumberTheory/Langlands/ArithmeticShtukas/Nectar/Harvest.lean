module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nectar.Revenue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nectar.Endowment
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Reception
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.LatticeModifications.SealSpec
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Thrift
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Receiving
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Credit

/-!
# Harvesting a crown

Given revenue at a crown, we can harvest the salary formulas. No
claim that the crown is unique. But Twilight gives one suitable crown
that works for every grant and holder class. The WT trace formula pays
the gap at a pulse, using the corresponding Reception (with alignment
from stock). Volume cancels because this is the gap of the gross reading.
For credit we instead submit the WT price at a flare's chip. This is
the weight-unit image of the fan chip; hence the price is the income
for the chip grant.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Nectar

open ArithmeticIntersections Arith LatticeModifications Supply Solo Moray Wall Filigree Lab AG
open scoped Flume Shuttles

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

private lemma cancelVol {X : Type} {d d' : ℕ} {v : ℝ} {y : ℚ}
    (g : (X → ℂ) →ₗ[ℂ] ℂ) (f : ℕ → X → ℂ) (χ : X → ℂ) (c : ℂ)
    (vpos : 0 < v) (deg : d' = d)
    (eqn : (v : ℂ)⁻¹ • χ = f d)
    (trace : g (f d') =
      ((-v⁻¹ * ((y : ℝ) ^ d' / d'.factorial) : ℝ) : ℂ) * c) :
    g χ = -((y : ℂ) ^ d / d.factorial) * c := by
  apply mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr vpos.ne'))
  rw [← smul_eq_mul, ← g.map_smul, eqn, ← deg, trace]
  push_cast
  ring

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [HaveLocale] [Flume] [Shuttles]

variable {g : Config F} {W : Palace g.setup} [Payroll W] [W.Installed]
  {P : Pulp W} {D : Daylight g.setup} {r : Reservoir} {c : Census}

variable [WTProgram (P.l.roster Unit)]
  [TileOrientationLaws P.p.val P.l.ground.k g.n g.setup.Emb]
  [Solo.Desk W] [DayLaw]
  [MarkProper P.p.val P.l.ground.k g.n g.setup.Emb]
  [ProperCancel (AG.Space P.l.ground.k)] [ChowPointAPI P.l.ground.k]
  [WTInjectAPI (P.l.roster Unit)] [WTBasicAPI (P.l.roster Unit)]
  [Gusts W] [BookLaw] [SealLaw] [Palm.ThriftLaw] [Oriel.ReceptionAPI]

open Plaza in
theorem Revenue.harvest (pay : Payor W D r c)
    {G : Face} {j : ℕ} {K : Set g.setup.clock.Color} {a : ℚ}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {b : U.Branch V} {x : J → ℝ} {i : P.SeatPad U} {m : Seal.Mode}
    {χ} {d : Diadem (g.arcRise P.l)} {k : Crown d}
    (R : Revenue g P c G j b x i m χ k)
    {s : Salon (g.arcRise P.l)} (u : Dusk g P.l)
    (flare : s.flare = u.flare) (stock : s.Stock r)
    (fest : u.flare.Festival r) (ap : a ∈ Set.Ioo 0 (s.pantry.rate D K)) :
    Harvest g P D r s.pantry K G j a i m χ := by
  rcases s with ⟨flare', mist, Y⟩
  change flare' = u.flare at flare
  subst flare'
  let s : Salon (g.arcRise P.l) := ⟨u.flare, mist, Y⟩
  let z := beta (g.arcRise P.l)
  let p := P.rankWage z G j k m b x i
  have earns (v : g.setup.FanMap) :
      (P.vol : ℂ)⁻¹ • χ (g.grant P.l (v.chip P.l).val)
        = reward P s z G j k m b x i v := by
    refine (R.price u _).trans ?_
    funext Z
    exact congrArg₂ (fun q w => p.price () q u.made Z w)
      u.degree.symm (v.weightsUnit_chip P.l)
  refine ⟨R.linear pay u, ?_, ?_, ?_, ?_⟩
  · intro v o pulse
    exact reward_valid pay R.brief stock R.far R.fit pulse ap m
  · intro v o pulse u' lift
    rw [earns v]
    exact reward_credit pay R.brief R.covers stock fest R.far R.fit pulse ap m lift
  · intro v o pulse
    rw [← u.degree, earns v]
    have h := reward_maker pay R.brief R.covers stock fest R.far R.fit pulse ap m 1
    rw [one_smul] at h
    exact h
  · intro v o pulse up buys w ordinary y hy α
    obtain ⟨σ, align⟩ := stock.valid.ready v
    obtain ⟨_, recp, mem⟩ := pay.rankReception (s := s) R.brief R.covers
      R.far R.fit pulse (fun v' _ => buys.issue v') align ap up
    have state := WTBasicAPI.state d.A R.ready _ (R.brief.valid R.covers)
      () u.flare.m 0
    exact cancelVol _ (fun q => p.income () q 0 α) _ _ P.vol_pos u.degree
      (R.earned α) (Oriel.ReceptionAPI.trace fest.amber
        (resonates stock z G) recp (P.l.trace_average Unit).toBalanced
        (fun _ => Nat.zero_le _) state mem ordinary hy α)

theorem endowment [WTCoarsenAPI (P.l.roster Unit)] (pay : Payor W D r c) :
    Endowment g P D r c := by
  constructor
  intro G K j viable sub cove cover s u flare stock fest a ap
    floor B tab S hire w o serves I J U V b x far i fit m
  obtain ⟨_, _, rev⟩ := revenue pay viable sub cove cover tab hire serves far fit m
  exact rev.harvest pay u flare stock fest ap

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Nectar
