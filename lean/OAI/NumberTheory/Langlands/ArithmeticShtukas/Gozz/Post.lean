module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz.Warm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nectar.Endowment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Sap
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance.Weather
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance.Entrance
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nectar.Draw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Sky.Flying
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz.Wage
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Issuing letters at a mixer

Charges rated by joint invoice; then Nectar gives us a weight-linear
family. Clearance with the same calibration colors lets the
chip makers work here.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz

open ArithmeticIntersections Arith LatticeModifications Supply Solo Exchange.Glacier
open Windrose Moray Emission Lab Nectar
open scoped Flume Shuttles

set_option autoImplicit false

private lemma cancel {v : ℝ} (h : 0 < v) :
    (Real.sqrt v : ℂ) * (v : ℂ)⁻¹ = ((Real.sqrt v)⁻¹ : ℝ) := by
  suffices Real.sqrt v * v⁻¹ = (Real.sqrt v)⁻¹ by exact_mod_cast this
  rw [←div_eq_mul_inv, inv_eq_one_div,
    div_eq_div_iff h.ne' (Real.sqrt_pos_of_pos h).ne',
    Real.mul_self_sqrt h.le, one_mul]

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [HaveLocale] [Flume] [Shuttles]
  {g : Config F} {D : Daylight g.setup} {r : Wall.Reservoir}

private theorem make {W : Palace g.setup} {P : Pulp W}
    {I : Type} {U : UFrame I} {i : P.SeatPad U}
    {M K G j a m χ}
    (h : Harvest g P D r M K G j a i m χ)
    (b : P.Buys D r M K G j)
    {B : Basic F g.n g.b} {ψ}
    {v : ℝ} (hv : P.vol = v)
    (e : ψ = (Real.sqrt v)⁻¹ • χ (g.grant P.l (B.mate.weight P.l))) :
    Letter P G (P.Punch D r M K G j)
      a i m (g.clock.totalDim / 2) ψ B := by
  subst v
  obtain ⟨T, eq, bound⟩ := h.linear
  refine ⟨T, bound, ?_, ?_⟩
  · rw [e,eq,smul_smul,cancel (g.setup.clock.vol_pos _)]
    rfl
  intro v
  obtain ⟨o, ho⟩ := b.issue v
  rw [eq]
  exact ⟨o,ho,h.maker ho⟩

variable [Brew] [Blend] [∀ R : Wall.Roster, Wall.WTProgram R]
  [Theme.GrowLaw] [CableKit] [BookLaw] [Price.InitialAPI]
  {W : Hanger g} {c : Census}

theorem post
    (weather : Clearance.Weather W.tree D r)
    (serves : ∀ (p : Townhall W.toAgora c) d hd,
      (p.slot d hd).Serves (c.emblem (W.scope d hd)))
    (hired : ∀ (p : Townhall W.toAgora c) d hd, (p.sash d hd).Hired c)
    (enamel : ∀ (_p : Townhall W.toAgora c) d hd,
      ∃ B : ((W.scope d hd).twilight ((W.scope d hd).moon c.min)).Tables, B.Enamel c)
    (nectar : ∀ P : Pulp W.toPalace, Endowment g P D r c) :
    Mama W D r c := by
  intro p B e o sun comfort near horiz m valid i jx j trial hq sd s prep festive P G vi fits panel
    K cove a pos small μ
  have sub : G ⊆ P.face := m.w.right.1
  have buy : P.Buys D r s.pantry K G m.b.twin.slot := by
    have gate : s.pantry.Gate r K P.t G m.b.twin.slot := ⟨cove,prep.stock.valid⟩
    have tint : Filigree.Tint rfl m.w.color G P.t := by
      refine .plainLag rfl fun i hi => ?_
      have h := YTravel.Sky.of_porch (trial.lot.all i (sub hi))
      exact Clearance.incoming h.top h.rat
    refine ⟨gate, fun v => ?_⟩
    obtain ⟨o,mild⟩ := weather.single (i := ⟨_,hq⟩) prep v m.w.color
    exact ⟨o,mild tint gate⟩
  obtain ⟨_, table⟩ := enamel p m.v.clear hq
  have h := (nectar P).absolutely vi sub cove panel s.salon s.k rfl prep.stock festive
    ⟨pos,small⟩ table (hired p _ hq) (p.warranty _ hq) (p.slot _ hq) (serves p _ hq)
    (fun _ => μ) fits .direct
  have vol : P.vol = g.clock.vol m.v.r := W.levelVisit_vol ..
  refine make h buy vol ?_
  have wage := Wage.wide (Y := m.w.color) valid.vista sun comfort near horiz trial.back
    (fun _ => rfl) (fun _ => rfl)
    (fun i hi => (porch_fits (trial.lot.all i hi)).range) μ m.q.d m.q.good
  apply wage.trans
  -- align `rClaim` and tariff arguments before the definitional comparison
  unfold Wage.money
  dsimp only [Spiral.estate, Townhall.tariff]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz
