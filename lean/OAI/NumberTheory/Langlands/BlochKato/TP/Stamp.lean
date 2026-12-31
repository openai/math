module

public import OAI.NumberTheory.Langlands.BlochKato.TP.TapeLaw
public import OAI.NumberTheory.Langlands.EdgeTower
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSpectrum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
public import OAI.NumberTheory.Langlands.Prices

/-!
# Tape energy cost identification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticIntersections FundamentalCurve Tower

/-- Dependencies for tariff identification. -/
class StampAPI : Prop extends MasterAPI, HaveTapeTransfer,
    ModesTheory.{0}, SetupPricesAPI

namespace Deck

attribute [local instance] MasterAPI.ambient
variable [StampAPI] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] {q : LieQuotient T.K}
    (X : Deck q)

/-- The energy from an arbitrary deck agrees with the energy
of the tower motion (on lsc profiles). -/
lemma mode {f : Profile q.G} (hf : LowerSemicontinuous f) :
    X.label.energy f.signal =
      modeEnergy (T.motion q).retainedᶜ (T.motion q).law f.signal := by
  have hm := Valid.level (T := T) q
  obtain ⟨t, l, ft, h⟩ := hm.exists_witness
  have hl : (Level.lie q).IsTape l :=
    (Level.isTape_lie _).mpr ⟨ft, _, hm, T.proj_motion q, h⟩
  obtain ⟨_, _, _, hx⟩ := X.valid.compatible
  obtain ⟨w, hw⟩ := exists_gt f.mass
  have e := (X.good.pair hl.source_good).height_eq hf w
  rw [hx.affine f w hw, h.mode_height f w hw] at e
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp e

omit [T.Valid] in
lemma tariff {f : Profile T.K} (hf : GentleAt q f)
    {e : ℝ} (he : 0 ≤ e)
    (h : X.label.energy (drop q f).signal = ENNReal.ofReal e) :
    Jet.Firm X.label (drop q f) ∧ X.label.slotCost (drop q f) = e ∧
      (f.mass < X.w → X.Ticket f e) := by
  obtain ⟨m, _, _, hm⟩ := X.valid.compatible
  have price := SetupPricesAPI.prices (show X.label.UnitPhase m from ⟨hm, X.valid.full, X.mult⟩)
  have reg : X.label.Regular (drop q f) :=
    (price.energy_ne_top _).mp (by rw [h]; exact ENNReal.ofReal_ne_top)
  have eligible : X.label.Eligible (drop q f) := ⟨reg⟩
  have c := price.cost eligible
  rw [h, ENNReal.toReal_ofReal he] at c
  refine ⟨price.firm reg, c, fun hw ↦ ⟨hf.onLevel, hw, ?_⟩⟩
  rw [EReal.coe_neg, ← neg_eq_iff_eq_neg]
  have k := price.kernel eligible ((hf.onLevel.mass_drop).trans_lt hw)
  rwa [hf.onLevel.mass_drop, hf.onLevel.moment_drop, c, add_comm] at k

end Deck

theorem stampTariffs [StampAPI] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] [Stabilizers T.K] [HasContact T.K]
    {R : Rates T.K} (h : T.EdgeCosts R) :
    Tariffs R := by
  have := h.valid
  have paid {q} (X : Deck (T := T) q) {f : Profile T.K} (hf : GentleAt q f) :=
    X.tariff hf (R.energy_nonneg hf.gentle)
      ((X.mode (hf.onLevel.continuous_drop.mpr hf.continuous).lowerSemicontinuous).trans
        (h.mode_energy _ hf hf.onLevel.drop_apply))
  exact {
    firm X _ hf := (paid X hf).1
    ticket X _ hf := (paid X hf).2.2
    cost X _ hf := (paid X hf).2.1
  }

end OAI.NumberTheory.Langlands.BlochKato.TP
