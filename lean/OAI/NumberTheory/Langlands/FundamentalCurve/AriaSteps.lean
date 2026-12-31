module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveAria.PairingAria
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.PriceMove
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpot
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rates
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Collar

/-! The narrow-profile limit -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open ArithmeticIntersections Arith Tower Level Filter

theorem haveAria [Jet.SetupAPI] [SlotsAPI] [HaveTapeDepth] [SetupPricesAPI] [RatesAPI]
    [HaveSpot] [HaveWindowDepth] [HaveResidual]
    (tot : ∀ R : Arith, TotalKit R)
    (tr : ∀ R : Arith, TraceKit R) :
    HaveAria where
  radix {B} _ _ {T} _ {q r t l} h {g} tip {p} hp b {ε} he := by
    obtain ⟨box,around,depths⟩ := Box.collar (m := b) h.tape.pos p he
    filter_upwards [Box.fits_eventually around tip.support tip.thin,
      tip.cost.eventually (ge_mem_nhds he)] with n fits cost X hx m w hm mb ew
    have setup : X.label.RunSetup (T.motion q) :=
      ⟨hx.toUnitPhase,h.arith,h.trimmed,h.form⟩
    have rates := RatesAPI.compare setup.prices h.prices rfl (fun _ _ => rfl)
    have ok : X.label.SlotOK 0 (g n) := rates.slotOK.symm ▸ tip.ok n
    have cheap : X.label.slotCost (g n) ≤ ε * (g n).mass := by
      rw [rates.cost ok.eligible]
      exact (div_le_iff₀ (tip.pos n)).mp cost
    unfold Pennant.slotH
    rw [ew]
    exact price_move setup (hx.uses.symm ▸ hp) hm ok (tip.pos n) cheap box
      (depths m mb).1 (depths m mb).2 fits
