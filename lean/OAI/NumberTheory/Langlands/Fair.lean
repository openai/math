module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Rates

/-! # Slot prices even for ambient arithmetics (not necessarily full) -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G}

namespace FundamentalCurve

structure Fair (l : t.Label G) (m : PrimeMotion P G) : Prop extends l.UnitPhase m where
  ambient : Arith.Ambient R

theorem Fair.prices [SetupPricesAPI] (h : Fair l m) : l.Prices m :=
  letI := h.ambient
  SetupPricesAPI.under h.toUnitPhase

variable {X : Pennant P L G}

theorem Pennant.Valid.fair (hx : X.Valid l m) (h : Fair l m) : Fair X.label m :=
  ⟨hx.toUnitPhase,h.ambient⟩

variable [SetupPricesAPI] [RatesAPI]

theorem Pennant.Valid.fair_rates (hx : X.Valid l m) (h : Fair l m) :
    SameRates X.label l :=
  RatesAPI.compare (hx.fair h).prices h.prices rfl fun _ _ => rfl

theorem Pennant.Valid.fair_slot (hx : X.Valid l m) (h : Fair l m)
    {w : ℝ} {f : Profile G} (hf : l.SlotOK (w + X.shift) f) :
    (X.slot w f).rank = f.mass ∧
    (X.slot w f).deg = l.slotCost f + (w + X.shift - f.mass) * f.moment := by
  have ok : X.label.SlotOK (w + X.shift) f := (hx.fair_rates h).symm.slotOK ▸ hf
  have p := (hx.fair h).prices
  refine ⟨(p.slots.valid.rank ok).trans ?_, (p.deg ok).trans ?_⟩
  · rw [Tape.Label.slots_mult,hx.mult,one_mul]
  · rw [(hx.fair_rates h).cost ok.eligible]

end FundamentalCurve

theorem ArithmeticIntersections.Tape.Label.RunSetup.fair [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI] (h : l.RunSetup m) : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Fair l m :=
  ⟨h.toUnitPhase,h.ambient⟩

end OAI.NumberTheory.Langlands
