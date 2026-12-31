module

public import OAI.NumberTheory.Langlands.Prices
import OAI.NumberTheory.Langlands.FocusProof
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Slot profile fits all and has good representative
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open scoped NNReal
open FundamentalCurve

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G}
variable {f g : Profile G}

public structure Badge (l : t.Label G) (f : Profile G) : Prop where
  ok : l.SlotOK 0 f
  lsc : LowerSemicontinuous f.toFun

namespace Badge


public lemma reg (hf : l.Badge f) : l.RegularLSC f := ⟨hf.ok.regular,hf.lsc⟩

public lemma slice [SetupPricesAPI] (hf : l.Badge f) (s : l.RunSetup m) {a : ℝ}
    (ha : 0 < a) (hm : a ≤ f.mass) :
    ∃ g, l.Badge g ∧ g ≤ f ∧ g.mass = a := by
  have p := ha.trans_le hm
  let c : ℝ≥0 := ⟨a/f.mass,by positivity⟩
  have h := s.prices.regularLSC_smul hf.reg c
  have le : c • f ≤ f := fun z =>
    mul_le_of_le_one_left (f.nonneg_apply z) ((div_le_one p).mpr hm)
  obtain ⟨b,e⟩ := hf.ok.fits.resolve_left (not_lt.mpr p.le)
  exact ⟨_,⟨s.prices.slotOK_iff.mpr ⟨h.eligible,.inr ⟨b,le.trans e⟩⟩,h.2⟩,le,
    (f.mass_smul c).trans (div_mul_cancel₀ _ p.ne')⟩

end Badge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
