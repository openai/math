module

public import OAI.NumberTheory.Langlands.Prices
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EnergyProfile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.FocusProof

/-! # More on eligible profiles -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Prices

open scoped NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G}
variable (h : l.Prices m) {f g : Profile G}
include h

theorem lattice (hf : l.Eligible f) (hg : l.Eligible g) :
    l.Eligible (f ⊔ g) ∧ l.Eligible (f ⊓ g) := by
  obtain ⟨r,s⟩ := h.spectral.toSemienergy.lattice_signal_ne_top
    ((h.energy_ne_top f).mpr hf.regular) ((h.energy_ne_top g).mpr hg.regular)
  exact ⟨⟨(h.energy_ne_top _).mp r⟩, ⟨(h.energy_ne_top _).mp s⟩⟩

theorem induct (pos : 0 < L) {Q : Profile G → Prop}
    (small : ∀ z, l.SlotOK 0 z → Q z)
    (step : ∀ x y, l.Eligible x → l.Eligible y → Disjoint x y → Q x → Q y → Q (x ⊔ y))
    (hf : l.Eligible f) :
    Q f := by
  have case0 (z) (hz : l.SlotOK 0 z) : l.Eligible z ∧ Q z := ⟨hz.eligible,small z hz⟩
  suffices l.Eligible f ∧ Q f from this.2
  apply Box.tiny_induction pos zero_lt_one (P := fun z => l.Eligible z ∧ Q z)
    (case0 _ (h.slots.valid.zero _))
  · intro B _
    apply case0
    rw [h.slotOK_iff]
    have b : l.SlotOK 0 _ := h.slots.valid.ok_box B 0
    exact ⟨(h.lattice hf b.eligible).2, .inr ⟨B,inf_le_right⟩⟩
  rintro x y d ⟨hx,q⟩ ⟨hy,r⟩
  exact ⟨(h.lattice hx hy).1, step x y hx hy d q r⟩

theorem shrink (hf : l.RegularLSC f) {w} (hw : 0 < w) :
    ∃ c : ℝ≥0, 0 < (c : ℝ) ∧ l.RegularLSC (c • f) ∧ (c • f).mass < w ∧
      l.slotCost (c • f) = (c : ℝ)^2 * l.slotCost f := by
  have nn := f.mass_nonneg
  have pn : 0 < f.mass + 1 := by positivity
  let c : ℝ≥0 := ⟨w / (f.mass + 1),by positivity⟩
  have pos : 0 < (c : ℝ) := div_pos hw pn
  refine ⟨c,pos,h.regularLSC_smul hf c,?_,h.cost_smul hf c⟩
  rw [Profile.mass_smul]
  calc
    _ < (c : ℝ) * (f.mass + 1) := mul_lt_mul_of_pos_left (by linarith) pos
    _ = w := div_mul_cancel₀ _ pn.ne'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Prices
