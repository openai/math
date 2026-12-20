module

public import OAI.NumberTheory.BSD.Prob.Label
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

variable {L : Type*} [RankLat L]

open scoped Classical in
/-- Bit label with the given cell for the `true` event. -/
def Cell.bit (p : Cell L) : Label L Bool where
  mass :=
    ENNReal.ofReal (len p.yes) • Measure.dirac true +
    ENNReal.ofReal (len p.no) • Measure.dirac false
  raw s _ :=
    if true ∈ s then
      if false ∈ s then ⊤ else p
    else
      if false ∈ s then pᶜ else ⊥
  len_raw {s} _ := by
    have hv : len p.yes + len p.no = total L := by
      simpa [p.inf_eq_bot, p.sup_eq_top] using (len_val p.yes p.no).symm
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
      simp [ht, hf,
        ← ENNReal.ofReal_add (len_nonneg _) (len_nonneg _), hv]
  raw_univ := by simp
  raw_compl {s} _ := by
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [ht, hf] <;> rfl
  raw_mono {s t _ _} h := by
    by_cases ht : true ∈ s
    · rw [ite_eq_left ht, ite_eq_left (h ht)]
      by_cases hf : false ∈ s
      · rw [ite_eq_left hf, ite_eq_left (h hf)]
      · rw [ite_eq_right hf]; split <;> simp
    · rw [ite_eq_right ht]
      by_cases hf : false ∈ s
      · simp only [hf, h hf, ↓reduceIte]
        split <;> simp
      · simp [hf]

/-- Supremum using rational thresholds (to ensure measurability). -/
def Label.thresholdSup (b : ℝ → Bool) : EReal :=
  ⨆ q : ℚ, if b q then ((q : ℝ) : EReal) else ⊥

lemma Label.measurable_thresholdSup : Measurable Label.thresholdSup :=
  .iSup fun _ => Measurable.ite
    (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
    measurable_const measurable_const

/-- Label from a family of threshold projections. Takes their left limits as
`Ici` cells, if antitone with full limits at both infinities. -/
def Label.ofThreshold (u : ℝ → Cell L) : Label L ℝ :=
  (Label.joint fun t => (u t).bit).map (EReal.toReal ∘ Label.thresholdSup)

end OAI.NumberTheory.BSD
