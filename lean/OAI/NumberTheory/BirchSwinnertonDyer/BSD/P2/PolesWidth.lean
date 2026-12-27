module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Partition

/-! Width as a strictly monotone integral on the step-function lattice. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open MeasureTheory

namespace Pole

lemma exists_partition (s : Finset Pole) :
    ∃ F t, Cell.Partition t F ∧ ∀ p ∈ s, p.Adapted t := by
  obtain ⟨F,hF⟩ := ((Filter.eventually_all_finset s).mpr (fun p _ => eventually_atLevel p)).exists
  obtain ⟨t,h,h',_⟩ := exists_partition_level s F hF zero_lt_one
  exact ⟨F,t,h,h'⟩

lemma exists_adapted (p : Pole) : ∃ F t, Cell.Partition t F ∧ p.Adapted t := by
  simpa using exists_partition {p}

lemma exists_adapted₂ (p q : Pole) : ∃ F t, Cell.Partition t F ∧ p.Adapted t ∧ q.Adapted t := by
  classical
  simpa using exists_partition {p,q}

lemma finite_range (p : Pole) : (Set.range p.toFun).Finite := by
  obtain ⟨_,t,_,h⟩ := p.exists_adapted
  exact ((t.finite_toSet.image _).insert _).subset h.range_subset

/-- Induction along finite sums of scalar multiples of cell indicators. -/
@[elab_as_elim]
theorem induction {motive : Pole → Prop} (p : Pole) (zero : motive 0)
    (cell : ∀ (c : Cell) (r : ℝ), motive (r • c.pole))
    (add : ∀ p q, motive p → motive q → motive (p + q)) : motive p := by
  obtain ⟨_,t,hs,h⟩ := p.exists_adapted
  rw [h.expand hs]
  exact Finset.sum_induction _ motive add zero (fun _ _ => cell _ _)

lemma integrable (p : Pole) : Integrable p Label.μ := by
  induction p using induction with
  | zero => exact integrable_zero _ _ _
  | add p q hp hq => exact hp.add hq
  | cell c r =>
    apply Integrable.smul r (f := c.pole.toFun)
    exact (integrable_indicator_iff c.measurableSet).mpr
      (integrableOn_const (by rw [c.measure_set]; simp))

@[fun_prop]
lemma measurable (p : Pole) : Measurable p := by
  induction p using induction with
  | zero => exact measurable_const
  | add p q hp hq => exact hp.add hq
  | cell c r =>
    exact (measurable_const.indicator c.measurableSet).const_mul _

/-- Width as a linear functional. -/
def widthLinear : Pole →ₗ[ℝ] ℝ where
  toFun := width
  map_add' p q := integral_add p.integrable q.integrable
  map_smul' c p := integral_smul c p

@[simp] lemma widthLinear_apply (p : Pole) : widthLinear p = p.width := rfl

@[simp] lemma width_zero : width 0 = 0 := widthLinear.map_zero

@[simp] lemma width_add (p q : Pole) : width (p + q) = p.width + q.width :=
  widthLinear.map_add _ _

@[simp] lemma width_neg (p : Pole) : width (-p) = -p.width := widthLinear.map_neg _

@[simp] lemma width_sub (p q : Pole) : width (p - q) = p.width - q.width :=
  widthLinear.map_sub _ _

@[simp] lemma width_smul (r : ℝ) (p : Pole) : width (r • p) = r * p.width :=
  widthLinear.map_smul _ _

@[simp] lemma width_sum {ι : Type*} (s : Finset ι) (f : ι → Pole) :
    width (∑ i ∈ s, f i) = ∑ i ∈ s, width (f i) := map_sum widthLinear _ _

end Pole

@[simp] lemma Cell.width_pole (c : Cell) : c.pole.width = c.mass :=
  (integral_indicator_one c.measurableSet).trans <| by
    rw [measureReal_def, c.measure_set, ENNReal.toReal_ofReal c.mass_pos.le]

@[simp] lemma TimeCell.width_pole (c : TimeCell) : c.pole.width = c.mass :=
  (Cell.time c).width_pole

lemma Cell.width_step (s : Finset Cell) (f) :
    (Cell.step s f).width = ∑ c ∈ s, f c * c.mass := by simp [Cell.step]

namespace Pole

variable {p q : Pole}

lemma Adapted.width_eq {s F} (hp : p.Adapted s) (hs : Cell.Partition s F) :
    p.width = ∑ c ∈ s, p c.center * c.mass :=
  (congrArg width (hp.expand hs)).trans (Cell.width_step _ _)

lemma strictMono_width : StrictMono width := by
  intro p q hpq
  obtain ⟨F,s,hs,hp,hq⟩ := exists_adapted₂ p q
  have hw : ∃ c ∈ s, p c.center < q c.center := by
    by_contra! hn
    exact hpq.not_ge ((hq.le_iff hp).mpr hn)
  obtain ⟨c,hc,hc'⟩ := hw
  rw [hp.width_eq hs, hq.width_eq hs]
  exact Finset.sum_lt_sum (fun d _ => mul_le_mul_of_nonneg_right (hpq.le _) d.mass_pos.le)
    ⟨c, hc, mul_lt_mul_of_pos_right hc' c.mass_pos⟩

@[gcongr] lemma width_le_width (h : p ≤ q) : p.width ≤ q.width := strictMono_width.monotone h

lemma width_nonneg (h : 0 ≤ p) : 0 ≤ p.width := by simpa using width_le_width h

lemma width_pos (h : 0 < p) : 0 < p.width := by simpa using strictMono_width h

lemma eq_of_le_of_width_ge (h : p ≤ q) (hw : q.width ≤ p.width) : p = q := by
  by_contra hn
  exact (strictMono_width (lt_of_le_of_ne h hn)).not_ge hw

end Pole

namespace Pole

lemma integrable_inl (p : Pole) :
    Integrable (fun x => p (.inl x)) AbsPlace.μ := by
  have h := p.integrable
  rw [Label.μ, integrable_add_measure, Label.measurableEmbedding_inl.integrable_map_iff] at h
  exact h.1

lemma integrable_inr (p : Pole) :
    Integrable (fun z => p (.inr z)) := by
  have h := p.integrable
  rw [Label.μ, integrable_add_measure, Label.measurableEmbedding_inr.integrable_map_iff] at h
  exact h.2

lemma width_eq_add (p : Pole) :
    p.width = (∫ x, p (.inl x) ∂AbsPlace.μ) + ∫ z, p (.inr z) := by
  have h := p.integrable
  rw [Label.μ, integrable_add_measure] at h
  rw [width, Label.μ, integral_add_measure h.1 h.2,
    Label.measurableEmbedding_inl.integral_map, Label.measurableEmbedding_inr.integral_map]

lemma pin_width (p : Pole) : p.pin.width = ∫ x, p (.inl x) ∂AbsPlace.μ := by
  rw [width_eq_add]; simp

lemma anchor_width (p : Pole) : p.anchor.width = ∫ z, p (.inr z) := by
  rw [width_eq_add]; simp

@[simp] lemma width_atBase (v : Place ℚ) : (atBase v).width = 1 := by
  have h : MeasurableSet (Label.baseSet v) :=
    (measurableSet_singleton v |>.preimage AbsPlace.continuous_base.measurable).inl_image
  exact (integral_indicator_one h).trans (by
    simp [measureReal_def, Label.measure, Label.baseSet, Sum.inl_injective.preimage_image])

@[simp] lemma width_H : H.width = 1 := width_atBase _

end Pole

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
