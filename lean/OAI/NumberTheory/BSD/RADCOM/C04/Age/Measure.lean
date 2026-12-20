module

public import OAI.NumberTheory.BSD.RADCOM.C04.Age.Defs
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Measure

/-!
# Age measures: rectangles and normalization
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Age

open Set Filter MeasureTheory

variable {ι : Type*} [Fintype ι] {A B : Box} {a : ι → ℝ}

private lemma ae_neq (μ : Measure ℝ) [NullSingletonClass μ] (t : ℝ) : ∀ᵐ r ∂μ, r ≠ t := by simp [ae_iff]

lemma ae_x_ne (B : Box) (a : ι → ℝ) (t : ℝ) : ∀ᵐ r ∂law B a, r.x ≠ t := by
  unfold law Band.oc
  exact Measure.quasiMeasurePreserving_fst.ae (ae_neq _ t)

lemma ae_u_ne (B : Box) (a : ι → ℝ) (t : ℝ) : ∀ᵐ r ∂law B a, r.u ≠ t := by
  unfold law Band.oc
  exact Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_fst.ae (ae_neq _ t))

lemma ae_y_ne (B : Box) (a : ι → ℝ) (i : ι) (t : ℝ) : ∀ᵐ r ∂law B a, r.y i ≠ t := by
  unfold law Band.oc
  exact Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_snd.ae (Jet.ae_axis_ne a i t))


lemma law_restrict (h : A ≤ B) (a : ι → ℝ) :
    (law B a).restrict {r | r.x ∈ A.oc ∧ r.u ∈ Ioc 0 A.h} = law A a := by
  have eq : {r : Age ι | r.x ∈ A.oc ∧ r.u ∈ Ioc 0 A.h} =
      A.oc ×ˢ (Ioc 0 A.h ×ˢ univ) := by ext; simp
  rw [eq]
  unfold law Band.oc
  rw [← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc h.1.1 h.1.2),
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc le_rfl h.2), Measure.restrict_univ]

lemma law_restrict_rectangle (h : A ≤ B) (a : ι → ℝ) :
    (law B a).restrict (rectangle A a) = law A a := by
  rw [← law_restrict h]
  refine Measure.restrict_congr_set ?_
  filter_upwards [ae_rectangle B a] with r hr
  exact propext ⟨fun g => ⟨g.1, g.2.1⟩, fun g => ⟨g.1, g.2, hr.2.2⟩⟩

lemma law_restrict_u (he : A.band = B.band) (h : A.h ≤ B.h) (a : ι → ℝ) :
    (law B a).restrict {r | r.u < A.h} = law A a := by
  rw [← law_restrict (show A ≤ B from ⟨he.le, h⟩), he]
  refine Measure.restrict_congr_set ?_
  filter_upwards [ae_rectangle B a, ae_u_ne B a A.h] with r hr hne
  exact propext ⟨fun hu => ⟨hr.1, hr.2.1.1, le_of_lt hu⟩, fun hu => hu.2.2.lt_of_ne hne⟩

lemma law_restrict_x (hh : A.h = B.h) (h : A.band ≤ B.band) (a : ι → ℝ) :
    (law B a).restrict {r | r.x ∈ A.oc} = law A a := by
  rw [← law_restrict (show A ≤ B from ⟨h, hh.le⟩), hh]
  refine Measure.restrict_congr_set ?_
  filter_upwards [ae_rectangle B a] with r hr
  exact propext ⟨fun hx => ⟨hx, hr.2.1⟩, And.left⟩

lemma law_real_u (he : A.band = B.band) (h : A.h ≤ B.h) (ha : ∀ i, 0 < a i) :
    (law B a).real {r | r.u < A.h} = A.mass := by
  rw [← law_real_univ A ha, ← law_restrict_u he h]
  simp [Measure.real]

lemma law_mono (h : A ≤ B) (a : ι → ℝ) : law A a ≤ law B a := by
  rw [← law_restrict h]
  exact Measure.restrict_le_self

lemma law_real (B : Box) (a : ι → ℝ) (X T : Set ℝ) (Y : ι → Set ℝ) :
    (law B a).real {r | r.x ∈ X ∧ r.u ∈ T ∧ ∀ i, r.y i ∈ Y i} =
      (volume.restrict B.oc).real X * (volume.restrict (Ioc 0 B.h)).real T *
      ∏ i, (uniform (a i)).real (Y i) := by
  have eq : {r : Age ι | r.x ∈ X ∧ r.u ∈ T ∧ ∀ i, r.y i ∈ Y i} =
      X ×ˢ (T ×ˢ univ.pi Y) := by ext; simp [Set.mem_pi]
  rw [eq]
  unfold law Band.oc Measure.real
  rw [Measure.prod_prod, Measure.prod_prod, Measure.pi_pi,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod, mul_assoc]

private lemma vol_Ioc {s t p q : ℝ} (h : s ≤ t) (hle : Ioc s t ⊆ Ioc p q) :
    (volume.restrict (Ioc p q)).real (Ioc s t) = t - s := by
  rw [Measure.real, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left hle, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

lemma uniform_real_Ioc {a s t : ℝ} (ha : 0 ≤ a) (h : s ≤ t) (hle : Ioc s t ⊆ Ioc 0 a) :
    (uniform a).real (Ioc s t) = (t - s) / a := by
  rw [uniform, Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr ha), ← Measure.real, vol_Ioc h hle, inv_mul_eq_div]

lemma law_real_Ioc {x₁ x₂ u₁ u₂ : ℝ} {y₁ y₂ : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hx : x₁ ≤ x₂) (hX : Ioc x₁ x₂ ⊆ B.oc) (hu : u₁ ≤ u₂) (hU : Ioc u₁ u₂ ⊆ Ioc 0 B.h)
    (hy : y₁ ≤ y₂) (hY : ∀ i, Ioc (y₁ i) (y₂ i) ⊆ Ioc 0 (a i)) :
    (law B a).real
      {r | r.x ∈ Ioc x₁ x₂ ∧ r.u ∈ Ioc u₁ u₂ ∧ ∀ i, r.y i ∈ Ioc (y₁ i) (y₂ i)}
      = (x₂ - x₁) * (u₂ - u₁) * ∏ i, ((y₂ i - y₁ i) / a i) := by
  rw [law_real B a _ _ (fun i => Ioc (y₁ i) (y₂ i)), Band.oc,
    vol_Ioc hx hX, vol_Ioc hu hU]
  simp_rw [uniform_real_Ioc (ha _) (hy _) (hY _)]

lemma law_real_rectangle {b : ι → ℝ} (h : A ≤ B) (hb : 0 ≤ b) (hle : b ≤ a) :
    (law B a).real (rectangle A b) = A.mass * ∏ i, b i / a i := by
  unfold rectangle Band.oc
  rw [law_real_Ioc (y₁ := fun _ => 0) (hb.trans hle) A.lo_lt_hi.le (Ioc_subset_Ioc h.1.1 h.1.2)
    A.h_nonneg (Ioc_subset_Ioc le_rfl h.2) hb (fun i => Ioc_subset_Ioc le_rfl (hle i))]
  simp [Box.mass, Band.ell, mul_comm]


lemma map_div {a : ℝ} (ha : 0 ≤ a) :
    (volume.restrict (Ioc 0 a)).map (fun t => t / a) =
      ENNReal.ofReal a • volume.restrict (Ioc 0 (1 : ℝ)) := by
  rcases ha.eq_or_lt with e | ha
  · simp [← e]
  have eq : (fun t => t / a) ⁻¹' (Ioc 0 (1 : ℝ)) = Ioc 0 a := by
    ext
    simp only [mem_preimage, mem_Ioc, lt_div_iff₀ ha, div_le_iff₀ ha, zero_mul, one_mul]
  rw [← eq, ← Measure.restrict_map (by fun_prop) measurableSet_Ioc]
  simp_rw [← inv_mul_eq_div]
  rw [Real.map_volume_mul_left (inv_ne_zero ha.ne'), inv_inv, abs_of_pos ha, Measure.restrict_smul]

lemma map_div_uniform {a : ℝ} (ha : 0 < a) :
    (uniform a).map (fun t => t / a) = volume.restrict (Ioc 0 (1 : ℝ)) := by
  rw [uniform, Measure.map_smul _ (by fun_prop), map_div ha.le, smul_smul,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one, one_smul]

/-- Normalize both kinds of age coordinates to the unit interval, forgetting the offset. -/
def normalize (h : ℝ) (a : ι → ℝ) (r : Age ι) : ℝ × (ι → ℝ) :=
  (r.u / h, fun i => r.y i / a i)

omit [Fintype ι] in
lemma measurable_normalize (h : ℝ) (a : ι → ℝ) : Measurable (normalize h a) := by
  unfold normalize Age.u Age.y
  fun_prop

lemma map_normalize (B : Box) (ha : ∀ i, 0 < a i) :
    (law B a).map (normalize B.h a) =
      ENNReal.ofReal B.mass • (volume.restrict (Ioc 0 (1 : ℝ))).prod
        (Measure.pi fun _ => volume.restrict (Ioc 0 (1 : ℝ))) := by
  change Measure.map ((Prod.map (fun u => u / B.h) (fun (y : ι → ℝ) i => y i / a i)) ∘ Prod.snd) _ = _
  unfold law Band.oc
  rw [← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod, Measure.map_smul _ (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.restrict_apply_univ, Real.volume_Ioc,
    map_div B.h_nonneg, Measure.pi_map_pi (f := fun i t => t / a i) (by fun_prop)]
  simp_rw [map_div_uniform (ha _)]
  rw [Measure.prod_smul_left, smul_smul, mul_comm, ← ENNReal.ofReal_mul B.h_nonneg]
  rfl

variable {g : ℕ}

def unitCoords (h : ℝ) (a : Fin g → ℝ) (r : Age (Fin g)) : Fin (g+1) → ℝ :=
  Fin.cons (r.u / h) fun i => r.y i / a i

lemma unitCoords_eq (h : ℝ) (a : Fin g → ℝ) :
    unitCoords h a =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (g+1) => ℝ) 0).symm ∘ normalize h a := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (g+1) => ℝ) 0
  funext r
  apply e.injective
  rw [Function.comp_apply, e.apply_symm_apply]
  change (unitCoords h a r 0, fun i => unitCoords h a r ((0 : Fin (g+1)).succAbove i)) = _
  simp [unitCoords, normalize]

lemma measurable_unitCoords (h : ℝ) (a : Fin g → ℝ) : Measurable (unitCoords h a) := by
  rw [unitCoords_eq]
  exact (MeasurableEquiv.measurable _).comp (measurable_normalize ..)

lemma map_unitCoords (B : Box) {a : Fin g → ℝ} (ha : ∀ i, 0 < a i) :
    (law B a).map (unitCoords B.h a) =
      ENNReal.ofReal B.mass • Measure.pi (fun _ => volume.restrict (Ioc 0 (1 : ℝ))) := by
  rw [unitCoords_eq, ← Measure.map_map (MeasurableEquiv.measurable _) (measurable_normalize ..),
    map_normalize _ ha, Measure.map_smul _ (by fun_prop)]
  congr 1
  exact (MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove
    (fun _ => volume.restrict (Ioc 0 (1 : ℝ))) 0)).map_eq

lemma integral_unitCoords (B : Box) {a : Fin g → ℝ} (ha : ∀ i, 0 < a i)
    {f : (Fin (g+1) → ℝ) → ℝ} (hf : Measurable f) :
    (∫ r, f (unitCoords B.h a r) ∂law B a) =
      B.mass * ∫ y, f y ∂(Measure.pi (fun _ => volume.restrict (Ioc 0 (1 : ℝ)))) := by
  rw [← integral_map (measurable_unitCoords ..).aemeasurable hf.aestronglyMeasurable,
    map_unitCoords _ ha, integral_smul_measure, ENNReal.toReal_ofReal B.mass_nonneg, smul_eq_mul]

end OAI.NumberTheory.BSD.RADCOM.Age
