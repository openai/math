module

public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Defs

@[expose] public section

open Set MeasureTheory
open scoped symmDiff ENNReal

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {G : QGroup}

/-- Joint intensity of log-frequency, phase, and age.
Marginal on log-frequency and age is Lebesgue for nonnegative age. -/
@[ext]
structure Intensity (G : QGroup) where
  μ : Measure (Z G × ℝ)
  marginal : μ.map (fun x => (x.1.t, x.2)) = volume.prod (volume.restrict (Ici 0))

namespace Intensity

def m (i : Intensity G) (P : Profile G) : ℝ := i.μ.real P.hypo

def M (i : Intensity G) (P : Profile G) : ℝ := ∫ x in P.hypo, x.1.R ∂i.μ

/-- Hypograph symmetric-difference pseudodistance. -/
def δ (i : Intensity G) (P Q : Profile G) : ℝ := i.μ.real (P.hypo ∆ Q.hypo)

/-- Product intensity with Haar phase independent of log-frequency, age. -/
def haar (G : QGroup) : Intensity G where
  μ := (kappa G).prod (volume.restrict (Ici 0))
  marginal := (kappa_time.prod (MeasurePreserving.id _)).map_eq

instance : Inhabited (Intensity G) := ⟨haar G⟩

lemma μ_haar : (haar G).μ = (kappa G).prod (volume.restrict (Ici 0)) := rfl

lemma marginal_preserving (i : Intensity G) :
    MeasurePreserving (fun x => (x.1.t, x.2)) i.μ
      (volume.prod (volume.restrict (Ici 0))) :=
  ⟨by fun_prop, i.marginal⟩

instance (i : Intensity G) : IsFiniteMeasureOnCompacts i.μ where
  lt_top_of_isCompact K hK := by
    let f : Z G × ℝ → ℝ × ℝ := fun x => (x.1.t, x.2)
    have hc : Continuous f := by unfold f; fun_prop
    calc
      _ ≤ i.μ (f ⁻¹' (f '' K)) := measure_mono (subset_preimage_image ..)
      _ = _ := i.marginal_preserving.measure_preimage (hK.image hc).measurableSet.nullMeasurableSet
      _ < _ := (hK.image hc).measure_lt_top

end Intensity

namespace Profile

variable (P Q : Profile G)

lemma measurableSet_hypo : MeasurableSet P.hypo :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (P.measurable.comp measurable_fst))

lemma isBounded_hypo : Bornology.IsBounded P.hypo := by
  refine (P.isCompact_closure_support.prod
    (isCompact_Icc (a := 0) (b := P.height))).isBounded.subset ?_
  rintro x ⟨hl, hu⟩
  exact ⟨subset_closure (P.mem_support.mpr (hl.trans_lt hu)), hl,
    hu.le.trans (P.le_height _)⟩

lemma isCompact_closure_hypo : IsCompact (closure P.hypo) :=
  P.isBounded_hypo.isCompact_closure

@[simp] lemma hypo_zero : (0 : Profile G).hypo = ∅ := by
  ext x; simp

lemma hypo_mono : Monotone (hypo (G := G)) :=
  fun _ _ h _ hx => ⟨hx.1, hx.2.trans_le (h _)⟩

lemma hypo_sup : (P ⊔ Q).hypo = P.hypo ∪ Q.hypo := by
  ext; simp [and_or_left]

lemma hypo_inf : (P ⊓ Q).hypo = P.hypo ∩ Q.hypo := by
  ext; simp [and_and_and_comm]

end Profile

namespace Intensity
variable (i : Intensity G) (P Q : Profile G)

lemma finite : i.μ P.hypo ≠ ∞ := P.isBounded_hypo.measure_lt_top.ne

lemma integrableOn_hypo {f : Z G × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f P.hypo i.μ :=
  (hf.continuousOn.integrableOn_compact P.isCompact_closure_hypo).mono_set subset_closure

lemma integrableOn_R : IntegrableOn (fun x => x.1.R) P.hypo i.μ :=
  i.integrableOn_hypo P (Z.continuous_R.comp continuous_fst)

@[simp] lemma m_zero : i.m 0 = 0 := by simp [m]
@[simp] lemma M_zero : i.M 0 = 0 := by simp [M]

lemma m_nonneg : 0 ≤ i.m P := measureReal_nonneg

lemma M_nonneg : 0 ≤ i.M P := integral_nonneg (fun x => x.1.R_pos.le)

lemma m_mono : Monotone i.m :=
  fun _ _ h => measureReal_mono (Profile.hypo_mono h) (i.finite _)

lemma M_mono : Monotone i.M :=
  fun _ _ h => setIntegral_mono_set (i.integrableOn_R _)
    (.of_forall (fun x => x.1.R_pos.le)) (.of_forall (Profile.hypo_mono h))

lemma m_sup_add_m_inf : i.m (P ⊔ Q) + i.m (P ⊓ Q) = i.m P + i.m Q := by
  unfold m
  rw [Profile.hypo_sup, Profile.hypo_inf,
    measureReal_union_add_inter Q.measurableSet_hypo (i.finite _) (i.finite _)]

lemma M_sup_add_M_inf : i.M (P ⊔ Q) + i.M (P ⊓ Q) = i.M P + i.M Q := by
  classical
  have hi := fun S => (i.integrableOn_R S).integrable_indicator S.measurableSet_hypo
  simp only [M, ← integral_indicator (Profile.measurableSet_hypo _),
    ← integral_add (hi _) (hi _)]
  apply integral_congr_ae
  refine .of_forall (fun x => ?_)
  rw [Profile.hypo_sup, Profile.hypo_inf]
  by_cases hp : x ∈ P.hypo <;> by_cases hq : x ∈ Q.hypo <;>
    simp only [indicator, mem_union, mem_inter_iff, hp, hq, true_or, false_or,
      true_and, false_and, ↓reduceIte, add_zero, zero_add]

lemma δ_nonneg : 0 ≤ i.δ P Q := measureReal_nonneg

lemma δ_comm : i.δ P Q = i.δ Q P := by
  unfold δ; rw [symmDiff_comm]

lemma δ_eq : i.δ P Q = i.m (P ⊔ Q) - i.m (P ⊓ Q) := by
  rw [δ, symmDiff_eq_sup_sdiff_inf]
  change i.μ.real ((P.hypo ∪ Q.hypo) \ (P.hypo ∩ Q.hypo)) = _
  rw [← Profile.hypo_sup,
    ← Profile.hypo_inf, measureReal_sdiff (Profile.hypo_mono
      (inf_le_left.trans le_sup_left)) (Profile.measurableSet_hypo _) (i.finite _)]
  rfl

lemma δ_of_le {P Q : Profile G} (h : P ≤ Q) : i.δ P Q = i.m Q - i.m P := by
  rw [δ_eq, sup_eq_right.mpr h, inf_eq_left.mpr h]

@[simp] lemma δ_self : i.δ P P = 0 := by simp [δ_eq]

lemma integral_haar_hypo {f : Z G → ℝ} (hf : Continuous f) :
    ∫ x in P.hypo, f x.1 ∂(haar G).μ = ∫ z, f z * P z ∂kappa G := by
  classical
  have hi : Integrable (P.hypo.indicator (fun x => f x.1))
      ((kappa G).prod (volume.restrict (Ici 0))) :=
    ((haar G).integrableOn_hypo P (hf.comp continuous_fst)).integrable_indicator
      P.measurableSet_hypo
  rw [← integral_indicator P.measurableSet_hypo, μ_haar, integral_prod _ hi]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  have he : (fun u => P.hypo.indicator (fun x => f x.1) (z, u)) =
      (Ico 0 (P z)).indicator (fun _ => f z) := by
    funext u; simp [indicator]
  dsimp only
  rw [he, integral_indicator_const _ measurableSet_Ico, smul_eq_mul, Measure.real,
    Measure.restrict_apply measurableSet_Ico,
    inter_eq_left.mpr Ico_subset_Ici_self, ← Measure.real_def, Real.volume_real_Ico,
    sub_zero, max_eq_left (P.nonneg z), mul_comm]

@[simp] lemma m_haar : (haar G).m P = P.mass := by
  simpa only [m, Profile.mass, setIntegral_const, smul_eq_mul, mul_one, one_mul] using
    (integral_haar_hypo P (f := fun _ => 1) continuous_const)

@[simp] lemma M_haar : (haar G).M P = P.comass := integral_haar_hypo P Z.continuous_R

end Intensity

namespace Profile
variable (P Q : Profile G)

lemma mass_sup_add_mass_inf : (P ⊔ Q).mass + (P ⊓ Q).mass = P.mass + Q.mass := by
  simpa only [Intensity.m_haar] using (Intensity.haar G).m_sup_add_m_inf P Q

lemma comass_sup_add_comass_inf :
    (P ⊔ Q).comass + (P ⊓ Q).comass = P.comass + Q.comass := by
  simpa only [Intensity.M_haar] using (Intensity.haar G).M_sup_add_M_inf P Q

lemma dist_eq_mass_sup_sub_mass_inf : dist P Q = (P ⊔ Q).mass - (P ⊓ Q).mass := by
  rw [dist_comm, dist_eq, mass, mass,
    ← integral_sub (P ⊔ Q).integrable (P ⊓ Q).integrable]
  simp only [sup_apply, inf_apply, max_sub_min_eq_abs]

end Profile

@[simp] lemma Intensity.δ_haar (P Q : Profile G) : (Intensity.haar G).δ P Q = dist P Q := by
  rw [δ_eq, m_haar, m_haar, P.dist_eq_mass_sup_sub_mass_inf]

end OAI.NumberTheory.BSD.RADCOM
