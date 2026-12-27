module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Masses of profiles; integrability. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Real Set Filter

namespace BSD.P2

namespace Profile

variable {a : ℝ}

lemma integrable_exp_abs (ha : 0 < a) :
    Integrable (fun t : ℝ => exp (-a * |t|)) := by
  rw [← integrableOn_univ, ← (show Iic (0:ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi)]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic ha 0).congr_fun ?_ measurableSet_Iic
    intro t ht; dsimp; rw [abs_of_nonpos ht, neg_mul_neg]
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun ?_ measurableSet_Ioi
    intro t ht; dsimp; rw [abs_of_pos ht]

lemma integral_exp_abs (ha : 0 < a) : ∫ t : ℝ, exp (-a * |t|) = 2/a := by
  rw [← integral_add_compl measurableSet_Iic (integrable_exp_abs ha) (s := Iic 0),
    compl_Iic]
  rw [setIntegral_congr_fun measurableSet_Iic (g := fun t => exp (a*t)),
    setIntegral_congr_fun measurableSet_Ioi (g := fun t => exp (-a*t)),
    integral_exp_mul_Iic ha, integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
  · simp; ring
  · intro t ht; dsimp; rw [abs_of_pos ht]
  · intro t ht; dsimp; rw [abs_of_nonpos ht, neg_mul_neg]


/-- Change of variables along a not necessarily injective measure-preserving map. -/
lemma integral_comp_of_mp {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
    {φ : α → β} (hφ : MeasurePreserving φ μ ν) {f : β → E}
    (hf : AEStronglyMeasurable f ν) :
    ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hφ.map_eq] at hf ⊢
  exact (integral_map hφ.measurable.aemeasurable hf).symm

section Exp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma integrable_time_exp (ha : 0 < a) :
    Integrable (fun z : TimeType G => exp (-a * |z.t|)) :=
  TimeType.measurePreserving_t.integrable_comp_of_integrable (integrable_exp_abs ha)

lemma integral_time_exp (ha : 0 < a) :
    ∫ z : TimeType G, exp (-a * |z.t|) = 2/a :=
  (integral_comp_of_mp TimeType.measurePreserving_t
    (integrable_exp_abs ha).aestronglyMeasurable).trans (integral_exp_abs ha)

lemma ExpBounded.integrable {f : TimeType G → ℝ} (h : ExpBounded f) (hm : Measurable f) :
    Integrable f := by
  obtain ⟨a,ha,C,_,h⟩ := h
  exact ((integrable_time_exp ha).const_mul C).mono' hm.aestronglyMeasurable
    (Eventually.of_forall h)


lemma integral_abs_le_of_bound {f : TimeType G → ℝ} (hf : Integrable f)
    {C : ℝ} (ha : 0 < a) (h : ∀ z, |f z| ≤ C * exp (-a * |z.t|)) :
    ∫ z, |f z| ≤ C * (2 / a) := by
  rw [← integral_time_exp (G := G) ha, ← integral_const_mul]
  exact integral_mono hf.abs ((integrable_time_exp ha).const_mul C) h

end Exp

lemma ExpBounded.integrable_slice {G : Type*} [TopologicalSpace G] {f : TimeType G → ℝ}
    (h : ExpBounded f) (hm : Measurable f) (g : G) : Integrable fun t => f ⟨t,g⟩ := by
  obtain ⟨a,ha,C,_,h⟩ := h
  have m := hm.comp
    (TimeType.continuous_mk continuous_id (continuous_const (y := g))).measurable
  exact ((integrable_exp_abs ha).const_mul C).mono' m.aestronglyMeasurable
    (Eventually.of_forall fun t => h ⟨t,g⟩)

variable (p q : Profile) (F : Level)


lemma integrable : Integrable p :=
  p.expBounded.integrable (by fun_prop)

lemma integrable_slice (g : GQ) :
    Integrable (fun t => p ⟨t,g⟩) :=
  p.expBounded.integrable_slice (by fun_prop) g

lemma integrable_bal : Integrable p.bal :=
  p.expBounded_bal.integrable (by fun_prop)

lemma integrable_bal_slice (g : GQ) :
    Integrable (fun t => p.bal ⟨t,g⟩) :=
  p.expBounded_bal.integrable_slice (by fun_prop) g

lemma integrable_R : Integrable (fun z : TimeAxis => z.R * p z) :=
  p.expBounded_R.integrable (by fun_prop)

lemma integrable_R_slice (g : GQ) :
    Integrable (fun t => exp t * p ⟨t,g⟩) :=
  p.expBounded_R.integrable_slice (by fun_prop) g

lemma integrable_down : Integrable (p.down F) :=
  (p.expBounded_down F).integrable (by fun_prop)

lemma integrable_down_slice (g : F.G) :
    Integrable (fun t => (p.down F) ⟨t,g⟩) :=
  (p.expBounded_down F).integrable_slice (by fun_prop) g

lemma integrable_balDown : Integrable (p.balDown F) :=
  (p.expBounded_balDown F).integrable (by fun_prop)

lemma integrable_balDown_slice (g : F.G) :
    Integrable (fun t => (p.balDown F) ⟨t,g⟩) :=
  (p.expBounded_balDown F).integrable_slice (by fun_prop) g

lemma integrable_R_down : Integrable (fun x : F.Time => x.R * p.down F x) :=
  (p.expBounded_R_down F).integrable (by fun_prop)

lemma integrable_R_down_slice (g : F.G) :
    Integrable (fun t => exp t * p.down F ⟨t,g⟩) :=
  (p.expBounded_R_down F).integrable_slice (by fun_prop) g

lemma integral_res {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : F.Time → E} (hf : AEStronglyMeasurable f) :
    ∫ z, f (F.resTime z) = ∫ x, f x :=
  integral_comp_of_mp
    (TimeType.measurePreserving_map F.res F.continuous_res F.surjective_res) hf


variable {F p q}

lemma AtLevel.mu_eq (hp : p.AtLevel F) : p.mu = ∫ x, p.down F x := by
  rw [← integral_res F (p.integrable_down F).aestronglyMeasurable]
  simp only [hp.down_resTime, mu]

lemma AtLevel.nu_eq (hp : p.AtLevel F) : p.nu = ∫ x : F.Time, x.R * p.down F x := by
  rw [← integral_res F (p.integrable_R_down F).aestronglyMeasurable]
  simp only [hp.down_resTime, nu, Level.resTime_R]

@[simp] lemma mu_transpose (p : Profile) : p.transpose.mu = p.nu := by
  unfold mu nu
  rw [← integral_inv_eq_self]
  simp only [transpose_inv]

@[simp] lemma nu_transpose (p : Profile) : p.transpose.nu = p.mu := by
  rw [← mu_transpose, transpose_transpose]

@[gcongr] lemma mu_mono (h : p ≤ q) : p.mu ≤ q.mu :=
  integral_mono p.integrable q.integrable h

@[gcongr] lemma nu_mono (h : p ≤ q) : p.nu ≤ q.nu := by
  simpa using mu_mono ((transpose_le_transpose ..).mpr h)

def muLinear : Profile →ₗ[ℝ] ℝ where
  toFun := mu
  map_add' p q := integral_add p.integrable q.integrable
  map_smul' r p := integral_const_mul r p

def nuLinear : Profile →ₗ[ℝ] ℝ where
  toFun := nu
  map_add' p q := by
    simp only [← mu_transpose, transpose_add]
    exact map_add muLinear _ _
  map_smul' r p := by
    simp only [← mu_transpose, transpose_smul]
    exact map_smul muLinear _ _


variable (p q)

@[simp] lemma muLinear_apply : muLinear p = p.mu := rfl

@[simp] lemma mu_zero :
    (0 : Profile).mu = 0 := map_zero muLinear

@[simp] lemma mu_add :
    (p + q).mu = p.mu + q.mu := map_add muLinear ..

@[simp] lemma mu_neg :
    (-p).mu = -p.mu := map_neg muLinear ..

@[simp] lemma mu_sub :
    (p - q).mu = p.mu - q.mu := map_sub muLinear ..

@[simp] lemma mu_smul (r : ℝ) :
    (r • p).mu = r * p.mu := map_smul muLinear ..

@[simp] lemma mu_nsmul (n : ℕ) :
    (n • p).mu = n • p.mu := map_nsmul muLinear ..

@[simp] lemma mu_zsmul (n : ℤ) :
    (n • p).mu = n • p.mu := map_zsmul muLinear ..

@[simp] lemma mu_sum {ι : Type*} (s : Finset ι) (f : ι → Profile) :
    (∑ i ∈ s, f i).mu = ∑ i ∈ s, (f i).mu := map_sum muLinear _ _

lemma mu_nonneg {p : Profile} (h : 0 ≤ p) : 0 ≤ p.mu :=
  mu_zero ▸ mu_mono h

lemma abs_mu_le : |p.mu| ≤ (|p|).mu := by
  rw [abs_le, ← mu_neg]
  exact ⟨mu_mono (fun _ => neg_abs_le _), mu_mono (le_abs_self _)⟩

@[simp] lemma nuLinear_apply : nuLinear p = p.nu := rfl

@[simp] lemma nu_zero :
    (0 : Profile).nu = 0 := map_zero nuLinear

@[simp] lemma nu_add :
    (p + q).nu = p.nu + q.nu := map_add nuLinear ..

@[simp] lemma nu_neg :
    (-p).nu = -p.nu := map_neg nuLinear ..

@[simp] lemma nu_sub :
    (p - q).nu = p.nu - q.nu := map_sub nuLinear ..

@[simp] lemma nu_smul (r : ℝ) :
    (r • p).nu = r * p.nu := map_smul nuLinear ..

@[simp] lemma nu_nsmul (n : ℕ) :
    (n • p).nu = n • p.nu := map_nsmul nuLinear ..

@[simp] lemma nu_zsmul (n : ℤ) :
    (n • p).nu = n • p.nu := map_zsmul nuLinear ..

@[simp] lemma nu_sum {ι : Type*} (s : Finset ι) (f : ι → Profile) :
    (∑ i ∈ s, f i).nu = ∑ i ∈ s, (f i).nu := map_sum nuLinear _ _

lemma nu_nonneg {p : Profile} (h : 0 ≤ p) : 0 ≤ p.nu :=
  nu_zero ▸ nu_mono h

lemma abs_nu_le : |p.nu| ≤ (|p|).nu := by
  rw [abs_le, ← nu_neg]
  exact ⟨nu_mono (fun _ => neg_abs_le _), nu_mono (le_abs_self _)⟩

variable (z : TimeAxis)

@[simp] lemma mu_right : (p.right z).mu = p.mu := integral_mul_right_eq_self p z⁻¹
@[simp] lemma mu_left : (p.left z).mu = p.mu := integral_mul_left_eq_self p z⁻¹

@[simp] lemma nu_right : (p.right z).nu = z.R * p.nu := by
  rw [← mu_transpose, transpose_right, mu_smul, mu_left, mu_transpose]

@[simp] lemma nu_left : (p.left z).nu = z.R * p.nu := by
  rw [← mu_transpose, transpose_left, mu_smul, mu_right, mu_transpose]


@[simp] lemma mu_U : (p.U z).mu = exp (-z.t/2) * p.mu := by simp [U]

@[simp] lemma nu_U : (p.U z).nu = exp (z.t/2) * p.nu := by
  rw [U, nu_smul, nu_right, TimeType.R, ← mul_assoc, ← exp_add,
      show -z.t/2 + z.t = z.t/2 by ring]

lemma mu_abs : (|p|).mu = ∫ z, |p z| := rfl

lemma nu_abs : (|p|).nu = ∫ z : TimeAxis, |z.R * p z| := by
  simp [nu, abs_mul, abs_of_pos (TimeType.R_pos _)]

variable {p q}

lemma Bound.mu_abs_le {C} (h : Bound a C p) (ha : 1/2 < a) :
    (|p|).mu ≤ C * (2/(a-1/2)) :=
  integral_abs_le_of_bound p.integrable (sub_pos.mpr ha) h.abs_le

lemma Bound.nu_abs_le {C} (h : Bound a C p) (ha : 1/2 < a) :
    (|p|).nu ≤ C * (2/(a-1/2)) := by
  rw [nu_abs]
  exact integral_abs_le_of_bound p.integrable_R (sub_pos.mpr ha) h.abs_R_le

lemma Bound.integral_abs_bal_le {C} (h : Bound a C p) (ha : 0 < a) :
    ∫ z, |p.bal z| ≤ C * (2/a) :=
  integral_abs_le_of_bound p.integrable_bal ha h.abs_bal_le


lemma mu_eq_zero_iff (h : 0 ≤ p) : p.mu = 0 ↔ p.toFun =ᵐ[volume] 0 :=
  integral_eq_zero_iff_of_nonneg h p.integrable

lemma nu_eq_zero_iff (h : 0 ≤ p) : p.nu = 0 ↔ p.toFun =ᵐ[volume] 0 := by
  rw [nu, integral_eq_zero_iff_of_nonneg _ p.integrable_R]
  · simp [EventuallyEq]
  · exact fun z => mul_nonneg z.R_pos.le (h z)

lemma mu_pos (h : 0 < p) (hc : Continuous p) : 0 < p.mu := by
  obtain ⟨z,hz⟩ : ∃ z, p z ≠ 0 := by
    by_contra! he
    exact h.ne' (ext he)
  exact integral_pos_of_integrable_nonneg_nonzero hc p.integrable h.le hz

lemma nu_pos (h : 0 < p) (hc : Continuous p) : 0 < p.nu := by
  apply (nu_nonneg h.le).lt_of_ne
  rw [Ne, eq_comm, nu_eq_zero_iff h.le, ← mu_eq_zero_iff h.le]
  exact (mu_pos h hc).ne'

lemma nu_le_of_support {T : ℝ} (h : 0 ≤ p) (hs : ∀ z, p z ≠ 0 → z.t ≤ T) :
    p.nu ≤ exp T * p.mu := by
  rw [mu, ← integral_const_mul]
  apply integral_mono p.integrable_R (p.integrable.const_mul _)
  intro z
  by_cases hz : p z = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hs z hz)) (h z)


lemma mu_le_of_support {T : ℝ} (h : 0 ≤ p) (hs : ∀ z, p z ≠ 0 → T ≤ z.t) :
    p.mu ≤ exp (-T) * p.nu := by
  rw [← nu_transpose, ←mu_transpose p]
  apply nu_le_of_support ((transpose_nonneg _).mpr h)
  intro z hz
  simp at hz
  simpa using neg_le_neg (hs _ hz)

lemma integral_abs_bal_le_of_support {T : ℝ} (hs : ∀ z, p z ≠ 0 → z.t ≤ T) :
    ∫ z, |p.bal z| ≤ exp (T/2) * (|p|).mu := by
  rw [mu_abs, ← integral_const_mul]
  apply integral_mono p.integrable_bal.abs (p.integrable.abs.const_mul _)
  intro z
  simp only [bal, abs_mul, abs_of_pos (exp_pos _)]
  by_cases hz : p z = 0
  · simp [hz]
  · gcongr; exact hs z hz

lemma integral_abs_bal_le (p : Profile) :
    ∫ z, |p.bal z| ≤ (|p|).mu + (|p|).nu := by
  rw [mu_abs, nu, ← integral_add p.integrable.abs (integrable_R _)]
  apply integral_mono p.integrable_bal.abs (p.integrable.abs.add (integrable_R _))
  intro z
  simp only [bal, abs_mul, abs_of_pos (exp_pos _), abs_apply, Pi.add_apply]
  rw [← one_add_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rcases le_total z.t 0 with h|h
  · exact (exp_le_one_iff.mpr (by linarith)).trans (le_add_of_nonneg_right z.R_pos.le)
  · exact (exp_le_exp.mpr (by linarith : z.t/2 ≤ z.t)).trans
      (le_add_of_nonneg_left zero_le_one)


end Profile
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
