module
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Grade
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open MeasureTheory
open scoped Matrix.Norms.Frobenius ENNReal
local instance binENorm : ContinuousENorm GBin := @SeminormedAddGroup.toContinuousENorm GBin _

namespace GVal

abbrev r (x : GVal) : GBin := realM x.t

def q (β : ℝ) (G : GBin) : ℝ :=
  G 0 0 * G 1 1 - β * G 0 1 ^ 2

def cash (β : ℝ) (x : GVal) : ℝ :=
  x.g 0 0 * x.r 0 0 + x.g 1 1 * x.r 1 1 + 2 * β * x.g 0 1 * x.r 0 1

def penalty (β : ℝ) (x : GVal) (v : ℝ) : ℝ :=
  v^2 - v * cash β x + x.r.det * q β x.g

theorem add_r (x y : GVal) : (x+y).r = x.r + y.r := realM_add _ _
theorem zero_r : (0 : GVal).r = 0 := realM_zero

end GVal

variable {α : Type*} [MeasurableSpace α]

structure GradeLaw (u : ℝ) (μ : Measure α) (f : α → GVal) : Prop where
  prob : IsProbabilityMeasure μ
  measurable : Measurable f
  g_symm : ∀ᵐ x ∂μ, (f x).g.IsSymm
  t_symm : ∀ᵐ x ∂μ, (f x).t.IsSymm
  t_mem : ∃ S : Finset TBin, ∀ᵐ x ∂μ, (f x).t ∈ S
  g_memLp : MemLp (fun x => (f x).g) 2 μ
  mean_g : ∫ x, (f x).g ∂μ = 0
  mean_r : ∫ x, (f x).r ∂μ = 0
  det : ∫ x, (f x).r.det ∂μ = 0
  mixed p q : ∫ x, quadM (f x).g p * quadM (f x).r q ∂μ = u * (p ⬝ᵥ q)^2

theorem GradeLabel.gradeLaw {μ} {β} {S} (h : GradeLabel β S μ) : GradeLaw β⁻¹ μ id where
  prob := h.prob
  measurable := measurable_id
  g_symm := h.g_symm
  t_symm := h.t_symm
  t_mem := ⟨_, h.t_mem⟩
  g_memLp := h.g_memLp
  mean_g := h.mean_g
  mean_r := h.mean_t
  det := h.det
  mixed := h.mixed

structure MomentClaim (β u : ℝ) (μ : Measure α) (f : α → GVal) (v : α → ℝ) : Prop where
  memLp : MemLp v 2 μ
  mean : ∫ x, v x ∂μ = u
  bound : ∫ x, (f x).penalty β (v x) ∂μ ≤ 0

namespace GradeLaw
variable {u : ℝ} {μ : Measure α} {f : α → GVal} (h : GradeLaw u μ f)
include h

theorem r_symm : ∀ᵐ x ∂μ, (f x).r.IsSymm :=
  h.t_symm.mono fun _ => realM_isSymm

theorem memLp_map_t {Y : Type*} [NormedAddCommGroup Y]
    (k : TBin → Y) (p) : MemLp (fun x => k (f x).t) p μ := by
  have hk : StronglyMeasurable k := continuous_of_discreteTopology.stronglyMeasurable
  have := h.prob
  obtain ⟨S,hS⟩ := h.t_mem
  obtain ⟨C,hC⟩ := (S.finite_toSet.image fun x => ‖k x‖).bddAbove
  exact MemLp.of_bound (hk.comp_measurable h.measurable.snd).aestronglyMeasurable C
    (hS.mono fun _ hx => hC (Set.mem_image_of_mem _ hx))

theorem r_memLp (p) : MemLp (fun x => (f x).r) p μ := h.memLp_map_t realM p

theorem linear_g_memLp (L : GBin →ₗ[ℝ] ℝ) : MemLp (fun x => L (f x).g) 2 μ :=
  L.toContinuousLinearMap.lipschitzWith.comp_memLp (map_zero _) h.g_memLp

theorem linear_r_memLp (L : GBin →ₗ[ℝ] ℝ) (p) : MemLp (fun x => L (f x).r) p μ :=
  h.memLp_map_t (fun T => L (realM T)) p

theorem integrable_g : Integrable (fun x => (f x).g) μ := by
  have := h.prob
  exact h.g_memLp.integrable (by norm_num)

theorem linear_mean_g (L : GBin →ₗ[ℝ] ℝ) : ∫ x, L (f x).g ∂μ = 0 := by
  have he := L.toContinuousLinearMap.integral_comp_comm h.integrable_g
  rw [h.mean_g, map_zero] at he
  exact he

theorem entry_g_memLp (i j) : MemLp (fun x => (f x).g i j) 2 μ :=
  h.linear_g_memLp (Matrix.entryLinearMap ℝ ℝ i j)

theorem entry_mean_g (i j) : ∫ x, (f x).g i j ∂μ = 0 :=
  h.linear_mean_g (Matrix.entryLinearMap ℝ ℝ i j)

theorem quad_g_memLp (v) : MemLp (fun x => quadM (f x).g v) 2 μ :=
  h.linear_g_memLp (quadL v)

theorem quad_mean_g (v) : ∫ x, quadM (f x).g v ∂μ = 0 :=
  h.linear_mean_g (quadL v)

theorem integrable_r : Integrable (fun x => (f x).r) μ := by
  have := h.prob
  exact (h.r_memLp 2).integrable (by norm_num)

theorem linear_mean_r (L : GBin →ₗ[ℝ] ℝ) : ∫ x, L (f x).r ∂μ = 0 := by
  have he := L.toContinuousLinearMap.integral_comp_comm h.integrable_r
  rw [h.mean_r, map_zero] at he
  exact he

theorem entry_r_memLp (i j) (p) : MemLp (fun x => (f x).r i j) p μ :=
  h.linear_r_memLp (Matrix.entryLinearMap ℝ ℝ i j) p

theorem entry_mean_r (i j) : ∫ x, (f x).r i j ∂μ = 0 :=
  h.linear_mean_r (Matrix.entryLinearMap ℝ ℝ i j)

theorem quad_r_memLp (v) (p) : MemLp (fun x => quadM (f x).r v) p μ :=
  h.linear_r_memLp (quadL v) p

theorem quad_mean_r (v) : ∫ x, quadM (f x).r v ∂μ = 0 :=
  h.linear_mean_r (quadL v)


theorem cash_memLp (β) : MemLp (fun x => (f x).cash β) 2 μ :=
  (((h.entry_g_memLp 0 0).fun_mul (r := 2) (h.entry_r_memLp 0 0 ∞)).add
    ((h.entry_g_memLp 1 1).fun_mul (h.entry_r_memLp 1 1 ∞))).add
    (((h.entry_g_memLp 0 1).const_mul (2*β)).fun_mul (h.entry_r_memLp 0 1 ∞))

theorem integrable_q (β) : Integrable (fun x => GVal.q β (f x).g) μ := by
  simp only [GVal.q, sq]
  exact ((h.entry_g_memLp 0 0).integrable_mul (h.entry_g_memLp 1 1)).sub
    (((h.entry_g_memLp 0 1).integrable_mul (h.entry_g_memLp 0 1)).const_mul β)

theorem det_memLp (p) : MemLp (fun x => (f x).r.det) p μ :=
  h.memLp_map_t (fun T => (realM T).det) p

theorem integrable_det_q (β) :
    Integrable (fun x => (f x).r.det * GVal.q β (f x).g) μ :=
  (h.det_memLp ∞).integrable_mul (memLp_one_iff_integrable.mpr (h.integrable_q β))

theorem integrable_penalty (β) {v : α → ℝ} (hv : MemLp v 2 μ) :
    Integrable (fun x => (f x).penalty β (v x)) μ := by
  simp only [GVal.penalty, sq]
  exact ((hv.integrable_mul hv).sub (hv.integrable_mul (h.cash_memLp β))).add
    (h.integrable_det_q β)

end GradeLaw
end OAI.NumberTheory.BSD.RADCOM.C11
