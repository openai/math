module

public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Law
public import OAI.NumberTheory.BSD.RADCOM.C11.GradeStep.Weighted
public import OAI.NumberTheory.BSD.RADCOM.WeakLimit.Square
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Grade label: existence, moments and uniform integrability
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11

open Filter MeasureTheory WeakLimit
open scoped Matrix.Norms.Frobenius Topology
attribute [local instance] binENorm

variable {ι : Type*} {u : Ultrafilter ι}

structure GSeq (u : Ultrafilter ι) (β : ℝ) (S : Finset TBin)
    (μ : ι → Measure GVal) : Prop where
  prob (n) : IsProbabilityMeasure (μ n)
  finite : ∃ (γ : ι → Type) (_ : ∀ n, Fintype (γ n)) (w : ∀ n, γ n → ℝ) (x : ∀ n, γ n → GVal),
    (∀ n, Atoms (μ n) (w n) (x n)) ∧
    LabelBounds β u S w (fun n i => (x n i).g) (fun n i => (x n i).t)

namespace GSeq

variable {β : ℝ} {S : Finset TBin} {μ : ι → Measure GVal} {ν : Measure GVal}
variable (h : GSeq u β S μ)
include h

theorem t_mem (n) : ∀ᵐ a ∂μ n, a.t ∈ S := by
  obtain ⟨_,_,_,_,eq,b⟩ := h.finite
  exact (eq n).ae (b.t_mem n)

theorem fourth : SqBound u μ (fun a => ‖a.g‖ ^ 2) := by
  obtain ⟨_,_,_,_,eq,b⟩ := h.finite
  obtain ⟨C,hC⟩ := b.fourth
  refine ⟨continuous_fst.norm.pow _, C, ?_⟩
  rw [eventually_map] at hC
  filter_upwards [hC] with n hn
  refine ⟨(eq n).integrable _, ?_⟩
  rw [(eq n).integral]
  simpa [← pow_mul]

theorem has_limit : ∃ ν, WeakLimit u μ ν := by
  have hp := h.prob
  refine h.fourth.exists (c := 1) (by simp) (fun R => ?_)
  refine ⟨_, (isCompact_closedBall (0 : GBin) (R + 2)).prod S.finite_toSet.isCompact,
    .of_forall fun n => (h.t_mem n).mono fun a ha hr => ⟨?_,ha⟩⟩
  change a.g ∈ Metric.closedBall 0 _
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [sq_nonneg (‖a.g‖ - 1), sq_nonneg (‖a.g‖ ^ 2 - 1)]

theorem t_bound (f : TBin → ℝ) : SqBound u μ (fun a => f a.t) := by
  obtain ⟨C,hC⟩ := (S.finite_toSet.image fun t => |f t|).bddAbove
  refine (SqBound.const h.has_limit.choose_spec C).mono
    (continuous_of_discreteTopology.comp continuous_snd) (.of_forall fun n => ?_)
  filter_upwards [h.t_mem n] with a ha
  exact (hC (Set.mem_image_of_mem _ ha)).trans (le_abs_self _)

theorem fourth_linear (f : GBin →ₗ[ℝ] ℝ) : SqBound u μ (fun a => f a.g ^ 2) := by
  obtain ⟨C,_,hb⟩ := f.toContinuousLinearMap.bound
  refine (h.fourth.const_mul (C^2)).mono
    ((f.continuous_of_finiteDimensional.comp continuous_fst).pow 2)
    (.of_forall fun _ => .of_forall fun a => ?_)
  rw [← mul_pow, abs_pow, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((hb a.g).trans (le_abs_self _)) _

theorem linear (f : GBin →ₗ[ℝ] ℝ) : SqBound u μ (fun a => f a.g) :=
  (h.fourth_linear f).of_sq (f.continuous_of_finiteDimensional.comp continuous_fst)
    h.has_limit.choose_spec

theorem euler (p q : Fin 2 → ℝ) :
    SqBound u μ (fun a => quadM a.g p * quadM a.g q - β * (p ⬝ᵥ a.g.mulVec q)^2) := by
  let L : GBin →ₗ[ℝ] ℝ :=
    { toFun := fun B => p ⬝ᵥ B.mulVec q
      map_add' := by simp [Matrix.add_mulVec]
      map_smul' := by simp [Matrix.smul_mulVec] }
  exact ((h.fourth_linear (quadL p)).mul (h.fourth_linear (quadL q))
    (h.linear _).cont (h.linear _).cont).sub ((h.fourth_linear L).const_mul β)

theorem word {I : Type*} [Fintype I] [DecidableEq I] (x : I × Fin 2 → ℝ) :
    SqBound u (fun n => Measure.pi (fun _ : I => μ n)) (fun a => quadM (GVal.wordG a) x) := by
  simp only [GVal.wordG, quadM_blocks]
  refine .sum fun j _ => ?_
  exact (h.linear (quadL (fun k => x (j,k)))).comp (continuous_apply j)
    (.of_forall fun n => have := h.prob n; measurePreserving_eval (fun _ => μ n) j)

theorem grade (lim : WeakLimit u μ ν) : GradeLabel β S ν := by
  have := lim.finite
  have gLp : MemLp GVal.g 2 ν :=
    (memLp_norm_iff (show Continuous GVal.g from continuous_fst).aestronglyMeasurable).mp
      ((h.fourth.of_sq continuous_fst.norm lim).limit_memLp lim)
  have rLp : MemLp GVal.r 2 ν :=
    (memLp_norm_iff ((continuous_of_discreteTopology (f := realM)).comp
      continuous_snd).aestronglyMeasurable).mp
      ((h.t_bound (fun t => ‖realM t‖)).limit_memLp lim)
  obtain ⟨γ,_,w,x,eq,b⟩ := h.finite
  have scalar (f : GVal → ℝ) (bound : SqBound u μ f) {z}
      (hy : Tendsto (fun n => ∑ i, w n i • f (x n i)) u (𝓝 z)) :
      ∫ a, f a ∂ν = z :=
    tendsto_nhds_unique (bound.tendsto lim)
      (hy.congr (fun n => ((eq n).integral f).symm))
  have matrix (f : GVal → GBin) (lp : MemLp f 2 ν)
      (bound : ∀ l : GBin →ₗ[ℝ] ℝ, SqBound u μ (fun a => l (f a)))
      (hy : Tendsto (fun n => ∑ i, w n i • f (x n i)) u (𝓝 0)) :
      ∫ a, f a ∂ν = 0 := by
    ext i j
    let l := Matrix.entryLinearMap ℝ ℝ i j
    change l.toContinuousLinearMap _ = l 0
    refine (l.toContinuousLinearMap.integral_comp_comm
      (lp.integrable (by norm_num))).symm.trans (scalar _ (bound l) ?_)
    exact (((l.continuous_of_finiteDimensional.tendsto _).comp hy).congr (fun n => by
      simp only [Function.comp_apply, map_sum, map_smul]))
  refine ⟨⟨?_⟩, ?_, ?_, ?_, gLp, matrix _ gLp h.linear b.mean_g,
    matrix _ rLp (fun l => h.t_bound (l <| realM ·)) b.mean_t,
    scalar _ (h.t_bound (fun t => (realM t).det)) b.det, fun p q => ?_⟩
  · have := h.prob
    exact tendsto_nhds_unique (lim.apply .univ) (by simp)
  · exact lim.ae_closed (s := {a | a.g.IsSymm})
      (isClosed_eq continuous_fst.matrix_transpose continuous_fst)
      (.of_forall fun n => (eq n).ae (b.g_symm n))
  · exact lim.ae_closed ((isClosed_discrete {t : TBin | t.IsSymm}).preimage continuous_snd)
      (.of_forall fun n => (eq n).ae (b.t_symm n))
  · exact lim.ae_closed (S.finite_toSet.isClosed.preimage continuous_snd) (.of_forall h.t_mem)
  · exact scalar _ ((h.fourth_linear (quadL p)).mul
      (g := fun a => quadM (realM a.t) q)
      (h.t_bound (fun t => quadM (realM t) q ^ 2))
      (h.linear _).cont (h.t_bound (fun t => quadM (realM t) q)).cont) (b.mixed p q)

end GSeq
end OAI.NumberTheory.BSD.RADCOM.C11
