module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Panel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Slots
public import OAI.NumberTheory.Langlands.Profile.Basic

/-!
# Columns and profile averages

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius Topology


open scoped InnerProductSpace

open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G]

section peaks
variable [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G]

def mat (q : TimeMode G) (f : Profile G) : q.Mat :=
  ∫ z, f z • q.S z ∂kappa G

structure PeaksAt (f : ℕ → Profile G) (z : TimeGroup G) : Prop where
  mass (n) : (f n).mass = 1
  peaks (u) (hu : u ∈ 𝓝 z) : ∀ᶠ n in atTop, Function.support (f n) ⊆ u

theorem weight_integrable (f : Profile G)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : TimeGroup G → E} (hg : Continuous g) :
    Integrable (fun z => f z • g z) (kappa G) := by
  refine ((f.isSignal.mul_continuous hg.norm).integrable).mono'
    (f.integrable.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (.of_forall fun z => ?_)
  simp [norm_smul,abs_of_nonneg (f.nonneg_apply z)]

namespace PeaksAt
variable {f : ℕ → Profile G} {z : TimeGroup G}

theorem tendsto (h : PeaksAt f z)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : TimeGroup G → E} (hg : Continuous g) :
    Tendsto (fun n => ∫ w, f n w • g w ∂kappa G) atTop (𝓝 (g z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.peaks _ (hg.continuousAt.preimage_mem_nhds (x := z)
    (Metric.ball_mem_nhds _ (half_pos hε)))] with n hn
  rw [dist_eq_norm]
  conv_lhs =>
    rhs
    rw [← one_smul ℝ (g z), ← h.mass n, Profile.mass, ← integral_smul_const]
  rw [← integral_sub (weight_integrable _ hg) (weight_integrable _ continuous_const)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le
    ((f n).integrable.mul_const (ε/2)) (.of_forall fun w => ?_)) ?_
  · rw [← smul_sub, norm_smul, Profile.norm_apply]
    by_cases hw : f n w = 0
    · simp [hw]
    refine mul_le_mul_of_nonneg_left ?_ ((f n).nonneg_apply w)
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp (hn hw)).le
  · rw [integral_mul_const, ← Profile.mass, h.mass, one_mul]
    exact half_lt_self hε

theorem tendsto_mat (h : PeaksAt f z) (q : TimeMode G) :
    Tendsto (mat q ∘ f) atTop (𝓝 (q.S z)) := h.tendsto q.continuous_S

theorem tendsto_moment (h : PeaksAt f z) :
    Tendsto (Profile.moment ∘ f) atTop (𝓝 z.scale) :=
  (h.tendsto continuous_scale).congr (by intro; simp [Profile.moment,mul_comm,scale])

theorem right (h : PeaksAt f 1) (z : TimeGroup G) :
    PeaksAt (fun n => (f n).right z) z where
  mass n := by
    rw [← h.mass n]
    exact integral_mul_right_eq_self _ _
  peaks u hu := by
    have : {w | w * z ∈ u} ∈ 𝓝 (1 : TimeGroup G) :=
      (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
        (by simpa)
    filter_upwards [h.peaks _ this] with n hn w hw
    simpa using (show (w*z⁻¹)*z ∈ u from hn hw)

end PeaksAt

end peaks

section columns

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {q : TimeMode G} {d : Type} {M : Model q d V}

def Model.exactSet (M : Model q d V) : Set (Columns q d V) :=
  {y | M.Near 0 y}

theorem Model.Near.norm {y : Columns q d V} (h : M.Near 0 y) (j : d) :
    ‖y j 1‖ ^ 2 = M.c j := by simpa using h.exact j 1

theorem Model.Good.exactSet (h : M.Good) : GoodColumns M.exactSet where
  compact := h.compact.of_isClosed_subset
    (h.closed_near.preimage (continuous_const.prodMk continuous_id))
    (fun _ hy => hy.1)
  ind y hy := h.independent y hy.1
  law y hy j z := by rw [Model.Near.exact hy, Model.Near.norm hy]

end columns

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {q : TimeMode G} {d : Type} [Fintype d] {M : Model q d V} {ν : Measure (Pair q d V)}
variable {j : d}

def interaction (j : d) (x : d → ℤ) (m : q.Mat) (y : Pair q d V) : ℝ :=
  ⟪y.1.1 j m, y.2 (combo x y.1.2)⟫_ℝ

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_interaction (j : d) (x : d → ℤ) :
    Continuous (fun p : q.Mat × Pair q d V => interaction j x p.1 p.2) := by
  unfold interaction combo
  fun_prop

variable {K : Set (d → V)} (h : Panel M K 0 ν) (hM : M.Good) (hK : IsCompact K)

include h hM hK

theorem integrable_interaction (j : d) (x : d → ℤ) (m : q.Mat) :
    Integrable (interaction j x m) ν :=
  h.integrable hM hK ((continuous_interaction j x).comp (continuous_const.prodMk continuous_id))

def quoteSquare (ν : Measure (Pair q d V)) (j : d) (E : Set (Pair q d V))
    (x : Unit ⊕ d → ℤ) (z : TimeGroup G) : ℝ :=
  ∫ y in E, square j z x y ∂ν

variable {E : Set (Pair q d V)}

theorem continuous_quoteSquare (hE : MeasurableSet E) (x : Unit ⊕ d → ℤ) :
    Continuous (quoteSquare ν j E x) :=
  h.continuous_integral hM hK (continuous_square _ _) hE

def blend (x : d → ℤ) : Unit ⊕ d → ℤ := Sum.elim 1 x

theorem quoteSquare_sub (j : d) (x : d → ℤ) (z : TimeGroup G) :
    quoteSquare ν j E (blend x) z - quoteSquare ν j E (blend (-x)) z =
      4 * ∫ y in E, interaction j x (q.S z) y ∂ν := by
  have hi (w) : Integrable (square j z w) (ν.restrict E) :=
    (h.integrable hM hK ((continuous_square j w).comp
      (continuous_const.prodMk continuous_id))).restrict
  unfold quoteSquare
  rw [← integral_const_mul, ← integral_sub (hi _) (hi _)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp [square,blend,combo,interaction,norm_add_sq_real, inner_neg_right]
  ring

variable [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G]

theorem average_interaction (f : Profile G) (j : d) (x : d → ℤ) (E : Set (Pair q d V)) :
    ∫ z, f z * (∫ y in E, interaction j x (q.S z) y ∂ν) ∂kappa G =
      ∫ y in E, interaction j x (mat q f) y ∂ν := by
  have hi m := (integrable_interaction h hM hK j x m).restrict (s := E)
  let a : q.Mat →ₗ[ℝ] ℝ := {
    toFun m := ∫ y in E, interaction j x m y ∂ν
    map_add' m p := by
      rw [← integral_add (hi _) (hi _)]
      simp [interaction,inner_add_left]
    map_smul' c m := by
      simp [interaction,real_inner_smul_left,integral_const_mul]
  }
  change (∫ z, f z • a.toContinuousLinearMap (q.S z) ∂kappa G) =
    a.toContinuousLinearMap (mat q f)
  rw [mat, ← ContinuousLinearMap.integral_comp_comm _ (weight_integrable _ q.continuous_S)]
  simp

theorem integrate_quoteSquare_sub (hE : MeasurableSet E)
    (j : d) (x : d → ℤ) (f : Profile G) :
    (∫ z, f z * quoteSquare ν j E (blend x) z ∂kappa G) -
      (∫ z, f z * quoteSquare ν j E (blend (-x)) z ∂kappa G) =
      4 * ∫ y in E, interaction j x (mat q f) y ∂ν := by
  have hi w : Integrable (fun z => f z * quoteSquare ν j E w z) (kappa G) :=
    weight_integrable f (continuous_quoteSquare h hM hK hE w)
  rw [← integral_sub (hi _) (hi _),
    ← average_interaction h hM hK, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [← mul_sub, quoteSquare_sub h hM hK, mul_left_comm]

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
