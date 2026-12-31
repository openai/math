module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SlabMajor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Stdlim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import Mathlib.Analysis.Calculus.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Slab
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Level.Level
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Coords
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Compactness tools for extraction

We build ancient shadows, then prove a detection theorem (`better_of_zero`)
reducing the key low order estimate to vanishing of shadows.

## Detecting ℓ² mass by correlations

A hyperfinite sequence of finite-dimensional vectors has infinitesimal ℓ² mass if all of its
correlations against the unit ball are infinitesimal. For the testing
criterion it's enough to use two types of correlations: ones with bounded support,
and ones with support escaping every finite interval (`major_of_corr`).

Also: Cauchy-Schwarz bounds with pointwise majorants.

## Compactness on a piecewise domain

An Ascoli lemma on closed patches `s i` covering a domain `d`. We have
a family (indexed by `UIdx`) of smooth functions on each patch. Assume
local bounds on the derivatives, and that where two patches meet,
the two jets agree up to an error converging to zero. We get a limit jet on
the whole domain, of class Cᵏ, and Cᵏ convergence on each patch including
up to the boundary (`Charts.Coherent.taylor`, `near_move`).

The local covering condition (“two patches together cover near each point”)
is chosen for convenience; a finite number would work as well.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Extract

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped SmoothBranching.FilterAll SmoothBranching.Ultra.Grow

section

section Correlation

open SmoothBranching.Ultra Filter MeasureTheory SmoothBranching.Gauge
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Kernel where
  s : Finset ℕ
  c : ℕ → ℝ
  unit : ∑ n ∈ s, c n ^ 2 ≤ 1

def Localized (K : Hy Kernel) : Prop :=
  (∃ m : ℕ, Ev (∀ n ∈ K.s, n < m)) ∨ ∀ m : ℕ, Ev (∀ n ∈ K.s, m ≤ n)

namespace Kernel

def sub (K : Kernel) (s : Finset ℕ) (h : s ⊆ K.s) : Kernel where
  s := s
  c := K.c
  unit := (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _).trans K.unit

/-- Ignore entries strictly before `m`. -/
def after (K : Kernel) (m : ℕ) : Kernel :=
  K.sub (K.s.filter fun n => m ≤ n) (Finset.filter_subset ..)

lemma after_mem {K : Kernel} {m n : ℕ} :
    n ∈ (K.after m).s ↔ n ∈ K.s ∧ m ≤ n := Finset.mem_filter

lemma after_zero (K : Kernel) : K.after 0 = K := by
  simp [after, sub]

section

variable {X Y : Type} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
variable (K : Kernel)

def corr (f : ℕ → X) : X :=
  ∑ n ∈ K.s, K.c n • f n

lemma corr_congr {f g : ℕ → X} (h : ∀ n ∈ K.s, f n = g n) : K.corr f = K.corr g :=
  Finset.sum_congr rfl (fun n hn => by rw [h n hn])

lemma corr_lm (f : ℕ → X) (L : X →ₗ[ℝ] Y) :
    K.corr (fun n => L (f n)) = L (K.corr f) := by
  simp only [corr, map_sum, map_smul]

lemma corr_apply {ι : Type} (f : ℕ → ι → X) (x : ι) :
    K.corr f x = K.corr (fun n => f n x) := by
  simp only [corr, Finset.sum_apply, Pi.smul_apply]

end

lemma corr_map (K : Kernel) (f : ℕ → E) (L : E →L[ℝ] F) :
    K.corr (fun n => L (f n)) = L (K.corr f) :=
  K.corr_lm f L.toLinearMap

lemma corr_diff_le (K : Kernel) (m : ℕ) (f : ℕ → E) :
    ‖(K.after m).corr f - (K.after (m + 1)).corr f‖ ≤ ‖f m‖ := by
  simp only [corr, after, sub, Finset.sum_filter, ← Finset.sum_sub_distrib]
  have off (n : ℕ) (hne : n ≠ m) :
      (if m ≤ n then K.c n • f n else 0) - (if m + 1 ≤ n then K.c n • f n else 0) = 0 := by
    simp only [show m ≤ n ↔ m + 1 ≤ n by omega, sub_self]
  by_cases hm : m ∈ K.s
  · rw [Finset.sum_eq_single_of_mem m hm fun n _ => off n, ite_eq_left le_rfl,
      ite_eq_right (Nat.not_succ_le_self _), sub_zero, norm_smul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact (sq_le_one_iff_abs_le_one _).mp
      ((Finset.single_le_sum (fun _ _ => sq_nonneg _) hm).trans K.unit)
  · rw [Finset.sum_eq_zero (fun n hn => off n (by rintro rfl; exact hm hn)), norm_zero]
    exact norm_nonneg _

end Kernel

variable {s : Hy (Finset ℕ)}

private lemma corr_of_localized {f : Hy (ℕ → E)}
    (h : ∀ K : Hy Kernel, Ev (K.s ⊆ s) → Localized K → Near (𝓝 0) (K.corr f))
    (K : Hy Kernel) (hs : Ev (K.s ⊆ s)) : Near (𝓝 0) (K.corr f) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have small (K : Hy Kernel) (hs : Ev (K.s ⊆ s)) (hl : Localized K) :
      Ev (‖K.corr f‖ < ε / 2) := by
    simpa only [Ev, dist_zero_right] using Metric.tendsto_nhds.mp (h K hs hl) _ (half_pos hε)
  have first (m : ℕ) : Ev (‖∑ n ∈ K.s with ¬m ≤ n, K.c n • f n‖ < ε / 2) :=
    small (K.sub (K.s.filter fun n => ¬m ≤ n) (Finset.filter_subset ..))
      (hs.mono fun h => (Finset.filter_subset ..).trans h)
      (.inl ⟨m, .of_forall fun _ hn => not_le.mp (Finset.mem_filter.mp hn).2⟩)
  obtain ⟨m, hm, hmε⟩ := overspill _ first
  have last : Ev (‖∑ n ∈ K.s with m ≤ n, K.c n • f n‖ < ε / 2) :=
    small (K.after m)
      (hs.mono fun h => (Finset.filter_subset ..).trans h)
      (.inr fun k => (near_atTop.mp hm k).mono fun hk _ hn =>
        hk.trans (Finset.mem_filter.mp hn).2)
  filter_upwards [last, hmε] with i h₁ h₂
  rw [dist_zero_right, Kernel.corr, ← Finset.sum_filter_add_sum_filter_not _ (fun n => m ≤ n)]
  exact (norm_add_le ..).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

private lemma scalar_l2 (s : Finset ℕ) (f : ℕ → ℝ) :
    ∃ c : ℕ → ℝ, ∑ n ∈ s, c n ^ 2 ≤ 1 ∧
      L2 Measure.count (fun n => if n ∈ s then f n else 0) (∑ n ∈ s, c n • f n) := by
  let r := √(∑ n ∈ s, f n ^ 2)
  have hr : r ^ 2 = ∑ n ∈ s, f n ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨fun n => f n / r, ?_, ?_⟩
  · simp only [div_pow, ← Finset.sum_div, ← hr]
    exact div_self_le_one _
  have eq : (∑ n ∈ s, (f n / r) • f n) = r := by
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← sq, ← Finset.sum_div, ← hr]
    by_cases h : r = 0
    · simp [h]
    · rw [sq, mul_div_cancel_right₀ _ h]
  let g (n : ℕ) := ‖if n ∈ s then f n else 0‖ ^ 2
  have hz : ∀ n ∉ s, g n = 0 := fun n hn => by simp [g, hn]
  have hi : Integrable g Measure.count :=
    integrable_count_iff.mpr (summable_of_ne_finset_zero fun n hn => by rw [hz n hn, norm_zero])
  rw [eq]
  refine ⟨Real.sqrt_nonneg _, g, hi, .of_forall fun _ => le_rfl, ?_⟩
  rw [integral_countable hi]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    tsum_eq_sum hz, OneTwo.pow_two, hr]
  exact Finset.sum_le_sum fun n hn => by simp [g, hn]

private lemma scalar_major {f : Hy (ℕ → ℝ)}
    (h : ∀ K : Hy Kernel, Ev (K.s ⊆ s) → Near (𝓝 0) (K.corr f)) :
    Often fun n A => Ev (n ∈ s) → ‖f n‖ ≺₀ A := by
  let g : Hy (ℕ → ℝ) := fun n => if n ∈ s then f n else 0
  have hb : g ≺₀g[L2 Measure.count] 1 := by
    let K : Hy Kernel := ⟨s, (scalar_l2 s f).choose, (scalar_l2 s f).choose_spec.1⟩
    exact ⟨K.corr f, .of_forall (scalar_l2 s f).choose_spec.2,
      Budget.little_base.mpr (little_one_iff.mpr
        (near_zero_iff.mp (h K (.of_forall fun hn => hn))))⟩
  majorize [hb.major] with n A hn hm
  simp only [one_mul, Budget.little_base] at hn
  exact (Bound.of_ev_eq (hm.mono fun hm => by simp [g, hm])).trans_little hn

theorem major_of_corr [FiniteDimensional ℝ E] {f : Hy (ℕ → E)}
    (h : ∀ K : Hy Kernel, Ev (K.s ⊆ s) → Localized K → Near (𝓝 0) (K.corr f)) :
    Often fun n A => Ev (n ∈ s) → ‖f n‖ ≺₀ A := by
  let b := Module.finBasis ℝ E
  let L i := (b.coord i).toContinuousLinearMap
  have one (i) : Often fun n A => Ev (n ∈ s) → ‖L i (f n)‖ ≺₀ A := by
    refine scalar_major (f := fun n => L i (f n)) fun K hK => ?_
    simp only [Kernel.corr_map]
    simpa only [map_zero] using (corr_of_localized h K hK).map ((L i).continuous.tendsto 0)
  majorize [Major.all one] with n A hn hm
  have hle : Ev (‖f n‖ ≤ ∑ i, ‖L i (f n) • b i‖) :=
    .of_forall ((congrArg (‖·‖) (b.sum_repr (f n)).symm).le.trans (norm_sum_le ..))
  have hs : (∑ i, ‖L i (f n) • b i‖) ≺₀ A := by
    refine Little.sum fun i _ => ?_
    simp only [norm_smul]
    ugrow [hn i hm]
  ugrow [hle, hs]

private lemma corr_le {s : Finset ℕ} {c a : ℕ → ℝ} {f : ℕ → E} {r C : ℝ}
    (hc : ∑ n ∈ s, c n ^ 2 ≤ 1) (ha : ∑ n ∈ s, a n ^ 2 ≤ 1)
    (h : ∀ n ∈ s, |‖f n‖| ≤ C * |r * a n|) :
    ‖∑ n ∈ s, c n • f n‖ ≤ |C * r| := by
  calc
    _ ≤ ∑ n ∈ s, |C * r| * (|c n| * |a n|) := by
      refine norm_sum_le_of_le _ fun n hn => ?_
      rw [norm_smul, Real.norm_eq_abs, mul_left_comm |C * r|, abs_mul, mul_assoc, ← abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans ((h n hn).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)))) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine mul_le_of_le_one_right (abs_nonneg _) ((Real.sum_mul_le_sqrt_mul_sqrt ..).trans ?_)
      simp only [sq_abs]
      exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hc)).trans (Real.sqrt_le_one.mpr ha)

variable (K : Hy Kernel) {f : Hy (ℕ → E)} {r : Hy ℝ}

private lemma corr_rel {R : Hy ℝ → Hy ℝ → Prop} [hr : GRel R Budget.base]
    (h : Often fun n A => Ev (n ∈ K.s) → A ≲ 1 → R ‖f n‖ (r * A)) :
    R ‖K.corr f‖ r := by
  obtain ⟨a, ha, hf⟩ := often_envelope h
  have small (n : Hy ℕ) : a n ≲ 1 :=
    Bound.of_at 1 (ha.mono fun ha => by simpa [sq_le_one_iff_abs_le_one] using ha {n})
  obtain ⟨C, hC, _, hm⟩ := GRel.uniform (fun n => n ∈ K.s) (fun n => ‖f n‖) (fun n => r * a n)
    (fun n hn => (hf n).2 hn (small n))
  have hbound : ‖K.corr f‖ ≲ C * r := by
    apply Bound.of_at 1
    filter_upwards [ha, hm] with i ha hm
    simpa [Kernel.corr] using corr_le K.unit (ha _) hm
  exact GRel.pre (Budget.bound_base.mpr hbound) (by
    simpa only [one_mul] using GRel.mul_left hC (show r ≲[Budget.base] r from .refl _))

lemma corr_bound (h : Often fun n A => Ev (n ∈ K.s) → ‖f n‖ ≲ r * A) :
    ‖K.corr f‖ ≲ r :=
  Budget.bound_base.mp (corr_rel K (h.mono fun _ _ h hn _ => Budget.bound_base.mpr (h hn)))

lemma corr_near (h : Often fun n A => Ev (n ∈ K.s) → A ≲ 1 → ‖f n‖ ≺₀ A) :
    Near (𝓝 0) (K.corr f) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr (little_one_iff.mp
    (Budget.little_base.mp (corr_rel K (by simpa only [Budget.little_base, one_mul] using h)))))

end Correlation

section Ascoli

open SmoothBranching.Ultra Filter Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Topology ContDiff

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma jnorm_select (k : ℕ) (f : Hy (E → F)) (x : Hy E) :
    ∃ m ≤ k, Ev (jnorm k f x = ‖iteratedFDeriv ℝ m f x‖) := by
  induction k with
  | zero => exact ⟨0, le_rfl, .of_forall (by intro; rw [jnorm_zero, norm_iteratedFDeriv_zero])⟩
  | succ k ih =>
      have choice : Ev (jnorm (k + 1) f x = jnorm k f x ∨
          jnorm (k + 1) f x = ‖iteratedFDeriv ℝ (k + 1) f x‖) :=
        .of_forall (by intro; rw [jnorm_succ]; exact max_choice ..)
      rcases ev_or.mp choice with h | h
      · obtain ⟨m, hm, he⟩ := ih
        exact ⟨m, hm.trans (Nat.le_succ k), (h.and he).mono fun e => e.1.trans e.2⟩
      · exact ⟨_, le_rfl, h⟩

structure Charts (ι E F : Type) where
  patch : ι → Set E
  f : Hy (ι → E → F)

namespace Charts

structure Coherent (c : Charts ι E F) (k : ℕ) (d : Set E) : Prop where
  cover (x) (hx : x ∈ d) :
    ∃ i j, x ∈ c.patch i ∧ x ∈ c.patch j ∧ c.patch i ∪ c.patch j ∈ 𝓝[d] x
  regular (i x) (hx : x ∈ c.patch i) :
    ∃ u ∈ 𝓝[c.patch i] x, Convex ℝ u ∧
      ∃ C : ℝ, 0 < C ∧ Ev (∀ y ∈ u, ContDiffAt ℝ ∞ (c.f i) y ∧ jnorm (k + 1) (c.f i) y ≤ C)
  agree (i j x) (hi : x ∈ c.patch i) (hj : x ∈ c.patch j) (m) (hm : m ≤ k) :
    Near (𝓝 0) (iteratedFDeriv ℝ m (c.f i) x - iteratedFDeriv ℝ m (c.f j) x)

def series (c : Charts ι E F) (x : E) : FormalMultilinearSeries ℝ E F := by
  classical
  exact if h : ∃ i, x ∈ c.patch i then
    fun m => stdlim (iteratedFDeriv ℝ m (c.f h.choose) x)
  else 0

def limit (c : Charts ι E F) (x : E) : F := (c.series x 0).curry0

variable {k m : ℕ} {c : Charts ι E F} {d : Set E} {i : ι} {x : E}

private lemma below_infty (m : ℕ) : (m : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)

/-- Mean-value inequality for the top derivative that we use in the limit. -/
lemma jet_lip {s : Set E} (hc : Convex ℝ s) {f : E → F} {C : ℝ}
    (hb : ∀ z ∈ s, ContDiffAt ℝ ∞ f z ∧ jnorm (k + 1) f z ≤ C)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hm : m ≤ k) :
    ‖iteratedFDeriv ℝ m f y - iteratedFDeriv ℝ m f x‖ ≤ C * ‖y - x‖ := by
  apply hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => (hb z hz).1.differentiableAt_iteratedFDeriv (below_infty m)) _ hx hy
  intro z hz
  rw [norm_fderiv_iteratedFDeriv]
  exact (iteratedFDeriv_le_jnorm (Nat.succ_le_succ hm)).trans (hb z hz).2

private abbrev curry (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ) :=
  continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F

private lemma remainder {s : Set E} (hc : Convex ℝ s) {f : E → F} {C : ℝ} (hC : 0 < C)
    (hb : ∀ z ∈ s, ContDiffAt ℝ ∞ f z ∧ jnorm (k + 1) f z ≤ C)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hm : m < k) :
    ‖iteratedFDeriv ℝ m f y - iteratedFDeriv ℝ m f x -
      curry E F m (iteratedFDeriv ℝ (m + 1) f x) (y - x)‖ ≤ C * ‖y - x‖ * ‖y - x‖ := by
  apply (hc.inter (convex_closedBall x ‖y - x‖)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hb z hz.1).1.differentiableAt_iteratedFDeriv (below_infty m)) _
    ⟨hx, Metric.mem_closedBall_self (norm_nonneg _)⟩ ⟨hy, (dist_eq_norm y x).le⟩
  intro z hz
  have h : fderiv ℝ (iteratedFDeriv ℝ m f) z =
      curry E F m (iteratedFDeriv ℝ (m + 1) f z) := by
    rw [iteratedFDeriv_succ_eq_comp_left]
    exact ((curry E F m).apply_symm_apply _).symm
  rw [h, ← map_sub, LinearIsometryEquiv.norm_map]
  exact (jet_lip hc hb hx hz.1 hm).trans <|
    mul_le_mul_of_nonneg_left ((dist_eq_norm z x).symm.le.trans hz.2) hC.le

-- As in Cyl.Cyc.finiteDimensional_multilinear

lemma finite [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (m : ℕ) :
    FiniteDimensional ℝ (E [×m]→L[ℝ] F) := by
  induction m with
  | zero => exact (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearEquiv.finiteDimensional
  | succ m ih => exact (curry E F m).symm.toLinearEquiv.finiteDimensional

namespace Coherent

attribute [local instance] finite

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : c.Coherent k d)
include h

lemma near (hx : x ∈ c.patch i) (hm : m ≤ k) :
    Near (𝓝 (c.series x m)) (iteratedFDeriv ℝ m (c.f i) x) := by
  have ex : ∃ i, x ∈ c.patch i := ⟨i, hx⟩
  let j := ex.choose
  have hj : x ∈ c.patch j := ex.choose_spec
  have lim : Near (𝓝 (c.series x m)) (iteratedFDeriv ℝ m (c.f j) x) := by
    obtain ⟨u, hu, _, C, _, hb⟩ := h.regular j x hj
    erw [series, dite_eq_left ex]
    apply near_stdlim
    apply Bound.of_at C
    filter_upwards [hb] with _ hb
    rw [abs_norm, abs_one, mul_one]
    exact (iteratedFDeriv_le_jnorm (hm.trans (Nat.le_succ k))).trans
      (hb x (mem_of_mem_nhdsWithin hj hu)).2
  simpa only [Near, sub_add_cancel, zero_add] using
    (h.agree i j x hx hj m hm).tendsto.add lim.tendsto

lemma near_move (hx : x ∈ c.patch i) (hm : m ≤ k) {y : Hy E} (hy : Near (𝓝[c.patch i] x) y) :
    Near (𝓝 (c.series x m)) (iteratedFDeriv ℝ m (c.f i) y) := by
  obtain ⟨u, hu, hc, C, _, hb⟩ := h.regular i x hx
  have move : Near (𝓝 0)
      (iteratedFDeriv ℝ m (c.f i) y - iteratedFDeriv ℝ m (c.f i) x) := by
    have zero : Near (𝓝 0) (C * ‖y - x‖) := by
      simpa only [Near, sub_self, norm_zero, mul_zero] using
        ((hy.mono nhdsWithin_le_nhds).tendsto.sub_const x).norm.const_mul C
    refine squeeze_zero_norm' ?_ zero
    filter_upwards [hb, hy.mem hu] with _ hb hy
    exact jet_lip hc hb (mem_of_mem_nhdsWithin hx hu) hy hm
  simpa only [Near, sub_add_cancel, zero_add] using move.tendsto.add (h.near hx hm).tendsto

private lemma continuous_patch (hx : x ∈ c.patch i) (hm : m ≤ k) :
    ContinuousWithinAt (fun x => c.series x m) (c.patch i) x := by
  obtain ⟨u, hu, hc, C, _, hb⟩ := h.regular i x hx
  have zero : Tendsto (fun y => C * ‖y - x‖) (𝓝[c.patch i] x) (𝓝 0) := by
    have lim : Tendsto id (𝓝[c.patch i] x) (𝓝 x) := tendsto_id.mono_right nhdsWithin_le_nhds
    simpa only [id_eq, sub_self, norm_zero, mul_zero] using
      (lim.sub_const x).norm.const_mul C
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ zero
  filter_upwards [hu, self_mem_nhdsWithin] with y hyu hy
  rw [dist_eq_norm]
  exact le_of_tendsto ((h.near hy hm).tendsto.sub (h.near hx hm).tendsto).norm
    (hb.mono fun hb => jet_lip hc hb (mem_of_mem_nhdsWithin hx hu) hyu hm)

private lemma deriv_patch (hx : x ∈ c.patch i) (hm : m < k) :
    HasFDerivWithinAt (fun x => c.series x m)
      (curry E F m (c.series x (m + 1))) (c.patch i) x := by
  obtain ⟨u, hu, hc, C, hC, hb⟩ := h.regular i x hx
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have ball : Metric.ball x (ε / C) ∈ 𝓝[c.patch i] x :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (div_pos hε hC))
  filter_upwards [hu, ball, self_mem_nhdsWithin] with y hyu hd hy
  have hd' : C * ‖y - x‖ ≤ ε :=
    ((lt_div_iff₀' hC).mp (by rwa [← dist_eq_norm])).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd' (norm_nonneg _))
  have h1 := (h.near hy hm.le).tendsto.sub (h.near hx hm.le).tendsto
  have h2 := ((h.near hx (Nat.succ_le_of_lt hm)).map_nhds
    (curry E F m).continuous.continuousAt).tendsto
  have h3 := ((ContinuousLinearMap.apply ℝ _ (y - x)).continuous.tendsto _).comp h2
  exact le_of_tendsto (h1.sub h3).norm
    (hb.mono fun hb => remainder hc hC hb (mem_of_mem_nhdsWithin hx hu) hyu hm)

lemma taylor : HasFTaylorSeriesUpToOn k c.limit c.series d where
  zero_eq _ _ := rfl
  fderivWithin m hm x hx := by
    obtain ⟨i, j, hi, hj, hij⟩ := h.cover x hx
    have hm : m < k := Nat.cast_lt.mp hm
    exact ((h.deriv_patch hi hm).union (h.deriv_patch hj hm)).mono_of_mem_nhdsWithin hij
  cont m hm x hx := by
    obtain ⟨i, j, hi, hj, hij⟩ := h.cover x hx
    have hm : m ≤ k := Nat.cast_le.mp hm
    exact ((h.continuous_patch hi hm).union (h.continuous_patch hj hm)).mono_of_mem_nhdsWithin hij

lemma cd (hx : d ∈ 𝓝 x) : ContDiffAt ℝ k c.limit x :=
  h.taylor.contDiffOn.contDiffAt hx

lemma series_eq (hx : d ∈ 𝓝 x) (hm : m ≤ k) :
    c.series x m = iteratedFDeriv ℝ m c.limit x :=
  have hx' : x ∈ interior d := mem_interior_iff_mem_nhds.mpr hx
  ((h.taylor.mono interior_subset).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (Nat.cast_le.mpr hm) isOpen_interior.uniqueDiffOn hx').trans
    (iteratedFDerivWithin_of_isOpen m isOpen_interior hx')

lemma near_limit (hx : x ∈ c.patch i) : Near (𝓝 (c.limit x)) (c.f i x) :=
  ((h.near hx (Nat.zero_le k)).map_nhds
    (continuousMultilinearCurryFin0 ℝ E F).continuous.continuousAt).congr
    (.of_forall (by
      intro
      rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply]))

lemma near_jnorm_sub (hd : d ∈ 𝓝 x) (hx : x ∈ c.patch i) {y : Hy E}
    (hy : Near (𝓝[c.patch i] x) y) :
    Near (𝓝 0) (jnorm k (c.f i - c.limit) y) := by
  obtain ⟨m, hm, he⟩ := jnorm_select k (c.f i - c.limit) y
  have h1 := h.near_move hx hm hy
  rw [h.series_eq hd hm] at h1
  have cd := h.cd hd
  have hy' := hy.mono nhdsWithin_le_nhds
  have h2 := hy'.map_nhds (cd.continuousAt_iteratedFDeriv (Nat.cast_le.mpr hm))
  have hlim := (h1.tendsto.sub h2.tendsto).norm
  rw [sub_self, norm_zero] at hlim
  apply Near.congr hlim
  obtain ⟨u, hu, _, _, _, hb⟩ := h.regular i x hx
  filter_upwards [he, hb, hy.mem hu, hy'.ev (cd.eventually (below_infty k).ne)]
    with _ he hb hy hc
  rw [he, iteratedFDeriv_sub_apply ((hb y hy).1.of_le (below_infty m).le)
    (hc.of_le (Nat.cast_le.mpr hm))]

lemma near_fderiv (hd : d ∈ 𝓝 x) (hx : x ∈ c.patch i) (hk : 1 ≤ k) :
    Near (𝓝 (fderiv ℝ c.limit x)) (fderiv ℝ (c.f i) x) := by
  have eq (f : E → F) :
      continuousMultilinearCurryFin1 ℝ E F (iteratedFDeriv ℝ 1 f x) = fderiv ℝ f x := by
    apply ContinuousLinearMap.ext
    intro y
    rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    rfl
  simpa only [h.series_eq hd hk, eq] using
    (h.near hx hk).map_nhds (continuousMultilinearCurryFin1 ℝ E F).continuous.continuousAt

/-- If the limit vanishes on an open set, all derivative limits vanish
on its relative closure. -/
lemma series_zero {s : Set E} (hs : IsOpen s) (hsub : s ⊆ d)
    (hz : EqOn c.limit 0 s) (hd : x ∈ d) (hx : x ∈ closure s) (hm : m ≤ k) :
    c.series x m = 0 := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  refine tendsto_nhds_unique_of_eventuallyEq
    ((h.taylor.cont m (Nat.cast_le.mpr hm) x hd).mono hsub) tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have eq : c.limit =ᶠ[𝓝 y] 0 := (hs.eventually_mem hy).mono fun z hz' => hz hz'
  rw [h.series_eq (mem_of_superset (hs.mem_nhds hy) hsub) hm,
    (eq.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]

end Coherent
end Charts
end Ascoli

end

/-!
## Ancient shadows of slab data

A construction at the heart of the low-frequency argument. Given a smooth function
on a long cylinder over an annulus, with bounds of type weighted ℓ² in time slabs
and zero (or smaller-order) initial data, form shadows as follows:

* Translate back in time by a variable number `n` of slabs. Normalize by the time weight
  at tick `n` (and a global smallness parameter). Extend by zero into the past.
* Sum over `n` against a unit ℓ² vector (kernel). This is to detect not just concentration
  or non-decay in the sup norm, but **all** of the ℓ² mass, even diffuse.
* Pass to the (ultra)limit. For kernels supported at bounded times, or at times
  escaping to infinity, the normalized time weight is admissible, uniformly for all
  fixed (arbitrarily negative) slabs. The shadow is bounded on compact subsets in space
  on the entire half-infinite cylinder.

To handle the artificial seams at initial time in this construction, we build
the shadow slab by slab; restricted to each slab, each summand is either
included or excluded throughout. The resulting local pictures agree to
high order in the limit thanks to initial smallness.
-/

section

open SmoothBranching.Ultra Filter Set Kerr.Gauge
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Topology ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma jet_bound {m k : ℕ} (hm : m ≤ k) (f : Hy (E → F)) (z : Hy E) :
    ‖iteratedFDeriv ℝ m f z‖ ≲ jnorm k f z :=
  Bound.of_at 1 (.of_forall (by
    intro; rw [one_mul, abs_norm, abs_of_nonneg (jnorm_nonneg ..)]
    exact iteratedFDeriv_le_jnorm hm))

abbrev W := (3 : Level).weight

section Weight

variable {s t D : ℝ}

lemma W_pos (hs : 0 ≤ s) : 0 < W s := Level.weight_pos _ hs

lemma W_mono (hs : 0 ≤ s) (h : s ≤ t) : W s ≤ W t :=
  Real.rpow_le_rpow (add_nonneg zero_le_one hs) (by gcongr)
    (div_nonneg (Level.expo_nonneg 3) zero_le_two)

lemma W_le (hs : 0 ≤ s) (ht : 0 ≤ t) (hD : 1 ≤ D)
    (h : 1 + s ≤ D * (1 + t)) : W s ≤ D * W t := by
  have he : (3 : Level).expo / 2 ≤ 1 := by norm_num
  have hD' := Real.rpow_le_rpow_of_exponent_le hD he
  rw [Real.rpow_one] at hD'
  refine (Real.rpow_le_rpow (by positivity) h
    (div_nonneg (Level.expo_nonneg 3) zero_le_two)).trans ?_
  rw [Real.mul_rpow (zero_le_one.trans hD) (by positivity)]
  exact mul_le_mul_of_nonneg_right hD' (W_pos ht).le

variable {T t : Hy ℝ} {n : Hy ℕ}

lemma slab_weight (h : Ev (t ∈ slab T n)) :
    W (tick n) ≲ W t ∧ W t ≲ W (tick n) := by
  refine ⟨.of_at 1 ?_, .of_at 33 ?_⟩ <;>
    filter_upwards [h] with _ hi <;>
    have ht := (slab_subset hi).1 <;>
    simp only [one_mul, abs_of_pos (W_pos ht), abs_of_pos (W_pos (tick_nonneg n))]
  · exact W_mono (tick_nonneg n) hi.1
  · exact W_le ht (tick_nonneg n) (by norm_num)
      (by linarith only [tick_nonneg n, (mem_slab.mp hi).2.1])

end Weight

structure Stage where
  a : ℝ
  hi : a < 2
  T : Hy ℝ
  k : ℕ
  ε : Hy ℝ
  pos : Ev (0 < ε)

namespace Stage

variable (S : Stage)

def box [UIdx] (δ : ℝ) (m : ℕ) : Set (V 4) :=
  {z | z 0 ∈ slab S.T m ∧ x z ∈ Icc δ S.a}

/-- Regularity and bounds at scale `ε` with one derivative to spare. -/
structure Prepared (f : Hy (V 4 → E)) : Prop where
  smooth {δ : ℝ} (hδ : 0 < δ) :
    Ev (∀ m, ∀ z ∈ S.box δ m, ContDiffAt ℝ ∞ f z)
  budget :
    Often fun m A => ∀ δ : ℝ, 0 < δ → ∀ z : Hy (V 4), Ev (z ∈ S.box δ m) →
      jnorm (S.k + 1) f z ≲ S.ε * A / W (z 0)
  start (z : V 4) (ht : z 0 = 0) (hx : x z ∈ Ioo 0 S.a) :
    jnorm S.k f z ≺₀ S.ε

def Better (f : Hy (V 4 → E)) : Prop :=
  Often fun m A => ∀ δ : ℝ, 0 < δ → ∀ z : Hy (V 4), Ev (z ∈ S.box δ m) →
    jnorm S.k f z ≺₀ S.ε * A / W (z 0)

/-- Additional pointwise envelope near the outer end, e.g. by a negative power of `x`. -/
def Thin (f : Hy (V 4 → E)) (p : ℝ → ℝ) : Prop :=
  ∃ δ : Hy ℝ, Near (𝓝 0) δ ∧
    Often fun m A => ∀ z : Hy (V 4), Ev (z ∈ S.box δ m ∧ x z ≤ 1 / 8) →
      ‖f z‖ ≲ S.ε * A / W (z 0) * p (x z)

def scale [UIdx] (n : ℕ) : ℝ := W (tick n) / S.ε

structure Frame where
  θ : ℝ
  phase : θ ∈ Icc (0 : ℝ) 32
  K : Hy Kernel
  loc : Localized K
  supp : Ev (∀ n ∈ K.s, tick n + θ ≤ S.T)

section Translation

def shift (n : ℕ) (z : V 4) : V 4 :=
  tx (tick n) 0 + z

lemma shift_time (n : ℕ) (z : V 4) : shift n z 0 = tick n + z 0 := rfl

lemma shift_sp (n : ℕ) (z : V 4) : sp (shift n z) = sp z := by
  rw [shift, sp_add, sp_tx, zero_add]

lemma shift_x (n : ℕ) (z : V 4) : x (shift n z) = x z := by
  rw [x, shift_sp]
  rfl

lemma tick_sub {j n : ℕ} (h : j ≤ n) : tick (n - j) = tick n - tick j :=
  eq_sub_of_add_eq (by rw [← tick_add, Nat.sub_add_cancel h])

/-- Ancient slab of index `j`. -/
def beat (j : ℕ) : Set ℝ := Icc (-tick j) (-tick j + 32)

private lemma beat_cover {t : ℝ} (ht : t ≤ 32) :
    ∃ i j, t ∈ beat i ∧ t ∈ beat j ∧ beat i ∪ beat j ∈ 𝓝[Iic 32] t := by
  let j := current (32 - t)
  have lo : -tick j < t := by linarith only [lt_tick_current_succ (32 - t)]
  have hi : t ≤ -tick j + 32 := by
    linarith only [tick_current_le (sub_nonneg.mpr ht)]
  have hj := show t ∈ beat j from ⟨lo.le, hi⟩
  rcases hi.lt_or_eq with hi | hi
  · refine ⟨j, j, hj, hj, ?_⟩
    rw [union_self]
    exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds lo hi)
  rcases he : j with _ | i
  · rw [he] at lo hj
    refine ⟨0, 0, hj, hj, ?_⟩
    rw [union_self, beat, tick_zero, neg_zero, zero_add]
    rw [tick_zero, neg_zero] at lo
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds lo)) self_mem_nhdsWithin
  have seam : -tick j + 32 = -tick i := by rw [he, tick_succ]; ring
  have hi' : t < -tick i + 32 := by rw [hi, seam]; linarith only
  refine ⟨j, i, hj, ⟨(hi.trans seam).symm.le, hi'.le⟩, ?_⟩
  rw [beat, beat, seam]
  exact mem_of_superset (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds lo hi'))
    Icc_subset_Icc_union_Icc

private lemma seam {i j : ℕ} (h : i < j) {t : ℝ} (hi : t ∈ beat i) (hj : t ∈ beat j) :
    j = i + 1 ∧ t = -tick i := by
  have he := tick_mono (show i + 1 ≤ j from h)
  obtain ⟨hl, hu⟩ := And.intro hi.1 hj.2
  refine ⟨tick_strictMono.injective (le_antisymm ?_ he), ?_⟩
  · rw [tick_succ]; linarith only [hl, hu]
  · rw [tick_succ] at he; linarith only [hl, hu, he]

lemma phase_shift {j n : ℕ} {t : ℝ} (h : j ≤ n) :
    tick n + t = tick (n - j) + (t + tick j) := by
  rw [tick_sub h]; ring

lemma phase_mem {j : ℕ} {t : ℝ} (h : t ∈ beat j) :
    t + tick j ∈ Icc (0 : ℝ) 32 :=
  ⟨by linarith only [h.1], by linarith only [h.2]⟩

end Translation

namespace Frame
open SmoothBranching.Extensions

variable {S} (b : S.Frame)

def region : Set (V 4) :=
  {z | z 0 ≤ b.θ ∧ x z ∈ Ioo 0 S.a}

def patch (j : ℕ) : Set (V 4) :=
  b.region ∩ {z | z 0 ∈ beat j}

def window (j : ℕ) : Set ℝ :=
  Iic b.θ ∩ beat j

def past : Set (V 4) :=
  {z | z 0 < b.θ ∧ x z ∈ Ioo 0 S.a}

lemma open_past : IsOpen b.past :=
  (isOpen_Iio.preimage (continuous_apply _)).inter (isOpen_Ioo.preimage continuous_x)

lemma past_region : b.past ⊆ b.region := fun _ h => ⟨h.1.le, h.2⟩

lemma region_nhds {z : V 4} (hz : z ∈ b.past) : b.region ∈ 𝓝 z :=
  mem_of_superset (b.open_past.mem_nhds hz) b.past_region

lemma closure_past : b.region ⊆ closure b.past := by
  intro z hz
  rw [← tx_sp z]
  have ht : z 0 ∈ closure (Iio b.θ) := by rw [closure_Iio]; exact hz.1
  have hm : MapsTo (fun t => tx t (sp z)) (Iio b.θ) b.past := by
    intro t h
    exact ⟨h, by rw [x_tx]; exact hz.2⟩
  exact hm.closure (continuous_id.tx continuous_const) ht

lemma cover (z : V 4) (hz : z ∈ b.region) :
    ∃ i j, z ∈ b.patch i ∧ z ∈ b.patch j ∧ b.patch i ∪ b.patch j ∈ 𝓝[b.region] z := by
  obtain ⟨i, j, hi, hj, h⟩ := beat_cover (hz.1.trans b.phase.2)
  refine ⟨i, j, ⟨hz, hi⟩, ⟨hz, hj⟩, ?_⟩
  have ht : Tendsto (fun y : V 4 => y 0) (𝓝[b.region] z) (𝓝[Iic (32 : ℝ)] (z 0)) :=
    (continuous_apply _).continuousAt.continuousWithinAt.tendsto_nhdsWithin
      fun _ hy => hy.1.trans b.phase.2
  rw [patch, patch, ← inter_union_distrib_left]
  exact inter_mem self_mem_nhdsWithin (ht h)

lemma exists_patch {z : V 4} (hz : z ∈ b.region) : ∃ j, z ∈ b.patch j := by
  obtain ⟨i, _, hi, _⟩ := b.cover z hz
  exact ⟨i, hi⟩

lemma win {z : V 4} {j : ℕ} (h : z ∈ b.patch j) : z 0 ∈ b.window j := ⟨h.1.1, h.2⟩

/-- On a frame window, contributing indices correspond to earlier slabs. -/
lemma translate [UIdx] (hs : ∀ n ∈ b.K.s, tick n + b.θ ≤ S.T)
    {j : ℕ} {t : ℝ} (hw : t ∈ b.window j)
    {n : ℕ} (hn : n ∈ (b.K.after j).s) :
    tick n + t ∈ slab S.T (n - j) := by
  obtain ⟨hn, hj⟩ := Kernel.after_mem.mp hn
  refine mem_slab.mpr ⟨?_, ?_, (add_le_add_right hw.1 _).trans (hs n hn)⟩
  · rw [phase_shift hj]
    exact le_add_of_nonneg_right (phase_mem hw.2).1
  · rw [phase_shift hj]
    gcongr
    exact (phase_mem hw.2).2

section

variable {X Y : Type} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]

def observe [UIdx] (j : ℕ) (g : ℕ → X) : X :=
  (b.K.after j).corr fun n => S.scale n • g n

lemma observe_congr [UIdx] {j : ℕ} {f g : ℕ → X}
    (h : ∀ n ∈ (b.K.after j).s, f n = g n) :
    b.observe j f = b.observe j g :=
  Kernel.corr_congr _ fun n hn => by rw [h n hn]

lemma observe_lm [UIdx] (j : ℕ) (g : ℕ → X) (L : X →ₗ[ℝ] Y) :
    b.observe j (fun n => L (g n)) = L (b.observe j g) := by
  simp only [observe, ← Kernel.corr_lm, map_smul]

lemma observe_apply [UIdx] {ι : Type} (j : ℕ) (g : ℕ → ι → X) (i : ι) :
    b.observe j g i = b.observe j (fun n => g n i) := by
  simp only [observe, Kernel.corr_apply, Pi.smul_apply]

lemma observe_pair [UIdx] (j : ℕ) (f : ℕ → X) (g : ℕ → Y) :
    b.observe j (fun n => (f n, g n)) = (b.observe j f, b.observe j g) := by
  let p n := (f n, g n)
  exact Prod.ext (b.observe_lm j p (LinearMap.fst ..)).symm
    (b.observe_lm j p (LinearMap.snd ..)).symm

end

lemma observe_map [UIdx] (j : ℕ) (g : ℕ → E) (L : E →L[ℝ] F) :
    b.observe j (fun n => L (g n)) = L (b.observe j g) :=
  b.observe_lm j g L.toLinearMap

/-- Approximate shadow on patch `j`. -/
def photo [UIdx] (j : ℕ) (f : V 4 → E) (z : V 4) :=
  b.observe j fun n => f (shift n z)

lemma photo_pair [UIdx] (j : ℕ) (f : V 4 → E) (g : V 4 → F) (z : V 4) :
    b.photo j (fun y => (f y, g y)) z = (b.photo j f z, b.photo j g z) :=
  b.observe_pair ..

lemma photo_map [UIdx] (j : ℕ) (f : V 4 → E) (L : E →L[ℝ] F) (z : V 4) :
    b.photo j (fun y => L (f y)) z = L (b.photo j f z) :=
  b.observe_map ..

def charts (f : Hy (V 4 → E)) : Charts ℕ (V 4) E :=
  ⟨b.patch, fun j => b.photo j f⟩

def shadow (f : Hy (V 4 → E)) : V 4 → E := (b.charts f).limit

section Bounds

/-- An admissibility condition on slab `j` for uniform estimates. -/
def tame [UIdx] (D : ℝ) (j : ℕ) : Prop :=
  ∀ n ∈ (b.K.after j).s, W (tick n) ≤ D * W (tick (n - j))

lemma tame_exists : ∃ D : ℝ, ∀ j : ℕ, Ev (b.tame D j) := by
  rcases b.loc with ⟨m, h⟩|h
  · refine ⟨W (tick m), fun j => ?_⟩
    filter_upwards [h] with _ h n hn
    have hnm := h n (Kernel.after_mem.mp hn).1
    exact (W_mono (tick_nonneg n) (tick_mono hnm.le)).trans
      (le_mul_of_one_le_right (W_pos (tick_nonneg m)).le
        (Level.one_le_weight _ (tick_nonneg _)))
  · refine ⟨2, fun j => ?_⟩
    filter_upwards [h (j + j)] with _ h n hn
    obtain ⟨hn, hj⟩ := Kernel.after_mem.mp hn
    apply W_le (tick_nonneg n) (tick_nonneg _) (by norm_num)
    rw [tick_sub hj]
    linarith only [tick_mono (h n hn), tick_add j j]

private lemma pull {P : Hy ℕ → Hy ℝ → Prop} {j : Hy ℕ} {t : Hy ℝ} {D : ℝ}
    (hd : Ev (b.tame D j)) (hw : Ev (t ∈ b.window j)) (h : Often P) :
    Often fun n A => Ev (n ∈ (b.K.after j).s) →
      P (n - j) A ∧ Ev (tick n + t ∈ slab S.T (n - j)) ∧
        S.scale n * (S.ε * A / W (tick n + t)) ≲ A := by
  have hi : Ev (InjOn (fun n => n - j) (Ici j)) :=
    .of_forall (by intro _ n hn m hm he; rw [mem_Ici] at hn hm; dsimp at he; omega)
  majorize [often_pull h hi] with n A hp hn
  have hs := filter_all _i => b.translate ¡b.supp ¡hw ¡hn
  refine ⟨hp (hn.mono fun hn => (Kernel.after_mem.mp hn).2), hs, ?_⟩
  have hW : W (tick n) ≲ W (tick (n - j)) := by
    apply Bound.of_at D
    filter_upwards [hd, hn] with _ hd hn
    rw [abs_of_pos (W_pos (tick_nonneg n)), abs_of_pos (W_pos (tick_nonneg _))]
    exact hd n hn
  unfold scale
  ugrow [hW.trans (slab_weight hs).1, S.pos]

private lemma photo_bound {j : Hy ℕ} {z : Hy (V 4)} {D : ℝ}
    (hd : Ev (b.tame D j)) (hw : Ev (z 0 ∈ b.window j))
    {f : Hy (V 4 → E)} {r : Hy ℝ}
    (h : Often fun m A => ∀ y : Hy (V 4), Ev (y 0 ∈ slab S.T m) → Ev (x y = x z) →
      ‖f y‖ ≲ S.ε * A / W (y 0) * r) :
    ‖b.photo j f z‖ ≲ r := by
  apply corr_bound
  majorize [b.pull hd hw h] with n A hp hn
  obtain ⟨hp, hs, hW⟩ := hp hn
  specialize hp (shift n z) hs (.of_forall (shift_x ..))
  simp only [norm_smul]
  simp only [shift_time] at hp
  ugrow [hp, hW]

/-- Vanishing for residuals. -/
lemma photo_near {j : ℕ} {z : V 4} (hw : z 0 ∈ b.window j) {f : Hy (V 4 → E)}
    (h : Often fun m A => A ≲ 1 → ∀ y : Hy (V 4),
      Ev (y 0 ∈ slab S.T m) → Ev (sp y = sp z) → ‖f y‖ ≺₀ S.ε * A / W (y 0)) :
    Near (𝓝 0) (b.photo j f z) := by
  obtain ⟨_, hd⟩ := b.tame_exists
  apply corr_near
  majorize [b.pull (hd j) (.of_forall hw) h] with n A hp hn hA
  obtain ⟨hp, hs, hW⟩ := hp hn
  specialize hp hA (shift n z) hs (.of_forall (shift_sp ..))
  simp only [norm_smul]
  simp only [shift_time] at hp
  ugrow [hp, hW]

/-- From hyper-slab pointwise bounds in admissible patches
to bounds uniform over all standard slabs. -/
private lemma uniformize (p : Hy (V 4 → Prop)) (f : Hy (ℕ → V 4 → ℝ)) (g : Hy (V 4 → ℝ))
    (h : ∀ (j : Hy ℕ) (z : Hy (V 4)) (D : ℝ), Ev (b.tame D j) →
      Ev (z 0 ∈ b.window j) → Ev (p z) → f j z ≲ g z) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, Ev (∀ z : V 4, z 0 ∈ b.window j → p z →
      f j z ≤ C * |g z|) := by
  obtain ⟨D, hd⟩ := b.tame_exists
  obtain ⟨C, hC, hb⟩ := uniformizeBound
    (fun q : ℕ × V 4 => b.tame D q.1 ∧ q.2 0 ∈ b.window q.1 ∧ p q.2)
    (fun q => f q.1 q.2) (fun q => g q.2)
    (fun q hq => h q.1 q.2 D hq.left hq.right.left hq.right.right)
  refine ⟨C, hC, fun j => ?_⟩
  filter_upwards [hb, hd j] with _ hb hd z hw hp
  exact (le_abs_self _).trans (hb (j, z) ⟨hd, hw, hp⟩)

end Bounds

section Differentiation

variable {f : Hy (V 4 → E)} (hf : S.Prepared f)
include hf

lemma photo_smooth {δ : ℝ} (hδ : 0 < δ) :
    Ev (∀ j (z : V 4), z 0 ∈ b.window j → x z ∈ Icc δ S.a →
      ContDiffAt ℝ ∞ (b.photo j f) z ∧
      ∀ m, iteratedFDeriv ℝ m (b.photo j f) z = b.photo j (iteratedFDeriv ℝ m f) z) := by
  filter_upwards [hf.smooth hδ, b.supp] with _ hs hb j z hw hx
  let K := b.K.after j
  have h (n) (hn : n ∈ K.s) : ContDiffAt ℝ ∞ (fun y => f (shift n y)) z :=
    (hs (n - j) (shift n z) ⟨b.translate hb hw hn, by rw [shift_x]; exact hx⟩).comp z
      (contDiffAt_const.add contDiffAt_id)
  let c n := K.c n * S.scale n
  unfold photo
  simp only [observe, Kernel.corr, smul_smul]
  refine ⟨.sum (fun n hn => (h n hn).const_smul (c n)), fun m => ?_⟩
  have hm (n) (hn : n ∈ K.s) := (h n hn).of_le (show (m : ℕ∞ω) ≤ ∞ from
    WithTop.coe_le_coe.mpr le_top)
  rw [iteratedFDeriv_fun_sum_apply (fun n hn => (hm n hn).const_smul (c n))]
  refine Finset.sum_congr rfl fun n hn => ?_
  exact (iteratedFDeriv_const_smul_apply (hm n hn)).trans
    (congrArg (c n • ·) (iteratedFDeriv_comp_add_left ..))

lemma photo_jet {j : ℕ} {z : V 4} (hz : z ∈ b.patch j) (m : ℕ) :
    Ev (iteratedFDeriv ℝ m (b.photo j f) z = b.photo j (iteratedFDeriv ℝ m f) z) :=
  (b.photo_smooth hf hz.1.2.1).mono fun h => (h j z (b.win hz) ⟨le_rfl, hz.1.2.2.le⟩).2 m

lemma photo_fderiv {j : ℕ} {z : V 4} (hz : z ∈ b.patch j) :
    Ev (fderiv ℝ (b.photo j f) z = b.photo j (fderiv ℝ f) z) := by
  let L := (continuousMultilinearCurryFin1 ℝ (V 4) E).toContinuousLinearEquiv.toContinuousLinearMap
  have eq (g : V 4 → E) : fderiv ℝ g = fun y => L (iteratedFDeriv ℝ 1 g y) := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    change _ = continuousMultilinearCurryFin1 ℝ (V 4) E (iteratedFDeriv ℝ 1 g y) v
    rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    rfl
  filter_upwards [b.photo_jet hf hz 1] with _ he
  rw [eq, eq f, b.photo_map]
  exact congrArg L he

private lemma uniform {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, Ev (∀ z : V 4, z 0 ∈ b.window j → x z ∈ Icc δ S.a →
      jnorm (S.k + 1) (b.photo j f) z ≤ C) := by
  refine (b.uniformize
    (fun z => x z ∈ Icc δ S.a) (fun j => jnorm (S.k + 1) (b.photo j f)) (fun _ => 1) ?_).imp
    (fun C => by simp)
  intro j z D hd hw hx
  obtain ⟨m, hm, eq⟩ := jnorm_select (S.k + 1) (b.photo j f) z
  have eq' := filter_all _i => ((¡(b.photo_smooth hf hδ)) j z ¡hw ¡hx).2 m
  refine (Bound.of_ev_eq (filter_all _i => (¡eq).trans (congrArg _ ¡eq'))).trans
    (b.photo_bound hd hw ?_)
  majorize [hf.budget] with n A hn y ht he
  specialize hn δ hδ y (filter_all _i => ⟨¡ht, (¡he) ▸ ¡hx⟩)
  simp only [mul_one]
  exact (jet_bound hm f y).trans hn

private lemma agree {i j : ℕ} {z : V 4} (hij : i < j)
    (hi : z ∈ b.patch i) (hj : z ∈ b.patch j) {m : ℕ} (hm : m ≤ S.k) :
    Near (𝓝 0) (iteratedFDeriv ℝ m (b.photo i f) z -
      iteratedFDeriv ℝ m (b.photo j f) z) := by
  obtain ⟨rfl, ht⟩ := seam hij hi.2 hj.2
  have h0 := (jet_bound hm f (shift i z)).trans_little
    (hf.start (shift i z) (by rw [shift_time, ht, add_neg_cancel])
      (by rw [shift_x]; exact hi.1.2))
  have small : Near (𝓝 0) ‖S.scale i • iteratedFDeriv ℝ m f (shift i z)‖ := by
    simp only [scale, norm_smul, near_zero_iff, ← little_one_iff]
    ugrow [h0]
  refine squeeze_zero_norm' ?_ small
  filter_upwards [b.photo_jet hf hi m, b.photo_jet hf hj m] with _ ei ej
  rw [ei, ej]
  exact b.K.corr_diff_le ..

lemma coherent : (b.charts f).Coherent S.k b.region where
  cover := b.cover
  regular j z hz := by
    change z ∈ b.patch j at hz
    obtain ⟨δ, hδ, hx⟩ := exists_between hz.1.2.1
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
      (continuous_x.continuousAt.preimage_mem_nhds (Icc_mem_nhds hx hz.1.2.2))
    obtain ⟨C, hC, hu⟩ := b.uniform hf hδ
    refine ⟨Metric.ball z r ∩ {y | y 0 ∈ b.window j}, ?_, ?_, C, hC, ?_⟩
    · exact inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr))
        (mem_of_superset self_mem_nhdsWithin fun _ => b.win)
    · have hw : Convex ℝ (b.window j) := (convex_Iic _).inter (convex_Icc ..)
      exact (convex_ball ..).inter fun _ ha _ hb => hw ha hb
    · filter_upwards [hu j, b.photo_smooth hf hδ] with _ hu hs y hy
      exact ⟨(hs j y hy.2 (h hy.1)).1, hu y hy.2 (h hy.1)⟩
  agree i j z hi hj m hm := by
    rcases lt_trichotomy i j with h | rfl|h
    · exact b.agree hf h hi hj hm
    · simp only [sub_self]
      exact tendsto_const_nhds
    · have h := (b.agree hf h hj hi hm).tendsto.neg
      simp only [neg_sub, neg_zero] at h
      exact h

variable [FiniteDimensional ℝ E] {j : ℕ} {z : V 4}

lemma shadow_cd (hz : z ∈ b.past) : ContDiffAt ℝ S.k (b.shadow f) z :=
  (b.coherent hf).cd (b.region_nhds hz)

lemma near_shadow (hz : z ∈ b.patch j) : Near (𝓝 (b.shadow f z)) (b.photo j f z) :=
  (b.coherent hf).near_limit hz

lemma near_fderiv (hk : 1 ≤ S.k) (hz : z ∈ b.past) (hj : z 0 ∈ beat j) :
    Near (𝓝 (fderiv ℝ (b.shadow f) z)) (b.photo j (fderiv ℝ f) z) :=
  have hp : z ∈ b.patch j := ⟨b.past_region hz, hj⟩
  ((b.coherent hf).near_fderiv (b.region_nhds hz) hp hk).congr (b.photo_fderiv hf hp)

lemma near_jet_zero (h : EqOn (b.shadow f) 0 b.past)
    (hz : z ∈ b.patch j) {m : ℕ} (hm : m ≤ S.k) :
    Near (𝓝 0) (b.photo j (iteratedFDeriv ℝ m f) z) := by
  have lim := (b.coherent hf).near hz hm
  rw [(b.coherent hf).series_zero b.open_past b.past_region h hz.1
    (b.closure_past hz.1) hm] at lim
  exact lim.congr (b.photo_jet hf hz m)

lemma shadow_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ b.past, δ ≤ x z → jnorm S.k (b.shadow f) z ≤ C := by
  obtain ⟨C, hC, h⟩ := b.uniform hf hδ
  refine ⟨C, hC, fun z hz hx => ?_⟩
  refine jnorm_le_iff.mpr fun m hm => ?_
  obtain ⟨j, hj⟩ := b.exists_patch (b.past_region hz)
  have lim := (b.coherent hf).near hj hm
  rw [(b.coherent hf).series_eq (b.region_nhds hz) hm] at lim
  exact le_of_tendsto lim.tendsto.norm ((h j).mono fun h =>
    jnorm_le_iff.mp (h z (b.win hj) ⟨hx, hz.2.2.le⟩) m (hm.trans (Nat.le_succ _)))

lemma shadow_thin {p : ℝ → ℝ} (h : S.Thin f p) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ b.past, x z ≤ 1 / 8 → ‖b.shadow f z‖ ≤ C * |p (x z)| := by
  obtain ⟨δ, hδ, h⟩ := h
  refine (b.uniformize (fun z => x z ∈ Icc δ S.a ∧ x z ≤ 1 / 8)
    (fun j z => ‖b.photo j f z‖) (fun z => p (x z)) ?_).imp ?_
  swap
  · rintro C ⟨hC, hu⟩
    refine ⟨hC, fun z hz hx => ?_⟩
    obtain ⟨j, hj⟩ := b.exists_patch (b.past_region hz)
    refine le_of_tendsto (b.near_shadow hf hj).tendsto.norm ?_
    filter_upwards [hu j, hδ.mem (Iic_mem_nhds hz.2.1)] with _ hu hδ
    exact hu z (b.win hj) ⟨⟨hδ, hz.2.2.le⟩, hx⟩
  intro j z D hd hw hx
  apply b.photo_bound hd hw
  majorize [h] with m A hm y ht he
  have hy := he.and hx |>.mono fun h => h.1.symm ▸ h.2
  exact (hm y (filter_all _i => ⟨⟨¡ht, ¡hy.left⟩, ¡hy.right⟩)).trans
    (Bound.of_ev_eq (filter_all _i => by rw [¡he]))

end Differentiation

end Frame
end Stage

end

/-!
## The detection theorem

If every ancient shadow of `f` vanishes then weighted slab bounds for `f`
improve to little-oh, with the loss of one derivative.

The correlations force the weighted ℓ² mass to be small when testing at
any fixed spatial point and phase. Use countably many such tests. Any
varying point (after subtracting the slab shift) can be approached by test
points, along segments contained in the domain; we finish by derivative
bounds. In this way there is no loss in detection near the spatial wall
or the terminal time, even for a very short final slab.
-/

namespace Stage

open SmoothBranching.Ultra Filter Set Kerr.Gauge
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {S : Stage} {f : Hy (V 4 → E)}

section Fixed

attribute [local instance] Charts.finite

private lemma support (T θ : ℝ) :
    ∃ s : Finset ℕ, ∀ n, n ∈ s ↔ tick n + θ ≤ T := by
  refine ⟨(Finset.range (current (T - θ) + 1)).filter (fun n => tick n + θ ≤ T), fun n => ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact and_iff_right_of_imp fun h => tick_strictMono.lt_iff_lt.mp (by
    rw [tick_succ]; exact (le_sub_iff_add_le.mpr h).trans_lt (lt_tick_current_succ _))

private lemma detect (hf : S.Prepared f)
    (h : ∀ b : S.Frame, EqOn (b.shadow f) 0 b.past)
    {z : V 4} (ht : z 0 ∈ Icc (0 : ℝ) 32) (hx : x z ∈ Ioo 0 S.a)
    {m : ℕ} (hm : m ≤ S.k) :
    Often fun n A => Ev (tick n + z 0 ≤ S.T) →
      ‖iteratedFDeriv ℝ m f (shift n z)‖ ≺₀ S.ε * A / W (tick n) := by
  obtain ⟨s, hs⟩ := ev_exists.mp (.of_forall (support S.T (z 0)))
  have hb : Often fun n A => Ev (n ∈ s) →
      ‖S.scale n • iteratedFDeriv ℝ m f (shift n z)‖ ≺₀ A := by
    refine major_of_corr (f := fun n => S.scale n • iteratedFDeriv ℝ m f (shift n z)) ?_
    intro K hK hl
    let b : S.Frame := ⟨z 0, ht, K, hl, filter_all _i => fun n hn => ((¡hs) n).mp ((¡hK) hn)⟩
    have hz : z ∈ b.patch 0 :=
      ⟨⟨le_rfl, hx⟩, by simpa only [beat, tick_zero, neg_zero, zero_add, mem_ofPred_eq] using ht⟩
    simpa only [Frame.photo, Frame.observe, Kernel.after_zero] using
      b.near_jet_zero hf (h b) hz hm
  majorize [hb] with n A hn ht
  specialize hn (filter_all _i => ((¡hs) n).mpr ¡ht)
  have hp : Ev (0 < W (tick n)) := .of_forall (W_pos (tick_nonneg _))
  simp only [scale, norm_smul] at hn
  ugrow [hn, hp, S.pos]

end Fixed

section Geometry
open SmoothBranching.Ultra.Extensions

open TopologicalSpace

variable {δ ρ : ℝ}

private lemma earlier {t : Hy ℝ} (ht : Ev (t ∈ Icc (0 : ℝ) 32)) (hρ : 0 < ρ) :
    ∃ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) 32 ∧ Ev (q ≤ t ∧ dist t q < ρ) := by
  obtain ⟨u, hu, h⟩ := isCompact_Icc.exists_near ht
  rcases hu.1.eq_or_lt with rfl | hu0
  · refine ⟨0, by norm_num, ?_⟩
    filter_upwards [ht, h.mem (Metric.ball_mem_nhds 0 hρ)] with _ ht h
    rw [Rat.cast_zero]
    exact ⟨ht.1, h⟩
  · obtain ⟨q, hq, hqu⟩ := exists_rat_btwn (max_lt hu0 (sub_lt_self u hρ))
    obtain ⟨hq0, hq⟩ := max_lt_iff.mp hq
    refine ⟨q, ⟨hq0.le, hqu.le.trans hu.2⟩, ?_⟩
    filter_upwards [h.mem (Ico_mem_nhds hqu (sub_lt_iff_lt_add.mp hq))] with _ h
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h.1)]
    exact ⟨h.1, sub_lt_iff_lt_add'.mpr h.2⟩

private lemma outward {r s s' : ℝ} (hr : 0 < r) (hs : s < s')
    {u : Hy (V 3)} (hu : Ev (rad u ∈ Icc r s)) (hρ : 0 < ρ) :
    ∃ k : ℕ,
      let v := denseSeq (V 3) k
      rad v ∈ Ioo r s' ∧ Ev (r ≤ dir u ⬝ᵥ v ∧ dist u v < ρ) := by
  have hc := (isCompact_rad_le (n := 3) s).of_isClosed_subset
    (isClosed_Icc (a := r) (b := s) |>.preimage continuous_rad) (fun _ h => h.2)
  obtain ⟨w, hw, h⟩ := hc.exists_near (x := u) hu
  have hw0 := rad_pos_iff.mp (hr.trans_le hw.1)
  have hn := rad_dir hw0
  let U := rad ⁻¹' Ioo r s' ∩ {v | r < dir w ⬝ᵥ v} ∩ Metric.ball w ρ
  have ho : IsOpen U :=
    ((isOpen_Ioo.preimage continuous_rad).inter
      (isOpen_Ioi.preimage (continuous_const.dotProduct continuous_id))).inter Metric.isOpen_ball
  have hne : U.Nonempty := by
    obtain ⟨t, ht, ht'⟩ := exists_between (lt_min (hw.2.trans_lt hs) (lt_add_of_pos_right _ hρ))
    obtain ⟨hts, htρ⟩ := lt_min_iff.mp ht'
    have hrt := hw.1.trans_lt ht
    refine ⟨t • dir w, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_preimage, rad_smul, hn, mul_one, abs_of_pos (hr.trans hrt)]
      exact ⟨hrt, hts⟩
    · rwa [mem_ofPred, dotProduct_smul, rad_eq_one.mp hn, smul_eq_mul, mul_one]
    · rw [Metric.mem_ball, dist_eq_norm]
      nth_rw 2 [← rad_smul_dir w]
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht)]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr ht.le)
        ((norm_le_rad _).trans_eq hn)).trans_lt (sub_lt_iff_lt_add'.mpr htρ)
  obtain ⟨k, ⟨hk, hd⟩, hb⟩ := (denseRange_denseSeq _).exists_mem_open ho hne
  have ht := (h.map_nhds (differentiableAt_dir hw0).continuousAt).map_nhds
    (continuous_id.dotProduct (continuous_const (y := denseSeq (V 3) k))).continuousAt
  exact ⟨k, hk, (ht.mem (Ici_mem_nhds hd)).and
    (h.mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball'.mpr hb)))⟩

private lemma blend {r s a b : ℝ} {u v : V 3} (hr : 0 < r)
    (hu : rad u ∈ Icc r s) (hv : rad v ≤ s) (hd : r ≤ dir u ⬝ᵥ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = 1) :
    rad (a • u + b • v) ∈ Icc r s := by
  constructor
  · have hn := rad_dir (rad_pos_iff.mp (hr.trans_le hu.1))
    have eq : dir u ⬝ᵥ u = rad u := by
      nth_rw 2 [← rad_smul_dir u]
      rw [dotProduct_smul, rad_eq_one.mp hn, smul_eq_mul, mul_one]
    have h := dotProduct_le (dir u) (a • u + b • v)
    rw [hn, one_mul, dotProduct_add, dotProduct_smul, dotProduct_smul, eq] at h
    exact le_trans (convex_Ici r hu.1 hd ha hb he) h
  · refine (rad_add_le ..).trans ?_
    rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact convex_Iic s hu.2 hv ha hb he

private def tests (S : Stage) : Set (V 4) :=
  range (fun p : ℚ × ℕ => tx (p.1 : ℝ) (denseSeq (V 3) p.2)) ∩
    {y | y 0 ∈ Icc (0 : ℝ) 32 ∧ x y ∈ Ioo 0 S.a}

private lemma rad_iff {z : V 4} :
    rad (sp z) ∈ Icc (2 - S.a) (2 - δ) ↔ x z ∈ Icc δ S.a := by
  rw [← two_sub_x, mem_Icc, mem_Icc, sub_le_sub_iff_left, sub_le_sub_iff_left, and_comm]

private lemma approximate (hδ : 0 < δ) {n : Hy ℕ} {z : Hy (V 4)}
    (hz : Ev (z ∈ S.box δ n)) (hρ : 0 < ρ) :
    ∃ y ∈ tests S, Ev (tick n + y 0 ≤ S.T ∧ ‖z - shift n y‖ ≤ ρ ∧
      segment ℝ z (shift n y) ⊆ S.box (δ / 2) n) := by
  obtain ⟨q, hq, he⟩ := earlier (t := z 0 - tick n) (hz.mono fun hz =>
    ⟨sub_nonneg.mpr hz.1.1, sub_le_iff_le_add'.mpr (mem_slab.mp hz.1).2.1⟩) hρ
  have hr := sub_pos.mpr S.hi
  have hs : 2 - δ < 2 - δ / 2 := by linarith only [hδ]
  obtain ⟨k, hk, hv⟩ := outward hr hs (u := sp z) (hz.mono fun hz => rad_iff.mpr hz.2) hρ
  let v := denseSeq (V 3) k
  let y := tx (q : ℝ) v
  change rad v ∈ _ at hk
  have hx : x y ∈ Ioo 0 S.a := by
    rw [x_tx]; constructor <;> linarith only [hk.1, hk.2, hδ]
  refine ⟨y, ⟨⟨(q, k), rfl⟩, hq, hx⟩, ?_⟩
  filter_upwards [hz, he, hv] with _ hz he hv
  have ht : shift n y 0 ∈ slab S.T n :=
    ⟨le_add_of_nonneg_right hq.1, (le_sub_iff_add_le'.mp he.1).trans hz.1.2⟩
  refine ⟨(slab_subset ht).2, ?_, ?_⟩
  · rw [show shift n y = tx (tick n + q) v by rw [shift, ← tx_add, zero_add]]
    rw [← dist_eq_norm, ← tx_sp z, dist_tx]
    refine max_le ?_ hv.2.le
    rw [← dist_sub_right _ _ (tick n), add_sub_cancel_left]
    exact he.2.le
  · rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨convex_Icc _ _ hz.1 ht ha hb hab, rad_iff.mp ?_⟩
    rw [sp_add, sp_smul, sp_smul, shift_sp, sp_tx]
    exact blend hr ((Icc_subset_Icc le_rfl hs.le) (rad_iff.mpr hz.2)) hk.2.le hv.1 ha hb hab

end Geometry

theorem Prepared.better_of_zero (hf : S.Prepared f)
    (h : ∀ b : S.Frame, EqOn (b.shadow f) 0 b.past) :
    S.Better f := by
  have : (tests S).Countable := (countable_range _).mono inter_subset_left
  have := this.to_subtype
  have hall := Major.all fun y : tests S => Major.all fun m : ↥(Iic S.k) =>
    detect hf h y.property.2.1 y.property.2.2 m.property
  unfold Better
  majorize [hf.budget, hall] with n A hb ha δ hδ z hz
  let r : Hy ℝ := S.ε * A / W (tick n)
  obtain ⟨m, hm, he⟩ := jnorm_select S.k f z
  suffices ‖iteratedFDeriv ℝ m f z‖ ≺₀ r by
    refine (Bound.of_ev_eq he).trans_little ?_
    have hp := hz.left.mono fun hz => W_pos (slab_subset hz).1
    unfold r at this
    ugrow [this, hp, (slab_weight hz.left).2]
  obtain ⟨C, hC, hb⟩ := uniformizeBound (fun y => y ∈ S.box (δ / 2) n)
    (jnorm (S.k + 1) f) (fun _ => r) (fun y hy => by
      unfold r
      have hp : Ev (0 < W (tick n)) := .of_forall (W_pos (tick_nonneg _))
      ugrow [hb _ (half_pos hδ) y hy, hp, (slab_weight hy.left).1])
  intro η hη
  obtain ⟨y, hy, hseg⟩ := approximate hδ hz (div_pos (half_pos hη) hC)
  have ht : Ev (|‖iteratedFDeriv ℝ m f (shift n y)‖| ≤ η / 2 * |r|) :=
    ha ⟨y, hy⟩ ⟨m, hm⟩ hseg.left (half_pos hη)
  filter_upwards [hb, hf.smooth (half_pos hδ), hseg, ht] with _ hb hs hseg ht
  rw [abs_norm] at ht ⊢
  have lip := Charts.jet_lip (convex_segment z (shift n y)) (fun w hw =>
    have hw' := hseg.2.2 hw
    ⟨hs n w hw', (le_abs_self _).trans (hb w hw')⟩)
    (right_mem_segment ..) (left_mem_segment ..) hm
  rw [mul_right_comm] at lip
  have hl := lip.trans (mul_le_mul_of_nonneg_right
    ((le_div_iff₀' hC).mp hseg.2.1) (abs_nonneg _))
  exact (norm_le_norm_sub_add ..).trans
    ((add_le_add hl ht).trans_eq (by rw [← add_mul, add_halves]))

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Extract
