module

public import OAI.NumberTheory.Langlands.Explicit.Atomic
public import OAI.NumberTheory.Langlands.Explicit.Recurrence
public import OAI.NumberTheory.Langlands.Explicit.Diffuse
public import OAI.NumberTheory.Langlands.EulerAnalytic
import OAI.NumberTheory.Langlands.Explicit.Uniqueness
import OAI.NumberTheory.Langlands.PrimeCoeff
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Variant of recurrence formulated with vague limits

Complex Radon measures on ℝ encoded as locally bounded functionals on C_c;
absence of atoms as smallness of variation on some open neighborhood.
-/

@[expose] public section
noncomputable section

open Function Filter Set
open scoped Topology ContDiff

namespace OAI.NumberTheory.Langlands.Explicit

/-- Complex Radon measure as locally bounded functional, as usual understood only
on continuous compactly supported tests. -/
structure RadonFunctional (L : (ℝ → ℂ) → ℂ) : Prop where
  sub {f g} : Continuous f → HasCompactSupport f → Continuous g → HasCompactSupport g →
    L (fun x ↦ f x - g x) = L f - L g
  mul {f} (c : ℂ) : Continuous f → HasCompactSupport f → L (fun x ↦ c * f x) = c * L f
  bound (r : ℝ) : 0 < r → ∃ C : ℝ, ∀ f : ℝ → ℂ, Continuous f →
    support f ⊆ Metric.closedBall 0 r → (∀ x, ‖f x‖ ≤ 1) → ‖L f‖ ≤ C

def VagueDiffuse (α : ℝ → ℂ) : Prop :=
  ∀ y : ℕ → ℝ, Tendsto y atTop atTop →
    ∀ L, RadonFunctional L →
      (∀ f, Continuous f → HasCompactSupport f →
        Tendsto (fun n ↦ ∑' x, α x * f (x-y n)) atTop (𝓝 (L f))) →
      ∀ x ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
        ∀ f, Continuous f → tsupport f ⊆ Metric.ball x r →
          (∀ t, ‖f t‖ ≤ 1) → ‖L f‖ < ε

def AtomicTail (α : ℝ → ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C, ∀ᶠ y in atTop, atomicMass α (Metric.closedBall y r) ≤ C

namespace VagueDiffuse

private def A (α f : ℝ → ℂ) (y : ℝ) := atomic α (fun x ↦ f (x-y))

variable {α f g : ℝ → ℂ} (hl : AtomicLocal α) (ht : AtomicTail α)

private lemma supp {r : ℝ} (hs : support f ⊆ Metric.closedBall 0 r) (y : ℝ) :
    support (fun x ↦ f (x-y)) ⊆ Metric.closedBall y r := by
  intro x hx
  simpa [Metric.mem_closedBall,dist_eq_norm] using hs (show x-y ∈ support f from hx)

private lemma radius (hf : HasCompactSupport f) :
    ∃ r : ℝ, 0 < r ∧ support f ⊆ Metric.closedBall 0 r := by
  obtain ⟨r,hr⟩ := hf.isBounded.subset_closedBall (0:ℝ)
  exact ⟨max r 1,by positivity,(subset_tsupport _).trans
    (hr.trans (Metric.closedBall_subset_closedBall (le_max_left ..)))⟩

include hl

private lemma summable (hf : Continuous f) (hc : HasCompactSupport f) :
    ∀ᶠ y in atTop, Summable (fun x ↦ α x * f (x-y)) := by
  obtain ⟨r,-,hr⟩ := radius hc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  exact (hl.closedBall r).mono fun y hy ↦ summable_atomic hy (supp hr y) (fun _ ↦ hC _)

include ht

private lemma cauchy {y : ℕ → ℝ} (hy : Tendsto y atTop atTop)
    {L : (ℝ → ℂ) → ℂ} (hL : ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun n ↦ A α f (y n)) atTop (𝓝 (L f)))
    (hf : Continuous f) (hc : HasCompactSupport f) :
    CauchySeq (fun n ↦ A α f (y n)) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨r,hr,hs⟩ := radius hc
  obtain ⟨C,hC⟩ := ht r hr
  have he : 0 < ε/4 := by positivity
  let D := max C 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right ..)
  obtain ⟨g,hg,ha,hs'⟩ := hf.exists_contDiff_approx ⊤ continuous_const
    (fun _ ↦ div_pos he hD)
  have hc' : HasCompactSupport g :=
    hc.of_isClosed_subset (isClosed_tsupport g) (closure_mono hs')
  have e : ∀ᶠ n in atTop, dist (A α f (y n)) (L g) < ε/2 := by
    filter_upwards [hy.eventually hC, hy.eventually (hl.closedBall r),
      hy.eventually (summable hl hf hc), hy.eventually (summable hl hg.continuous hc'),
      Metric.tendsto_nhds.mp (hL g hg hc') _ he] with n hn hi h1 h2 ht
    rw [show ε/2=ε/4+ε/4 by ring]
    refine (dist_triangle _ _ _).trans_lt (add_lt_add_of_le_of_lt ?_ ht)
    rw [dist_eq_norm,A,A,atomic_sub h1 h2]
    refine (norm_atomic (C := ε/4/D) hi
      ((support_sub ..).trans (union_subset (supp hs _) (supp (hs'.trans hs) _)))
      (fun x ↦ by rw [← dist_eq_norm,dist_comm]; exact (ha _).le)).trans ?_
    exact (mul_le_mul_of_nonneg_right (hn.trans (le_max_left ..))
      (div_pos he hD).le).trans_eq (mul_div_cancel₀ _ hD.ne')
  obtain ⟨N,hN⟩ := eventually_atTop.mp e
  exact ⟨N, fun n hn ↦ (dist_triangle_right _ _ _).trans_lt
    ((add_lt_add (hN n hn) (hN N le_rfl)).trans_eq (add_halves ε))⟩

private lemma radon {y : ℕ → ℝ} (hy : Tendsto y atTop atTop)
    {L : (ℝ → ℂ) → ℂ} (hL : ∀ f, Continuous f → HasCompactSupport f →
      Tendsto (fun n ↦ A α f (y n)) atTop (𝓝 (L f))) : RadonFunctional L where
  sub {f g} hf hc hg hd := by
    refine tendsto_nhds_unique (hL _ (hf.sub hg) (hc.sub hd))
      (((hL _ hf hc).sub (hL _ hg hd)).congr' ?_)
    filter_upwards [hy.eventually (summable hl hf hc),hy.eventually (summable hl hg hd)]
      with n h1 h2 using atomic_sub h1 h2
  mul {f} c hf hc := by
    refine tendsto_nhds_unique (hL _ (continuous_const.mul hf) hc.mul_left)
      (((hL _ hf hc).const_mul c).congr ?_)
    intro
    simp [A,atomic,mul_left_comm _ c,tsum_mul_left]
  bound r hr := by
    obtain ⟨C,hC⟩ := ht r hr
    refine ⟨C*1,fun f hf hs hb ↦ ?_⟩
    have hc : HasCompactSupport f := (isCompact_closedBall ..).of_isClosed_subset
      (isClosed_tsupport f) (closure_minimal hs Metric.isClosed_closedBall)
    refine le_of_tendsto (hL _ hf hc).norm ?_
    filter_upwards [hy.eventually hC,hy.eventually (hl.closedBall r)] with n hn hi
    exact (norm_atomic hi (supp hs (y n)) (fun _ ↦ hb _)).trans
      (mul_le_mul_of_nonneg_right hn zero_le_one)

lemma diffuseLimits (h : VagueDiffuse α) : DiffuseLimits α := by
  intro y hy L hL x f hd hb hs
  let M := fun f ↦ limUnder atTop (fun n ↦ A α f (y n))
  have hM (f) (hf : Continuous f) (hc : HasCompactSupport f) :
      Tendsto (fun n ↦ A α f (y n)) atTop (𝓝 (M f)) := by
    obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (cauchy hl ht hy hL hf hc)
    rwa [show M f = z from hz.limUnder_eq]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r,hr,he⟩ := h y hy M (radon hl ht hy hM) hM x ε hε
  filter_upwards [hs r hr] with n hn
  have hc : HasCompactSupport (f n) := (isCompact_closedBall ..).of_isClosed_subset
    (isClosed_tsupport _) (hn.trans Metric.ball_subset_closedBall)
  rw [dist_zero_right,tendsto_nhds_unique (hL _ (hd n) hc) (hM _ (hd n).continuous hc)]
  exact he _ (hd n).continuous hn (hb n)

end VagueDiffuse

/-- P1 recurrence with vague limits tested on continuous functions and analytic
hypotheses given via a meromorphic completion. -/
theorem recurrence_vague {E : (ℝ → ℂ) → ℂ} {D : ExplicitData} {L Λ : MerUnits}
    (hs : IsSpectral E) (ha : D.HasCompletion L Λ)
    {α : ℝ → ℂ} (hl : AtomicLocal α) (ht : AtomicTail α) (hv : VagueDiffuse α)
    (hd : Diffuse (fun f ↦ D.trace f - E f - atomic α f))
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : D.trace f = E f := by
  let := recurrence
  exact (Recurrence.eq (α := α) hs ha.isAnalytic
    ⟨hl,ht,hv.diffuseLimits hl ht,hd⟩).1 f hf hc

/-- P1 prime-specific corollary, including the case coefficients are specified only via
a decomposition of the distributions on positive times. -/
theorem recurrence_primes {E : (ℝ → ℂ) → ℂ} {D : ExplicitData} {L Λ : MerUnits}
    (hs : IsSpectral E) (ha : D.HasCompletion L Λ)
    (hμ : ∀ μ ∈ D.pos + D.neg, -(1/2) < μ.re)
    {a b : Nat.Primes × ℕ+ → ℂ}
    (hD : HasPrimeCoeffs D.trace a) (hE : HasPrimeCoeffs E b)
    (ha' : BddCoeffs a) (hb : BddCoeffs b)
    (hd : Summable (fun p ↦ primeWeight (p,1) * (b (p,1) - a (p,1))))
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : D.trace f = E f := by
  let := uniqueness
  obtain rfl := hD.unique (D.hasPrimeCoeffs hμ)
  exact ((Uniqueness.compare hs hE hb ha.isAnalytic hμ ha' hd).1 f hf hc).symm

end OAI.NumberTheory.Langlands.Explicit
