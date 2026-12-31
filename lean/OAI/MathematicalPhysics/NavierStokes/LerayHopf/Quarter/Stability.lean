module

public import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Common
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.SobolevComparison
import OAI.Analysis.Volterra.PowerWeights


open OAI.Analysis OAI.Analysis.Fourier.WeightedSobolev HeatKernel
open VectorCalculus Volterra
open OAI.MathematicalPhysics.NavierStokes.BoundedMild
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set _root_.MeasureTheory Filter
open scoped Topology

namespace LerayHopf.Quarter
open scoped FastVector FastLp FastSob

open Volterra (Vanishes QuadraticBound)
open Mixed

local notation "X∞" => Leb ⊤ R3
local notation "p" => (1 / 4 : ℝ)

variable {ν T A t : ℝ} {f g : X∞}

/-- Cost of initial velocity. -/
def cost (ν : ℝ) (f : X∞) : ℝ := Volterra.gauge p 1 (free ν ⊤ ⊤ f)

lemma p_pos : 0 < p := by norm_num

lemma vanishes_free (hν : 0 < ν) (f : X∞) (T) :
    Vanishes p T (free ν ⊤ ⊤ f) :=
  (BoundedMild.free_traj hν f T).vanishes p_pos

lemma cost_add (hν : 0 < ν) (f g : X∞) :
    cost ν (f + g) ≤ cost ν f + cost ν g :=
  (vanishes_free hν f 1).gauge_add_of_eq (vanishes_free hν g 1)
    (fun t _ => map_add (heatLp ⊤ ⊤ (ν * t)) f g)

lemma cost_near (hν : 0 < ν)
    (hc : cost ν g ≤ A) (hd : cost ν (f - g) ≤ 1) :
    cost ν f ≤ A + 1 := by
  rw [← add_sub_cancel g f]
  exact (cost_add hν _ _).trans (add_le_add hc hd)

lemma cost_le (hν : 0 < ν) (q : ENNReal) [Fact (1 ≤ q)] (h : -heatGain 3 q ⊤ ≤ p) :
    ∃ C > (0 : ℝ), ∀ {f : X∞} {b : Leb q R3}, f =ᵐ[volume] b → cost ν f ≤ C * ‖b‖ := by
  obtain ⟨C, hC, hc⟩ := free_le hν (show q ≤ ⊤ from le_top)
  refine ⟨C, hC, fun {f b} e => Volterra.gauge_le (mul_nonneg hC.le (norm_nonneg _))
    fun t ht => ?_⟩
  rw [Lp.ext (free_ae hν le_rfl le_top e ht.1)]
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 h)
    (norm_nonneg _)).trans (hc b t ht.1)

lemma cost_top (hν : 0 < ν) : ∃ C > (0 : ℝ), ∀ f, cost ν f ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hc⟩ := cost_le hν ⊤ (by rw [heatGain_self, neg_zero]; exact p_pos.le)
  exact ⟨C, hC, fun _ => hc .rfl⟩

lemma cost_six (hν : 0 < ν) :
    ∃ C > (0 : ℝ), ∀ {f : X∞} {b : Leb 6 R3}, f =ᵐ[volume] b → cost ν f ≤ C * ‖b‖ :=
  cost_le hν 6 (by norm_num [heatGain])

/-! ## Weighted fixed point through a uniform short time -/

def term (ν : ℝ) (u : ℝ → X∞) :=
  Volterra.duhamel 0 (BoundedMild.kernel ν) (fun s => BoundedMild.flux s (u s))

lemma quadratic (hν : 0 < ν) :
    ∃ C > 0, ∀ T, QuadraticBound p 0 (term ν) C T := by
  obtain ⟨_, k⟩ := BoundedMild.kernelOn hν
  exact Volterra.quadratic k (outerLp ⊤ ⊤ ⊤ ℝ) (by norm_num) (by norm_num)

/-- Weighted estimates available through time T at cost A. -/
structure Short (ν A T : ℝ) : Prop where
  life {f : X∞} (h : cost ν f ≤ A) : T < BoundedMild.lifespan ν f
  bound {f : X∞} (h : cost ν f ≤ A) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    t ^ p * ‖BoundedMild.solution ν f t‖ ≤ 2 * A
  lip {f g : X∞} (hf : cost ν f ≤ A) (hg : cost ν g ≤ A) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    t ^ p * ‖BoundedMild.solution ν f t - BoundedMild.solution ν g t‖ ≤ 2 * cost ν (f - g)

/-- Any weighted fixed point upgrades to a genuinely bounded solution
by applying the Picard map once, using weight zero for the output. -/
lemma upgrade (hν : 0 < ν) {u : ℝ → X∞}
    (hv : Vanishes 0 T (term ν u))
    (hu : EqOn u (Volterra.pic 0 (BoundedMild.kernel ν) BoundedMild.flux
      (BoundedMild.free ν f) u) (Ioc 0 T)) :
    T < BoundedMild.lifespan ν f ∧ EqOn u (BoundedMild.solution ν f) (Ioc 0 T) := by
  let v := Volterra.pic 0 (BoundedMild.kernel ν) BoundedMild.flux (BoundedMild.free ν f) u
  have mild : BoundedMild.Solves ν f T v :=
    ⟨(BoundedMild.free_traj hν f T).add (.of_continuousOn (hv.ends (Volterra.duhamel_self ..))),
      fun _ ht => Volterra.pic_congr (hu.mono Ioo_subset_Ioc_self) ht⟩
  obtain ⟨hl, e⟩ := BoundedMild.maximal hν mild
  exact ⟨hl, hu.trans (e.mono Ioc_subset_Icc_self)⟩

lemma short (hν : 0 < ν) (A : ℝ) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), Short ν A T := by
  obtain ⟨C, -, hC⟩ := quadratic hν
  have lim : Tendsto (fun T => T ^ p * C * (2 * A)) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using ((Volterra.weight_lim p_pos).mul_const C).mul_const (2 * A)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
    (lim.mono_left nhdsWithin_le_nhds).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with T hT small
  -- Relax to output weight p to gain T^p; solve on a ball of radius 2A.
  have q := (hC T).relax p_pos.le hT.1.le
  rw [sub_zero] at q
  have solve f (hf : cost ν f ≤ A) :=
    q.exists_solution small hT.1.le (vanishes_free hν f T)
      (((vanishes_free hν f 1).gauge_mono hT.2).trans (by rwa [mul_div_cancel_left₀ _ two_ne_zero]))
  choose u vanU boundU eqU using solve
  have upgradeU f hf := upgrade hν ((hC T).vanishes (vanU f hf)) (eqU f hf)
  refine ⟨fun hf => (upgradeU _ hf).1, ?_, ?_⟩
  · intro f hf t ht
    rw [← (upgradeU f hf).2 ht]
    exact ((vanU f hf).bound ht).trans (boundU f hf)
  · intro f g hf hg t ht
    rw [← (upgradeU f hf).2 ht, ← (upgradeU g hg).2 ht]
    refine (((vanU f hf).sub (vanU g hg)).bound ht).trans ?_
    refine (q.compare small ((vanishes_free hν ..).sub (vanishes_free hν ..))
      (vanU f hf) (vanU g hg)
      (boundU f hf) (boundU g hg) (eqU f hf) (eqU g hg)).trans ?_
    rw [← free_sub]
    exact mul_le_mul_of_nonneg_left ((vanishes_free hν _ 1).gauge_mono hT.2) zero_le_two

/-! ## Consequences for strong solutions -/

namespace Short

variable (h : Short ν A T) (hν : 0 < ν)
variable {φ : H3} (hφ : cost ν (toSup φ) ≤ A)
include h hν hφ

lemma life3 : T < SobolevSolution.lifespan ν 1 φ :=
  (h.life hφ).trans_eq (BoundedMild.lifespan_toLp (SobolevSolution.good_polynomial (by decide)) hν φ)

lemma sol3 (ht : t ∈ Ioc 0 T) :
    BoundedMild.solution ν (toSup φ) t = toSup (SobolevSolution.solution ν 1 φ t) :=
  BoundedMild.solution_toLp (SobolevSolution.good_polynomial (by decide)) hν ht.1.le
    ((EReal.coe_le_coe_iff.mpr ht.2).trans_lt (h.life3 hν hφ))

lemma discounted : Discounted (SobolevSolution.solution ν 1 φ) T (2 * A) := by
  intro t ht
  rw [← h.sol3 hν hφ ht]
  exact h.bound hφ ht

end Short

lemma six_rep (φ : H3) : toSix φ =ᵐ[volume] φ :=
  HartleySpace.toLp_ae (by decide) (by norm_num) φ

lemma cost_strong (hν : 0 < ν) :
    ∃ C > 0, ∀ φ, cost ν (toSup φ) ≤ C * ‖toSix φ‖ := by
  obtain ⟨C, hC, hc⟩ := cost_six hν
  exact ⟨C, hC, fun φ => hc ((sup_rep φ).trans (six_rep φ).symm)⟩

lemma cost_small (hν : 0 < ν) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ {a b}, ‖toSup a‖ ≤ δ → ‖toSix b‖ ≤ δ → cost ν (toSup (a + b)) ≤ η := by
  obtain ⟨C, hC, hc⟩ := cost_top hν
  obtain ⟨D, hD, hd⟩ := cost_strong hν
  refine ⟨η / (C + D), by positivity, fun {a b} ha hb => ?_⟩
  rw [toSup.map_add]
  refine (cost_add hν ..).trans ((add_le_add (hc _) (hd _)).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left ha hC.le)
    (mul_le_mul_of_nonneg_left hb hD.le)).trans ?_
  rw [← add_mul, mul_div_cancel₀ _ (add_pos hC hD).ne']

lemma near (hν : 0 < ν) (φ : H3) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖toSup (SobolevSolution.solution ν 1 φ t) - toSup φ‖ ≤ ε := by
  have h := lwp hν 1
  obtain ⟨T, hT, hl⟩ := EReal.exists_between_coe_real (h.lifespan_pos φ)
  have hp := EReal.coe_lt_coe_iff.mp hT
  have c := h.continuous hl 0 (left_mem_Icc.mpr hp.le)
  replace c := (c.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hp)).tendsto
  rw [h.solution_zero] at c
  filter_upwards [((toSup.continuous.tendsto _).comp c).eventually
    (Metric.closedBall_mem_nhds _ hε)] with t ht
  rw [← dist_eq_norm]
  exact ht

public theorem dwell {ν : ℝ} (hν : 0 < ν) (M : ℝ) :
    ∃ T > (0 : ℝ), ∀ g : H3, ‖toH1 g‖ ≤ M → T < SobolevSolution.lifespan ν 1 g := by
  obtain ⟨C, hC, hc⟩ := cost_strong hν
  obtain ⟨D, hD, hd⟩ := sobolev
  obtain ⟨T, hT, h⟩ := (eventually_mem_nhdsWithin.and (short hν (C * (D * M)))).exists
  refine ⟨T, hT, fun g hg => h.life3 hν ((hc g).trans ?_)⟩
  exact mul_le_mul_of_nonneg_left ((hd g).trans
    (mul_le_mul_of_nonneg_left ((gradNorm_le _).trans hg) hD.le)) hC.le

public theorem entry (φ : H3) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ∈ Ioc 0 ε, ∃ M, ∃ δ > 0, ∀ {g a b : H3}, g - φ = a + b →
      ‖toSup a‖ ≤ δ → ‖toSix b‖ ≤ δ →
        T < SobolevSolution.lifespan 1 1 g ∧ Discounted (SobolevSolution.solution 1 1 g) T M ∧
        ∀ t ∈ Icc (T / 2) T, ‖toSup (SobolevSolution.solution 1 1 g t - φ)‖ ≤ ε := by
  have hν : (0 : ℝ) < 1 := zero_lt_one
  -- Choose T first by persistence with cost A and by continuity at zero.
  let A := cost 1 (toSup φ) + 1
  have ha : cost 1 (toSup φ) ≤ A := le_add_of_nonneg_right hν.le
  obtain ⟨T, hT, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((short hν A).and ((near hν φ (half_pos hε)).and (Ioc_mem_nhdsGT hε)))
  change 0 < T at hT
  obtain ⟨s, -, he⟩ := h (right_mem_Ioc.mpr hT)
  -- Allow cost η of perturbation: absorbs the inverse weight on [T/2,T].
  let η := min (1 : ℝ) ((T / 2) ^ p * (ε / 2) / 2)
  obtain ⟨δ, hδ, small⟩ := cost_small hν (show 0 < η by unfold η; positivity)
  refine ⟨T, he, 2 * A, δ, hδ, ?_⟩
  intro g a b e h₁ h₂
  have hd := small h₁ h₂
  rw [← e, toSup.map_sub] at hd
  have hg := cost_near hν le_rfl (le_min_iff.mp hd).1
  refine ⟨s.life3 hν hg, s.discounted hν hg, fun t ht => ?_⟩
  have hit : t ∈ Ioc 0 T := ⟨(half_pos hT).trans_le ht.1, ht.2⟩
  rw [toSup.map_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ?_ (h hit).2.1).trans (add_halves ε).le)
  rw [← s.sol3 hν hg hit, ← s.sol3 hν ha hit]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hit.1 p)
  refine (s.lip hg ha hit).trans ?_
  exact ((le_div_iff₀' zero_lt_two).mp (le_min_iff.mp hd).2).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (half_pos hT).le ht.1 p_pos.le)
      (half_pos hε).le)

end LerayHopf.Quarter

end

end OAI.MathematicalPhysics.NavierStokes
