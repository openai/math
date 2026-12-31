module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick.Evolution
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TrackingTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.BasinTheory
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick.Through
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.LocalTheory

/-!
# Corollary 7.9 (Stability under late kicks)

A disturbed flow is presented as three consecutive pieces:

* `SobolevSolution.solution` to `start`
* a piecewise strong `Plan.Solves` on the disturbed segment in
  elapsed physical time
* `SobolevSolution.solution` from its outgoing state to the singularity.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates


public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick

open Set Filter FlowTheory
open Real (exp log sqrt)
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

local notation "α" => (1 / 8 : ℝ)

variable {start d t : ℝ}

/-! ## Passing the kick estimate to the L⁴ flow -/

private lemma norm_incl [SpaceTheory] (g : H) :
    ‖incl g‖ = ‖HartleySpace.toLp 4 g.val‖ := by
  have he : (incl g).val = g.val.toLp 4 :=
    MeasureTheory.Lp.ext ((SpaceTheory.incl_ae g).trans
      (HartleySpace.toLp_ae order_ok hp4 _).symm)
  rw [← he]
  rfl

variable [FlowTheory]

-- Start the reference at the beginning of the window.
private lemma reference (hd : 0 < d) (hs : 0 ≤ start) (f : H)
    (hl : ↑(start + (3 * d / 4) : ℝ) < life (incl f)) :
    ∃ x : H, x.val = SobolevSolution.solution 1 1 f.val start ∧
      ∃ v, (Plan.quiet d).Solves x.val (3 * d / 4) v ∧
        ∀ t ∈ Icc (0 : ℝ) (3 * d / 4), ∃ y : H, y.val = v t ∧ S (start + t) (incl f) = incl y := by
  have hst : (start : EReal) < life (incl f) :=
    (EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right (by positivity))).trans_lt hl
  obtain ⟨x, hx, he⟩ := S_incl hs (life_incl f ▸ hst)
  have hq := (lt_life_S_iff hs hst).mpr hl
  rw [he, life_incl] at hq
  refine ⟨x, hx, _, Plan.quiet_iff.mpr ((SobolevSolution.lwp ℝ order_ok zero_lt_one 1).solves hq),
    fun t ht => ?_⟩
  have ht0 := ht.1
  rw [S_add _ hs ht0, he]
  exact S_incl ht0 ((EReal.coe_le_coe_iff.mpr ht.2).trans_lt hq)

-- Disturbed solution to visit time, identified with unforced evolution
-- from the outgoing state at d/2 on.
private lemma visit_tail {pl : Plan d} {x : X} {u : ℝ → X} (hd : 0 < d)
    (hu : pl.Solves x t u) (ht : d / 2 ≤ t) (g : H) (hg : g.val = u (d / 2)) :
    ↑(t - d / 2 : ℝ) < life (incl g) ∧
      ∃ y : H, y.val = u t ∧ S (t - d / 2) (incl g) = incl y := by
  have h := hu.tail hd le_rfl
  rw [← hg] at h
  obtain ⟨hl, he⟩ := (SobolevSolution.lwp ℝ order_ok zero_lt_one 1).maximal h
  have he := he ⟨sub_nonneg.mpr ht, le_rfl⟩
  simp only [add_sub_cancel] at he
  rw [he, life_incl]
  exact ⟨hl, S_incl (sub_nonneg.mpr ht) hl⟩

variable [SpaceTheory]

private lemma passage (M : ℝ) :
    ∃ ε > 0, ∃ C > 0, ∀ (f : H) (start d : ℝ), 0 ≤ start →
      0 < d → ↑(start + (3 * d / 4) : ℝ) < life (incl f) →
      (∀ t ∈ Icc (0 : ℝ) (3 * d / 4), d ^ α * ‖S (start + t) (incl f)‖ ≤ M) →
      ∀ (k : Plan d) (I : ℝ), k.cost ≤ I → I < ε →
      ∃ u, k.Solves (SobolevSolution.solution 1 1 f.val start) (d / 2) u ∧
        (∀ t ∈ Icc (0 : ℝ) (d / 2), Solenoidal (u t)) ∧
        ∃ g : H, g.val = u (d / 2) ∧ ∃ t ∈ Ioo (d / 2 : ℝ) (3 * d / 4),
          ↑(t - d / 2 : ℝ) < life (incl g) ∧
          d ^ α * dist (S (t - d / 2) (incl g)) (S (start + t) (incl f)) ≤ C * I := by
  obtain ⟨ε, hε, C, hC, h⟩ := Plan.passage M
  refine ⟨ε, hε, C, hC, ?_⟩
  intro f start d hs hd hl hm k I hc hI
  have hk := k.cost_nonneg hd
  obtain ⟨x, hx, v, hv, he⟩ := reference hd hs f hl
  have hv' t (ht : t ∈ Icc (0 : ℝ) (3 * d / 4)) : ‖HartleySpace.toLp 4 (v t)‖ ≤ M / d ^ α := by
    obtain ⟨_, hy, hey⟩ := he t ht
    rw [← hy, ← norm_incl, ← hey]
    exact (le_div_iff₀' (by positivity)).mpr (hm t ht)
  obtain ⟨u, hu, t, ht, hb⟩ := h k hd hv hv' ⟨hk, hc.trans_lt hI⟩
  have hu' := hu.mono (show (d / 2 : ℝ) ≤ 3 * d / 4 by linarith only [hd])
  have hus := fun t => hu'.solenoidal (t := t) x.solenoidal
  let g : H := ⟨_, SpaceTheory.mem_Hsub.mpr (hus _ ⟨by positivity, le_rfl⟩)⟩
  obtain ⟨hl', y, hy, hey⟩ := visit_tail hd (hu.mono ht.2.le) ht.1.le g rfl
  obtain ⟨z, hz, hez⟩ := he t ⟨by linarith only [ht.1, hd], ht.2.le⟩
  refine ⟨u, hx ▸ hu', hus, g, rfl, t, ht, hl', ?_⟩
  rw [hey, hez, dist_eq_norm, ← map_sub, norm_incl, Submodule.coe_sub, hy, hz]
  exact hb.trans (mul_le_mul_of_nonneg_left hc hC.le)

/-! ## Late window from tracking -/

private lemma late [BasinTheory] [RecognitionTheory] {P : ProfileClass} (h : P.Stable)
    {K : Set H} (hc : IsCompact K) (hk : K ⊆ P.basin) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0,
      ∀ f ∈ K, ∀ A, Tracks (incl f) A → ∀ t < A.1, A.1 - t ≤ δ →
      0 ≤ t ∧ ∃ ℓ > 0, ℓ ^ 2 = 2 * (A.1 - t) ∧
        dist (restart t A.2.1 ℓ (incl f)) (F (-log ℓ) A.2.2) < ρ := by
  obtain ⟨B, hB, hb⟩ := BasinTheory.compact_uniform hc (fun _ hf => ⟨P, h, hk hf⟩)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp ((eventually_ge_atTop B).and
    ((tendsto_decay (C := B) (zero_lt_one.trans_le hB)).eventually_lt_const hρ))
  refine ⟨exp (-s₀) ^ 2 / 2, by positivity, ?_⟩
  intro f hf A ha t ht hδ
  have hf' := (subset_of_mem_nhdsSet hb hf).toTracksWith
  rw [ha.settingsMap_eq] at hf'
  let ℓ := sqrt (2 * (A.1 - t))
  have hdt := sub_pos.mpr ht
  have hp : 0 < ℓ := by unfold ℓ; positivity
  have he : ℓ ^ 2 = 2 * (A.1 - t) := Real.sq_sqrt (by positivity)
  have hs : s₀ ≤ -log ℓ := by
    rw [← neg_le_neg_iff, neg_neg, Real.log_le_iff_le_exp hp]
    apply le_of_sq_le_sq _ (Real.exp_pos _).le
    rw [he]
    exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mp hδ
  obtain ⟨hbs, hlt⟩ := hs₀ _ hs
  have ht0 := hf'.starts _ hbs
  have hr := (hf'.bound _ hbs).trans_lt hlt
  rw [zoom] at hr
  rw [neg_neg, Real.exp_log hp, he, mul_div_cancel_left₀ _ (by norm_num),
    sub_sub_cancel] at ht0 hr
  exact ⟨ht0, ℓ, hp, he, hr⟩

omit [SpaceTheory] [FlowTheory] in
private lemma scale {ℓ : ℝ} (hp : 0 < ℓ) : ℓ ^ (1 / 4 : ℝ) = (ℓ ^ 2) ^ α := by
  rw [← Real.rpow_natCast_mul hp.le]
  norm_num

private lemma reference_bound (P : ProfileClass) (ρ : ℝ) :
    ∃ M, ∀ {t z ℓ d f} {y : E}, y ∈ P.poses → 0 < ℓ → 0 < d → d ≤ 2 * ℓ ^ 2 →
      dist (restart t z ℓ f) y < ρ → d ^ α * ‖S t f‖ ≤ M := by
  obtain ⟨D, hD⟩ := (P.compact.image continuous_norm).bddAbove
  refine ⟨2 ^ α * (ρ + D), ?_⟩
  intro t z ℓ d f y hy hp hd hℓ h
  have h' : ‖restart t z ℓ f‖ ≤ ρ + D := by
    rw [← dist_zero_right]
    apply (dist_triangle _ y _).trans
    rw [dist_zero_right]
    exact add_le_add h.le (hD (mem_image_of_mem _ hy))
  rw [restart, norm_dilate hp.le, norm_translate, scale hp] at h'
  calc
    _ ≤ (2 * ℓ ^ 2) ^ α * ‖S t f‖ := by
      gcongr
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left h' (by positivity)

/-! ## Comparing the two visits -/

private lemma error_undo {ℓ : ℝ} (hp : 0 < ℓ) (hd : 0 < d) (hℓ : ℓ ^ 2 ≤ d)
    {t₁ t₂ b : ℝ} (ht : t₁ = b + t₂) (z : R3) {u₁ u₂ : Settings}
    (h₁ : IsReturning u₁.2.2) (h₂ : IsReturning u₂.2.2) :
    let A := undo t₁ z ℓ u₁
    let B := undo t₂ z ℓ u₂
    |b + B.1 - A.1| / d + ‖B.2.1 - A.2.1‖ / sqrt d + poseDist B.2.2 A.2.2 ≤
      settingsError u₂ u₁ := by
  dsimp only [undo, settingsError]
  rw [Real.dist_eq, dist_eq_norm]
  rw [← add_assoc b, ← ht, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub,
    ← mul_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hp.le,
    abs_mul, abs_of_nonneg (sq_nonneg _), poseDist_F h₂ h₁]
  apply add_le_add_left
  apply add_le_add
  · exact (div_le_iff₀' hd).mpr (mul_le_mul_of_nonneg_right hℓ (abs_nonneg _))
  · exact (div_le_iff₀' (by positivity)).mpr
      (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hℓ) (norm_nonneg _))

variable [RecognitionTheory]

-- On a sufficiently close pair of visits near a pose, compare settings
-- and undo. Time origins differ by `b`.
private lemma visits [BasinTheory] {P : ProfileClass} (h : P.Stable) :
    ∃ ρ > 0, ∃ C > 0, ∀ {d t₁ t₂ b ℓ η : ℝ} {f g A z y}, Tracks f A →
    0 < d → t₁ = b + t₂ → 0 ≤ t₁ → 0 ≤ t₂ → t₁ < life f → t₂ < life g →
    0 < ℓ → ℓ ^ 2 ≤ d → y ∈ P.poses → dist (restart t₁ z ℓ f) y < ρ →
    d ^ α * dist (S t₂ g) (S t₁ f) ≤ η → η < ρ →
    ∃ B ∈ P.settings, Tracks g B ∧
      |b + B.1 - A.1| / d + ‖B.2.1 - A.2.1‖ / sqrt d + poseDist B.2.2 A.2.2 ≤ C * η := by
  obtain ⟨r, hr, C, hC, hfit⟩ := BasinTheory.fit_lipschitz h
  refine ⟨r / 2, by positivity, C, hC, ?_⟩
  intro d t₁ t₂ b ℓ η f g A z y ha hd ht h₁ h₂ l₁ l₂ hp hℓ hy hv hdif hη
  have herr : dist (restart t₂ z ℓ g) (restart t₁ z ℓ f) ≤ η := by
    rw [restart, restart, dist_dilate hp.le, dist_translate, scale hp]
    refine le_trans ?_ hdif
    gcongr
  have m₁ : restart t₁ z ℓ f ∈ Metric.ball y r := hv.trans (half_lt_self hr)
  have m₂ : restart t₂ z ℓ g ∈ Metric.ball y r :=
    (dist_triangle _ _ _).trans_lt ((add_lt_add (herr.trans_lt hη) hv).trans_eq (add_halves r))
  obtain ⟨hb, hlip⟩ := hfit y hy
  have hf := P.tracks (hb m₁)
  have hg := P.tracks (hb m₂)
  refine ⟨_, P.undo_mem h₂ hp (P.settingsMap_mem (hb m₂)), hg.of_restart h₂ l₂ hp, ?_⟩
  rw [ha.unique (hf.of_restart h₁ l₁ hp)]
  exact (error_undo hp hd hℓ ht z hf.pose hg.pose).trans
    ((hlip _ m₂ _ m₁).trans (mul_le_mul_of_nonneg_left herr hC.le))

/-! ## Stability -/

theorem prove_stability [BasinTheory] : Stability := by
  intro P h
  obtain ⟨ρ, hρ, C, hC, hv⟩ := visits h
  obtain ⟨M, hm⟩ := reference_bound P ρ
  obtain ⟨ε, hε, D, hD, hp⟩ := passage M
  refine ⟨min ε (ρ / D), by positivity, C * D, by positivity, ?_⟩
  intro K hc hk
  obtain ⟨δ, hδ, hw⟩ := late h hc hk hρ
  refine ⟨δ, hδ, ?_⟩
  intro f hf A ha start d htime hd hdδ
  have hy : A.2.2 ∈ P.poses :=
    ha.settingsMap_eq ▸ (P.settingsMap_mem (hk hf)).2.2
  -- Uniformly near poses, throughout the window.
  have hbase := hw f hf A ha
  have hs' : start < A.1 := htime.symm ▸ lt_add_of_pos_right _ hd
  have hs := (hbase start hs' (by rwa [htime, add_sub_cancel_left])).1
  have hlife (t) (ht : t < A.1) : t < life (incl f) :=
    (EReal.coe_lt_coe ht).trans_le ha.existsUntil
  refine ⟨hs, life_incl f ▸ hlife start hs', ?_⟩
  -- Control the reference; thus get a visit after disturbances.
  have hM : ∀ t ∈ Icc (0 : ℝ) (3 * d / 4), d ^ α * ‖S (start + t) (incl f)‖ ≤ M := by
    intro t ht
    have hb := ht.2
    obtain ⟨-, ℓ, hℓ, he, hnear⟩ := hbase (start + t) (by linarith only [htime, hd, hb])
      (by linarith only [htime, hdδ, ht.1])
    exact hm (P.F_mem hy _) hℓ hd (by linarith only [htime, he, hb]) hnear
  intro k I hcst hI
  have ht : start + (3 * d / 4) < A.1 := by linarith only [htime, hd]
  obtain ⟨hi, hsmall⟩ := lt_min_iff.mp hI
  obtain ⟨u, hu, hus, g, hg, t, ht', hgl, herr⟩ :=
    hp f start d hs hd (hlife _ ht) hM k I hcst hi
  -- Compare at this visit, with ℓ = √(2 * remaining unperturbed time).
  have hvisit : start + t < A.1 :=
    (add_lt_add_right ht'.2 _).trans ht
  have hd2 := (sub_nonneg.mpr ht'.1.le)
  obtain ⟨ht0, ℓ, hℓ, he, hnear⟩ := hbase _ hvisit (by linarith only [htime, hd, hdδ, hd2])
  obtain ⟨B, hB, htr, hshift⟩ := hv (b := start + d / 2) ha hd (by ring) ht0 hd2
    (hlife _ hvisit) hgl hℓ (by linarith only [htime, hd2, he]) (P.F_mem hy _) hnear herr
    ((lt_div_iff₀' hD).mp hsmall)
  obtain ⟨hl, hsite, -⟩ := (tracks_incl_iff htr.pos htr.pose).mp htr
  exact ⟨u, hu, hus, g, hg, B, hB, htr, hl, hsite, by rwa [mul_assoc]⟩

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick
