module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEEvolution
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof

/-!
# Existence and uniqueness on Banach spaces

* `ode_good` gives a wellposed evolution on an open domain as soon as
  the RHS is continuous and locally Lipschitz in the state variable.
* `ode_good_of_contDiff` only needs C¹; `odeC_good` always holds.
* `exists_linear_ode` gives global solvability for inhomogeneous linear equations.

The external ODE results used here are Mathlib's Picard–Lindelöf construction
and Grönwall inequality.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open Topology Set Filter Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Set (ℝ × E)} {v : ℝ × E → E} {γ δ : ℝ → E} {I J : Set ℝ} {s t : ℝ} {x : E}

/-! ## Grönwall estimate and uniqueness -/

private lemma gronwall_right {K ε d : ℝ} {f f' : ℝ → E} (hst : s ≤ t)
    (hf : ∀ u ∈ Icc s t, HasDerivWithinAt f (f' u) (Icc s t) u)
    (hd : ‖f s‖ ≤ d) (hb : ∀ u ∈ Icc s t, ‖f' u‖ ≤ K * ‖f u‖ + ε) :
    ‖f t‖ ≤ gronwallBound d K ε (t - s) :=
  norm_le_gronwallBound_of_norm_deriv_right_le
    (fun u hu => (hf u hu).continuousWithinAt)
    (fun u hu => (hf u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu))
    hd (fun u hu => hb u (Ico_subset_Icc_self hu)) t ⟨hst, le_rfl⟩

lemma norm_le_gronwall {K ε d : ℝ} {f f' : ℝ → E}
    (hf : ∀ u ∈ uIcc s t, HasDerivWithinAt f (f' u) (uIcc s t) u)
    (hd : ‖f s‖ ≤ d) (hb : ∀ u ∈ uIcc s t, ‖f' u‖ ≤ K * ‖f u‖ + ε) :
    ‖f t‖ ≤ gronwallBound d K ε |t - s| := by
  rcases le_total s t with h | h
  · rw [uIcc_of_le h] at hf hb
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact gronwall_right h hf hd hb
  · rw [uIcc_of_ge h] at hf hb
    have hm : MapsTo Neg.neg (Icc (-s) (-t)) (Icc t s) :=
      fun _ hu => ⟨le_neg.mpr hu.2, neg_le.mpr hu.1⟩
    rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub']
    have : ‖f (- -t)‖ ≤ gronwallBound d K ε (-t - -s) :=
      gronwall_right (f := f ∘ Neg.neg) (f' := fun u => (-1 : ℝ) • f' (-u))
        (neg_le_neg h)
        (fun u hu => (hf _ (hm hu)).scomp u (hasDerivWithinAt_neg ..) hm)
        (by simpa only [Function.comp_apply, neg_neg] using hd)
        (fun u hu => by rw [neg_one_smul, norm_neg]; exact hb _ (hm hu))
    simpa only [neg_neg] using this

/-- Stability under an estimate directly on the two trajectories. -/
lemma dist_le_of_ode {K : ℝ} {D' : Set (ℝ × E)} {w : ℝ × E → E}
    (hγ : (ode D v).Sol γ I) (hδ : (ode D' w).Sol δ I)
    (hst : uIcc s t ⊆ I)
    (hb : ∀ u ∈ uIcc s t, dist (v (u, γ u)) (w (u, δ u)) ≤ K * dist (γ u) (δ u)) :
    dist (γ t) (δ t) ≤ dist (γ s) (δ s) * Real.exp (K * |t - s|) := by
  simp only [dist_eq_norm] at hb ⊢
  rw [← gronwallBound_ε0]
  exact norm_le_gronwall (f := γ - δ) (f' := fun u => v (u, γ u) - w (u, δ u))
    (fun u hu => ((hγ u (hst hu)).2.sub (hδ u (hst hu)).2).mono hst)
    le_rfl (fun u hu => by rw [add_zero]; exact hb u hu)

/-- `OdeAt v p` says that locally near `p`, the RHS is continuous,
and uniformly Lipschitz in the state variable. -/
def OdeAt (v : ℝ × E → E) (p : ℝ × E) : Prop :=
  ∃ U ∈ 𝓝 p, ContinuousOn v U ∧ ∃ K, ∀ t : ℝ,
    LipschitzOnWith K (fun x => v (t, x)) {x | (t, x) ∈ U}

variable {p : ℝ × E}

omit [NormedSpace ℝ E] in
lemma OdeAt.of_lipschitzOnWith {K : ℝ≥0} {U : Set (ℝ × E)}
    (hv : LipschitzOnWith K v U) (hU : U ∈ 𝓝 p) : OdeAt v p := by
  refine ⟨U, hU, hv.continuousOn, K, fun t =>
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    using hv.dist_le_mul (t, x) hx (t, y) hy

lemma OdeAt.of_contDiffAt (hv : ContDiffAt ℝ 1 v p) : OdeAt v p := by
  obtain ⟨_, _, hU, hl⟩ := hv.exists_lipschitzOnWith
  exact OdeAt.of_lipschitzOnWith hl hU

omit [NormedSpace ℝ E] in
lemma OdeAt.eventually (hv : OdeAt v p) : ∀ᶠ q in 𝓝 p, OdeAt v q := by
  obtain ⟨U, hU, h⟩ := hv
  exact (eventually_eventually_nhds.mpr hU).mono fun _ hU => ⟨U, hU, h⟩

lemma ode_continuousOn (hγ : (ode D v).Sol γ I) : ContinuousOn γ I :=
  fun t ht => (hγ t ht).2.continuousWithinAt

lemma OdeAt.unique_local (hv : OdeAt v (s, γ s)) (hI : IsPreconnected I)
    (hγ : (ode D v).Sol γ I) (hδ : (ode D v).Sol δ I) (hs : s ∈ I) (he : γ s = δ s) :
    γ =ᶠ[𝓝[I] s] δ := by
  obtain ⟨U, hU, -, K, hL⟩ := hv
  have H : ∀ᶠ t in 𝓝 s, t ∈ I → (t, γ t) ∈ U ∧ (t, δ t) ∈ U := by
    apply eventually_nhdsWithin_iff.mp
    apply Eventually.and
    · exact (continuousWithinAt_id.prodMk (ode_continuousOn hγ s hs)) hU
    · rw [he] at hU
      exact (continuousWithinAt_id.prodMk (ode_continuousOn hδ s hs)) hU
  filter_upwards [self_mem_nhdsWithin,
    tendsto_smallSets_iff.mp (tendsto_const_nhds.uIcc continuousWithinAt_id) _ H] with t ht ht'
  have hst := hI.ordConnected.uIcc_subset hs ht
  apply dist_le_zero.mp
  have h := dist_le_of_ode (K := K) hγ hδ hst (fun u hu =>
    (hL u).dist_le_mul _ (ht' hu (hst hu)).1 _ (ht' hu (hst hu)).2)
  rwa [he, dist_self, zero_mul] at h

/-! ## Box existence at all starting times -/

open ODE in
/-- Solve in a closed ball given Lipschitz and speed bounds on the box. -/
theorem exists_ode_ball [CompleteSpace E] {a b R L : ℝ} {K : ℝ≥0} {y : E}
    (hD : Icc a b ×ˢ closedBall x R ⊆ D)
    (hc : ContinuousOn v (Icc a b ×ˢ closedBall x R))
    (hK : ∀ u ∈ Icc a b, LipschitzOnWith K (fun z => v (u, z)) (closedBall x R))
    (hL : 0 ≤ L)
    (hb : ∀ q ∈ Icc a b ×ˢ closedBall x R, ‖v q‖ ≤ L)
    (hs : s ∈ Icc a b)
    (hm : L * max (b - s) (s - a) ≤ R - dist y x) :
    ∃ γ, (ode D v).Sol γ (Icc a b) ∧ γ s = y ∧ MapsTo γ (Icc a b) (closedBall x R) := by
  have hR : 0 ≤ R := dist_nonneg.trans (sub_nonneg.mp
    ((mul_nonneg hL (le_max_of_le_left (sub_nonneg.mpr hs.2))).trans hm))
  let f := Function.curry v
  let r : ℝ≥0 := ⟨dist y x, dist_nonneg⟩
  have hp : IsPicardLindelof f (⟨s, hs⟩ : Icc a b) x ⟨R, hR⟩ r ⟨L, hL⟩ K :=
    ⟨hK, fun z hz =>
      hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hu => ⟨hu, hz⟩),
      fun _ hu _ hz => hb _ ⟨hu, hz⟩, hm⟩
  have hy : y ∈ closedBall x (r : ℝ) := mem_closedBall.mpr le_rfl
  obtain ⟨g, hg⟩ := FunSpace.exists_isFixedPt_next hp hy
  have he : EqOn g.compProj (picard f s y g.compProj) (Icc a b) := fun t ht =>
    (FunSpace.compProj_of_mem ht).trans ((FunSpace.isFixedPt_next_iff hp hy).mp hg ⟨t, ht⟩)
  have hmem : ∀ t ∈ Icc a b, g.compProj t ∈ closedBall x R :=
    fun _ _ => g.compProj_mem_closedBall hp.mul_max_le
  refine ⟨g.compProj, fun t ht => ⟨hD ⟨ht, hmem t ht⟩, ?_⟩, (he hs).trans picard_apply₀,
    fun _ => hmem _⟩
  exact (hasDerivWithinAt_picard_Icc (f := f) hs hc
    g.continuous_compProj.continuousOn hmem y ht).congr_of_mem he ht

private lemma local_box [CompleteSpace E] (hv : OdeAt v (s, x)) (hd : D ∈ 𝓝 (s, x)) :
    ∃ I : Set ℝ, ∃ B : Set E, ∃ K, IsPreconnected I ∧
      (∀ u ∈ I, LipschitzOnWith K (fun z => v (u, z)) B) ∧
      ∀ᶠ p in 𝓝 (s, x, s), ∃ γ, p.1 ∈ I ∧ p.2.2 ∈ I ∧
        (ode D v).Sol γ I ∧ γ p.1 = p.2.1 ∧ MapsTo γ I B := by
  obtain ⟨U, hU, hc, K, hK⟩ := hv
  obtain ⟨L, hL⟩ := exists_gt ‖v (s, x)‖
  have hL0 := (norm_nonneg _).trans hL.le
  obtain ⟨T, hT, A, hA, hTA⟩ := mem_nhds_prod_iff.mp (inter_mem hd (inter_mem hU
    ((hc.continuousAt hU).norm (Iio_mem_nhds hL))))
  obtain ⟨R, hR, hRA⟩ := nhds_basis_closedBall.mem_iff.mp hA
  have hlen : ∀ᶠ t in 𝓝 s, L * |t - s| < R :=
    ((continuous_const.mul (continuous_id.sub continuous_const).abs).tendsto s)
      (Iio_mem_nhds (by simpa))
  obtain ⟨a, b, hs, hn, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem hT hlen)
  have hbox := (prod_mono (hsub.trans inter_subset_left) hRA).trans hTA
  have hK' : ∀ u ∈ Icc a b, LipschitzOnWith K (fun z => v (u, z)) (closedBall x R) :=
    fun u hu => (hK u).mono fun z hz => (@hbox (u, z) ⟨hu, hz⟩).2.1
  have hm : ∀ᶠ p in 𝓝 (s, x, s),
      L * max (b - p.1) (p.1 - a) < R - dist p.2.1 x := by
    refine (continuousAt_const.mul ((continuousAt_const.sub continuousAt_fst).max
      (continuousAt_fst.sub continuousAt_const))).eventually_lt
        (continuousAt_const.sub (continuousAt_snd.fst.dist continuousAt_const)) ?_
    dsimp
    rw [dist_self, sub_zero, mul_max_of_nonneg _ _ hL0, max_lt_iff]
    have hle := hs.1.trans hs.2
    constructor
    · rw [← abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact (hsub ⟨hle, le_rfl⟩).2
    · rw [← abs_of_nonneg (sub_nonneg.mpr hs.1), abs_sub_comm]
      exact (hsub ⟨le_rfl, hle⟩).2
  refine ⟨_, _, _, isPreconnected_Icc, hK', ?_⟩
  filter_upwards [continuousAt_fst hn, continuousAt_snd.snd hn, hm] with p hp ht hlen
  obtain ⟨γ, hγ⟩ := exists_ode_ball (fun _ h => (hbox h).1) (hc.mono fun _ h => (hbox h).2.1)
    hK' hL0 (fun _ h => le_of_lt (hbox h).2.2) hp hlen.le
  exact ⟨γ, hp, ht, hγ⟩

lemma ode_mono (hγ : (ode D v).Sol γ I) (h : J ⊆ I) : (ode D v).Sol γ J :=
  fun t ht => ⟨(hγ t (h ht)).1, (hγ t (h ht)).2.mono h⟩

lemma OdeAt.exists_local [CompleteSpace E] (hv : OdeAt v (s, x)) (hd : D ∈ 𝓝 (s, x)) :
    ∃ F : ℝ × E × ℝ → E, ∀ᶠ p in 𝓝 (s, x, s), ContinuousAt F p ∧
      ∃ γ, (ode D v).Sol γ (uIcc p.1 p.2.2) ∧ γ p.1 = p.2.1 ∧ γ p.2.2 = F p := by
  obtain ⟨I, B, K, hI, hK, he⟩ := local_box hv hd
  obtain ⟨g, hg⟩ := he.choice
  refine ⟨fun p => g p p.2.2, ?_⟩
  filter_upwards [hg.eventually_nhds] with p hp
  obtain ⟨hs, ht, hsol, hinit, hmem⟩ := hp.self_of_nhds
  refine ⟨?_, _, ode_mono hsol (hI.ordConnected.uIcc_subset hs ht), hinit, rfl⟩
  -- Compare perturbed trajectories against the trajectory through p.
  have hc := ode_continuousOn hsol
  have hs' : Tendsto (fun q => g p q.1) (𝓝 p) (𝓝 (g p p.1)) :=
    (hc _ hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨continuousAt_fst, hp.mono fun _ => And.left⟩)
  have ht' : Tendsto (fun q => g p q.2.2) (𝓝 p) (𝓝 (g p p.2.2)) :=
    (hc _ ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨continuousAt_snd.snd, hp.mono fun _ h => h.2.1⟩)
  have hlim : Tendsto (fun q => dist (g p q.1) q.2.1 * Real.exp (K * |q.2.2 - q.1|))
      (𝓝 p) (𝓝 0) := by
    have := (hs'.dist ((continuous_snd.fst).tendsto p)).mul
      ((tendsto_const_nhds (x := (K : ℝ))).mul
        (((continuous_snd.snd).tendsto p).sub (continuous_fst.tendsto p)).abs).rexp
    rwa [hinit, dist_self, zero_mul] at this
  refine ht'.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim)
  filter_upwards [hp] with q hq
  obtain ⟨hsq, htq, hsolq, hinitq, hmemq⟩ := hq
  have hsub := hI.ordConnected.uIcc_subset hsq htq
  rw [← hinitq]
  exact dist_le_of_ode hsol hsolq hsub fun u hu =>
    (hK u (hsub hu)).dist_le_mul _ (hmem (hsub hu)) _ (hmemq (hsub hu))

/-! ## Good evolution -/

lemma ode_deriv_of_isClosed (hI : IsClosed I) (hγ : (ode D v).Sol γ I) (t : ℝ) :
    HasDerivWithinAt γ (v (t, γ t)) I t := by
  by_cases ht : t ∈ I
  · exact (hγ t ht).2
  · exact HasFDerivWithinAt.of_notMem_closure (hI.closure_eq.symm ▸ ht)

lemma ode_union (hI : IsClosed I) (hJ : IsClosed J)
    (h₁ : (ode D v).Sol γ I) (h₂ : (ode D v).Sol γ J) : (ode D v).Sol γ (I ∪ J) :=
  fun t ht => ⟨ht.elim (fun h => (h₁ _ h).1) (fun h => (h₂ _ h).1),
    (ode_deriv_of_isClosed hI h₁ t).union (ode_deriv_of_isClosed hJ h₂ t)⟩

lemma ode_congr (hγ : (ode D v).Sol γ I) (he : EqOn δ γ I) : (ode D v).Sol δ I := by
  intro t ht
  rw [he ht]
  exact ⟨(hγ t ht).1, (hγ t ht).2.congr_of_mem he ht⟩

lemma ode_sheaf : (ode D v).Sheaf where
  mono := ode_mono
  congr := ode_congr
  union := ode_union
  locality h t ht := by
    obtain ⟨_, hJ, h⟩ := h t ht
    obtain ⟨hm, hd⟩ := h t (mem_of_mem_nhdsWithin ht hJ)
    exact ⟨hm, hd.mono_of_mem_nhdsWithin hJ⟩

section
variable [CompleteSpace E]

lemma ode_local (hd : IsOpen D) (hv : ∀ p ∈ D, OdeAt v p) : (ode D v).Local where
  toSheaf := ode_sheaf
  maps hγ ht := (hγ _ ht).1
  continuousOn := ode_continuousOn
  unique_local hI hγ hδ hs := (hv _ (hγ _ hs).1).unique_local hI hγ hδ hs
  exists_local hx := (hv _ hx).exists_local (hd.mem_nhds hx)

/-- Local Lipschitz control gives a wellposed evolution. -/
theorem ode_good (hd : IsOpen D) (hv : ∀ p ∈ D, OdeAt v p) : (ode D v).Good :=
  (ode_local hd hv).good

theorem ode_good_of_contDiffOn (hd : IsOpen D) (hv : ContDiffOn ℝ 1 v D) :
    (ode D v).Good :=
  ode_good hd fun _ hp => OdeAt.of_contDiffAt (hv.contDiffAt (hd.mem_nhds hp))

theorem ode_good_of_contDiff (hd : IsOpen D) (hv : ContDiff ℝ 1 v) : (ode D v).Good :=
  ode_good_of_contDiffOn hd hv.contDiffOn

theorem odeC_good (v : ℝ × E → E) : (odeC v).Good :=
  ode_good (isOpen_iff_mem_nhds.mpr fun _ hp => ContDiffAt.eventually hp (by decide))
    fun _ hp => OdeAt.of_contDiffAt hp

end

lemma Evolution.Good.hasDerivAt (h : (ode D v).Good) (hl : (ode D v).Lives s x t) :
    HasDerivAt ((ode D v).flow s x) (v (t, (ode D v).flow s x t)) t :=
  (h.sol_flow s x t hl).2.hasDerivAt ((h.isOpen_life s x).mem_nhds hl)

/-! ## Global solvability on a time interval -/

variable {k : ℝ → ℝ≥0}

theorem ode_gluing (hk : ContinuousOn k I)
    (hv : ∀ t ∈ I, LipschitzWith (k t) (fun x => v (t, x))) :
    (ode (I ×ˢ univ) v).Gluing where
  toSheaf := ode_sheaf
  unique {γ δ J s} hJ hγ hδ hs he := by
    intro t ht
    have hst := hJ.ordConnected.uIcc_subset hs ht
    have hi : uIcc s t ⊆ I := fun u hu => (hγ u (hst hu)).1.1
    obtain ⟨K, hK⟩ := isCompact_uIcc.bddAbove_image (hk.mono hi)
    have h := dist_le_of_ode hγ hδ hst (fun u hu =>
      ((hv u (hi hu)).weaken (hK (mem_image_of_mem k hu))).dist_le_mul _ _)
    rwa [he, dist_self, zero_mul, dist_le_zero] at h

private lemma lives_short [CompleteSpace E] {K : ℝ≥0} (hi : uIcc s t ⊆ I)
    (hc : ContinuousOn v (I ×ˢ univ))
    (hv : ∀ u ∈ uIcc s t, LipschitzWith K (fun z => v (u, z)))
    (hshort : (1 + K) * |t - s| ≤ 1) (x : E) :
    (ode (I ×ˢ univ) v).Lives s x t := by
  have hc' : ContinuousOn (fun u => v (u, x)) (uIcc s t) :=
    hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hu => ⟨hi hu, trivial⟩)
  obtain ⟨R, hR⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc'
  have hR0 := (norm_nonneg _).trans (hR s left_mem_uIcc)
  have hd := prod_mono hi (subset_univ (closedBall x R))
  have hL : 0 ≤ (1 + K) * R := by positivity
  refine (exists_ode_ball (y := x) hd (hc.mono hd)
    (fun u hu => (hv u hu).lipschitzOnWith) hL ?_ left_mem_uIcc ?_).imp
      fun _ h => ⟨h.1, h.2.1⟩
  · rintro ⟨u, y⟩ ⟨hu, hy⟩
    have hxy : dist x y ≤ R := (dist_comm x y).trans_le hy
    rw [add_mul, one_mul]
    refine (norm_le_norm_add_norm_sub (v (u, x)) _).trans (add_le_add (hR u hu) ?_)
    rw [← dist_eq_norm]
    exact ((hv u hu).dist_le_mul x y).trans (mul_le_mul_of_nonneg_left hxy K.coe_nonneg)
  · rw [dist_self, sub_zero]
    have hs : s ∈ uIcc s t := left_mem_uIcc
    have hlen : max (max s t - s) (s - min s t) ≤ |t - s| := by
      rw [← max_sub_min_eq_abs]
      exact max_le (sub_le_sub_left hs.1 _) (sub_le_sub_right hs.2 _)
    refine (mul_le_mul_of_nonneg_left hlen hL).trans ?_
    rw [mul_right_comm]
    exact mul_le_of_le_one_left hR0 hshort

theorem ode_solvable [CompleteSpace E] (hI : IsPreconnected I)
    (hc : ContinuousOn v (I ×ˢ univ)) (hk : ContinuousOn k I)
    (hv : ∀ t ∈ I, LipschitzWith (k t) (fun x => v (t, x)))
    (hs : s ∈ I) (x : E) :
    ∃ γ, (ode (I ×ˢ univ) v).Sol γ I ∧ γ s = x := by
  refine (ode_gluing hk hv).solvable hI ?_ hs x
  intro s hs
  obtain ⟨K, hK⟩ := exists_gt (k s)
  have hk' : ∀ᶠ u in 𝓝 s, u ∈ I → k u < K :=
    eventually_nhdsWithin_iff.mp ((hk s hs).eventually (eventually_lt_nhds hK))
  have hshort : ∀ᶠ t in 𝓝 s, (1 + K) * |t - s| < 1 :=
    (continuousAt_const.mul (continuousAt_id.sub continuousAt_const).abs).eventually_lt
      continuousAt_const (by simp)
  filter_upwards [self_mem_nhdsWithin, hshort.filter_mono nhdsWithin_le_nhds,
    tendsto_smallSets_iff.mp (tendsto_const_nhds.uIcc continuousWithinAt_id) _ hk'] with t ht hm hl
  have hi := hI.ordConnected.uIcc_subset hs ht
  have hb : ∀ u ∈ uIcc s t, LipschitzWith K (fun z => v (u, z)) :=
    fun u hu => (hv u (hi hu)).weaken (hl hu (hi hu)).le
  refine ⟨lives_short hi hc hb hm.le, ?_⟩
  rw [uIcc_comm] at hi hb
  rw [abs_sub_comm] at hm
  exact lives_short hi hc hb hm.le

variable {A : ℝ → (E →L[ℝ] E)} {b : ℝ → E}

private lemma linear_lip (A : E →L[ℝ] E) (b : E) :
    LipschitzWith ‖A‖₊ (fun x => A x + b) :=
  LipschitzWith.of_dist_le_mul fun x y =>
    (dist_add_right ..).trans_le (A.lipschitzWith.dist_le_mul x y)

/-- Inhomogeneous linear equations have global solutions. -/
theorem exists_linear_ode [CompleteSpace E] (hI : IsPreconnected I)
    (hA : ContinuousOn A I) (hb : ContinuousOn b I) (hs : s ∈ I) (x : E) :
    ∃ γ, γ s = x ∧ ∀ t ∈ I, HasDerivWithinAt γ (A t (γ t) + b t) I t := by
  have hm : MapsTo Prod.fst (I ×ˢ (univ : Set E)) I := fun _ hp => hp.1
  have hc : ContinuousOn (fun p : ℝ × E => A p.1 p.2 + b p.1) (I ×ˢ univ) :=
    ((hA.comp continuousOn_fst hm).clm_apply continuousOn_snd).add
      (hb.comp continuousOn_fst hm)
  obtain ⟨γ, hγ, he⟩ := ode_solvable hI hc hA.nnnorm (fun t _ => linear_lip (A t) (b t)) hs x
  exact ⟨γ, he, fun t ht => (hγ t ht).2⟩

theorem unique_linear_ode (hI : IsPreconnected I) (hA : ContinuousOn A I)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (A t (γ t) + b t) I t)
    (hδ : ∀ t ∈ I, HasDerivWithinAt δ (A t (δ t) + b t) I t)
    (hs : s ∈ I) (he : γ s = δ s) : EqOn γ δ I :=
  (ode_gluing (v := fun p => A p.1 p.2 + b p.1) hA.nnnorm
    (fun t _ => linear_lip (A t) (b t))).unique
    hI (fun t ht => ⟨⟨ht, trivial⟩, hγ t ht⟩) (fun t ht => ⟨⟨ht, trivial⟩, hδ t ht⟩) hs he

theorem exists_homogeneous_ode [CompleteSpace E] (hI : IsPreconnected I)
    (hA : ContinuousOn A I) (hs : s ∈ I) (x : E) :
    ∃ γ, γ s = x ∧ ∀ t ∈ I, HasDerivWithinAt γ (A t (γ t)) I t := by
  simpa only [add_zero] using
    exists_linear_ode (b := fun _ => 0) hI hA continuousOn_const hs x

theorem unique_homogeneous_ode (hI : IsPreconnected I) (hA : ContinuousOn A I)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (A t (γ t)) I t)
    (hδ : ∀ t ∈ I, HasDerivWithinAt δ (A t (δ t)) I t)
    (hs : s ∈ I) (he : γ s = δ s) : EqOn γ δ I :=
  unique_linear_ode (b := fun _ => 0) hI hA (by simpa only [add_zero]) (by simpa only [add_zero])
    hs he

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
