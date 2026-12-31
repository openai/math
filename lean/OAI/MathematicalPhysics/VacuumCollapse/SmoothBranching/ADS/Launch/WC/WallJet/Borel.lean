module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.WallJet.Formal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tame Borel extension; wall preparation

ADS launch theorem (SB ADg2). Given a whole catalog of formal
series with spacetime-dependent coefficients (as constructed in
`Formal`), simultaneously realize them by smooth tensors on a
collar, supported away from the center. Moreover, do so with
estimates and continuity in parameters.

Price each series at a cost a; each fixed coefficient is estimated
by a constant times a in each fixed smooth norm, uniformly across
the catalog. The final output has similar estimates. By including
differences at given prices we can arrange Lipschitz estimates.
Further, the estimate for any given final norm is uniform under
control of just finitely many input estimates. We exploit this via
ultrapowers.

This concludes the preparation theorem; see `wallPrep` at the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.WallJet

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter Canvas Ext
open scoped _root_.ContDiff Real Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ### Cutoff estimate

For the term at weight n+3 we will mask the power z^(n+3)
so as to pay as little as we like through n derivatives.
-/

/-- Compact enlargement of any collar with time parameter ≤ 30. -/
def band : Set (V 4) :=
  {p | |p 0| ≤ 30 ∧ 1 / 2 ≤ χ p ∧ χ p ≤ 2}

lemma compact_band : IsCompact band := compact_ring ..

lemma collar_band {T : ℝ} (ht : T ≤ 30) {p : V 4} (hp : p ∈ collar T) : p ∈ band :=
  ⟨hp.1.le.trans ht, hp.2.1.le, hp.2.2.le⟩

lemma compact_jets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K, jnorm k f x ≤ C := by
  have hc : ContDiff ℝ k f := hf.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  obtain ⟨C, h⟩ := hK.bddAbove_image hc.continuous_jnorm.continuousOn
  exact ⟨max C 1, le_max_right .., fun x hx => le_trans (h ⟨x, hx, rfl⟩) (le_max_left ..)⟩

private lemma bump (n : ℕ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      f =ᶠ[𝓝 0] (fun t => t ^ (n + 3)) ∧
      ∀ t, 1 ≤ |t| → f t = 0 := by
  let g (t : ℝ) := 2 - 2 * t ^ 2
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  refine ⟨fun t => Real.smoothTransition (g t) * t ^ (n + 3),
    (Real.smoothTransition.contDiff.comp hg).mul (contDiff_id.pow _), ?_, ?_⟩
  · have h₀ : 1 < g 0 := by norm_num [g]
    filter_upwards [hg.continuous.continuousAt.eventually (lt_mem_nhds h₀)] with t ht
    rw [Real.smoothTransition.one_of_one_le (le_of_lt ht), one_mul]
  · intro t ht
    have he : g t ≤ 0 := by
      unfold g
      nlinarith [sq_abs t]
    simp only [Real.smoothTransition.zero_of_nonpos he, zero_mul]

private lemma bump_jets {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ t, 1 ≤ |t| → f t = 0) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t, jnorm n f t ≤ C := by
  obtain ⟨C, hC, hc⟩ := compact_jets (isCompact_Icc (a := -1) (b := 1)) hf n
  refine ⟨C, hC, fun t => ?_⟩
  rcases le_or_gt |t| 1 with h | h
  · exact hc t (abs_le.mp h)
  · have he : f =ᶠ[𝓝 t] 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h)] with t ht
      exact hz t (le_of_lt ht)
    rw [jnorm_congr he, jnorm_zero_fun]
    exact zero_le_one.trans hC

/-- Properties of a mask. -/
structure MaskSpec (n : ℕ) (ε : ℝ) (μ : V 4 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ μ
  wall {p : V 4} (hp : z p = 0) : μ =ᶠ[𝓝 p] (fun q => z q ^ (n + 3))
  cutoff {p : V 4} (hp : 1 ≤ (n + 4 : ℝ) * |z p|) : μ p = 0
  small {p : V 4} (hp : p ∈ band) : jnorm n μ p ≤ ε

section Borel

variable [Canvas.API]

theorem mask_exists (n : ℕ) {ε : ℝ} (he : 0 < ε) : ∃ μ, MaskSpec n ε μ := by
  obtain ⟨f, hf, hw, hz⟩ := bump n
  obtain ⟨C, hC, hc⟩ := bump_jets hf hz n
  obtain ⟨D, hD, hd⟩ := compact_jets compact_band cd_z n
  -- Choose a sufficiently large dilation.
  let K := n.factorial * C * D ^ n
  obtain ⟨L, hl, hk⟩ : ∃ L : ℝ, (n : ℝ) + 4 ≤ L ∧ K / ε ≤ L :=
    ⟨_, le_max_left .., le_max_right ..⟩
  have hL : 1 ≤ L := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have hl₀ : 0 < L := zero_lt_one.trans_le hL
  have hK : K ≤ L ^ 3 * ε := by
    refine ((div_le_iff₀ he).mp hk).trans (mul_le_mul_of_nonneg_right ?_ he.le)
    simpa using pow_le_pow_right₀ hL (by decide : 1 ≤ 3)
  let g := L • z
  have hg : ContDiff ℝ ∞ g := contDiff_const.smul cd_z
  refine ⟨(L ^ (n + 3))⁻¹ • (f ∘ g), ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.smul (hf.comp hg)
  · intro p hp
    have ht : Tendsto g (𝓝 p) (𝓝 0) := by
      have e : g p = 0 := by simp [g, hp]
      rw [← e]
      exact hg.continuous.continuousAt
    filter_upwards [ht.eventually hw] with q hq
    change (L ^ (n + 3))⁻¹ * f (g q) = _
    rw [hq, show g q = L * z q from rfl, mul_pow, inv_mul_cancel_left₀ (by positivity)]
  · intro p hp
    have ha : 1 ≤ |L * z p| := by
      rw [abs_mul, abs_of_pos hl₀]
      exact hp.trans (mul_le_mul_of_nonneg_right hl (abs_nonneg _))
    rw [Pi.smul_apply, Function.comp_apply, hz (g p) ha, smul_zero]
  · intro p hp
    have hb : max 1 (jnorm n g p) ≤ L * D := by
      refine max_le (one_le_mul_of_one_le_of_one_le hL hD) ?_
      rw [jnorm_const_smul L (smooth_z.cd_nat n), Real.norm_of_nonneg hl₀.le]
      exact mul_le_mul_of_nonneg_left (hd p hp) hl₀.le
    have hs := (smooth_of (hf.comp hg) (x := p)).cd_nat n
    rw [jnorm_const_smul _ hs, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    calc
      _ ≤ n.factorial * jnorm n f (g p) * max 1 (jnorm n g p) ^ n :=
        jnorm_comp ((smooth_of hf).cd_nat n) ((smooth_of hg).cd_nat n)
      _ ≤ (n.factorial : ℝ) * C * (L * D) ^ n := by gcongr; exact hc _
      _ = L ^ n * K := by unfold K; ring
      _ ≤ _ := by rw [pow_add, mul_assoc]; gcongr

/-- Required smallness, given a coefficient bound m. -/
def threshold (n m : ℕ) : ℝ := (1 / 2) ^ n / (m + 1 : ℝ) / 2 ^ n

omit [Canvas.API] in
lemma threshold_pos (n m : ℕ) : 0 < threshold n m := by unfold threshold; positivity

def mask (n m : ℕ) : V 4 → ℝ := (mask_exists n (threshold_pos n m)).choose

lemma mask_spec (n m : ℕ) : MaskSpec n (threshold n m) (mask n m) :=
  (mask_exists n (threshold_pos n m)).choose_spec

def maskBound (n m k : ℕ) : ℝ :=
  (compact_jets compact_band (mask_spec n m).smooth k).choose

lemma maskBound_one (n m k : ℕ) : 1 ≤ maskBound n m k :=
  (compact_jets compact_band (mask_spec n m).smooth k).choose_spec.1

lemma maskBound_spec (n m k : ℕ) {p : V 4} (hp : p ∈ band) :
    jnorm k (mask n m) p ≤ maskBound n m k :=
  (compact_jets compact_band (mask_spec n m).smooth k).choose_spec.2 p hp

namespace Catalog

/-- Weight-n+3 term, cut off for a given catalog. -/
def term (c : Catalog) (s : Series) (n : ℕ) : Tensor :=
  mask n (c.rate n n) • s n

/-- Finite cut sum (first N terms). -/
def through (c : Catalog) (s : Series) (N : ℕ) : Tensor :=
  ∑ n ∈ Finset.range N, c.term s n

/-- Borel extension for a given catalog. This sum stabilizes pointwise. -/
def realize (c : Catalog) (s : Series) : Tensor :=
  fun p => ∑' n, c.term s n p

/-! ### Pointwise properties -/

section Pointwise

variable (c : Catalog)

lemma through_zero (s : Series) : c.through s 0 = 0 := by simp [through]

lemma through_succ (s : Series) (N : ℕ) :
    c.through s (N + 1) = c.through s N + c.term s N :=
  Finset.sum_range_succ _ _

lemma through_eval (s : Series) (N : ℕ) (p : V 4) :
    c.through s N p = ∑ n ∈ Finset.range N, c.term s n p :=
  Finset.sum_apply ..

lemma through_sub (s t : Series) (N : ℕ) :
    c.through (s - t) N = c.through s N - c.through t N := by
  simp only [through, term, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

lemma term_germ (s : Series) (n : ℕ) {p : V 4} (hp : z p = 0) :
    c.term s n =ᶠ[𝓝 p] weight (n + 3) (s n) := by
  filter_upwards [(mask_spec n (c.rate n n)).wall hp] with q hq
  change mask n (c.rate n n) q • s n q = _
  rw [hq, weight]

lemma term_stable (p : V 4) :
    ∀ᶠ n in atTop, ∀ s : Series, c.term s n p = 0 := by
  by_cases hp : z p = 0
  · filter_upwards with n s
    rw [(c.term_germ s n hp).self_of_nhds, weight, hp,
      zero_pow (by omega), zero_smul]
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / |z p|)
    filter_upwards [eventually_ge_atTop N] with n hn s
    have h : 1 ≤ (n + 4 : ℝ) * |z p| := by
      apply (div_le_iff₀ (abs_pos.mpr hp)).mp
      linarith [show (N : ℝ) ≤ n by exact_mod_cast hn]
    change mask n (c.rate n n) p • s n p = _
    rw [(mask_spec _ _).cutoff h, zero_smul]

lemma stable (p : V 4) :
    ∀ᶠ N in atTop, ∀ s, c.realize s p = c.through s N p := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (c.term_stable p)
  filter_upwards [eventually_ge_atTop N] with m hm s
  rw [through_eval]
  apply tsum_eq_sum
  intro n hn
  exact hN n (hm.trans (le_of_not_gt (mt Finset.mem_range.mpr hn))) s

lemma through_limit (s : Series) (p : V 4) :
    Tendsto (fun N => c.through s N p) atTop (𝓝 (c.realize s p)) :=
  tendsto_const_nhds.congr' ((c.stable p).mono fun _ h => h s)

lemma realize_sub (s t : Series) :
    c.realize (s - t) = c.realize s - c.realize t := by
  funext p
  obtain ⟨N, h⟩ := (c.stable p).exists
  rw [Pi.sub_apply, h, h, h, through_sub, Pi.sub_apply]

lemma realize_pointwise {ι : Type} {l : Filter ι} {v : ι → Series} {s : Series}
    {p : V 4} (h : ∀ n, Tendsto (fun i => v i n p) l (𝓝 (s n p))) :
    Tendsto (fun i => c.realize (v i) p) l (𝓝 (c.realize s p)) := by
  obtain ⟨N, hN⟩ := (c.stable p).exists
  simp_rw [hN, through_eval]
  exact tendsto_finsetSum _ fun n _ => (h n).const_smul (mask n (c.rate n n) p)

lemma realize_core (s : Series) {p : V 4} (hp : χ p < 1) : c.realize s p = 0 := by
  have hz : (1 : ℝ) / 2 ≤ |z p| := by
    have he : (χ p) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (rad_nonneg _) hp.le 2
    rw [z_eq]
    refine le_trans ?_ (le_abs_self _)
    linarith [Real.one_sub_sq_div_two_le_cos (x := χ p)]
  have h (n : ℕ) : c.term s n p = 0 := by
    have hp : 1 ≤ (n + 4 : ℝ) * |z p| := by
      nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
    change mask n (c.rate n n) p • s n p = _
    rw [(mask_spec _ _).cutoff hp, zero_smul]
  simp [realize, h]

end Pointwise

/-! ### Tame estimates -/

/-- Price constant at jet order k for term n. -/
def bill (c : Catalog) (k n : ℕ) : ℝ :=
  2 ^ k * maskBound n (c.rate n n) k * c.rate n k

/-- Price constant at order k for the sum. -/
def total (c : Catalog) (k : ℕ) : ℝ :=
  (∑ n ∈ Finset.range k, c.bill k n) + 2

lemma bill_nonneg (c : Catalog) (k n : ℕ) : 0 ≤ c.bill k n :=
  mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans (maskBound_one ..))) (by positivity)

lemma total_nonneg (c : Catalog) (k : ℕ) : 0 ≤ c.total k :=
  add_nonneg (Finset.sum_nonneg fun _ _ => bill_nonneg ..) (by norm_num)

/-- An item in a bounded (ordinary) catalog. -/
structure Paid (c : Catalog) (s : Series) (a : ℝ) : Prop where
  bounded : c.Bounded
  lists : c.lists s a

namespace Paid

variable {c : Catalog} {s : Series} {a : ℝ} (h : c.Paid s a)
variable {p : V 4}

include h

omit [Canvas.API] in
lemma price : 0 ≤ a ∧ a ≤ 3 := h.bounded.regular.price h.lists

omit [Canvas.API] in
lemma tensor (hp : p ∈ collar c.T) (n : ℕ) : IsTensor (s n) p :=
  h.bounded.regular.tensor h.lists n p hp

lemma term_tensor (hp : p ∈ collar c.T) (n : ℕ) : IsTensor (c.term s n) p :=
  (h.tensor hp n).smul (smooth_of (mask_spec _ _).smooth)

lemma through_tensor (hp : p ∈ collar c.T) (N : ℕ) : IsTensor (c.through s N) p := by
  induction N with
  | zero => rw [through_zero]; exact tensor_zero
  | succ n ih => rw [through_succ]; exact ih.add (h.term_tensor hp n)

private lemma raw_estimate (hp : p ∈ collar c.T) (n k : ℕ)
    {b : ℝ} (hb : jnorm k (mask n (c.rate n n)) p ≤ b) :
    jnorm k (c.term s n) p ≤ (2 ^ k * b * c.rate n k) * a := by
  refine (jnorm_smul ((smooth_of (mask_spec _ _).smooth).cd_nat k)
    ((h.tensor hp n).smooth.cd_nat k)).trans ?_
  have hb₀ := (jnorm_nonneg ..).trans hb
  rw [mul_assoc _ (c.rate n k : ℝ) a]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity))
    (h.bounded.rate_spec h.lists hp n k) (jnorm_nonneg ..) (by positivity)

lemma term_estimate (hp : p ∈ collar c.T) (n k : ℕ) :
    jnorm k (c.term s n) p ≤ c.bill k n * a :=
  h.raw_estimate hp n k (maskBound_spec _ _ _ (collar_band h.bounded.regular.time hp))

lemma term_small (hp : p ∈ collar c.T) {k n : ℕ} (hn : k ≤ n) :
    jnorm k (c.term s n) p ≤ (1 / 2) ^ n * a := by
  refine (jnorm_mono hn).trans ((h.raw_estimate hp n n
    ((mask_spec _ _).small (collar_band h.bounded.regular.time hp))).trans
      (mul_le_mul_of_nonneg_right ?_ h.price.1))
  have hd := mul_nonneg (show (0 : ℝ) ≤ 2 ^ n by positivity)
    (threshold_pos n (c.rate n n)).le
  calc
    _ ≤ 2 ^ n * threshold n (c.rate n n) * ((c.rate n n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hd
    _ = _ := by unfold threshold; field_simp

lemma through_bound (hp : p ∈ collar c.T) {k N : ℕ} (hN : k ≤ N) :
    jnorm k (c.through s N) p ≤ c.total k * a := by
  refine (jnorm_sum fun n _ => (h.term_tensor hp n).smooth.cd_nat k).trans ?_
  rw [← Finset.sum_range_add_sum_Ico _ hN, total, add_mul, Finset.sum_mul]
  refine add_le_add (Finset.sum_le_sum fun n _ => h.term_estimate hp n k) ?_
  refine (Finset.sum_le_sum fun n hn => h.term_small hp (Finset.mem_Ico.mp hn).1).trans ?_
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ h.price.1
  refine le_trans ?_ (sum_geometric_two_le N)
  rw [← Finset.sum_range_add_sum_Ico _ hN]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => by positivity)

/-- Smooth convergence on the collar, by compactness plus pointwise
convergence. -/
theorem tends_through (hp : p ∈ collar c.T) :
    TendsCAt ∞ atTop (c.through s) (c.realize s) p := by
  refine .infty fun k => .ascoli_of_pointwise (B := c.total (k + 1) * a) ?_
    (Eventually.of_forall (c.through_limit s))
  filter_upwards [prod_mem_prod (eventually_ge_atTop (k + 1)) (collar_nhds hp)]
  rintro ⟨N, q⟩ ⟨hN, hq⟩
  exact ⟨by simpa using! (h.through_tensor hq N).smooth.cd_nat (k + 1), h.through_bound hq hN⟩

lemma realize_tensor_collar (hp : p ∈ collar c.T) : IsTensor (c.realize s) p := by
  constructor
  · filter_upwards [collar_nhds hp] with q hq using (h.tends_through hq).contDiffAt
  · filter_upwards [collar_nhds hp] with q hq
    obtain ⟨N, e⟩ := (c.stable q).exists
    rw [e]
    exact (h.through_tensor hq N).isSymm

lemma realize_bound_collar (hp : p ∈ collar c.T) (k : ℕ) :
    jnorm k (c.realize s) p ≤ c.total k * a := by
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  refine le_of_tendsto ((h.tends_through hp).tendsto_jnorm hk) ?_
  filter_upwards [prod_mem_prod (eventually_ge_atTop k) (collar_nhds hp)]
  rintro ⟨N, q⟩ ⟨hN, hq⟩
  exact h.through_bound hq hN

end Paid

section Zone
variable {p : V 4} {c : Catalog} {s : Series} {a : ℝ}

omit [Canvas.API] in
lemma split_zone (hp : p ∈ zone c.T) : χ p < 1 ∨ p ∈ collar c.T := by
  refine or_iff_not_imp_left.mpr fun hn => ⟨hp.1, ?_, hp.2.trans_lt ?_⟩
  · linarith
  · linarith [Real.pi_lt_four]

lemma near_core (hp : χ p < 1) : c.realize s =ᶠ[𝓝 p] 0 := by
  filter_upwards [continuous_radius.continuousAt.eventually (gt_mem_nhds hp)] with q hq
  exact c.realize_core s hq

lemma Paid.realize_tensor (h : c.Paid s a) (hp : p ∈ zone c.T) : IsTensor (c.realize s) p := by
  rcases split_zone hp with hc | hc
  · exact tensor_zero.congr (near_core hc)
  · exact h.realize_tensor_collar hc

lemma Paid.realize_bound (h : c.Paid s a) (hp : p ∈ zone c.T) (k : ℕ) :
    jnorm k (c.realize s) p ≤ c.total k * a := by
  rcases split_zone hp with hc | hc
  · rw [jnorm_congr (near_core hc), jnorm_zero_fun]
    exact mul_nonneg (total_nonneg ..) h.price.1
  · exact h.realize_bound_collar hc k

lemma Paid.realize_zero (h : c.Paid s 0) (hp : p ∈ zone c.T) : c.realize s p = 0 := by
  have := h.realize_bound hp 0
  rwa [jnorm_zero, mul_zero, norm_le_zero_iff] at this

/-- Continuity in parameters follows from pointwise continuity
of formal coefficients. -/
theorem continuity {ι : Type} {l : Filter ι} [l.NeBot] {v : ι → Series}
    (hv : ∀ᶠ i in l, ∃ a, c.Paid (v i) a)
    (ht : ∀ q ∈ collar c.T, ∀ n, Tendsto (fun i => v i n q) l (𝓝 (s n q)))
    (hp : p ∈ zone c.T) :
    TendsCAt ∞ l (fun i => c.realize (v i)) (c.realize s) p := by
  rcases split_zone hp with hc | hc
  · refine (smooth_zero.cd.tendsCAt).congr ?_ (near_core hc).symm
    filter_upwards [(tendsto_snd (f := l)).eventually
      (continuous_radius.continuousAt.eventually (gt_mem_nhds hc))]
      with z hz using (c.realize_core _ hz).symm
  · refine .infty fun k => .ascoli_of_pointwise (B := c.total (k + 1) * 3) ?_ ?_
    · filter_upwards [prod_mem_prod hv (collar_nhds hc)]
      rintro ⟨i, q⟩ ⟨⟨a, h⟩, hq⟩
      exact ⟨by simpa using! (h.realize_tensor_collar hq).smooth.cd_nat (k + 1),
        (h.realize_bound_collar hq (k + 1)).trans
          (mul_le_mul_of_nonneg_left h.price.2 (total_nonneg ..))⟩
    · filter_upwards [collar_nhds hc] with q hq using c.realize_pointwise (ht q hq)

end Zone

/-! ### Realization of the formal series

We do not need any precise rates in the wall asymptotics themselves,
only agreement of the jets. This follows immediately from smooth
convergence.
-/

namespace Paid

variable {c : Catalog} {s : Series} {a : ℝ} {p : V 4}
variable (h : c.Paid s a) (hp : p ∈ wall c.T)
include h hp

lemma order_term (n : ℕ) : JOrder (n + 3) (c.term s n) p := by
  have hz := z_wall hp.2
  have hs := (h.tensor (wall_collar hp) n).smooth
  exact ((weight_thick hs).order hz).congr (c.term_germ s n hz)

lemma order_tail_finite {m n : ℕ} (hn : m ≤ n) :
    JOrder (m + 3) (c.through s n - c.through s m) p := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact .zero
  | succ n hn ih =>
    rw [through_succ, add_sub_right_comm]
    exact ih.add ((h.order_term hp n).of_le (Nat.add_le_add_right hn _))

lemma order_tail (m : ℕ) : JOrder (m + 3) (c.realize s - c.through s m) p := by
  have hc := wall_collar hp
  have ht : TendsCAt ∞ atTop (fun n => c.through s n - c.through s m)
      (c.realize s - c.through s m) p :=
    (h.tends_through hc).sub (h.through_tensor hc m).smooth.cd.tendsCAt
  apply JOrder.of_jnorm ht.contDiffAt
  refine tendsto_nhds_unique
    ((ht.tendsto_jnorm (WithTop.coe_le_coe.mpr le_top)).comp
      (tendsto_id.prodMk tendsto_const_nhds))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact ((h.order_tail_finite hp hn).jnorm_eq (Nat.lt_succ_self _)).symm

lemma order_first : JOrder 4 (c.realize s - weight 3 (s 0)) p := by
  have ht := h.order_tail hp 1
  rw [through_succ, through_zero, zero_add] at ht
  exact ht.congr ((EventuallyEq.refl ..).sub (c.term_germ s 0 (z_wall hp.2)).symm)

end Paid

section TrialSeries

variable [KV.CanvasAPI] {c : Catalog} {p : V 4}

lemma through_trial (x : Trial) (hp : p ∈ wall c.T) (n : ℕ) :
    x.g + c.through x.series (n + 1) =ᶠ[𝓝 p] x.partialSum n := by
  have hz := z_wall hp.2
  induction n with
  | zero =>
    rw [through_succ, through_zero, zero_add, Trial.base]
    exact (EventuallyEq.refl ..).add (c.term_germ x.series 0 hz)
  | succ n ih =>
    rw [through_succ, ← add_assoc, Trial.step]
    exact ih.add (c.term_germ x.series (n + 1) hz)

lemma Paid.matches_trial {a : ℝ} {x : Trial} (h : c.Paid x.series a)
    (hp : p ∈ wall c.T) (n : ℕ) :
    JOrder (n + 4) (x.g + c.realize x.series - x.partialSum n) p := by
  refine (h.order_tail hp (n + 1)).congr ?_
  filter_upwards [through_trial x hp n] with q hq
  rw [Pi.sub_apply, ← hq, Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub,
    Pi.sub_apply]

end TrialSeries

/-! ### Estimates uniform even with varying catalog -/

open Ultra

namespace Priced

variable {c : Hy Catalog}

lemma bill_stable (h : Priced c) (k n : ℕ) : ∃ b : ℝ, Ev (c.bill k n = b) := by
  obtain ⟨m, hm⟩ := h.rate_stable n n
  obtain ⟨r, hr⟩ := h.rate_stable n k
  refine ⟨2 ^ k * maskBound n m k * r, ?_⟩
  filter_upwards [hm, hr] with i hm hr
  rw [bill, hm, hr]

lemma total_stable (h : Priced c) (k : ℕ) : ∃ b : ℝ, Ev (c.total k = b) := by
  choose b hb using h.bill_stable k
  refine ⟨(∑ n ∈ Finset.range k, b n) + 2, ?_⟩
  have he : Ev (∀ n ∈ Finset.range k, c.bill k n = b n) :=
    (eventually_all_finset _).mpr fun n _ => hb n
  filter_upwards [he] with i he
  rw [total, Finset.sum_congr rfl he]

/-- Apply to a varying listed series. We need both pricing
through standard orders with uniform estimates, and (eventually)
ordinary pricing to all orders as included in `Paid`. -/
theorem all_realize {s : Hy Series} {a : Hy ℝ} {p : Hy (V 4)}
    (h : Priced c) (hs : Ev (c.Paid s a)) (hp : Ev (p ∈ zone c.T)) :
    AllJetAt .base a (c.realize s) p := by
  intro k
  obtain ⟨C, hC⟩ := h.total_stable k
  refine JetAt.of_bound (B := C * a) ?_ ?_
  · simpa only [one_mul] using
      (Budget.Bound.const C).mul (show a ≲[.base] a from .rfl)
  · filter_upwards [hC, hs, hp] with i hC hs hp
    rw [← hC]
    exact ⟨(hs.realize_tensor hp).smooth.cd_nat k, hs.realize_bound hp k⟩

end Priced
end Catalog

/-! ### Conclusions for a family of inputs -/

attribute [local instance] columns

open Ultra

variable [KV.CanvasAPI]

namespace BatchPlan

/-- Correction for an input in the family. -/
def correction (w : BatchPlan) (g : Tensor) (b : Coeff) : Tensor :=
  w.catalog.realize (vacuum g b).series

/-- Hypotheses for an ordinary family, including bounds through
all orders. -/
def Bounded (w : BatchPlan) : Prop := Priced w

/-- Hypotheses for an internal family. -/
structure Sound (w : Hy BatchPlan) : Prop extends Priced w where
  bounded : Ev w.Bounded

variable [Canvas.EmptyAPI] [CoreAPI] [CurvatureAPI]

namespace Bounded

variable {w : BatchPlan} (h : Bounded w)

omit [Canvas.API] [KV.CanvasAPI] [Canvas.EmptyAPI] [CoreAPI] [CurvatureAPI] in
lemma ready (hw : Bounded w) : w.Ready :=
  ev_const.mp (Priced.ready hw)

include h

lemma bounded_catalog : w.catalog.Bounded := Priced.catalog h

section Item

variable {g : Tensor} {d : ℝ} {b : Coeff}
variable (hg : w.admits g d) (hb : ‖b‖ ≤ 1)

include hg hb

lemma paid : w.catalog.Paid (vacuum g b).series (d + ‖b‖) :=
  ⟨h.bounded_catalog, lists hg hb⟩

lemma solution {p : V 4} (hp : p ∈ zone w.T) :
    IsTensor (w.correction g b) p ∧ Lead (w.correction g b) b p ∧
    Compatible (g + w.correction g b) p := by
  have hs := h.paid hg hb
  refine ⟨hs.realize_tensor hp, fun hw => hs.order_first ⟨hp.1, hw⟩, ?_⟩
  intro hw k
  have hm : p ∈ wall w.T := ⟨hp.1, hw⟩
  have hz := z_wall hw
  have h₀ := h.ready.start hg
  have hx := h₀.success b
  let G := g + w.correction g b
  let Gk := (vacuum g b).partialSum k
  have hk : MetricHere Gk p := hx.metric k hm
  have he : JOrder (k + 4) (G - Gk) p := hs.matches_trial hm k
  have hG : MetricHere G p := by
    refine ⟨(h₀ _ hm).metric.toIsTensor.add (hs.realize_tensor hp), ?_⟩
    have hev : G p = Gk p := sub_eq_zero.mp (he.val (by omega))
    rw [hev]
    exact hk.det
  have hr : JOrder (k + 4) (Q Gk) p := by
    have ho := (hx.thick k hm).order hz
    rwa [Trial.defect_vacuum] at ho
  have hf : JOrder (k + 4) (Q G) p := by
    rw [← sub_add_cancel (Q G) (Q Gk)]
    exact (order_Q_sub hG hk he hz).add hr
  exact hf.jnorm_eq (by omega)

end Item

lemma pinned {g : Tensor} (hg : w.admits g 0) {p : V 4} (hp : p ∈ zone w.T) :
    w.correction g 0 p = 0 := by
  have hs := h.paid hg (b := 0) (by simp)
  rw [norm_zero, add_zero] at hs
  exact hs.realize_zero hp

lemma continuity {ι : Type} {l : Filter ι} [l.NeBot]
    {g : Tensor} {d : ℝ} (hg : w.admits g d) {b : Coeff}
    {v : ι → Tensor} {u : ι → Coeff}
    (hv : ∀ᶠ i in l, (∃ e, w.admits (v i) e) ∧ ‖u i‖ ≤ 1)
    (ht : ∀ q ∈ wall w.T, TendsCAt ∞ l v g q)
    (hu : Tendsto u l (𝓝 b))
    {p : V 4} (hp : p ∈ zone w.T) :
    TendsCAt ∞ l (fun i => w.correction (v i) (u i)) (w.correction g b) p := by
  refine Catalog.continuity (c := w.catalog)
    (s := (vacuum g b).series) (v := fun i => (vacuum (v i) (u i)).series) ?_ ?_ hp
  · filter_upwards [hv]
    rintro i ⟨⟨e, he⟩, hi⟩
    exact ⟨_, h.paid he hi⟩
  · intro q hq n
    have hs : ∀ᶠ i in l, (vacuum (v i) (u i)).Success w.T := by
      filter_upwards [hv]
      rintro i ⟨⟨e, he⟩, -⟩
      exact (h.ready.start he).success _
    have hc := (Trial.continuity ((h.ready.start hg).success b) hs hu ht
      (fun _ _ => tendsCAt_fixed) n).1 q hq
    have he := hc.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)
    exact he

end Bounded

namespace Sound

variable {w : Hy BatchPlan} (h : Sound w)
variable {g : Hy Tensor} {d : Hy ℝ} {p : Hy (V 4)}

include h

lemma at_zero (hg : Ev (w.admits g d)) (hp : Ev (p ∈ zone w.T)) :
    AllJetAt .base d (w.correction g 0) p := by
  refine h.toPriced.catalog.all_realize (s := (vacuum g 0).series) ?_ hp
  filter_upwards [h.bounded, hg] with i h hg
  simpa only [norm_zero, add_zero] using h.paid hg (b := 0) (by simp)

lemma lip (hg : Ev (w.admits g d)) {b b' : Hy Coeff}
    (hb : Ev (‖b‖ ≤ 1)) (hb' : Ev (‖b'‖ ≤ 1)) (hp : Ev (p ∈ zone w.T)) :
    AllJetAt .base ‖b - b'‖ (w.correction g b - w.correction g b') p := by
  have hs : Ev (w.catalog.Paid ((vacuum g b).series - (vacuum g b').series) ‖b - b'‖) := by
    filter_upwards [h.bounded, hg, hb, hb'] with i h hg hb hb'
    exact ⟨h.bounded_catalog, lists_sub hg hb hb'⟩
  simpa only [correction, Catalog.realize_sub] using h.toPriced.catalog.all_realize hs hp

end Sound
end BatchPlan

end Borel

/-! ### Wall preparation theorem

We can now consume a Prelude. It chooses a family plan over
the ordinary control set. A key point is boundedness of
the plan at almost every index: we cannot assume the asymptotic
estimates there simultaneously at every order. Instead we use
ordinary compactness and continuity, with a margin in time and
with no relative estimates to show at price smaller than m
except exact pinning.
-/

open Ultra Years

variable [Request] [Design]

namespace Preparation
open Ultra.Extensions

section Ordinary

variable [Moment]

lemma M_small : M < 1 := M_lt_h.trans (h_lt_d.trans d_lt_one)

lemma Mp_le_one {u : ℝ} (hu : 0 ≤ u) : M ^ u ≤ 1 :=
  Real.rpow_le_one M_pos.le M_small.le hu

lemma m_small : m < 1 := m_lt_M.trans M_small

lemma coeff_le {b : Coeff} (hb : b ∈ coeffs) : ‖b‖ ≤ 1 := by
  rw [coeffs, Metric.mem_closedBall, dist_zero_right] at hb
  exact hb.trans (by simpa using Real.sqrt_le_sqrt m_small.le)

def cutoff : ℝ := 27 * r0

lemma cutoff_le : cutoff ≤ 30 := by
  unfold cutoff
  linarith [r0_lt_h.trans (h_lt_d.trans d_lt_one)]

lemma time_lt : cutoff < 30 * r0 :=
  mul_lt_mul_of_pos_right (by norm_num) r0_pos

lemma longer {p : V 4} (hp : p ∈ wall cutoff) : p ∈ wall (30 * r0) :=
  ⟨hp.1.trans time_lt, hp.2⟩

variable [Dial]

open Classical in
/-- Price assigned to the defect. -/
def cost (q : Control) : ℝ :=
  if Pin q then 0 else slack q

lemma cost_pin {q : Control} (h : Pin q) : cost q = 0 := by
  simp [cost, h]

lemma cost_else {q : Control} (h : ¬ Pin q) : cost q = slack q := by
  simp [cost, h]

lemma slack_lo (q : Control) : m ≤ slack q :=
  le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg M_pos.le _) (norm_nonneg _))

lemma slack_hi {q : Control} (hq : q ∈ controlSet) : slack q ≤ 2 := by
  have ha := (amp_bound hq).trans ((div_le_one M_pos).mpr m_lt_M.le)
  calc
    _ ≤ 1 + 1 * 1 :=
      add_le_add m_small.le (mul_le_mul (Mp_le_one (by norm_num)) ha (norm_nonneg _) zero_le_one)
    _ = _ := by norm_num

lemma cost_bounds (q : Control) : 0 ≤ cost q ∧ cost q ≤ slack q := by
  have hp := m_pos.le.trans (slack_lo q)
  unfold cost
  split <;> simp [hp]

def plan (g : Batch) : BatchPlan where
  T := cutoff
  admits f δ := ∃ q ∈ controlSet, f = g q ∧ δ = cost q

lemma admits (g : Batch) {q : Control} (hq : q ∈ controlSet) :
    (plan g).admits (g q) (cost q) := ⟨q, hq, rfl, rfl⟩

/-- Qualitative hypotheses at an ordinary index. -/
structure Setup (g : Batch) : Prop where
  start (q : Control) (hq : q ∈ controlSet) : Start (30 * r0) (g q)
  varies : Varies (zone (30 * r0)) g
  pin (q : Control) (hq : q ∈ controlSet) (hp : Pin q) :
    ∀ p ∈ wall (30 * r0), Compatible (g q) p

lemma Setup.ready {g : Batch} (h : Setup g) : (plan g).Ready where
  time := cutoff_le
  size := by
    rintro _ _ ⟨q, hq, rfl, rfl⟩
    exact ⟨(cost_bounds q).1, (cost_bounds q).2.trans (slack_hi hq)⟩
  start := by
    rintro _ _ ⟨q, hq, rfl, rfl⟩
    exact (h.start q hq).mono time_lt.le

end Ordinary

variable [Dial]

section Uniform

variable [times : ∀ [UIdx], Moment]

/-- Propagate input estimates including exact pinning. Works both for
the Prelude and for checking ordinary boundedness. -/
lemma priced [Canvas.API] [CoreAPI]
    {g : Hy Batch} (h : Ev (Setup g))
    (he : ∀ (q : Hy Control) (p : Hy (V 4)), Ev (q ∈ controlSet) → Ev (p ∈ wall cutoff) →
      AllJetAt .base 1 (g q) p ∧ AllJetAt .base (slack q) (Q (g q)) p) :
    BatchPlan.Priced (plan g) where
  ready := by filter_upwards [h] with i h using h.ready
  full := by
    intro f δ hf p hp
    simp only [plan, ev_exists, ev_and] at hf
    obtain ⟨q, hq, hf, -⟩ := hf
    apply (he q p hq hp).1.congr
    filter_upwards [hf] with i hf
    rw [hf]
  defect := by
    intro f δ hf p hp
    simp only [plan, ev_exists, ev_and] at hf
    obtain ⟨q, hq, hf, hδ⟩ := hf
    suffices hk : AllJetAt .base δ (Q (g q)) p by
      apply hk.congr
      filter_upwards [hf] with i hf
      rw [hf]
    have hor : Ev (Pin q ∨ ¬ Pin q) := by filter_upwards with i using em _
    rcases ev_or.mp hor with hi | hi
    · intro k
      apply JetAt.of_bound (B := δ) .rfl
      filter_upwards [h, hq, hi, hδ, hp] with i h hq hi hδ hp
      exact ⟨((h.start q hq p (longer hp)).metric.Q_tensor).smooth.cd_nat k,
        by rw [h.pin q hq hi p (longer hp) hp.2 k, hδ]; exact (cost_bounds q).1⟩
    · apply (he q p hq hp).2.mono
      apply Budget.Bound.of_le
      · filter_upwards with i using m_pos.le.trans (slack_lo q)
      · filter_upwards [hδ, hi] with i hδ hi
        rw [hδ, cost_else hi]

end Uniform

lemma Setup.bounded [Moment] [Canvas.API] [CoreAPI]
    {g : Batch} (h : Setup g) : (plan g).Bounded := by
  refine priced (g := g) (ev_const.mpr h) ?_
  intro q p hq hp
  obtain ⟨i, hi, hn⟩ := compact_controlSet.exists_near hq
  obtain ⟨x, ⟨hx, hu, hv⟩, hnx⟩ :=
    (compact_ring cutoff (π / 2) (π / 2)).exists_near (x := p) (by
      filter_upwards [hp] with j hp using ⟨hp.1.le, hp.2.ge, hp.2.le⟩)
  have hw : x ∈ wall (30 * r0) := ⟨hx.trans_lt time_lt, hv.antisymm hu⟩
  have ht := (h.varies i hi x (wall_zone hw)).reindex
    (tendsto_nhdsWithin_iff.mpr ⟨hn, hq⟩)
  have hd := tends_Q ht (h.start i hi x hw).metric.det
  have ha : MatchJet (g q) (g i) p x :=
    fun _ => (ht.of_le (WithTop.coe_le_coe.mpr le_top)).nearJet hnx
  have hb : MatchJet (Q (g q)) (Q (g i)) p x :=
    fun _ => (hd.of_le (WithTop.coe_le_coe.mpr le_top)).nearJet hnx
  refine ⟨ha.all, hb.all.mono ?_⟩
  have hm : m ≲[.base] slack q := Budget.Bound.of_le (ev_const.mpr m_pos.le)
    (by filter_upwards with j using slack_lo q)
  simpa only [inv_mul_cancel₀ m_pos.ne', one_mul] using (Budget.Bound.const m⁻¹).mul hm

section Output

variable [Moment] [Canvas.API] [KV.CanvasAPI]

abbrev changeBy (g : Batch) : ArrayFamily :=
  fun a => (plan g).correction (g a.1) a.2

variable [Canvas.EmptyAPI] [CoreAPI] [CurvatureAPI]

lemma Setup.varies_change {g : Batch} (h : Setup g)
    (a : Control × Coeff) (ha : a ∈ rangeSet) {p : V 4} (hp : p ∈ zone cutoff) :
    TendsCAt ∞ (𝓝[rangeSet] a) (changeBy g) (changeBy g a) p := by
  have : (𝓝[rangeSet] a).NeBot := nhdsWithin_neBot_of_mem ha
  have hf : Tendsto Prod.fst (𝓝[rangeSet] a) (𝓝[controlSet] a.1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousAt.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using hx.1
  refine h.bounded.continuity (admits g ha.1)
    (b := a.2) (l := 𝓝[rangeSet] a) (v := fun x => g x.1) (u := Prod.snd) ?_ ?_
    (continuous_snd.continuousAt.mono_left nhdsWithin_le_nhds) hp
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact ⟨⟨_, admits g hx.1⟩, coeff_le hx.2⟩
  · intro q hq
    exact (h.varies _ ha.1 q (wall_zone (longer hq))).reindex hf

lemma Setup.support {g : Batch} (h : Setup g)
    (a : Control × Coeff) (ha : a ∈ rangeSet) {p : V 4} (hp : p ∈ zone cutoff)
    (hi : χ p < 1 ∨ Pin a.1 ∧ a.2 = 0) :
    changeBy g a p = 0 := by
  rcases hi with hi | ⟨hpin, he⟩
  · exact (plan g).catalog.realize_core (vacuum (g a.1) a.2).series hi
  · have had := admits g ha.1
    rw [cost_pin hpin] at had
    change (plan g).correction (g a.1) a.2 p = 0
    rw [he]
    exact h.bounded.pinned had hp

end Output

variable [Canvas.EmptyAPI] [CoreAPI] [Scene]
variable {g : Hy Batch}

lemma setup (h : Prelude g) : Ev (Setup g) := by
  filter_upwards [h.regular, h.early, h.varies] with i hr he hv
  refine ⟨?_, hv, fun q hq hi p hp => (he q hq p (wall_zone hp) hp.2).2 hi⟩
  intro q hq p hp
  have hg := CoreAPI.basic_metric (hr q hq p (wall_zone hp)).1
  have hi := past_wall hp.2.le
  refine ⟨hp.2, hg, Thick.of_wall (hg.smooth.sub (empty_tensor hi).smooth) hi ?_,
    Thick.of_wall hg.Q_tensor.smooth hi ?_, fun e => (by omega : False).elim⟩
  · filter_upwards [near_zone hp.1] with r ht hw
    exact (hr q hq r ⟨ht, hw.le⟩).2 hw
  · filter_upwards [near_zone hp.1] with r ht hw
    exact (he q hq r ⟨ht, hw.le⟩ hw).1

variable [Canvas.API]

lemma sound (h : Prelude g) : BatchPlan.Sound (plan g) := by
  have hs := setup h
  refine ⟨priced (times := Scene.moment) hs ?_, ?_⟩
  · intro q p hq hp
    have he : Ev (q ∈ controlSet ∧ p ∈ zone (30 * r0) ∧ χ p = π / 2) := by
      filter_upwards [hq, hp] with i hq hp using ⟨hq, wall_zone (longer hp), hp.2⟩
    refine ⟨?_, h.error he⟩
    have hd : AllJetAt .base 1 (g q - emptyMetric) p := by
      apply (h.close (q := q) (p := p) (by
        filter_upwards [he] with i he using ⟨he.1, he.2.1⟩)).mono
      apply Budget.Bound.of_le
      · filter_upwards with i using Real.rpow_nonneg M_pos.le _
      · filter_upwards with i using Mp_le_one (by norm_num)
    have ht : Ev (cutoff ≤ 30) := by filter_upwards with i using cutoff_le
    obtain ⟨_, hn, -⟩ := collar_near ht (p := p) (by
      filter_upwards [hp] with i hp using wall_collar hp)
    have ha := hd.add (AllJetAt.of_near EmptyAPI.smooth.contDiffAt hn)
    apply ha.congr
    filter_upwards with i
    exact Eventually.of_forall fun _ => (sub_add_cancel ..).symm
  · filter_upwards [hs] with i hs using hs.bounded

attribute [local instance] columns

variable [KV.CanvasAPI] [CurvatureAPI]

theorem complete (h : Prelude g) : Completion g (changeBy g) where
  varies := by
    filter_upwards [setup h] with i hs
    exact fun a ha _ hp => hs.varies_change a ha hp
  lip := by
    intro q b b' p he
    simp only [ev_and] at he
    obtain ⟨hq, hb, hb', hp⟩ := he
    refine (sound h).lip (g := g q) (d := cost q) (b := b) (b' := b') ?_ ?_ ?_ hp
    · filter_upwards [hq] with i hq using admits _ hq
    · filter_upwards [hb] with i hb using coeff_le hb
    · filter_upwards [hb'] with i hb' using coeff_le hb'
  regular := by
    filter_upwards [setup h] with i hs
    exact fun _ ha _ hp => hs.bounded.solution (admits _ ha.1) (coeff_le ha.2) hp
  support := by
    filter_upwards [setup h] with i hs
    exact fun a ha _ hp => hs.support a ha hp
  cost := by
    intro q p he
    obtain ⟨hq, hp⟩ := ev_and.mp he
    refine ((sound h).at_zero (g := g q) (d := cost q)
      (by filter_upwards [hq] with i hq using admits _ hq) hp).mono ?_
    apply Budget.Bound.of_le
    · filter_upwards with i using (cost_bounds q).1
    · filter_upwards with i using (cost_bounds q).2

end Preparation

attribute [local instance] columns

theorem wallPrep [Scene] [Dial] [KV.CanvasAPI] [Canvas.API] [Canvas.EmptyAPI]
    [CoreAPI] [CurvatureAPI] : WallPrep where
  complete hg := ⟨_, Preparation.complete hg⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Launch.WC.WallJet.wallPrep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.WallJet
