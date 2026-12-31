module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralQuasi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.StrongStarAt.WaveSpectralStrongStar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spectral.QuasiAux -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spectral.Tools

-- internal

/-!
# Quasi-compact families: abstract wave period principle [V, E2]

Hypothesis: `QuasiCompactAt A l B r`.
The main theorem, `tendsto_outerProj`, is norm continuity of
outer spectral projection at a fixed separating circle (at radius
r or greater). Also stability persists, with uniform exponential
decay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.QuasiCompactAt

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open ContinuousLinearMap Spectral -- internal
-- Uniform Banach hypotheses throughout. -- internal

set_option linter.unusedSectionVars false -- internal

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {ι : Type*} {A : ι → E →L[ℂ] E} {l : Filter ι} {B : E →L[ℂ] E} {r : ℝ}

/-! ## Uniform quasi-compactness -/

public theorem base (h : QuasiCompactAt A l B r) : QuasiCompact B r := /-impl-/ by
  obtain ⟨n, K, _, hn, hK, hc, hb, _⟩ := h.split
  exact ⟨h.pos, n, K, hn, hK, hb.trans_lt hc⟩

public theorem eventually (h : QuasiCompactAt A l B r) :
    ∀ᶠ i in l, QuasiCompact (A i) r := /-impl-/ by
  obtain ⟨n, K, _, hn, hK, hc, _, hb⟩ := h.split
  exact hb.mono fun i hi => ⟨h.pos, n, K, hn, hK, hi.trans_lt hc⟩

public theorem exists_lt (h : QuasiCompactAt A l B r) :
    ∃ s < r, QuasiCompactAt A l B s := /-impl-/ by
  obtain ⟨n, K, c, hn, hK, hc, hb⟩ := h.split
  obtain ⟨s, hs, hsr, hcs⟩ := lower_rate h.pos hc
  exact ⟨s, hsr, hs, h.strongStar, n, K, c, hn, hK, hcs, hb⟩

-- begin internal

local notation "End" => (E →L[ℂ] E)

variable {K : ι → E →L[ℂ] E} {k : E →L[ℂ] E}

lemma pass_bound [l.NeBot] (h : StrongStarAt A l B)
    {c : ℝ} (hb : ∀ᶠ i in l, ‖A i‖ ≤ c) : ‖B‖ ≤ c := by
  obtain ⟨i, hi⟩ := hb.exists
  exact B.opNorm_le_bound ((norm_nonneg _).trans hi) fun x =>
    le_of_tendsto (h.strong x).norm
      (hb.mono fun j hj => (A j).le_of_opNorm_le hj x)

lemma freeze (hk : Tendsto K l (𝓝 k)) {c d : ℝ}
    (hb : ∀ᶠ i in l, ‖A i - K i‖ ≤ c) (hd : c < d) :
    ∀ᶠ i in l, ‖A i - k‖ ≤ d := by
  filter_upwards [hb, Metric.tendsto_nhds.mp hk _ (sub_pos.mpr hd)] with i hi hi'
  rw [dist_eq_norm, lt_sub_iff_add_lt'] at hi'
  exact (norm_sub_le_norm_sub_add_norm_sub _ (K i) _).trans
    ((add_le_add_left hi _).trans hi'.le)

lemma pow_diff_lim {C : ι → E →L[ℂ] E} {D : E →L[ℂ] E}
    (h : StrongStarAt A l B) (h' : StrongStarAt C l D)
    (hc : Tendsto (fun i => A i - C i) l (𝓝 (B - D))) (hp : Cpt (B - D)) (n : ℕ) :
    Tendsto (fun i => A i ^ n - C i ^ n) l (𝓝 (B ^ n - D ^ n)) := by
  induction n with
  | zero => simp only [pow_zero, sub_self]; exact tendsto_const_nhds
  | succ n ih =>
    have e (X Y : End) : X ^ (n + 1) - Y ^ (n + 1) =
        (X ^ n - Y ^ n) * X + Y ^ n * (X - Y) := by
      rw [pow_succ, pow_succ, sub_mul, mul_sub, sub_add_sub_cancel]
    simp only [e]
    exact (h.tendsto_compact_comp ih (cpt_pow hp n)).add
      ((h'.pow n).tendsto_comp_compact hc hp)

lemma part_lim (h : StrongStarAt A l B) (hk : Cpt k) (n m : ℕ) :
    Tendsto (fun i => compactPart (A i) k n m) l (𝓝 (compactPart B k n m)) := by
  simp only [compactPart, pow_mul]
  apply pow_diff_lim (h.pow n) ((h.pow n).sub (.const k))
  · simp only [sub_sub_cancel]
    exact tendsto_const_nhds
  · rwa [sub_sub_cancel]

-- By taking powers we gain any constant ε in the quasi-compactness bound.

lemma amplify (h : QuasiCompactAt A l B r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (K : E →L[ℂ] E), 0 < n ∧ Cpt K ∧
      ‖B ^ n - K‖ < r ^ n * ε ∧ (∀ᶠ i in l, ‖A i ^ n - K‖ < r ^ n * ε) := by
  obtain ⟨n, k, c, hn, hk, hc, hB, hA⟩ := h.split
  obtain ⟨m, hm, hm'⟩ := grow_small ((norm_nonneg _).trans hB) hc hε
  rw [← pow_mul] at hm'
  have est (X : End) (hX : ‖X ^ n - k‖ ≤ c) : ‖X ^ (n * m) - compactPart X k n m‖ ≤ c ^ m :=
    (part_bound hm).trans (pow_le_pow_left₀ (norm_nonneg _) hX m)
  obtain ⟨d, hd, hd'⟩ := exists_between hm'
  refine ⟨n * m, _, Nat.mul_pos hn hm, cpt_part hk n m, (est B hB).trans_lt hm', ?_⟩
  have := freeze (A := fun i => A i ^ (n * m)) (part_lim h.strongStar hk n m)
    (hA.mono fun _ => est _) hd
  exact this.mono fun _ hi => hi.trans_lt hd'

-- end internal

/-- To establish uniform quasi-compactness one can subtract a moving
norm-convergent term (compact in the limit). -/
public theorem of_split [l.NeBot] (h : StrongStarAt A l B) (hr : 0 < r)
    {n : ℕ} (hn : 0 < n) {K : ι → E →L[ℂ] E} {C}
    (hc : Tendsto K l (𝓝 C)) (hcpt : IsCompactOperator C)
    {c : ℝ} (hc' : c < r ^ n)
    (hb : ∀ᶠ i in l, ‖A i ^ n - K i‖ ≤ c) :
    QuasiCompactAt A l B r := /-impl-/ by
  obtain ⟨d, hd, hd'⟩ := exists_between hc'
  have hbd := freeze (A := fun i => A i ^ n) hc hb hd
  exact ⟨hr, h, n, C, d, hn, hcpt, hd', pass_bound ((h.pow n).sub (.const C)) hbd, hbd⟩

public theorem of_high [l.NeBot] (h : StrongStarAt A l B) (hr : 0 < r)
    {n : ℕ} (hn : 0 < n) {S : E →L[ℂ] E} (hcpt : IsCompactOperator S)
    {c : ℝ} (hc : c < r ^ n)
    (hb : ∀ᶠ i in l, ‖A i ^ n * (1 - S)‖ ≤ c) :
    QuasiCompactAt A l B r := /-impl-/ by
  have hlim : Tendsto (fun i => A i ^ n * S) l (𝓝 (B ^ n * S)) :=
    (h.pow n).tendsto_comp_compact tendsto_const_nhds hcpt
  apply of_split h hr hn hlim (hcpt.clm_comp _) hc
  simpa only [mul_sub, mul_one] using hb

public theorem add_compact (h : QuasiCompactAt A l B r)
    {K : ι → E →L[ℂ] E} {C} (hc : Tendsto K l (𝓝 C)) (hcpt : IsCompactOperator C) :
    QuasiCompactAt (fun i => A i + K i) l (B + C) r := /-impl-/ by
  obtain ⟨n, S, c, hn, hS, hc', hB, hA⟩ := h.split
  obtain ⟨d, hd, hd'⟩ := exists_between hc'
  have hp : Cpt (B + C - B) := by rwa [add_sub_cancel_left]
  have hs := h.strongStar.add (.of_tendsto hc)
  have ht := (pow_diff_lim hs h.strongStar
    (by simpa only [add_sub_cancel_left] using hc) hp n).add_const S
  refine ⟨h.pos, hs, n, _, d, hn, (cpt_pow hp n).plus hS, hd', ?_, ?_⟩
  · rw [← sub_sub, sub_sub_cancel]
    exact hB.trans hd.le
  · apply freeze ht _ hd
    simpa only [← sub_sub, sub_sub_cancel] using hA

/-! ## Resolvent bound -/

-- begin internal
-- Finite power telescoping.

lemma tele (n : ℕ) {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : End), ‖T‖ ≤ M → ∀ z : ℂ, ‖z‖ ≤ R →
      ∀ x, ‖z ^ n • x - (T ^ n) x‖ ≤ C * ‖z • x - T x‖ := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun T _ z _ x => ?_⟩
    rw [pow_zero, pow_zero, one_smul, show (1 : End) x = x from rfl,
      sub_self, norm_zero, zero_mul]
  | succ n ih =>
    obtain ⟨C, hC, hb⟩ := ih
    refine ⟨R ^ n + M * C, add_nonneg (pow_nonneg hR _) (mul_nonneg hM hC),
      fun T hT z hz x => ?_⟩
    rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_smul,
      ← sub_add_sub_cancel _ (T (z ^ n • x)), ← map_sub,
      map_smul, ← smul_sub, add_mul, mul_assoc M]
    refine (norm_add_le _ _).trans
      (add_le_add ?_ (T.le_of_opNorm_le_of_le hT (hb T hT z hz x)))
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz n) (norm_nonneg _)

-- The key smallness coming from strong-star, uniform on compact
-- subsets of the resolvent set.

lemma uniform_K (h : StrongStarAt A l B) (hk : Cpt k)
    {s : Set ℂ} (hc : IsCompact s) (hs : s ⊆ resolventSet ℂ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ z ∈ s, ‖k * resolvent B z * (A i - B)‖ ≤ ε := by
  apply mem_iff_ultrafilter.mpr
  intro u hu
  apply ultra_all
  intro z hz
  obtain ⟨w, hw, ht⟩ := compact_lim hc hz
  have hR := (spectrum.hasDerivAt_resolvent_const_left (hs hw)).continuousAt
  have hkR : Tendsto (fun i => k * resolvent B (z i)) (u : Filter ι) (𝓝 (k * resolvent B w)) :=
    (hR.tendsto.comp ht).const_mul k
  have hlim := ((h.filter_mono hu).sub (.const B)).tendsto_compact_comp hkR (hk.right _)
  rw [sub_self, comp_zero] at hlim
  exact hlim.norm.eventually (ge_mem_nhds (by simpa only [norm_zero] using hε))

lemma coercive (h : QuasiCompactAt A l B r)
    {s : Set ℂ} (hc : IsCompact s) (hs : s ⊆ resolventSet ℂ B)
    (hr : ∀ z ∈ s, r ≤ ‖z‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ z ∈ s, ∀ x, ‖x‖ ≤ C * ‖z • x - A i x‖ := by
  obtain ⟨n, k, c, _, hk, hc', _, hb⟩ := h.split
  obtain ⟨M, hM⟩ := h.strongStar.bound
  obtain ⟨R, hR⟩ := hc.bddAbove_image continuous_norm.continuousOn
  obtain ⟨C, hC, hT⟩ := tele (E := E) n (le_max_left 0 M) (le_max_left 0 R)
  have hcont : ContinuousOn (resolvent B) s := fun _ hz =>
    (spectrum.hasDerivAt_resolvent_const_left (hs hz)).continuousAt.continuousWithinAt
  obtain ⟨D, hD⟩ := hc.bddAbove_image ((continuousOn_const (c := k)).mul hcont).norm
  let δ := (r ^ n - c) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hc')
  have hK := uniform_K h.strongStar hk hc hs hδ
  refine ⟨(C + max D 0) / δ, div_nonneg (add_nonneg hC (le_max_right _ _)) hδ.le, ?_⟩
  filter_upwards [hb, hM, hK] with i hi hiM hiK
  intro z hz x
  let d := z • x - A i x
  -- Split zⁿ x relative to (A i)^n, then relative to k.
  have h1 : r ^ n * ‖x‖ ≤ C * ‖d‖ + (c * ‖x‖ + ‖k x‖) := calc
    _ ≤ ‖z ^ n • x‖ := by
      rw [norm_smul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.pos.le (hr z hz) _) (norm_nonneg _)
    _ ≤ _ :=
      (norm_le_norm_sub_add _ _).trans (add_le_add
        (hT _ (hiM.trans (le_max_right _ _)) z ((hR ⟨z, hz, rfl⟩).trans (le_max_right _ _)) x)
        ((norm_le_norm_sub_add _ _).trans (add_le_add_left
          ((A i ^ n - k).le_of_opNorm_le hi x) _)))
  -- Estimate k x by writing x using the limiting resolvent.
  have h2 : ‖k x‖ ≤ max D 0 * ‖d‖ + δ * ‖x‖ := by
    have he : d + (A i - B) x = (z • 1 - B : End) x :=
      sub_add_sub_cancel _ _ _
    have e : (k * resolvent B z) (d + (A i - B) x) = k x := by
      rw [he, ← mul_apply_eq_comp, mul_assoc, R_left (hs hz), mul_one]
    rw [← e, map_add]
    exact (norm_add_le _ _).trans (add_le_add
      ((k * resolvent B z).le_of_opNorm_le ((hD ⟨z, hz, rfl⟩).trans (le_max_left _ _)) d)
      ((k * resolvent B z * (A i - B)).le_of_opNorm_le (hiK z hz) x))
  change ‖x‖ ≤ _ * ‖d‖
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  unfold δ at h2 ⊢
  linarith only [h1, h2]

-- end internal

public theorem resolvent_bound (h : QuasiCompactAt A l B r)
    {s : Set ℂ} (hc : IsCompact s) (hs : s ⊆ resolventSet ℂ B)
    (hr : ∀ z ∈ s, r ≤ ‖z‖) :
    ∃ C : ℝ, ∀ᶠ i in l, s ⊆ resolventSet ℂ (A i) ∧ ∀ z ∈ s, ‖resolvent (A i) z‖ ≤ C := /-impl-/ by
  obtain ⟨C, hC, hb⟩ := coercive h hc hs hr
  refine ⟨C, ?_⟩
  filter_upwards [h.eventually, hb] with i hi hbi
  have hmem : s ⊆ resolventSet ℂ (A i) := by
    intro z hz
    by_contra hn
    obtain ⟨x, hx, hx'⟩ := hi.exists_eigenvector (hr z hz) hn
    have he := hbi z hz x
    rw [hx', sub_self, norm_zero, mul_zero] at he
    exact hx (norm_le_zero_iff.mp he)
  refine ⟨hmem, fun z hz => (resolvent (A i) z).opNorm_le_bound hC fun x => ?_⟩
  refine (hbi z hz _).trans_eq ?_
  have e : z • resolvent (A i) z x - A i (resolvent (A i) z x) = x :=
    DFunLike.congr_fun (R_right (hmem hz)) x
  rw [e]

-- begin internal

structure BGap (X : End) (s C : ℝ) : Prop where
  gap : CircleGap X s
  bound : ∀ z : ℂ, ‖z‖ = s → ‖resolvent X z‖ ≤ C

lemma gap_bound (h : QuasiCompactAt A l B r)
    {s : ℝ} (hrs : r ≤ s) (hg : CircleGap B s) :
    ∃ C : ℝ, 0 < C ∧ BGap B s C ∧ ∀ᶠ i in l, BGap (A i) s C := by
  obtain ⟨D, hD, hb⟩ := exists_bound hg
  obtain ⟨C, hC⟩ := h.resolvent_bound (isCompact_sphere (0 : ℂ) s)
    (fun z hz => hg.mem z (mem_sphere_zero_iff_norm.mp hz))
    (fun _ hz => hrs.trans_eq (mem_sphere_zero_iff_norm.mp hz).symm)
  refine ⟨max D C, hD.trans_le (le_max_left _ _), ⟨hg,
    fun z hz => (hb z hz).trans (le_max_left _ _)⟩, ?_⟩
  exact hC.mono fun i hi =>
    ⟨⟨hg.pos, fun _ hz => hi.1 (mem_sphere_zero_iff_norm.mpr hz)⟩,
      fun z hz => (hi.2 z (mem_sphere_zero_iff_norm.mpr hz)).trans (le_max_right _ _)⟩

-- end internal

public theorem eventually_gap (h : QuasiCompactAt A l B r) {s : ℝ} (hrs : r ≤ s)
    (hgap : CircleGap B s) : ∀ᶠ i in l, CircleGap (A i) s := /-impl-/ by
  obtain ⟨_, _, _, hgs⟩ := gap_bound h hrs hgap
  exact hgs.mono fun _ => BGap.gap

/-! ## Continuity of projection -/

-- begin internal

lemma R_diff {X Y : End} {z : ℂ} (hx : z ∈ resolventSet ℂ X) (hy : z ∈ resolventSet ℂ Y) :
    resolvent X z - resolvent Y z = resolvent Y z * (X - Y) * resolvent X z := by
  rw [show X - Y = (z • 1 - Y) - (z • 1 - X) by rw [sub_sub_sub_cancel_left], mul_sub, sub_mul,
    R_left hy, one_mul, mul_assoc, R_right hx, mul_one]

-- Key application: for fixed compact k, composition on the left by
-- k gives norm convergence of the Laurent coefficients from the circle.

lemma coef_diff {X Y : End} {s C δ : ℝ} (hC : 0 ≤ C) (hx : CircleGap X s)
    (hy : CircleGap Y s)
    (hb : ∀ z : ℂ, ‖z‖ = s → ‖resolvent X z‖ ≤ C)
    (hd : ∀ z : ℂ, ‖z‖ = s → ‖k * resolvent Y z * (X - Y)‖ ≤ δ) (m : ℤ) :
    ‖k * coef X s m - k * coef Y s m‖ ≤ s * (s ^ m * (δ * C)) := by
  let L := ContinuousLinearMap.mul ℂ (E →L[ℂ] E) k
  change ‖L _ - L _‖ ≤ _
  unfold coef
  rw [← map_sub, ← smul_sub, ← circleIntegral.integral_sub (int_pow_R hx m) (int_pow_R hy m),
    map_smul, map_circle L (f := fun z => z ^ m • resolvent X z - z ^ m • resolvent Y z)
      ((int_pow_R hx m).sub (int_pow_R hy m))]
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hx.pos.le
  intro z hz
  have hz' := mem_sphere_zero_iff_norm.mp hz
  rw [← smul_sub, map_smul, norm_smul, norm_zpow, hz']
  apply mul_le_mul_of_nonneg_left _ (zpow_pos hx.pos m).le
  change ‖k * _‖ ≤ _
  rw [R_diff (hx.mem z hz') (hy.mem z hz'), ← mul_assoc, ← mul_assoc]
  exact (norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_left (hb z hz') (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hd z hz') hC))

-- Approximate the projection in norm by such a product.

lemma near_proj {X : End} {s C ε : ℝ} (hC : 0 < C) (hx : BGap X s C)
    {n : ℕ} (hn : 0 < n) (hb : ‖X ^ n - k‖ < s ^ n * (ε / (C * s))) :
    dist (outerProj X s) (-(k * coef X s (-n))) < ε := by
  have he := (cut hx.gap.left.gap).pow_step 0 n
  rw [zero_add] at he
  have hp : X ^ n * -(coef X s (-n)) = outerProj X s := by
    change _ = outerProj X s at he
    rwa [negLim_eq hx.gap, raw, ite_eq_right hn.ne', zero_sub] at he
  rw [dist_eq_norm, ← hp, ← mul_neg, ← sub_mul]
  apply rem_small hx.gap.pos (mul_pos hC hx.gap.pos) hb
  rw [norm_neg]
  exact (coef_bound hx.gap hx.bound (-n)).trans_eq (by
    rw [add_comm, zpow_add₀ hx.gap.pos.ne', zpow_one, zpow_neg, zpow_natCast, inv_pow, mul_assoc])

-- end internal

public theorem tendsto_outerProj (h : QuasiCompactAt A l B r) {s : ℝ} (hrs : r ≤ s)
    (hgap : CircleGap B s) :
    Tendsto (fun i => outerProj (A i) s) l (𝓝 (outerProj B s)) := /-impl-/ by
  obtain ⟨C, hC, hg, hgs⟩ := gap_bound h hrs hgap
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' : 0 < ε / 3 := by positivity
  have hp := div_pos hε' (mul_pos hC hg.gap.pos)
  obtain ⟨n, k, hn, hk, hB, hA⟩ := amplify h hp
  have hle := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.pos.le hrs n) hp.le
  have hc : Continuous (fun δ => s * (s ^ (-n : ℤ) * (δ * C))) := by fun_prop
  obtain ⟨δ, hδ, hδ'⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually
    ((hc.tendsto 0).eventually (eventually_lt_nhds
      (show s * (s ^ (-n : ℤ) * (0 * C)) < ε / 3 by simpa using hε')))).exists
  have hK := uniform_K h.strongStar hk (isCompact_sphere (0 : ℂ) s)
    (fun z hz => hg.gap.mem z (mem_sphere_zero_iff_norm.mp hz)) hδ
  filter_upwards [hgs, hA, hK] with i hi hb hd
  have hcoef := (coef_diff hC.le hi.gap hg.gap hi.bound
    (fun z hz => hd z (mem_sphere_zero_iff_norm.mpr hz)) (-n)).trans_lt hδ'
  rw [← dist_eq_norm, ← dist_neg_neg] at hcoef
  have h1 := near_proj hC hi hn (hb.trans_le hle)
  have h2 := near_proj hC hg hn (hB.trans_le hle)
  rw [dist_comm] at h2
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add h1 hcoef) h2).trans_eq (by ring))

/-! ## Consequences -/

-- begin internal

lemma proj_inj {X Y : End} (hX : X * X = X) (hd : dist X Y < 1) :
    ∀ x ∈ X.range, Y x = 0 → x = 0 := by
  rintro _ ⟨x, rfl⟩ he
  by_contra hn
  change Y (X x) = 0 at he
  have hb := (X - Y).le_opNorm (X x)
  rw [sub_apply, he, sub_zero, ← mul_apply_eq_comp, hX, ← dist_eq_norm] at hb
  exact hb.not_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) hd)

lemma rank_le {X Y : End} [FiniteDimensional ℂ Y.range]
    (hX : X * X = X) (hd : dist X Y < 1) :
    Module.finrank ℂ X.range ≤ Module.finrank ℂ Y.range := by
  let T := Y.toLinearMap.rangeRestrict.comp X.range.subtype
  exact LinearMap.finrank_le_finrank_of_injective (f := T)
    ((injective_iff_map_eq_zero _).mpr fun x hx =>
      Subtype.ext (proj_inj hX hd _ x.property (congrArg Subtype.val hx)))

lemma proj_ev_zero (h : QuasiCompactAt A l B r)
    {s : ℝ} (hrs : r ≤ s) (hg : CircleGap B s) (hz : outerProj B s = 0) :
    ∀ᶠ i in l, outerProj (A i) s = 0 := by
  have hc := h.tendsto_outerProj hrs hg
  rw [hz] at hc
  filter_upwards [h.eventually_gap hrs hg, Metric.tendsto_nhds.mp hc 1 zero_lt_one] with i hi hdi
  exact ext fun x => proj_inj hi.left.idempotent hdi _ ⟨x, rfl⟩ rfl

-- end internal

public theorem eventually_rank (h : QuasiCompactAt A l B r) {s : ℝ} (hrs : r ≤ s)
    (hgap : CircleGap B s) :
    ∀ᶠ i in l, Module.finrank ℂ (outerProj (A i) s).range =
      Module.finrank ℂ (outerProj B s).range := /-impl-/ by
  have ht := Metric.tendsto_nhds.mp (h.tendsto_outerProj hrs hgap) 1 zero_lt_one
  filter_upwards [h.eventually, ht] with i hi hd
  have := (hi.mono hrs).finite
  have := (h.base.mono hrs).finite
  exact le_antisymm (rank_le (hi.mono hrs).left.idempotent hd)
    (rank_le hgap.left.idempotent ((dist_comm _ _).trans_lt hd))

public theorem eventually_isStable (h : QuasiCompactAt A l B 1) (hs : IsStable B) :
    ∀ᶠ i in l, IsStable (A i) := /-impl-/ by
  have hg : CircleGap B 1 :=
    ⟨zero_lt_one, fun _ hz => hs.mem_resolventSet hz.ge⟩
  have he := proj_ev_zero h le_rfl hg (h.base.isStable_iff.mp hs)
  exact (h.eventually.and he).mono fun _ hi => hi.1.isStable_iff.mpr hi.2

public theorem uniform_exp_bound (h : QuasiCompactAt A l B 1) (hs : IsStable B) :
    ∃ (q C : ℝ), 0 < q ∧ q < 1 ∧ 0 < C ∧
      ∀ᶠ i in l, ∀ n : ℕ, ‖A i ^ n‖ ≤ C * q ^ n := /-impl-/ by
  obtain ⟨s, hs1, hq⟩ := h.exists_lt
  have hl := h.base.left
  obtain ⟨q, hg, hp, hsq, hq1⟩ := (hl.gap.and (hl.eventually_outerProj.and
    (Ioo_mem_nhdsLT hs1))).exists
  obtain ⟨C, hC, _, hgs⟩ := gap_bound hq hsq.le hg
  have hz := proj_ev_zero hq hsq.le hg (hp.trans (h.base.isStable_iff.mp hs))
  refine ⟨q, C * q, hg.pos, hq1, mul_pos hC hg.pos, ?_⟩
  filter_upwards [hz, hgs] with i hi hgi n
  have hb := hgi.gap.norm_pow_mul_one_sub hgi.bound n
  rwa [hi, sub_zero, mul_one, pow_succ', ← mul_assoc] at hb

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.QuasiCompactAt
