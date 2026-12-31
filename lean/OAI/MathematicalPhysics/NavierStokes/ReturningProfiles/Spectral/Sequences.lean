module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral.Split
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Bounded sequences

Shift invertibility and real analytic substitution, used both for
recovery of orbit sequences and for solving the tracking problem.
-/

open scoped OAI.Analysis.NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral
open scoped Analysis.NormEstimates.FastNormed

/-!
## Shifts on bounded sequences

We shift by precomposition with a partial map (fill missing values by zero).
They commute with pointwise linear operators. A power decay bound on a
linear operator still controls the shifted powers, so `1 - L` is invertible
for such a shifted operator `L`.
-/

public section
namespace Sequences

open BoundedContinuousFunction

variable {X Y ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace ι]

/-- Pointwise operator. -/
@[expose] def post (T : X →L[ℝ] Y) : (ι →ᵇ X) →L[ℝ] (ι →ᵇ Y) :=
  T.compLeftContinuousBounded ι

@[simp] theorem post_apply (T : X →L[ℝ] Y) (x : ι →ᵇ X) (i : ι) :
    post T x i = T (x i) := rfl

theorem post_mul (T S : X →L[ℝ] X) :
    post (ι := ι) T * post S = post (T * S) := rfl

theorem post_pow (T : X →L[ℝ] X) (n : ℕ) :
    post (ι := ι) T ^ n = post (T ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, post_mul, pow_succ]

theorem post_norm (T : X →L[ℝ] Y) : ‖post (ι := ι) T‖ ≤ ‖T‖ :=
  (post T).opNorm_le_bound (norm_nonneg _) fun x =>
    (norm_le (by positivity)).mpr fun i => T.le_opNorm_of_le (x.norm_coe_le_norm i)

theorem post_zero : post (ι := ι) (0 : X →L[ℝ] Y) = 0 := rfl

section
variable [DiscreteTopology ι]

/-- Package a uniformly bounded family as an operator. -/
@[expose] def family (A : ι → X →L[ℝ] Y) {C : ℝ} (hc : 0 ≤ C) (h : ∀ i, ‖A i‖ ≤ C) :
    X →L[ℝ] (ι →ᵇ Y) :=
  have hb (i) (x) : ‖A i x‖ ≤ C * ‖x‖ := (A i).le_of_opNorm_le (h i) x
  let L : X →ₗ[ℝ] (ι →ᵇ Y) :=
    { toFun := fun x => ofNormedAddCommGroupDiscrete _ _ fun i => hb i x
      map_add' := fun _ _ => ext fun i => (A i).map_add _ _
      map_smul' := fun _ _ => ext fun i => (A i).map_smul .. }
  L.mkContinuous C (fun x => (norm_le (by positivity)).mpr fun i => hb i x)

theorem family_norm (A : ι → X →L[ℝ] Y) {C : ℝ} (hc : 0 ≤ C) (h : ∀ i, ‖A i‖ ≤ C) :
    ‖family A hc h‖ ≤ C :=
  (family A hc h).opNorm_le_bound hc fun x =>
    (norm_le (by positivity)).mpr fun i => (A i).le_of_opNorm_le (h i) x
end

section
variable {κ : Type*} [TopologicalSpace κ] [DiscreteTopology κ]
  {φ : κ → Option ι} {i : ι} {j : κ}

private def opt : Option ι → ((ι →ᵇ X) →L[ℝ] X)
  | none => 0
  | some i => evalCLM ℝ i

private theorem norm_opt (o : Option ι) : ‖opt (X := X) o‖ ≤ 1 := by
  cases o with
  | none => simp [opt]
  | some i =>
    exact (opt (X := X) (some i)).opNorm_le_bound zero_le_one fun x => by
      rw [one_mul]
      exact x.norm_coe_le_norm i

/-- Precomposition and zero fill. -/
def pull (φ : κ → Option ι) : (ι →ᵇ X) →L[ℝ] (κ →ᵇ X) :=
  family (fun j => opt (φ j)) zero_le_one (fun _ => norm_opt _)

theorem pull_some (h : φ j = some i) (x : ι →ᵇ X) : pull φ x j = x i := by
  show opt (φ j) x = _
  rw [h]
  rfl

theorem pull_none (h : φ j = none) (x : ι →ᵇ X) : pull φ x j = 0 := by
  show opt (φ j) x = _
  rw [h]
  rfl

theorem pull_norm (φ : κ → Option ι) : ‖pull (X := X) φ‖ ≤ 1 :=
  family_norm _ _ _
end

theorem unit_sum {R : Type*} [Ring R] {a b : R} (hz : a * b = 0)
    (ha : IsUnit (1 - a)) (hb : IsUnit (1 - b)) : IsUnit (1 - (a + b)) := by
  have e : (1 - a) * (1 - b) = 1 - (a + b) := by
    rw [mul_sub, mul_one, sub_mul, hz, one_mul, sub_zero, sub_sub]
  rw [← e]
  exact ha.mul hb

theorem unit_step {R : Type*} [NormedRing R] [CompleteSpace R] {x : R}
    {n : ℕ} (h : ‖x ^ n‖ < 1) : IsUnit (1 - x) := by
  have hc : Commute (1 - x) (∑ i ∈ Finset.range n, x ^ i) :=
    (mul_neg_geom_sum x n).trans (geom_sum_mul_neg x n).symm
  have ht := isUnit_one_sub_of_norm_lt_one h
  rw [← mul_neg_geom_sum] at ht
  exact (hc.isUnit_mul_iff.mp ht).1

variable [DiscreteTopology ι]

theorem pull_commute (φ : ι → Option ι) (T : X →L[ℝ] X) :
    Commute (pull φ) (post T) := by
  show pull φ * post T = post T * pull φ
  ext x i
  rw [mul_apply_eq_comp, mul_apply_eq_comp, post_apply]
  cases h : φ i with
  | some j => rw [pull_some h, pull_some h, post_apply]
  | none => rw [pull_none h, pull_none h, map_zero]

variable [CompleteSpace X]

private theorem unit_pull {T : X →L[ℝ] X} {n : ℕ} (hn : 0 < n) (h : ‖T ^ n‖ < 1)
    (φ : ι → Option ι) :
    IsUnit (1 - pull φ * post T) := by
  apply unit_step (n := n)
  rw [(pull_commute φ T).mul_pow, post_pow]
  have hp : ‖pull (X := X) φ ^ n‖ ≤ 1 :=
    (norm_pow_le' _ hn).trans (pow_le_one₀ (norm_nonneg _) (pull_norm _))
  exact (norm_mul_le _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hp).trans_lt
    ((post_norm _).trans_lt h))

open Filter in
theorem unit_weighted (M P : X →L[ℝ] X) (hp : P * P = P) (hc : Commute M P)
    {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (htr : t * r < 1)
    (h : Rate (fun n => M ^ n * P) r)
    (φ : ι → Option ι) :
    IsUnit (1 - pull φ * post (t • (M * P))) := by
  obtain ⟨C, -, hb⟩ := h
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg ht hr) htr).const_mul C
  obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop 0).and
    (hl.eventually_lt_const (u := 1) (by simp))).exists
  refine unit_pull hn ?_ φ
  rw [smul_pow, norm_smul, Real.norm_of_nonneg (pow_nonneg ht n), hc.mul_pow,
    IsIdempotentElem.pow_eq hp hn.ne']
  refine (mul_le_mul_of_nonneg_left (hb n) (pow_nonneg ht _)).trans_lt ?_
  rwa [mul_left_comm, ← mul_pow]

end Sequences
end

/-!
## Analytic substitution on bounded sequences

For `f` analytic near `y`, and weights `0<w_j≤1`, consider
`(a,b) ↦ (w_j⁻¹ • (f(y+a_j+w_j • b_j) - f(y+a_j)))_j`
on a neighborhood of zero in pairs of bounded sequences.

Taylor coefficients lift term by term. The norm of a lifted coefficient
of degree `n` is at most `4^n` times the original: in the multilinear
difference one input carries `w_j`, cancelling the inverse weight.
Thus we get an analytic map. As a special case we get ordinary
(unweighted) substitution.
-/

open scoped NNReal ENNReal Topology
open BoundedContinuousFunction

variable {X Y Z ι : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [TopologicalSpace ι] [DiscreteTopology ι]

private theorem lift_mlm {n : ℕ} (p : ι → (Z [×n]→L[ℝ] Y))
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖p i‖ ≤ C) :
    ∃ q : Z [×n]→L[ℝ] (ι →ᵇ Y), ‖q‖ ≤ C ∧ ∀ v i, q v i = p i v := by
  let q : MultilinearMap ℝ (fun _ : Fin n => Z) (ι →ᵇ Y) :=
    { toFun := fun v => ofNormedAddCommGroupDiscrete _ _
        (fun i => ContinuousMultilinearMap.le_of_opNorm_le (h i) v)
      map_update_add' := fun v j a b => ext fun i => (p i).map_update_add v j a b
      map_update_smul' := fun v j a b => ext fun i => (p i).map_update_smul v j a b }
  have hq (v) : ‖q v‖ ≤ C * ∏ j, ‖v j‖ := (norm_le (by positivity)).mpr
    (fun i => ContinuousMultilinearMap.le_of_opNorm_le (h i) v)
  exact ⟨q.mkContinuous _ hq, ContinuousMultilinearMap.opNorm_le_bound hC hq, fun _ _ => rfl⟩

private def diff {n : ℕ} (p : X [×n]→L[ℝ] Y) (A B : Z →L[ℝ] X) (w : ℝ) :
    Z [×n]→L[ℝ] Y :=
  w⁻¹ • (p.compContinuousLinearMap (fun _ => A) - p.compContinuousLinearMap (fun _ => B))

private theorem norm_diff {n : ℕ} (p : X [×n]→L[ℝ] Y)
    {A B : Z →L[ℝ] X} {w : ℝ} (hw : 0 < w)
    (ha : ‖A‖ ≤ 2) (hb : ‖B‖ ≤ 2) (hd : ‖A - B‖ ≤ w) :
    ‖diff p A B w‖ ≤ ‖p‖ * 4 ^ n := by
  let a := fun _ : Fin n => A
  let b := fun _ : Fin n => B
  let T := p.compContinuousLinearMapLRight (E := fun _ => Z)
  have ht : ‖T‖ ≤ ‖p‖ := p.norm_compContinuousLinearMapLRight_le _
  show ‖w⁻¹ • (T a - T b)‖ ≤ _
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hw.le, inv_mul_le_iff₀ hw]
  refine (T.norm_image_sub_le a b).trans ?_
  rw [Fintype.card_fin, mul_comm w, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, ← mul_assoc ‖p‖]
  have hm : max ‖a‖ ‖b‖ ≤ 2 := max_le
    ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun _ => ha))
    ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun _ => hb))
  have hp : max ‖a‖ ‖b‖ ^ (n-1) ≤ 2 ^ n :=
    (pow_le_pow_left₀ (by positivity) hm (n-1)).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..))
  gcongr
  · exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  · exact (pi_norm_le_iff_of_nonneg hw.le).mpr (fun _ => hd)

private theorem diff_substitution [CompleteSpace Y] {f : X → Y} {y : X}
    (hf : AnalyticAt ℝ f y)
    {A B : ι → Z →L[ℝ] X} {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ha : ∀ i, ‖A i‖ ≤ 2)
    (hb : ∀ i, ‖B i‖ ≤ 2) (hd : ∀ i, ‖A i - B i‖ ≤ w i) :
    ∃ g : Z → (ι →ᵇ Y), AnalyticAt ℝ g 0 ∧
      ∀ᶠ z in 𝓝 0, ∀ i, g z i = (w i)⁻¹ • (f (y + A i z) - f (y + B i z)) := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨q, hq, he⟩ : ∃ q : FormalMultilinearSeries ℝ Z (ι →ᵇ Y),
      (∀ n, ‖q n‖ ≤ ‖p n‖ * 4 ^ n) ∧
      ∀ n v i, q n v i = diff (p n) (A i) (B i) (w i) v := by
    choose q hq he using fun n => lift_mlm _ (by positivity)
      (fun i => norm_diff (p n) (hw i) (ha i) (hb i) (hd i))
    exact ⟨q, hq, he⟩
  have hr : 0 < q.radius := by
    obtain ⟨s, hs, hs'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
    obtain ⟨C, _, hc⟩ := p.norm_mul_pow_le_of_lt_radius (hs'.trans_le hp.r_le)
    rw [ENNReal.coe_pos] at hs
    refine lt_of_lt_of_le ?_ (q.le_radius_of_bound C (r := s / 4) (fun n => ?_))
    · rw [ENNReal.coe_pos]; positivity
    · refine (mul_le_mul_of_nonneg_right (hq n) (by positivity)).trans ?_
      rw [mul_assoc, ← mul_pow, NNReal.coe_div, NNReal.coe_ofNat,
        mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
      exact hc n
  have ht := q.hasFPowerSeriesOnBall hr
  refine ⟨q.sum, ht.analyticAt, ?_⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (Metric.eball_mem_nhds (0 : X) hp.r_pos)
  have hn : ∀ᶠ z : Z in 𝓝 0, 2 * ‖z‖ < ε :=
    (continuous_const.mul continuous_norm).continuousAt.eventually (gt_mem_nhds (by simpa))
  filter_upwards [hn, Metric.eball_mem_nhds (0 : Z) hr] with z hz hzr i
  have hall (L : Z →L[ℝ] X) (hL : ‖L‖ ≤ 2) : L z ∈ Metric.eball 0 r := by
    refine hsub ?_
    rw [Metric.mem_ball, dist_zero_right]
    exact (L.le_opNorm z).trans_lt ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_lt hz)
  have hs := ht.hasSum hzr
  rw [zero_add] at hs
  have hsi : HasSum (fun n => q n (fun _ => z) i) (q.sum z i) :=
    hs.mapL (evalCLM ℝ i)
  simp_rw [he] at hsi
  exact hsi.unique (((hp.hasSum (hall _ (ha i))).sub (hp.hasSum (hall _ (hb i)))).const_smul _)

variable [CompleteSpace Y] {f : X → Y} {y : X}
variable {M : X →L[ℝ] Y}

public theorem substitution_weighted (hf : AnalyticAt ℝ f y) (hm : HasFDerivAt f M y)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hw' : ∀ i, w i ≤ 1) :
    ∃ g : (ι →ᵇ X) × (ι →ᵇ X) → (ι →ᵇ Y), AnalyticAt ℝ g 0 ∧
      HasFDerivAt g (Sequences.post M ∘L .snd ..) 0 ∧
      ∀ᶠ z in 𝓝 0, ∀ i, g z i = (w i)⁻¹ • (f (y + z.1 i + w i • z.2 i) - f (y + z.1 i)) := by
  let S := (ι →ᵇ X) × (ι →ᵇ X)
  let B (i : ι) : S →L[ℝ] X := evalCLM ℝ i ∘L ContinuousLinearMap.fst ..
  let D (i : ι) : S →L[ℝ] X := w i • (evalCLM ℝ i ∘L ContinuousLinearMap.snd ..)
  have hb (i) : ‖B i‖ ≤ 1 := by
    refine (B i).opNorm_le_bound zero_le_one (fun z => ?_)
    rw [one_mul]
    exact (z.1.norm_coe_le_norm i).trans (norm_fst_le z)
  have hd (i) : ‖D i‖ ≤ w i := by
    refine (D i).opNorm_le_bound (hw i).le (fun z => ?_)
    show ‖w i • z.2 i‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (hw i).le]
    exact mul_le_mul_of_nonneg_left ((z.2.norm_coe_le_norm i).trans (norm_snd_le z)) (hw i).le
  have ha (i) : ‖B i + D i‖ ≤ 2 :=
    (norm_add_le ..).trans
      ((add_le_add (hb i) ((hd i).trans (hw' i))).trans (by norm_num))
  obtain ⟨g, hg, he⟩ := diff_substitution hf hw ha
    (fun i => (hb i).trans (by norm_num)) (fun i => by rw [add_sub_cancel_left]; exact hd i)
  refine ⟨g, hg, ?_, ?_⟩
  · have chain (L : S →L[ℝ] X) : HasFDerivAt (fun z => f (y + L z)) (M ∘L L) 0 := by
      have hm' : HasFDerivAt f M (y + L 0) := by simpa
      exact hm'.comp (f := fun z => y + L z) 0 (L.hasFDerivAt.const_add _)
    have dh := hg.differentiableAt.hasFDerivAt
    suffices fderiv ℝ g 0 = Sequences.post M ∘L .snd .. by rwa [← this]
    refine ContinuousLinearMap.ext fun v => ext fun i => ?_
    have h₁ := (evalCLM ℝ i).hasFDerivAt.comp _ dh
    have h₂ := ((chain (B i + D i)).sub (chain (B i))).const_smul (w i)⁻¹
    have eq := h₁.unique (h₂.congr_of_eventuallyEq (he.mono fun _ h => h i))
    refine (DFunLike.congr_fun eq v).trans ?_
    show (w i)⁻¹ • (M (B i v + w i • v.2 i) - M (B i v)) = M (v.2 i)
    rw [map_add, map_smul, add_sub_cancel_left, inv_smul_smul₀ (hw i).ne']
  · filter_upwards [he] with z hz i
    rw [add_assoc]
    exact hz i

public theorem substitution (ι : Type*) [TopologicalSpace ι] [DiscreteTopology ι]
    (hf : AnalyticAt ℝ f y) (hm : HasFDerivAt f M y) :
    ∃ g : (ι →ᵇ X) → (ι →ᵇ Y), AnalyticAt ℝ g 0 ∧ HasFDerivAt g (Sequences.post M) 0 ∧
      ∀ᶠ z in 𝓝 0, ∀ i, g z i = f (y + z i) - f y := by
  obtain ⟨g, hg, hd, he⟩ := substitution_weighted hf hm (w := fun _ : ι => 1)
    (fun _ => zero_lt_one) (fun _ => le_rfl)
  let L := ContinuousLinearMap.inr ℝ (ι →ᵇ X) (ι →ᵇ X)
  refine ⟨_, hg.comp_of_eq (L.analyticAt _) rfl, hd.comp (f := L) _ L.hasFDerivAt, ?_⟩
  have ht := (L.analyticAt 0).continuousAt.tendsto
  rw [map_zero] at ht
  filter_upwards [ht.eventually he] with z hz i
  simpa [L] using hz i

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral
