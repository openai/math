module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PS.Point
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Asymptotics.Theta

/-!
# Projective gap
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

namespace Blackboard

open Common Asymptotics Filter Topology

variable {ι : Type} {K : Type} [Field K]

lemma exists_coords (x : PS.Point ι K) : ∃ v, x.Coords v :=
  (x.exists_inChart).elim fun _ h => ⟨_, h.coords⟩

lemma coords_nonzero {x : PS.Point ι K} {v : ι → K} (h : x.Coords v) :
    v ≠ 0 := by
  rintro rfl
  obtain ⟨i,hi⟩ := x.exists_inChart
  simpa using (h.inChart_iff _).mp hi

lemma coords_prop {x : PS.Point ι K} {v w : ι → K} (h : x.Coords v) (h' : x.Coords w) :
    ∃ c : K, c ≠ 0 ∧ v = c • w := by
  obtain ⟨i,hi⟩ := x.exists_inChart
  have hv := ((h.inChart_iff _).mp hi).ne_zero
  have hw := ((h'.inChart_iff _).mp hi).ne_zero
  exact ⟨v i / w i, div_ne_zero hv hw, funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hw]
    exact h.cross h' _ _⟩

lemma coords_smul {x : PS.Point ι K} {v : ι → K} (h : x.Coords v)
    {c : K} (hc : c ≠ 0) :
    x.Coords (c • v) := by
  let e : x.line ≃ₗ[K] K := h.equiv
  let f := e.trans (LinearEquiv.smulOfUnit (Units.mk0 c hc))
  refine ⟨f, fun i => ?_⟩
  exact congrArg (c * ·) (h.equiv_coord i)

def minors (v w : ι → K) : ι × ι → K :=
  fun (i,j) => v i * w j - v j * w i

lemma minors_smul (a b : K) (v w : ι → K) :
    minors (a • v) (b • w) = (a*b) • minors v w := by
  ext ⟨i,j⟩
  simp only [minors, Pi.smul_apply, smul_eq_mul]
  ring

lemma minors_eq_zero {x y : PS.Point ι K} {v w : ι → K}
    (h : x.Coords v) (h' : y.Coords w) (he : minors v w = 0) : x = y := by
  obtain ⟨i,hi⟩ := y.exists_inChart
  have hw := ((h'.inChart_iff _).mp hi).ne_zero
  have hv : v = (v i / w i) • w := by
    ext j
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hw]
    exact sub_eq_zero.mp (congrFun he (j,i))
  apply h.unique
  rw [hv]
  refine coords_smul h' (fun e => coords_nonzero h ?_)
  rw [hv,e,zero_smul]

variable [Fintype ι]

def gapV (v w : ι → ℂ) : ℝ :=
  ‖minors v w‖ / (‖v‖ * ‖w‖)

def gap (x y : PS.Point ι ℂ) : ℝ :=
  gapV (exists_coords x).choose (exists_coords y).choose

lemma gap_nonneg (x y : PS.Point ι ℂ) : 0 ≤ gap x y := by
  unfold gap gapV; positivity

lemma gap_eq {x y : PS.Point ι ℂ} {v w : ι → ℂ}
    (h : x.Coords v) (h' : y.Coords w) : gap x y = gapV v w := by
  obtain ⟨a,ha,he⟩ := coords_prop (exists_coords x).choose_spec h
  obtain ⟨b,hb,hf⟩ := coords_prop (exists_coords y).choose_spec h'
  unfold gap gapV
  rw [he,hf,minors_smul, norm_smul, norm_smul, norm_smul, norm_mul,
    mul_mul_mul_comm ‖a‖ ‖v‖, mul_div_mul_left _ _ (by positivity)]

lemma gap_pos {x y : PS.Point ι ℂ} (h : x ≠ y) : 0 < gap x y := by
  obtain ⟨v,hv⟩ := exists_coords x
  obtain ⟨w,hw⟩ := exists_coords y
  rw [gap_eq hv hw]
  exact div_pos (norm_pos_iff.mpr fun e => h (minors_eq_zero hv hw e))
    (mul_pos (norm_pos_iff.mpr (coords_nonzero hv)) (norm_pos_iff.mpr (coords_nonzero hw)))

lemma gap_comm (x y : PS.Point ι ℂ) : gap x y = gap y x := by
  have hh (v w : ι → ℂ) : minors v w = -minors w v := by
    ext1 ⟨i,j⟩
    simp [minors, mul_comm]
  unfold gap gapV
  rw [hh, norm_neg, mul_comm]

lemma continuousAt_gapV {v w : ι → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    ContinuousAt (fun p : (ι → ℂ) × (ι → ℂ) => gapV p.1 p.2) (v,w) := by
  unfold gapV
  refine ContinuousAt.div (ContinuousAt.norm (continuousAt_pi.mpr ?_))
    (by fun_prop) (by positivity)
  rintro ⟨i,j⟩
  unfold minors
  dsimp only
  fun_prop

private lemma one_le {v : ι → ℂ} {i : ι} (h : v i = 1) : 1 ≤ ‖v‖ := by
  simpa [h] using norm_le_pi_norm v i

lemma norm_minors_le (v w : ι → ℂ) : ‖minors v w‖ ≤ 2 * ‖v‖ * ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  rintro ⟨i,j⟩
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,mul_assoc,two_mul]
  gcongr <;> apply norm_le_pi_norm

private lemma gapV_le {i : ι} {v w : ι → ℂ} (hv : v i = 1) (hw : w i = 1) :
    gapV v w ≤ 2 * ‖v - w‖ := by
  have he : minors v w = minors (v - w) w := by
    ext1 ⟨j,k⟩
    simp only [minors,Pi.sub_apply]; ring
  unfold gapV
  rw [he, div_le_iff₀ (mul_pos (lt_of_lt_of_le zero_lt_one (one_le hv))
    (lt_of_lt_of_le zero_lt_one (one_le hw)))]
  refine (norm_minors_le _ _).trans ?_
  gcongr
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le hv)

private lemma le_gapV {i : ι} {v w : ι → ℂ} (hv : v i = 1) (hw : w i = 1) :
    ‖v - w‖ ≤ ‖v‖ * ‖w‖ * gapV v w := by
  unfold gapV
  rw [mul_div_cancel₀ _ (mul_pos (lt_of_lt_of_le zero_lt_one (one_le hv))
    (lt_of_lt_of_le zero_lt_one (one_le hw))).ne']
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  simpa [minors,hv,hw] using norm_le_pi_norm (minors v w) (j,i)

variable {α : Type*} {l : Filter α} {v w : α → ι → ℂ} {v₀ w₀ : ι → ℂ}

lemma gapV_theta (hv : Tendsto v l (𝓝 v₀)) (hw : Tendsto w l (𝓝 w₀))
    (i : ι) (hi : ∀ a, v a i = 1) (hi' : ∀ a, w a i = 1) :
    (fun a => gapV (v a) (w a)) =Θ[l] (fun a => v a - w a) := by
  constructor
  · refine isBigO_iff.mpr ⟨2, .of_forall fun a => ?_⟩
    rw [Real.norm_of_nonneg (by unfold gapV; positivity)]
    exact gapV_le (hi _) (hi' _)
  · obtain ⟨c,hc⟩ := exists_gt (‖v₀‖ * ‖w₀‖)
    refine isBigO_iff.mpr ⟨c, ?_⟩
    filter_upwards [(hv.norm.mul hw.norm).eventually_lt_const hc] with a ha
    have hg : 0 ≤ gapV (v a) (w a) := by unfold gapV; positivity
    rw [Real.norm_of_nonneg hg]
    exact (le_gapV (hi a) (hi' a)).trans (mul_le_mul_of_nonneg_right ha.le hg)

lemma coord_max [Nonempty ι] (v : ι → ℂ) : ∃ i, ‖v i‖ = ‖v‖ := by
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i => ‖v i‖)
  exact ⟨i, le_antisymm (norm_le_pi_norm v i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hi)⟩

lemma exists_unit_coords (x : PS.Point ι K) (σ : K →+* ℂ) :
    ∃ v, x.Coords v ∧ ‖σ ∘ v‖ = 1 := by
  have : Nonempty ι := ⟨x.exists_inChart.choose⟩
  obtain ⟨v,hv⟩ := exists_coords x
  have hn : ‖σ ∘ v‖ ≠ 0 := norm_ne_zero_iff.mpr (coords_nonzero (hv.map σ))
  obtain ⟨i, hi⟩ := coord_max (σ ∘ v)
  change ‖σ (v i)‖ = _ at hi
  have hz : v i ≠ 0 := by
    intro e
    rw [e,map_zero,norm_zero] at hi
    exact hn hi.symm
  refine ⟨_,coords_smul hv (inv_ne_zero hz),?_⟩
  rw [show σ ∘ ((v i)⁻¹ • v) = (σ (v i))⁻¹ • (σ ∘ v) from by
    ext1; simp, norm_smul, norm_inv, hi, inv_mul_cancel₀ hn]

lemma gap_unit {x y : PS.Point ι ℂ} {v w : ι → ℂ}
    (h : x.Coords v) (h' : y.Coords w) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    gap x y = ‖minors v w‖ := by simp [gap_eq h h', gapV,hv,hw]

/-! ## Linear forms cutting out disjoint regions -/

private lemma minors_diff [Nonempty ι] (x y z : ι → ℂ)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (i j : ι) :
    ‖minors x y (i,j)‖ ≤ ‖minors x z (i,j)‖ + 2 * ‖minors y z‖ := by
  obtain ⟨k,hk⟩ := coord_max z
  calc
    _ = ‖minors x y (i,j) * z k‖ := by rw [norm_mul,hk,hz,mul_one]
    _ = ‖minors x z (i,j) * y k +
        (x i * minors y z (j,k) - x j * minors y z (i,k))‖ := by
      congr 1; simp [minors]; ring
    _ ≤ ‖minors x z (i,j) * y k‖ +
        (‖x i * minors y z (j,k)‖ + ‖x j * minors y z (i,k)‖) :=
      (norm_add_le ..).trans (by gcongr; apply norm_sub_le)
    _ ≤ ‖minors x z (i,j)‖ * ‖y‖ + (‖x‖ * ‖minors y z‖ + ‖x‖ * ‖minors y z‖) := by
      simp only [norm_mul]
      gcongr <;> apply norm_le_pi_norm
    _ = _ := by rw [hx,hy]; ring

private lemma dot_cont (z : ι → ℂ) : Continuous (fun w => w ⬝ᵥ z) := by
  unfold dotProduct; fun_prop

private lemma perturb_one (σ : K →+* ℂ) (z : ι → ℂ) (hz : z ≠ 0)
    (u : ι → K) (s : Set (ι → ℂ)) (hs : s ∈ 𝓝 (σ ∘ u)) :
    ∃ v : ι → K, σ ∘ v ∈ s ∧ (σ ∘ v) ⬝ᵥ z ≠ 0 := by
  classical
  by_cases hu : (σ ∘ u) ⬝ᵥ z ≠ 0
  · exact ⟨u, mem_of_mem_nhds hs, hu⟩
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h; exact hz (funext h)
  have hc : Continuous fun q : ℚ => (σ ∘ u) + Pi.single i (q:ℂ) := by
    refine continuous_const.add ((continuous_single i).comp ?_)
    simpa [Function.comp_def] using Complex.continuous_ofReal.comp Rat.continuous_coe_real
  have ht : Tendsto (fun q : ℚ => (σ ∘ u) + Pi.single i (q:ℂ))
      (𝓝[≠] 0) (𝓝 (σ ∘ u)) := by
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := {(0:ℚ)}ᶜ) (x := 0)
  obtain ⟨q,h,hq⟩ := ((ht.eventually hs).and self_mem_nhdsWithin).exists
  refine ⟨u + Pi.single i (q:K), ?_⟩
  rw [show σ ∘ (u + Pi.single i (q:K)) = (σ ∘ u) + Pi.single i (q:ℂ) by
    ext1 k
    by_cases e : i = k <;> simp [e, eq_comm]]
  refine ⟨h,?_⟩
  rw [add_dotProduct, not_ne_iff.mp hu, zero_add, single_dotProduct]
  exact mul_ne_zero (Rat.cast_ne_zero.mpr hq) hi

private lemma perturb {A : Type*} [Finite A] (σ : K →+* ℂ) (z : A → ι → ℂ)
    (hz : ∀ a, z a ≠ 0) (u : ι → K) (s : Set (ι → ℂ)) (hs : s ∈ 𝓝 (σ ∘ u)) :
    ∃ v : ι → K, σ ∘ v ∈ s ∧ ∀ a, (σ ∘ v) ⬝ᵥ z a ≠ 0 := by
  classical
  suffices ∀ t : Finset A, ∃ v : ι → K, σ ∘ v ∈ s ∧ ∀ a ∈ t, (σ ∘ v) ⬝ᵥ z a ≠ 0 by
    let ff := Fintype.ofFinite A
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on generalizing s u with
  | empty => exact ⟨u, mem_of_mem_nhds hs, by simp⟩
  | @insert a t _ ih =>
    obtain ⟨v,hv,h⟩ := perturb_one σ _ (hz a) u _
      (show {x | s ∈ 𝓝 x} ∈ 𝓝 (σ ∘ u) from eventually_eventually_nhds.mpr hs)
    obtain ⟨w,⟨hw,he⟩,k⟩ := ih v _ (inter_mem (show s ∈ 𝓝 (σ ∘ v) from hv)
      ((dot_cont (z a)).continuousAt.eventually_ne h))
    refine ⟨w,hw,fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl|h'
    · exact he
    · exact k _ h'

lemma separating_form {A : Type*} [Finite A] (σ : K →+* ℂ)
    (x y : PS.Point ι K) (z : A → PS.Point ι ℂ) (Z : A → ι → ℂ)
    (hZ : ∀ a, (z a).Coords (Z a)) (hz : ∀ a, ‖Z a‖ = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ι → K, ‖σ ∘ f‖ ≤ 3 ∧ (∀ a, (σ ∘ f) ⬝ᵥ Z a ≠ 0) ∧
      (∀ a, ‖(σ ∘ f) ⬝ᵥ Z a‖ ≤ gap (x.map σ) (z a) + ε) ∧
      (∀ a, gap (x.map σ) (y.map σ) ≤ ‖(σ ∘ f) ⬝ᵥ Z a‖ + 2 * gap (y.map σ) (z a) + ε) := by
  classical
  have : Nonempty ι := ⟨x.exists_inChart.choose⟩
  obtain ⟨v,hv,hx⟩ := exists_unit_coords x σ
  obtain ⟨w,hw,hy⟩ := exists_unit_coords y σ
  obtain ⟨⟨i,j⟩,hij⟩ := coord_max (minors (σ ∘ v) (σ ∘ w))
  let u : ι → K := Pi.single j (v i) - Pi.single i (v j)
  have hu : σ ∘ u = Pi.single j ((σ ∘ v) i) - Pi.single i ((σ ∘ v) j) := by
    ext1
    simp [u, Pi.single_apply, apply_ite σ]
  have hh : ‖σ ∘ u‖ < 3 := by
    rw [hu]
    refine (norm_sub_le ..).trans_lt ?_
    rw [Pi.norm_single,Pi.norm_single]
    linarith [norm_le_pi_norm (σ ∘ v) i, norm_le_pi_norm (σ ∘ v) j]
  have hs : ∀ᶠ v' in 𝓝 (σ ∘ u), ‖v'‖ < 3 ∧
      ∀ a, |‖v' ⬝ᵥ Z a‖ - ‖minors (σ ∘ v) (Z a) (i,j)‖| < ε := by
    refine (continuous_norm.continuousAt.eventually (gt_mem_nhds hh)).and
      (eventually_all.mpr fun a => ?_)
    have h := (dot_cont (Z a)).norm.continuousAt (x := σ ∘ u)
    have hminor : (σ ∘ u) ⬝ᵥ Z a = minors (σ ∘ v) (Z a) (i,j) := by
      rw [hu,sub_dotProduct,single_dotProduct,single_dotProduct]
      rfl
    simpa [Real.dist_eq,hminor] using (Metric.tendsto_nhds.mp h ε hε)
  obtain ⟨f,⟨hf,h⟩,h'⟩ := perturb σ Z (fun a => coords_nonzero (hZ a)) u _ hs
  have hv : (x.map σ).Coords (σ ∘ v) := hv.map σ
  have hw : (y.map σ).Coords (σ ∘ w) := hw.map σ
  refine ⟨f,hf.le,h',fun a => ?_,fun a => ?_⟩
  · rw [gap_unit hv (hZ a) hx (hz a)]
    linarith [(abs_lt.mp (h a)).2, norm_le_pi_norm (minors (σ ∘ v) (Z a)) (i,j)]
  · rw [gap_unit hv hw hx hy, gap_unit hw (hZ a) hy (hz a), ← hij]
    linarith [(abs_lt.mp (h a)).1, minors_diff _ _ _ hx hy (hz a) i j]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
