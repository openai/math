module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Teich

/-!
# Cyclotomic invariants in FF rings

The invariant ring is densely spanned by invariant Teichmüller lifts.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands

open FF IsUltrametricDist Filter Topology

section

variable [Theory] {p : ℕ} [hp : Fact p.Prime] {I : Region}

variable (p I) in
/-- Cyclotomic kernel fixed subalgebra. -/
def fixed : Subalgebra ℚ_[p] (A p I) where
  carrier := {x | ∀ g : H p, g • x = x}
  add_mem' hx hy g := by rw [smul_add, hx g, hy g]
  mul_mem' hx hy g := by rw [smul_mul', hx g, hy g]
  algebraMap_mem' x g := (B.galois I (incl p g)).commutes x

lemma closed_fixed : IsClosed (fixed p I : Set (A p I)) := by
  change IsClosed {x | ∀ g : H p, g • x = x}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun g ↦ isClosed_eq (continuous_const.smul continuous_id) continuous_id

variable [Estimates] [Good I] [TiltDense]

private lemma smooth_approx (x : A p I) {r ε : ℝ} (hr : ‖x‖ ≤ r) (hε : 0 < ε) (he : ε ≤ r) :
    ∃ (s : Finset ℤ) (b : ℤ → ℚ_[p]) (y : ℤ → Flat p),
      (∀ i ∈ s, ‖b i • te p I (y i)‖ ≤ r) ∧
      (∀ᶠ g : H p in 𝓝 1, ∀ i ∈ s, g • y i = y i) ∧
      ‖x - ∑ i ∈ s, b i • te p I (y i)‖ ≤ ε := by
  obtain ⟨s, a, ha, he'⟩ := exists_approx_bounded x hε
  let b (i : ℤ) := (p : ℚ_[p]) ^ i
  let f i z := b i • te p I z
  have ex (i : ℤ) : ∃ z, (∀ᶠ g : H p in 𝓝 1, g • z = z) ∧ ‖f i (a i) - f i z‖ ≤ ε := by
    have hc : Continuous (f i) := continuous_const.smul (continuous_te p I)
    obtain ⟨z, (hz : ‖f i (a i) - f i z‖ < ε), ho⟩ :=
      mem_closure_iff.mp (dense_smooth (H := ⊤) (a i)) {z | ‖f i (a i) - f i z‖ < ε}
        (isOpen_lt (continuous_const.sub hc).norm continuous_const) (by simpa)
    exact ⟨z, IsOpen.mem_nhds ho (one_smul _ z), hz.le⟩
  choose y ho hy using ex
  refine ⟨s, b, y, fun i hi ↦ ?_, (eventually_all_finset s).mpr (fun i _ ↦ ho i), ?_⟩
  · change ‖f i (y i)‖ ≤ r
    rw [← sub_sub_self (f i (a i)) (f i (y i))]
    rw [sub_eq_add_neg]
    exact (norm_add_le_max ..).trans (max_le ((ha i hi).2.trans hr)
      ((norm_neg _).trans_le ((hy i).trans he)))
  · rw [← sub_add_sub_cancel _ (∑ i ∈ s, f i (a i)), ← Finset.sum_sub_distrib]
    exact (norm_add_le_max ..).trans (max_le he'.le
      (norm_sum_le_of_forall_le_of_nonneg hε.le (fun i _ ↦ hy i)))

private lemma step (R : Subalgebra ℚ_[p] (A p I))
    (ht : ∀ z, (∀ g : H p, g • z = z) → te p I z ∈ R)
    {C : ℝ} (hC : 1 < C) (x : A p I) (hx : x ∈ fixed p I)
    {r : ℝ} (hr : 0 < r) (hn : ‖x‖ ≤ r) :
    ∃ y ∈ R, ‖x - y‖ ≤ (p : ℝ)⁻¹ * C * r := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have Cpos : 0 < C := by linarith
  obtain ⟨s, b, y, hy, ho, he⟩ := smooth_approx x hn
    (show 0 < (p : ℝ)⁻¹ * r from by positivity)
    (mul_le_of_le_one_left hr.le (inv_le_one_of_one_le₀ hp'.le))
  obtain ⟨d, hd, hd'⟩ := te_bound I p hC
  obtain ⟨U, inst, hU, a, ha, hf, htr⟩ := AlmostTrace.tilt hd _ ho
  let T (w : Flat p) := ∑ j : H p ⧸ U, j.out • (a * w)
  let M : A p I →ₗ[ℚ_[p]] A p I := ∑ j : H p ⧸ U,
    (B.galois I (incl p j.out)).toLinearMap.comp (LinearMap.mulLeft ℚ_[p] (te p I a))
  have m (z : A p I) :
      M z = ∑ j : H p ⧸ U, j.out • (te p I a * z) := by
    unfold M; rw [LinearMap.sum_apply]; rfl
  have normh (g : H p) (z : A p I) : ‖g • z‖ = ‖z‖ := B.norm_smul_galois (incl p g) z
  have err (w) : ‖M (te p I w) - te p I (T w)‖ ≤ (p : ℝ)⁻¹ * (C * ‖te p I w‖) := by
    rw [norm_sub_rev, m]
    simp only [← map_mul, ← te_h]
    refine carries I (by positivity) _ _ fun j _ ↦ ?_
    rw [te_h, normh, map_mul]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (hd' _ ha) (norm_nonneg _))
  let z := ∑ i ∈ s, b i • te p I (y i)
  refine ⟨∑ i ∈ s, b i • te p I (T (y i)), R.sum_mem fun i hi ↦ R.smul_mem (ht _ ?_) _, ?_⟩
  · refine cosetSum_fixed U fun g hg ↦ ?_
    rw [smul_mul', hf _ hg, hU hg i hi]
  rw [← sub_add_sub_cancel _ (M x), ← sub_add_sub_cancel (M x) (M z)]
  refine (norm_add_le_max ..).trans (max_le ?_ ((norm_add_le_max ..).trans (max_le ?_ ?_)))
  · have eq : M x = M 1 * x := by
      rw [m, m, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul', show j.out • x = x from hx _, mul_one]
    have h1 : ‖M 1 - 1‖ ≤ (p : ℝ)⁻¹ * C := by simpa [T, htr] using err 1
    rw [norm_sub_rev, eq, ← sub_one_mul]
    exact (norm_mul_le ..).trans (mul_le_mul h1 hn (norm_nonneg _) (by positivity))
  · rw [← map_sub, m]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ ↦ ?_
    rw [normh, mul_comm _ C, mul_assoc]
    exact (norm_mul_le ..).trans (mul_le_mul (hd' _ ha) he (norm_nonneg _) Cpos.le)
  · unfold z; rw [map_sum, ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦ ?_
    rw [map_smul, ← smul_sub, norm_smul]
    refine (mul_le_mul_of_nonneg_left (err _) (norm_nonneg _)).trans ?_
    rw [← mul_assoc _ C, mul_left_comm, ← norm_smul]
    exact mul_le_mul_of_nonneg_left (hy i hi) (by positivity)

end

open Metric

lemma closed_improve {E : Type*} [MetricSpace E]
    {s : Set E} (hs : IsClosed s) (hne : s.Nonempty)
    {x : E} {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (h : ∀ y ∈ s, 0 < dist x y → ∃ z ∈ s, dist x z ≤ c * dist x y) :
    x ∈ s := by
  by_contra hx
  have hpos := (hs.notMem_iff_infDist_pos hne).mp hx
  obtain ⟨y, hy, hlt⟩ := (infDist_lt_iff hne).mp
    ((lt_div_iff₀ hc).mpr (mul_lt_of_lt_one_right hpos hc'))
  obtain ⟨z, hz, he⟩ := h y hy (hpos.trans_le (infDist_le_dist_of_mem hy))
  exact ((infDist_le_dist_of_mem hz).trans he).not_gt ((lt_div_iff₀' hc).mp hlt)

variable [Theory] {p : ℕ} [hp : Fact p.Prime] {I : Region}

theorem eq_fixed [Good I] [Estimates] [TiltDense]
    (R : Subalgebra ℚ_[p] (A p I)) (hc : IsClosed (R : Set (A p I)))
    (h : R ≤ fixed p I) (ht : ∀ z, (∀ g : H p, g • z = z) → te p I z ∈ R) :
    R = fixed p I := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨C, hC, hC'⟩ := exists_between hp'
  have Cpos : 0 < C := by linarith
  have hlt : (p : ℝ)⁻¹ * C < 1 := by rwa [inv_mul_lt_iff₀ (by linarith), mul_one]
  apply le_antisymm h
  intro x hx
  refine closed_improve hc ⟨0, R.zero_mem⟩ (by positivity) hlt ?_
  intro y hy hpos
  rw [dist_eq_norm] at hpos
  obtain ⟨z, hz, he⟩ := step R ht hC (x-y) ((fixed ..).sub_mem hx (h hy)) hpos le_rfl
  exact ⟨y+z, R.add_mem hy hz, by rwa [dist_eq_norm, dist_eq_norm, ← sub_sub]⟩

omit [Theory] in
lemma same_cyclo {g g' : Gp p} (h : cycloQ ℚ_[p] p g = cycloQ ℚ_[p] p g') :
    ∃ a, g = g' * incl p a := by
  obtain ⟨a, ha⟩ := (range_incl p (g'⁻¹ * g)).mpr
    (by rw [map_mul, h, ← map_mul, inv_mul_cancel, map_one])
  exact ⟨a, by rw [ha, mul_inv_cancel_left]⟩

omit [Theory] in
lemma cyclo_incl (a : H p) : cycloQ ℚ_[p] p (incl p a) = 1 :=
  (range_incl p _).mp ⟨a, rfl⟩

lemma smul_same {x : A p I} (hx : x ∈ fixed p I)
    {g g' : Gp p} (h : cycloQ ℚ_[p] p g = cycloQ ℚ_[p] p g') :
    g • x = g' • x := by
  obtain ⟨a, rfl⟩ := same_cyclo h
  rw [mul_smul, show incl p a • x = x from hx a]

lemma smul_mem_fixed {x : A p I} (hx : x ∈ fixed p I) (g : Gp p) :
    g • x ∈ fixed p I := by
  intro a
  change incl p a • g • x = _
  rw [← mul_smul]
  exact smul_same hx (by rw [map_mul, cyclo_incl, one_mul])

end OAI.ArithmeticGeometry.Langlands.Sen.CC
