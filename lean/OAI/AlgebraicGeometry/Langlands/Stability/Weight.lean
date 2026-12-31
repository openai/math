module

public import OAI.AlgebraicGeometry.Langlands.Stability.Cartesian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Value classes (logarithmic, modulo base). -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

variable (K : Type) [NormedField K]

def levels : AddSubgroup ℝ where
  carrier := {r | ∃ x : K, x ≠ 0 ∧ Real.log ‖x‖ = r}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, mul_ne_zero hx hy, by rw [norm_mul, Real.log_mul] <;> simp [*]⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x⁻¹, inv_ne_zero hx, by rw [norm_inv, Real.log_inv]⟩

abbrev Γ := ℝ ⧸ levels K

variable {L : Type} [NormedField L]

def wt (x : L) : Γ K := (QuotientAddGroup.mk' (levels K)) (Real.log ‖x‖)

lemma wt_one : wt K (1 : L) = 0 := by simp [wt]

lemma wt_congr {M : Type} [NormedField M] {x : L} {y : M} (h : ‖x‖ = ‖y‖) :
    wt K x = wt K y := by simp only [wt, h]

lemma wt_eq_zero (x : L) : wt K x = 0 ↔ ∃ c : K, ‖x‖ = ‖c‖ := by
  by_cases hx : x = 0
  · simp [hx, wt]
    exact ⟨0, by simp⟩
  change ((Real.log ‖x‖ : ℝ) : Γ K) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨c, hc, e⟩
    exact ⟨c, Real.log_injOn_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hc) e.symm⟩
  · rintro ⟨c, e⟩
    exact ⟨c, norm_ne_zero_iff.mp (by simpa [← e]), by rw [e]⟩

lemma wt_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : wt K (x * y) = wt K x + wt K y := by
  unfold wt
  rw [norm_mul, Real.log_mul, map_add] <;> simp [*]

lemma wt_inv (x : L) : wt K x⁻¹ = -wt K x := by
  unfold wt
  rw [norm_inv, Real.log_inv, map_neg]

lemma wt_div {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : wt K (x / y) = wt K x - wt K y := by
  rw [div_eq_mul_inv, wt_mul K hx (inv_ne_zero hy), wt_inv, sub_eq_add_neg]

lemma wt_eq {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    wt K x = wt K y ↔ ∃ c : K, ‖x‖ = ‖c‖ * ‖y‖ := by
  rw [← sub_eq_zero, ← wt_div K hx hy, wt_eq_zero]
  simp only [norm_div, div_eq_iff (norm_ne_zero_iff.mpr hy)]

lemma wt_smul [NormedAlgebra K L] {c : K} (hc : c ≠ 0) (x : L) :
    wt K (c • x) = wt K x := by
  by_cases hx : x = 0
  · simp [hx]
  exact (wt_eq K (smul_ne_zero hc hx) hx).mpr ⟨c, norm_smul _ _⟩

lemma wt_pow (x : L) (n : ℕ) : wt K (x ^ n) = n • wt K x := by
  unfold wt
  rw [norm_pow, Real.log_pow, ← nsmul_eq_mul, map_nsmul]

lemma wt_zpow (x : L) (n : ℤ) : wt K (x ^ n) = n • wt K x := by
  unfold wt
  rw [norm_zpow, Real.log_zpow, ← zsmul_eq_mul, map_zsmul]

variable {ι : Type}

lemma wt_prod {s : Finset ι} {x : ι → L} (hx : ∀ i ∈ s, x i ≠ 0) :
    wt K (∏ i ∈ s, x i) = ∑ i ∈ s, wt K (x i) := by
  unfold wt
  rw [norm_prod, Real.log_prod, map_sum]
  exact fun i hi ↦ norm_ne_zero_iff.mpr (hx i hi)

variable [IsUltrametricDist L] {s : Finset ι} {f : ι → L}

lemma lead_gap {i} (hi : i ∈ s) (hp : 0 < ‖f i‖)
    (h : ∀ j ∈ s, j ≠ i → ‖f j‖ < ‖f i‖) :
    ‖f i - ∑ j ∈ s, f j‖ < ‖f i‖ := by
  classical
  rw [norm_sub_rev, ← Finset.sum_erase_eq_sub hi]
  exact nsum_lt hp fun j hj ↦ h j (by simp_all) (by simp_all)

lemma exists_lead (h : ∀ i ∈ s, ∀ j ∈ s, ‖f i‖ = ‖f j‖ → 0 < ‖f i‖ → i = j)
    {i} (hi : i ∈ s) (hp : 0 < ‖f i‖) :
    ∃ k ∈ s, ‖f i‖ ≤ ‖f k‖ ∧ ‖f k - ∑ j ∈ s, f j‖ < ‖f k‖ := by
  obtain ⟨k, hk, hm⟩ := s.exists_max_image (fun j ↦ ‖f j‖) ⟨i, hi⟩
  have hkp := hp.trans_le (hm i hi)
  refine ⟨k, hk, hm i hi, lead_gap hk hkp fun j hj he ↦ (hm j hj).lt_of_ne ?_⟩
  exact fun e ↦ he (h k hk j hj e.symm hkp).symm

variable {K} [NormedAlgebra K L] {x : ι → L}

lemma wt_lead (h : Function.Injective (fun i ↦ wt K (x i))) (a : ι → K)
    {i} (hi : i ∈ s) (hp : 0 < ‖a i • x i‖) :
    ∃ k ∈ s, ‖a i • x i‖ ≤ ‖a k • x k‖ ∧
      ‖a k • x k - ∑ j ∈ s, a j • x j‖ < ‖a k • x k‖ := by
  apply exists_lead _ hi hp
  intro i _ j _ e h0
  apply h
  have h0' := h0.trans_eq e
  dsimp only
  rw [← wt_smul K (left_ne_zero_of_smul (norm_pos_iff.mp h0)) (x i),
    ← wt_smul K (left_ne_zero_of_smul (norm_pos_iff.mp h0')) (x j)]
  exact wt_congr K e

lemma wt_sum_bound (h : Function.Injective (fun i ↦ wt K (x i))) (a : ι → K)
    {i} (hi : i ∈ s) :
    ‖a i • x i‖ ≤ ‖∑ j ∈ s, a j • x j‖ := by
  by_contra! hh
  obtain ⟨k, _, hk, he⟩ := wt_lead h a hi ((norm_nonneg _).trans_lt hh)
  exact hh.not_ge (hk.trans_eq (nclose he).symm)

lemma orth_weight [Fintype ι] (h : Function.Injective (fun i ↦ wt K (x i)))
    (hx : ∀ i, x i ≠ 0) : Orth K x :=
  ⟨hx, fun a i ↦ wt_sum_bound h a (Finset.mem_univ i)⟩

lemma cartesian_of_weight [FiniteDimensional K L]
    {p : ℕ} [Fact p.Prime] (hd : finrank K L ≤ p) (x : L)
    (h : ¬ ∃ c : K, ‖x‖ = ‖c‖) (hp : ∃ c : K, ‖x‖ ^ p = ‖c‖) :
    Cartesian K L := by
  have hx : x ≠ 0 := fun e ↦ h ⟨0, by simp [e]⟩
  have order : addOrderOf (wt K x) = p := by
    rw [addOrderOf_eq_prime_iff, ← wt_pow, wt_eq_zero, norm_pow]
    exact ⟨hp, (wt_eq_zero K x).not.mpr h⟩
  have o : Orth K (fun i : Fin p ↦ x ^ i.val) := by
    refine orth_weight ?_ (fun _ ↦ pow_ne_zero _ hx)
    intro i j e
    simp only [wt_pow] at e
    apply Fin.ext
    exact nsmul_injOn_Iio_addOrderOf (by simp [order]) (by simp [order]) e
  obtain ⟨b, he⟩ := o.basis (by simpa)
  rw [← he] at o
  exact o.cartesian

end OAI.AlgebraicGeometry.Langlands.Stability
