module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Gauges
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Local

/-!
# Propagation from coarse to fine events

Uniform estimate from the coarse bound and PSD structure of pair
degrees. Sparse probes in the second slot let us localize near the
zero locus of pair readings. Additivity of degrees on partitions
pays for errors from these probes.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12

open scoped Quaternion

variable {a : ℕ} {I : Type} [Fintype I] {Z : Type*} {s : Z → ℍ} {S : FrameSet a I}

namespace Gauges.Sound

open Set Topology

open scoped Classical

private lemma probe_bound (p : Seminorm ℝ ((I → ℝ) × (I → ℝ)))
    (w : I → ℝ) {t} (hw : ‖w‖ ≤ t) :
    p (0,w) ^ 2 ≤ (Fintype.card I * t ^ 2) * ∑ i, p (0,Pi.single i 1) ^ 2 := by
  have aux (s : Finset I) :
      p (0, ∑ i ∈ s, w i • Pi.single i 1) ≤ ∑ i ∈ s, t * p (0,Pi.single i 1) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact (map_zero p).le
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        show ∀ (y : I → ℝ), ((0 : I → ℝ), w i • Pi.single i 1 + y) =
          w i • (0,Pi.single i 1) + (0,y) by intro; simp]
      refine (map_add_le_add p _ _).trans (add_le_add ?_ ih)
      rw [map_smul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ _).trans hw) (apply_nonneg _ _)
  have h := aux Finset.univ
  rw [show ∑ i, w i • Pi.single i (1 : ℝ) = w by
    ext i; simp [Finset.sum_apply, Pi.single_apply]] at h
  refine (pow_le_pow_left₀ (apply_nonneg p _) h 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq
    Finset.univ (fun _ => t) (fun i => p (0,Pi.single i 1))

private lemma two_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  linarith only [sq_nonneg (a - b)]

variable {g : Gauges S Z} {A B : ℝ} (hg : g.Sound s)
include hg

private lemma local_est (ρ τ : Setting Z) (E) (x y w : I → ℝ)
    {t} (hw : ‖w‖ ≤ t) :
    g.deg ρ τ E x y ≤ 2 * g.deg ρ τ E x (y-w) +
      2 * (Fintype.card I * t ^ 2) * ∑ i, g.deg ρ τ E 0 (Pi.single i 1) := by
  unfold deg
  have h := map_add_le_add (g.pair ρ τ E) (x,y-w) (0,w)
  rw [Prod.mk_add_mk, add_zero, sub_add_cancel] at h
  have k := (pow_le_pow_left₀ (apply_nonneg _ _) h 2).trans ((two_sq ..).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (probe_bound _ w hw) (by norm_num))))
  refine (mul_le_mul_of_nonneg_left k (hg.mass_nonneg E)).trans ?_
  rw [← Finset.mul_sum]
  exact le_of_eq (by ring)

private lemma partition_est (ρ τ : Setting Z) {E} (hE : MeasurableSet E)
    (x y : I → ℝ) (t : ℝ) {K : Set S.PairVal} (hK : IsCompact K)
    (hle : E ⊆ S.rough ⁻¹' K)
    (zero : ∀ p ∈ K, ∃ w, ‖w‖ ≤ t ∧ S.pairRead (ρ.val s) (τ.val s) p x (y-w) = 0) :
    g.deg ρ τ E x y ≤ 2 * (Fintype.card I * t ^ 2) *
      ∑ i, g.deg ρ τ E 0 (Pi.single i 1) := by
  have est (ε : ℝ) (hε : 0 < ε) :=
    of_local_measurable hK hK.measurableSet Subset.rfl
      (fun H => g.deg ρ τ (E ∩ S.rough ⁻¹' H) x y ≤
        2 * (g.mass (S.rough ⁻¹' H) * ε ^ 2) + 2 * (Fintype.card I * t ^ 2) *
        ∑ i, g.deg ρ τ (E ∩ S.rough ⁻¹' H) 0 (Pi.single i 1))
      (by simp [deg, hg.mass_empty])
      (by
        intro H L hH hL hd a b
        have m := S.measurable_rough hH
        have n := S.measurable_rough hL
        have d := hd.preimage S.rough
        simp only [preimage_union, inter_union_distrib_left, hg.mass_add m n d,
          hg.deg_add ρ τ (hE.inter m) (hE.inter n)
            (d.mono inter_subset_right inter_subset_right), Finset.sum_add_distrib]
        exact (add_le_add a b).trans (le_of_eq (by ring)))
      (by
        intro p hp
        obtain ⟨w,hw,he⟩ := zero p hp
        refine ⟨{p' | ‖S.pairRead (ρ.val s) (τ.val s) p' x (y-w)‖ < ε},
          (isOpen_lt (S.continuous_pairRead _ _ continuous_id
            continuous_const continuous_const).norm continuous_const).mem_nhds
            (by simpa [he]), ?_⟩
        intro H hH _ hu
        have m := S.measurable_rough hH
        refine (hg.local_est ρ τ _ x y w hw).trans
          (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl)
        exact (hg.deg_mono ρ τ (hE.inter m) m inter_subset_right _ _).trans
          (hg.coarse ρ τ hH _ _ hε.le fun _ hp => le_of_lt (hu hp)))
  simp only [inter_eq_left.mpr hle] at est
  have at_zero {a b m : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ 2 * (m * ε ^ 2) + b) : a ≤ b := by
    have cl : IsClosed {ε : ℝ | a ≤ 2 * (m * ε ^ 2) + b} :=
      isClosed_le continuous_const (by fun_prop)
    have hle : Ioi 0 ⊆ {ε : ℝ | a ≤ 2 * (m * ε ^ 2) + b} := fun _ => h _
    simpa using (closure_minimal hle cl) (show (0:ℝ) ∈ closure (Ioi 0) by simp)
  exact at_zero est

omit hg in
private lemma find_zero (hS : S.Bounds A B) {z v : ℍ} (hv : v ≠ 0)
    {x y : I → ℝ} {b : ℝ} (p : S.PairVal)
    (h : ‖S.pairRead z v p x y‖ ≤ b) :
    ∃ w, ‖w‖ ≤ B * b / ‖v‖ ∧ S.pairRead z v p x (y-w) = 0 := by
  obtain ⟨⟨l,k⟩,rfl⟩ := S.surjective_rough p
  rw [S.norm_pairRead_rough] at h
  obtain ⟨w,hw⟩ := S.read_surjective hv k (S.read z l x + S.read v k y)
  refine ⟨w, ?_, ?_⟩
  · rw [le_div_iff₀ (norm_pos_iff.mpr hv), mul_comm]
    rw [← hw] at h
    exact (hS.lower v k w).trans (mul_le_mul_of_nonneg_left h hS.pos'.le)
  · rw [← norm_eq_zero, S.norm_pairRead_rough, map_sub, hw, ← add_sub_assoc,
      sub_self, norm_zero]

private lemma propagate (hS : S.Bounds A B)
    (ρ τ : Setting Z) {J K} (hJ : g.Thick J) (hK : g.Thick K)
    (x y : I → ℝ) {b C : ℝ} (hb : 0 ≤ b)
    (h : ∀ l ∈ J, ∀ k ∈ K, ‖S.read (ρ.val s) l x + S.read (τ.val s) k y‖ ≤ b)
    (hC : 0 ≤ C) (hu : ∀ w, g.unary τ K w ≤ C * (‖τ.val s‖ * ‖w‖)) :
    g.pair ρ τ (J ×ˢ K) (x,y) ≤ (Real.sqrt 2 * Fintype.card I * B * C) * b := by
  have cp : IsCompact {p | ‖S.pairRead (ρ.val s) (τ.val s) p x y‖ ≤ b} :=
    (isClosed_le (S.continuous_pairRead _ _ continuous_id continuous_const
      continuous_const).norm continuous_const).isCompact
  have hv := τ.val_ne hg.ne
  have k := hg.partition_est ρ τ (hJ.meas.prod hK.meas) x y (B*b/‖τ.val s‖) cp
    (by
      rintro ⟨l,k⟩ ⟨hl,hk⟩
      simp only [mem_preimage, mem_ofPred, S.norm_pairRead_rough]
      exact h _ hl _ hk)
    (fun p hp => find_zero hS hv p hp)
  unfold deg at k
  rw [← Finset.mul_sum, mul_left_comm _ (g.mass _)] at k
  have hB := hS.pos'
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (le_of_mul_le_mul_left k (hg.mass_pos hJ hK)).trans ?_
  have hi (i : I) :
      g.pair ρ τ (J ×ˢ K) (0,Pi.single i 1) ^ 2 ≤ (C * ‖τ.val s‖) ^ 2 := by
    rw [hg.right ρ τ hJ hK]
    apply pow_le_pow_left₀ (apply_nonneg _ _)
    simpa only [Pi.norm_single, norm_one, mul_one] using hu (Pi.single i 1)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi i)
    (by positivity)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have := norm_pos_iff.mpr hv
  field_simp

private lemma initial (hS : S.Bounds A B) (τ : Setting Z) (w : I → ℝ) :
    g.unary τ univ w ≤ A * (‖τ.val s‖ * ‖w‖) := by
  have hb : 0 ≤ A * (‖τ.val s‖ * ‖w‖) := mul_nonneg hS.pos.le (by positivity)
  have h := hg.coarse τ τ .univ 0 w hb (by
    intro p _
    obtain ⟨⟨l,k⟩,rfl⟩ := S.surjective_rough p
    rw [S.norm_pairRead_rough, map_zero, zero_add]
    exact hS.upper _ k w)
  rw [preimage_univ, ← univ_prod_univ, deg, hg.right τ τ hg.full hg.full] at h
  exact le_of_sq_le_sq (le_of_mul_le_mul_left h (hg.mass_pos hg.full hg.full)) hb

public lemma exists_fineBound : ∃ R, g.FineBound s R := by
  obtain ⟨A,B,hS⟩ := S.exists_bounds
  have hA := hS.pos
  have hB := hS.pos'
  let D := (Real.sqrt 2 * Fintype.card I * B * A) * A
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨Real.sqrt 2 * Fintype.card I * B * D, by positivity, ?_⟩
  intro ρ τ J K hJ hK x y b hb h
  refine hg.propagate hS ρ τ hJ hK x y hb h hD fun w => ?_
  rw [← hg.left τ τ hK hg.full, show D = _ * A from rfl, mul_assoc]
  refine hg.propagate hS τ τ hK hg.full _ _ (by positivity) ?_ hA.le (hg.initial hS τ)
  intro l _ _ _
  rw [map_zero, add_zero]
  exact hS.upper _ l w

end Gauges.Sound
end OAI.NumberTheory.BSD.RADCOM.C12
