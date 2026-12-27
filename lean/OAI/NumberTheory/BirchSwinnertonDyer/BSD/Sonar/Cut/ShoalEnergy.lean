module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Swell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Coffer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Hull


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate
open Real

variable {m : ℂ → ℝ} {d a : ℝ}
variable (h : Shoal m d)

private def roll (m : ℂ → ℝ) (s : Finset ℂ) (y : ℝ) : ℂ :=
  ∑ z ∈ s, slice m z y

private lemma cont_roll (s : Finset ℂ) : Continuous (roll m s) :=
  continuous_finsetSum _ (fun _ _ => continuous_slice ..)

private lemma energy_hump {M : ℝ} {hump : ℝ → ℝ} (H : Majorant a M hump)
    (v : ℝ) (s : Finset ℂ) (left : ∀ z ∈ s, z.re ≤ 0) :
    (∫ y, ‖roll m s y‖^2 ∂tile (a+v)) ≤
      M * ∑ z ∈ s, ‖slice m z v‖ * ∑ w ∈ s, ‖slice m w v‖ * (1+(w.im-z.im)^2)⁻¹ := by
  let f u := ‖roll m s (u+v)‖^2 * hump u
  let g z w := conj (slice m z v) * slice m w v
  have e : (fun u => (f u : ℂ)) = fun u =>
      ∑ z ∈ s, ∑ w ∈ s, g z w * spike hump (w+conj z) u := by
    funext u
    dsimp only [f]
    rw [Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj, mul_comm (roll ..)]
    rw [roll, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    simp only [g, spike, slice, Complex.ofReal_add, mul_add, Complex.exp_add,
      add_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
    ring
  have l z (hz : z ∈ s) w (hw : w ∈ s) : (w+conj z).re ≤ 0 := by
    simpa using add_nonpos (left w hw) (left z hz)
  have i z (_ : z ∈ s) w (_ : w ∈ s) :
      Integrable (fun u => g z w * spike hump (w+conj z) u) :=
    (H.int _).const_mul _
  have j z hz := integrable_finsetSum s (i z hz)
  have ifc : Integrable (fun u => (f u : ℂ)) := e ▸ integrable_finsetSum s j
  calc
    _ = ∫ u, f u ∂tile a := by
      rw [← (tile_shift a v).integral_comp (Homeomorph.addRight v).measurableEmbedding]
      refine integral_congr_ae ?_
      filter_upwards [tile_mem a] with u hu
      unfold f; rw [H.one u hu, mul_one]
    _ ≤ ∫ u, f u := integral_mono_measure (Measure.restrict_le_self)
      (.of_forall fun u => mul_nonneg (sq_nonneg _) (H.nonneg _)) ifc.re
    _ ≤ _ := by
      refine (Complex.re_le_norm (∫ u, f u : ℝ)).trans ?_
      rw [← integral_complex_ofReal, e, integral_finsetSum s j, Finset.mul_sum]
      refine (norm_sum_le ..).trans (Finset.sum_le_sum (fun z hz => ?_))
      rw [integral_finsetSum s (i z hz), Finset.mul_sum, Finset.mul_sum]
      refine (norm_sum_le ..).trans (Finset.sum_le_sum (fun w hw => ?_))
      rw [integral_const_mul, norm_mul, ← mul_assoc ‖slice m z v‖, mul_left_comm M]
      simpa [g, sub_eq_add_neg] using
        mul_le_mul_of_nonneg_left (H.decay _ (l z hz w hw)) (norm_nonneg (g z w))

private lemma int_tile {f : ℝ → ℝ} (hf : Continuous f) (Y : ℝ) : Integrable f (tile Y) :=
  (hf.intervalIntegrable Y (Y+1)).1

private lemma rib_slab {n : ℕ} {z : ℂ} (hz : z ∈ h.rib n) : Slab n z :=
  (h.mem_rib.mp hz).1 ▸ slab_shell z

/-- The squared L² estimate (shell form). -/
private lemma energy (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : ℝ) (n : ℕ) (s : Finset ℂ),
    s ⊆ h.rib n → (∀ z ∈ s, a ≤ Y ∨ z.re = 0) →
    (∫ y, ‖roll m s y‖^2 ∂tile Y) ≤ C * (((n+1:ℝ)^d)^2 * exp (-n)) := by
  obtain ⟨M,hM,hump,mj⟩ := majorant (half_pos ha)
  obtain ⟨C,hC,row⟩ := h.row (half_pos ha)
  obtain ⟨D,hD,t⟩ := h.slab (half_pos ha)
  refine ⟨M*(D*C), by positivity, ?_⟩
  intro Y n s hs e
  let v := Y-a/2
  have key := energy_hump (m:=m) mj v s (fun z hz => h.left z (h.mem_rib.mp (hs hz)).2)
  have sl z hz := rib_slab h (hs (x:=z) hz)
  have bd z hz : ‖slice m z v‖ ≤ weight m (a/2) z :=
    h.norm_slice_le v ((e z hz).imp_left (by unfold v; intro; linarith))
  rw [show Y = a/2+v by dsimp [v]; ring, mul_assoc]
  refine key.trans (mul_le_mul_of_nonneg_left ?_ hM)
  have := price_nonneg d n
  rw [show D*C*_ = D*(n+1:ℝ)^d*(C*price d n) by unfold price; ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (t n s sl) (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun z hz => mul_le_mul (bd z hz) ?_ (by positivity) weight_nonneg)
  refine le_trans ?_ (row n s sl z.im)
  exact Finset.sum_le_sum (fun w hw => mul_le_mul_of_nonneg_right (bd w hw) (by positivity))

private lemma moment (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Y : ℝ) (p n : ℕ), p ≠ 0 → ∀ s : Finset ℂ,
    s ⊆ h.rib n → (∀ z ∈ s, a ≤ Y ∨ z.re = 0) →
    Pays (tile Y) p (roll m s) (C * spend d p n) := by
  obtain ⟨E,hE,L⟩ := energy h ha
  obtain ⟨D,hD,u⟩ := h.slab ha
  let C := D+E+1
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro Y p n hp s hs e
  apply Pays.lower _ hp (le_max_left p 2)
  obtain ⟨j,hj⟩ : ∃ j, max p 2 = j+2 := ⟨max p 2 - 2, by omega⟩
  rw [hj]
  have c := (cont_roll (m:=m) s).norm
  refine pays_of_moment (by omega) (mul_nonneg hC (spend_nonneg ..))
    (cont_roll _).aestronglyMeasurable (int_tile (c.pow _) _) ?_
  calc
    _ ≤ ∫ y, (D*(n+1:ℝ)^d)^j * ‖roll m s y‖^2 ∂tile Y := by
      refine integral_mono_ae (int_tile (c.pow _) _) (int_tile (by fun_prop) _) ?_
      filter_upwards [tile_mem Y] with y hy
      rw [pow_add]
      gcongr
      refine le_trans ?_ (u n s (fun z hz => rib_slab h (hs hz)))
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun z hz => ?_))
      exact h.norm_slice_le y ((e z hz).imp_left (fun u => u.trans hy.1.le))
    _ ≤ (D*(n+1:ℝ)^d)^j * (E * (((n+1:ℝ)^d)^2 * exp (-n))) := by
      rw [integral_const_mul]
      gcongr
      exact L Y n s hs e
    _ ≤ (C*(n+1:ℝ)^d)^j * (C^2 * (((n+1:ℝ)^d)^2 * exp (-n))) := by
      gcongr
      · unfold C; linarith
      · unfold C; nlinarith
    _ = _ := by
      rw [spend, hj, ← mul_assoc C, mul_pow _ (exp (_/_)), ← exp_nat_mul]
      rw [mul_div_cancel₀ _ (by positivity), pow_add]
      ring

theorem Shoal.current (ha : 0 < a) : ∃ C, Current h a C := by
  obtain ⟨D,hD,f⟩ := moment h ha
  obtain ⟨C,hC,g⟩ := can_spend h.nonneg hD
  refine ⟨C,hC,?_⟩
  intro Y p hp n s hs e
  let t := s.filter (m · ≠ 0)
  let j (z : ℂ) := shell z - n
  let u k := t.filter (j · = k)
  have b k : Pays (tile Y) p (roll m (u k)) (D * spend d p (n+k)) := by
    apply f Y p (n+k) hp
    · intro z hz
      obtain ⟨r,q⟩ := Finset.mem_filter.mp hz
      obtain ⟨w,l⟩ := Finset.mem_filter.mp r
      exact h.mem_rib.mpr ⟨by rw [← q]; exact (Nat.add_sub_of_le (hs z w)).symm, l⟩
    · intro z hz
      exact e z (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
  refine ((pays_sum hp (fun k _ => b k)).weaken (g p n (t.image j))).congr
    (.of_forall fun y => ?_)
  refine (Finset.sum_fiberwise_of_maps_to (fun z _ => Finset.mem_image_of_mem j ‹z ∈ t›)
    (fun z => slice m z y)).trans ?_
  refine Finset.sum_subset (Finset.filter_subset ..) (fun z hz hz' => slice_zero ?_ y)
  exact not_not.mp (fun h => hz' (Finset.mem_filter.mpr ⟨hz,h⟩))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
