module

public import OAI.NumberTheory.HeckeWeil.AR.ExtendedAPI

/-!
# Extended calls define a distance

Steps toward `ExtendedAPI`, in particular the extended metric (triangle by
splitting strikes in proportion to distances) and lower semicontinuity in `eD1`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ELat.Raw

variable {X : Type*} [ELat X]

lemma eD1_move (x y : X) (s : ℝ) : eD1 (move x s) (move y s) = eD1 x y := by
  rw [eD1, eD1, eGap_move, eGap_move]

lemma gap_shift (x : X) (s t : ℝ) :
    eGap (move x s) (move x t) = ENNReal.ofReal (mass X * (s - t)) := by
  rw [← eGap_move _ _ (-t), move_move_neg, move_move, eGap_move_self_eq, sub_eq_add_neg]

lemma eCall_triangle (x y z : X) (s t : ℝ) :
    eCall x z (s + t) ≤ eCall x y s + eCall y z t := by
  rw [eCall, eCall, add_comm (eGap y _), ← move_move, ← eGap_move y _ t]
  exact eGap_triangle ..

lemma eGap_change (x y z w : X) :
    eGap x y ≤ eGap z w + (eD1 x z + eD1 y w) := by
  apply (eGap_triangle x z y).trans
  rw [add_left_comm, eD1_comm y w]
  exact add_le_add (eGap_le_eD1 ..)
    ((eGap_triangle ..).trans (add_le_add le_rfl (eGap_le_eD1 ..)))

section
variable {ι : Type*} {l : Filter ι} {u v : ι → X} {x y : X}

lemma tendsto_eGap (hu : Tendsto (fun i => eD1 (u i) x) l (𝓝 0))
    (hv : Tendsto (fun i => eD1 (v i) y) l (𝓝 0)) :
    Tendsto (fun i => eGap (u i) (v i)) l (𝓝 (eGap x y)) := by
  have h := hu.add hv
  rw [zero_add] at h
  have k := h.const_add (eGap x y)
  have k' := ENNReal.Tendsto.sub (tendsto_const_nhds (x := eGap x y)) h (by simp)
  rw [add_zero] at k; rw [tsub_zero] at k'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le k' k (fun i => ?_) (fun _ => eGap_change ..)
  rw [eD1_comm, eD1_comm (v _)]
  exact tsub_le_iff_right.mpr (eGap_change ..)

lemma tendsto_eCall (hu : Tendsto (fun i => eD1 (u i) x) l (𝓝 0))
    (hv : Tendsto (fun i => eD1 (v i) y) l (𝓝 0)) (s : ℝ) :
    Tendsto (fun i => eCall (u i) (v i) s) l (𝓝 (eCall x y s)) :=
  tendsto_eGap hv (by simpa only [eD1_move])

lemma eCall_cont (x y : X) : Continuous (eCall x y) := by
  refine continuous_iff_continuousAt.mpr fun s => tendsto_eGap (by simp) ?_
  have h : Continuous (fun t => eD1 (move x t) (move x s)) := by
    simp only [eD1, gap_shift]
    have := ENNReal.continuous_ofReal
    exact (this.comp (continuous_const.mul (continuous_id.sub continuous_const))).add
      (this.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  simpa only [eD1_self] using h.tendsto s
end

lemma eCall_bound (x y : X) (s : ℝ) :
    eCall x y s * ENNReal.ofReal s ≤ eD x y ^ 2 := by
  rw [sq_eD, eDsq]
  apply le_trans _ (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  rw [show ENNReal.ofReal s = volume (Ioc 0 s) by simp, ← setLIntegral_const]
  exact le_trans (setLIntegral_mono' measurableSet_Ioc fun _ ht =>
    (antitone_eCall x y ht.2).trans le_self_add) (lintegral_mono_set Ioc_subset_Ioi_self)

lemma eGap_lt {x y : X} (h : eD x y < ⊤) : eGap y x < ⊤ := by
  apply (eGap_triangle y (move x 1) x).trans_lt
  rw [eGap_move_self_eq, ENNReal.add_lt_top]
  refine ⟨?_, ENNReal.ofReal_lt_top⟩
  simpa only [ENNReal.ofReal_one, mul_one, eCall] using
    (eCall_bound x y 1).trans_lt (ENNReal.pow_lt_top h)

lemma le_of_zero {x y : X} (h : eD x y = 0) : y ≤ x := by
  have k (s : ℝ) (hs : 0 < s) : eCall x y s ≤ 0 := by
    have g := eCall_bound x y s
    simpa [h, hs.not_ge] using g
  have g := le_of_tendsto (((eCall_cont x y).tendsto 0).mono_left (nhdsWithin_le_nhds
    (s := Ioi 0))) (eventually_nhdsWithin_of_forall k)
  simpa [eCall, move_zero, eGap_zero] using g

lemma zero_iff {x y : X} : eD x y = 0 ↔ x = y :=
  ⟨fun h => le_antisymm (le_of_zero ((eD_comm y x).trans h)) (le_of_zero h), by rintro rfl; simp⟩

def density (x y : X) (s : ℝ) := 2 * (eCall x y s + eCall y x s)

lemma measurable_density (x y : X) : Measurable (density x y) :=
  measurable_const.mul ((eCall_cont ..).measurable.add (eCall_cont ..).measurable)

lemma sq_density (x y : X) : eD x y ^ 2 = ∫⁻ s in Ioi 0, density x y s := by
  rw [sq_eD, eDsq]
  exact (lintegral_const_mul _ ((eCall_cont ..).measurable.add (eCall_cont ..).measurable)).symm

lemma sq_scaled (x y : X) {a : ℝ} (ha : 0 < a) :
    eD x y ^ 2 = ENNReal.ofReal a * ∫⁻ s in Ioi 0, density x y (a * s) := by
  rw [sq_density]
  conv_lhs => rw [← Real.smul_map_volume_mul_left ha.ne']
  rw [abs_of_pos ha, Measure.restrict_smul, lintegral_smul_measure,
    setLIntegral_map (g := fun s => a * s) measurableSet_Ioi (measurable_density ..)
      (by fun_prop),
    show (fun s => a * s) ⁻¹' Ioi 0 = Ioi 0 from Set.ext fun _ => mul_pos_iff_of_pos_left ha]
  rfl

/-- After rescaling the integration variable by the distance,
the density integrates to the distance itself. -/
lemma scaled_eq {x y : X} {a : ℝ} (ha : 0 < a) (he : ENNReal.ofReal a = eD x y) :
    ∫⁻ s in Ioi 0, density x y (a * s) = eD x y := by
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top).mp
  rw [← sq_scaled x y ha, he, sq]

lemma density_triangle (x y z : X) (s t : ℝ) :
    density x z (s + t) ≤ density x y s + density y z t := by
  rw [density, density, density, ← mul_add, add_add_add_comm]
  apply mul_le_mul_right
  apply add_le_add (eCall_triangle ..)
  rw [add_comm s, add_comm (eCall y x s)]
  exact eCall_triangle ..

lemma triangle (x y z : X) : eD x z ≤ eD x y + eD y z := by
  rcases eq_or_ne x y with rfl | hx
  · simp
  rcases eq_or_ne y z with rfl | hy
  · simp
  rcases eq_or_ne (eD x y) ⊤ with h | h
  · simp [h]
  rcases eq_or_ne (eD y z) ⊤ with k | k
  · simp [k]
  let a := (eD x y).toReal
  let b := (eD y z).toReal
  have ha : 0 < a := ENNReal.toReal_pos (mt zero_iff.mp hx) h
  have hb : 0 < b := ENNReal.toReal_pos (mt zero_iff.mp hy) k
  apply (ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0)).mp
  rw [sq_scaled x z (add_pos ha hb), ENNReal.ofReal_add ha.le hb.le,
    ENNReal.ofReal_toReal h, ENNReal.ofReal_toReal k, sq]
  apply mul_le_mul_right
  rw [← scaled_eq ha (ENNReal.ofReal_toReal h), ← scaled_eq hb (ENNReal.ofReal_toReal k),
    ← lintegral_add_left (f := fun s => density x y (a * s))
      ((measurable_density ..).comp (measurable_const.mul measurable_id'))]
  exact lintegral_mono fun s => by simp only [add_mul]; exact density_triangle ..

lemma compare {x y z w : X} {c : ℝ} (hc : 0 < c)
    (h₁ : ∀ s : ℝ, 0 < s → eCall x y (c * s) ≤ ENNReal.ofReal c * eCall z w s)
    (h₂ : ∀ s : ℝ, 0 < s → eCall y x (c * s) ≤ ENNReal.ofReal c * eCall w z s) :
    eD x y ≤ ENNReal.ofReal c * eD z w := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0)).mp
  rw [sq_scaled x y hc, mul_pow, sq_density, sq, mul_assoc,
    ← lintegral_const_mul _ (measurable_density ..)]
  apply mul_le_mul_right
  refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
  simp only [density]
  rw [mul_left_comm (ENNReal.ofReal _), mul_add (ENNReal.ofReal _)]
  exact mul_le_mul_right (add_le_add (h₁ s hs) (h₂ s hs)) _

lemma liminf_bound {u v : ℕ → X} {x y : X}
    (hu : Tendsto (fun n => eD1 (u n) x) atTop (𝓝 0))
    (hv : Tendsto (fun n => eD1 (v n) y) atTop (𝓝 0)) :
    eD x y ≤ liminf (fun n => eD (u n) (v n)) atTop := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0)).mp
  have mono : Monotone (fun a : ℝ≥0∞ => a ^ 2) := fun _ _ h => pow_le_pow_left₀ bot_le h _
  rw [mono.map_liminf_of_continuousAt _ ((ENNReal.continuous_pow 2).continuousAt)]
  simp only [Function.comp_def, sq_density]
  refine le_trans ?_ (lintegral_liminf_le fun i => measurable_density ..)
  refine lintegral_mono fun s => ge_of_eq (Tendsto.liminf_eq ?_)
  exact ((ENNReal.continuous_const_mul (by simp)).tendsto _).comp
    ((tendsto_eCall hu hv s).add (tendsto_eCall hv hu s))

end OAI.NumberTheory.HeckeWeil.AR.ELat.Raw
