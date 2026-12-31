module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Flat.Bessel.Exterior


open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Flat
open Analysis.AsymptoticField Filter Set
open scoped Topology

variable [Scale]

open Bessel

variable {R Λ : 𝓡}

private theorem wall_ready (h : Good R Λ) (s : Side) (m : ℤ) : WallReady s R m := by
  cases s
  · exact wall_ready_inner R m
  · exact wall_ready_outer h m

private theorem amp_ready (h : Good R Λ) (s : Side) (m : ℤ) : AmpReady s R Λ m := by
  cases s
  · exact amp_ready_inner h m
  · exact amp_ready_outer h m

private theorem cut_origin (h : Good R Λ) : ccut Λ 0 = 1 :=
  ccut_eq_one_of_lt h.posΛ (by trop [h.largeΛ])

private theorem wall_outer (R Λ : 𝓡) (m : ℤ) (k : 𝓡) :
    wall .outer R Λ m k =
      cOfReal (if m = 0 then -(k^2) else 1) * amp .outer R Λ m (1 / 2) k := by
  have hr : csqrt (2 * (1 / 2)) = 1 := rad_wall
  rw [wall, amp, wallSym, ampSym, hr, ← map_mul, mul_left_comm]

theorem norm_eq_of_close {ξ k : 𝓡} (hξ : |ξ - k| ≤ |k| / 2) :
    ‖ξ‖ = ‖k‖ := by
  apply le_antisymm
  · have hh : |ξ| ≤ 2 * |k| := by
      tiny_linarith only [abs_sub_abs_le_abs_sub ξ k, abs_nonneg k, hξ]
    simpa [norm_abs_eq_norm] using norm_le_of_abs_le hh
  · have hh : |k| ≤ 2 * |ξ| := by
      rw [abs_sub_comm] at hξ
      tiny_linarith only [abs_sub_abs_le_abs_sub k ξ, hξ]
    simpa [norm_abs_eq_norm] using norm_le_of_abs_le hh

/-! ## Results -/

/-! ### Impedance -/

/-- The bore DtN map is smooth, including at zero. -/
theorem regular_imp (m : ℤ) :
    Regular (imp m) :=
  regular_P m.natAbs

theorem imp_symm (m : ℤ) (k : 𝓡) :
    imp (-m) (-k) = imp m k :=
  by simp only [imp, Int.natAbs_neg, P_neg]

theorem imp_pos (m : ℤ) {k : 𝓡} (hk : k ≠ 0) :
    0 < imp m k :=
  P_pos m.natAbs hk

theorem norm_imp (m : ℤ) {k : 𝓡} (hk : 1 ≤ ‖k‖) :
    ‖imp m k‖ = ‖k‖ :=
  norm_P m.natAbs hk

theorem cjet_imp (m : ℤ) (k : 𝓡) :
    JetBound {v | ‖v‖ ≤ max 1 ‖k‖} (imp m) k (max 1 ‖k‖) :=
  cjet_P _ k

/-- At high frequency, compare to the half-space operator. -/
theorem cjet_imp_sub (m : ℤ) (k : 𝓡) (hk : 1 < ‖k‖) :
    JetBound {v | ‖v‖ ≤ ‖k‖} (fun x => imp m x - |x|) k 1 := by
  simpa only [imp, max_eq_right hk.le] using cjet_remainder m.natAbs hk

theorem imp_high (m : ℤ) (k : 𝓡) (hk : 1 < ‖k‖) :
    ‖imp m k - (|k| - 1 / 2 + ((m : 𝓡)^2 / 2 - 1 / 8) / |k|)‖ ≤ ‖k‖⁻¹ ^ 2 := by
  simpa only [imp, natAbs_sq] using high m.natAbs k hk

theorem imp_mul_wallSym (m : ℤ) (k R : 𝓡) :
    imp m k * wallSym .inner R m k = if m = 0 then -(k^2) else 1 := by
  by_cases hm : m = 0
  · subst m
    rw [wall_zero_mode, imp, Int.natAbs_zero, P_eq, Nat.cast_zero, zero_add, ite_eq_left rfl,
      mul_assoc, mul_neg, mul_inv_cancel₀ (D_pos 0 k).ne', mul_neg_one]
  · rw [wallSym, ite_eq_right hm, ite_eq_right hm, mul_inv_cancel₀ (imp_ne hm k)]

/-! ### Wall estimates -/

theorem wall_symm (s : Side) (R Λ : 𝓡) (m : ℤ) (k : 𝓡) :
    wall s R Λ (-m) (-k) = wall s R Λ m k := by
  cases s <;> simp only [wall, wallSym, ccut_neg, imp, Int.natAbs_neg, P_neg,
    j_neg, neg_eq_zero, oFun_neg, neg_sq]

theorem wall_inner_zero (h : Good R Λ) :
    wall .inner R Λ 0 0 = -2 := by
  rw [wall, cut_origin h, one_mul, wall_zero_mode_eq, sq, zero_mul, zero_mul, add_zero,
    map_neg, map_ofNat]

theorem test_wall (h : Good R Λ) (s : Side) (m : ℤ) :
    Test (wall s R Λ m) :=
  (wall_ready h s m).test h

theorem cjet_wall (h : Good R Λ) (s : Side) (m : ℤ) (k : 𝓡) :
    JetBound {v | ‖v‖ ≤ width s R k} (wall s R Λ m) k (wallSize m k) :=
  (wall_ready h s m).cut_jet h k

/-- At low frequencies for nonzero angular modes,
compare with the decaying exterior branch at k=0. -/
theorem cjet_wall_outer_error (h : Good R Λ) {m : ℤ} (hm : m ≠ 0) (k : 𝓡) :
    JetBound {v | ‖v‖ ≤ width .outer R k}
      (fun x => wall .outer R Λ m x + (ccut Λ x : 𝓒) / m.natAbs) k (width .outer R k) := by
  have hc := (cjet_cut h k).mul (cjet_oFun h (l := m.natAbs) (by simpa) k)
  refine ((hc.mono (one_mul _).le).ofReal).congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [wall, wallSym, ite_eq_right hm, one_mul, mul_add, mul_one_div, map_add, map_div₀, map_natCast]

/-! ### Volume estimates -/

theorem amp_symm (s : Side) (R Λ : 𝓡) (m : ℤ) (Y k : 𝓡) :
    amp s R Λ (-m) Y (-k) = amp s R Λ m Y k := by
  cases s <;> simp only [amp, ampSym, ccut_neg, imp, Int.natAbs_neg, P_neg,
    iFun_neg, neg_eq_zero, oFun_neg]

theorem testOn_amp (h : Good R Λ) (s : Side) (m : ℤ) :
    TestOn (amp s R Λ m) (tube s R Λ) :=
  (amp_ready h s m).testOn h

theorem cjet_amp (h : Good R Λ) (s : Side) (m : ℤ)
    {Y : 𝓡} (hY : Y ∈ tube s R Λ) (k : 𝓡) :
    JetBound ({v | ‖v‖ ≤ reach Λ Y k} ×ˢ {v | ‖v‖ ≤ width s R k})
      (Function.uncurry (amp s R Λ m)) (Y, k) 1 :=
  (amp_ready h s m).cut_unit h hY k

/-- Sharper high-frequency size in nonzero angular modes. -/
theorem cjet_amp_gain (h : Good R Λ) (s : Side) {m : ℤ} (hm : m ≠ 0)
    {Y : 𝓡} (hY : Y ∈ tube s R Λ) (k : 𝓡) :
    JetBound ({v | ‖v‖ ≤ reach Λ Y k} ×ˢ {v | ‖v‖ ≤ width s R k})
      (Function.uncurry (amp s R Λ m)) (Y, k) (max 1 ‖k‖)⁻¹ := by
  simpa only [ampSize, ite_eq_right hm] using (amp_ready h s m).cut_jet h hY k

/-! ### Equation -/

/-- Interior harmonic equation (including the stream formulation). -/
theorem ode_amp_inner (h : Good R Λ) (m : ℤ)
    {Y : 𝓡} (hY : Y ∈ tube .inner R Λ) (k : 𝓡) :
    let f := fun y => amp .inner R Λ m y k
    2 * (Y : 𝓒) * cds univ [1, 1] f Y +
      2 * (index m + 1 : 𝓒) * dirDerivWithin univ 1 f Y = (k : 𝓒)^2 * f Y := by
  let a := ccut Λ k * inside m k
  have he : (fun y => cOfReal (a * iFun (index m) y k)) =
      (fun y => amp .inner R Λ m y k) := by
    funext y
    rw [amp, ampSym_inner, ← mul_assoc]
  have hd (ha : a ≠ 0) : (q k Y, w k) ∈ domain := by
    have hk : k ∈ cap Λ := by
      by_contra hn
      exact ha (by unfold a; rw [(cut_zero h hn).self_of_nhds, zero_mul])
    exact dom_of_small (q_cap h hY hk)
  have hh := ode_cast a (2 * Y) (2 * (index m + 1 : 𝓡)) (k^2)
    (fun ha => ode_iFun (index m) (hd ha))
  rw [he] at hh
  simp only [map_mul, map_pow, map_add, map_ofNat, map_one, map_natCast] at hh
  exact hh

theorem ode_amp_outer (h : Good R Λ) (m : ℤ)
    {Y : 𝓡} (hY : Y ∈ tube .outer R Λ) (k : 𝓡) :
    let f := fun y => amp .outer R Λ m y k
    2 * (Y : 𝓒) * cds univ [1, 1] f Y + 2 * dirDerivWithin univ 1 f Y =
      ((k : 𝓒)^2 + (m : 𝓒)^2 / (2 * (Y : 𝓒))) * f Y := by
  let a := ccut Λ k / denom m.natAbs R k
  have hp (ha : a ≠ 0) : OuterLoc R Y k := by
    refine outer_loc h hY ?_
    by_contra hn
    exact ha (by unfold a; rw [(cut_zero h hn).self_of_nhds, zero_div])
  have hh := ode_cast a (2 * Y) 2 (k^2 + (m.natAbs : 𝓡)^2 / (2 * Y)) fun ha =>
    ode_Narea m.natAbs (hp ha).pos (hp ha).ok (hp ha).lt
  rw [natAbs_sq] at hh
  simp only [amp_outer]
  simpa only [map_add, map_div₀, map_pow, map_mul, map_ofNat, map_intCast, a] using hh

/-! ### Boundary identities -/

theorem normal_amp_inner (_h : Good R Λ) {m : ℤ} (hm : m ≠ 0)
    (k : 𝓡) :
    let f := fun y => amp .inner R Λ m y k
    dirDerivWithin univ 1 f (1 / 2) + (m.natAbs : 𝓒) * f (1 / 2) = ccut Λ k := by
  dsimp only
  rw [dirDerivWithin_inner_wall, amp_inner_wall, inside, index, ite_eq_right hm, ite_eq_right hm,
    mul_comm (m.natAbs : 𝓒), ← map_natCast cOfReal, ← map_mul, ← map_add, ← mul_add,
    add_comm _ (m.natAbs : 𝓡), ← P_eq, ← imp, mul_assoc, inv_mul_cancel₀ (imp_ne hm k), mul_one]

theorem normal_amp_stream (_h : Good R Λ) (k : 𝓡) :
    amp .inner R Λ 0 (1 / 2) k = -2 * (ccut Λ k : 𝓒) := by
  rw [amp_inner_wall, inside, ite_eq_left rfl, map_mul, map_neg, map_ofNat, mul_comm]

theorem normal_amp_outer (h : Good R Λ) (m : ℤ) (k : 𝓡) :
    dirDerivWithin univ 1 (fun y => amp .outer R Λ m y k) (1 / 2) = ccut Λ k := by
  simp only [amp_outer]
  rw [dirDerivWithin_cast (der_Narea_wall _ _ h.one_lt_R.le), div_mul_cancel₀ _ (denom_ne _ h k)]

theorem wall_nonzero_mode (_h : Good R Λ) (s : Side)
    {m : ℤ} (hm : m ≠ 0) (k : 𝓡) :
    wall s R Λ m k = amp s R Λ m (1 / 2) k := by
  cases s
  · rw [wall, amp_inner_wall, wallSym, inside, ite_eq_right hm, ite_eq_right hm]
  · rw [wall_outer, ite_eq_right hm, map_one, one_mul]

theorem wall_stream (_h : Good R Λ) (k : 𝓡) :
    let f := fun y => amp .inner R Λ 0 y k
    wall .inner R Λ 0 k = f (1 / 2) + (1 / 2) * dirDerivWithin univ 1 f (1 / 2) := by
  dsimp only
  rw [wall, wall_zero_mode_eq, amp_inner_wall, dirDerivWithin_inner_wall, inside, index,
    ite_eq_left rfl, ite_eq_left rfl, show (1 / 2 : 𝓒) =
      cOfReal (1 / 2) by rw [map_div₀, map_one, map_ofNat],
    ← map_mul, ← map_add]
  exact congrArg cOfReal (by ring)

theorem wall_outer_mean (_h : Good R Λ) (k : 𝓡) :
    wall .outer R Λ 0 k = -((k : 𝓒)^2) * amp .outer R Λ 0 (1 / 2) k :=
  by rw [wall_outer, ite_eq_left rfl, map_neg, map_pow]

theorem amp_stream_zero (h : Good R Λ)
    {Y : 𝓡} (_hY : Y ∈ tube .inner R Λ) :
    amp .inner R Λ 0 Y 0 = -2 := by
  rw [amp, ampSym, ite_eq_left rfl, cut_origin h, one_mul, iFun_k_zero, mul_one,
    map_neg, map_ofNat]

/-! ### Penetration -/

/-- No screening of fixed frequencies. -/
theorem norm_amp_axis (h : Good R Λ) (m : ℤ) (k : ℝ) :
    ‖amp .inner R Λ m 0 (fixed k)‖ = 1 := by
  rw [amp, ampSym_inner, ccut_eq_one_of_lt h.posΛ ((norm_fixed_le k).trans_lt h.largeΛ),
    one_mul, norm_algebraMap, norm_mul, norm_iFun_axis, mul_one, norm_inside, ampSize,
    max_eq_left (norm_fixed_le k), inv_one, ite_self, norm_one, one_mul]

/-- High frequencies do not penetrate to the axis. -/
theorem amp_eq_zero (h : Good R Λ) (m : ℤ)
    {Y : 𝓡} (hY : Y ∈ tube .inner R Λ) (hY' : Y ≤ 1 / 4) {k : 𝓡}
    (hk : 1 < ‖k‖) :
    amp .inner R Λ m Y k = 0 :=
  amp_gap_screen h m hY (inner_screen hY' hk)

theorem amp_eq_zero_outer (h : Good R Λ) (m : ℤ)
    {Y : 𝓡} (hY : Y ∈ tube .outer R Λ) (hY' : 1 ≤ Y) {k : 𝓡}
    (hk : 1 < ‖k‖) :
    amp .outer R Λ m Y k = 0 := by
  rw [amp, ampSym_outer, N]
  by_cases he : k ∈ cap Λ
  · have p := outer_loc h hY he
    rw [ratio_zero _ p.ok.2 (p.far hY' hk), zero_mul, zero_div, mul_zero, map_zero]
  · rw [(cut_zero h he).self_of_nhds, zero_mul, map_zero]

/-! ## Convenient forms -/

theorem cjet_wall_crude (h : Good R Λ) (s : Side) (m : ℤ) (k : 𝓡) :
    JetBound {v | ‖v‖ ≤ width s R k} (wall s R Λ m) k
      (if m = 0 then ‖Λ‖ else 1) :=
  (wall_ready h s m).cut_crude h k

theorem cjet_wall_carrier (h : Good R Λ) (s : Side) (m : ℤ) {k ξ : 𝓡}
    (hξ : |ξ - k| ≤ |k| / 2) :
    JetBound {v | ‖v‖ ≤ ‖k‖} (wall s R Λ m) ξ (wallSize m k) := by
  unfold wallSize
  rw [← norm_eq_of_close hξ]
  exact (cjet_wall h s m ξ).mono_set fun _ hv => le_trans hv (norm_le_width _ _ _)

theorem cjet_wall_low (h : Good R Λ) (s : Side) (m : ℤ) {k : 𝓡} (hk : ‖k‖ ≤ 1) :
    JetBound {v | ‖v‖ ≤ width s R k} (wall s R Λ m) k 1 := by
  simpa only [wallSize, max_eq_left hk, inv_one, ite_self] using cjet_wall h s m k

theorem band_wall_inner (h : Good R Λ) (m : ℤ) :
    Band (wall .inner R Λ m) 1 :=
  ⟨_, fun k => (cjet_wall_crude h .inner m k).mono_set fun _ hv => le_max_of_le_left
    (by simpa using hv)⟩

theorem cjet_amp_crude (h : Good R Λ) (s : Side) (m : ℤ) {Y : 𝓡}
    (hY : Y ∈ tube s R Λ) (k : 𝓡) :
    JetBound ({v | ‖v‖ ≤ max 1 ‖Y‖ / ‖Λ‖} ×ˢ {v | ‖v‖ ≤ ‖k‖})
      (Function.uncurry (amp s R Λ m)) (Y, k) 1 := by
  refine (cjet_amp h s m hY k).mono_set fun p hv =>
    ⟨le_trans hv.1 (show max 1 ‖Y‖ / ‖Λ‖ ≤ reach Λ Y k from ?_),
      le_trans hv.2 (norm_le_width _ _ _)⟩
  have := h.largeΛ
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (min_le_left _ _)

theorem cjet_amp_axis (h : Good R Λ) (m : ℤ) (k : 𝓡) :
    JetBound ({v | ‖v‖ ≤ 1} ×ˢ {v | ‖v‖ ≤ 1})
      (Function.uncurry (amp .inner R Λ m)) (0, k) 1 := by
  by_cases hk : ‖k‖ ≤ 1
  · simpa [width, reach, max_eq_left hk, min_eq_right h.largeΛ.le] using
      cjet_amp h .inner m h.axis k
  · refine ((JetBound.const 0).mono (by simp)).congr ?_
    filter_upwards
      [continuous_fst.continuousAt.eventually ((isOpen_tube _ _ _).mem_nhds h.axis),
       continuous_fst.continuousAt.eventually (gt_mem_nhds (show (0 : 𝓡) < 1 / 4 by norm_num)),
       continuous_snd.norm.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hk))]
      with p hp hy hk
    exact amp_eq_zero h m hp (le_of_lt hy) hk

theorem amp_band_inner {Y : 𝓡} (h : Good R Λ) (m : ℤ)
    (hy : Y ∈ tube .inner R Λ) : Band (amp .inner R Λ m Y) 1 := by
  refine ⟨1, fun k => (cjet_amp h .inner m hy k).right fun v hv => ⟨?_, ?_⟩⟩
  · simp only [mem_ofPred_eq, norm_zero, reach]
    positivity
  · exact le_trans (by simpa using hv : ‖v‖ ≤ 1) (le_max_left ..)

end HarmonicTransfer.Flat

end

end OAI.MathematicalPhysics.NavierStokes
