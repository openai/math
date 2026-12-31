module

public import OAI.Analysis.AsymptoticField.FourierTransform.Multiplier
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.MVT


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace FourierTransform
open Filter Set
open scoped Topology

variable [Scale]

section

variable {m f : 𝓡 → 𝓒} {A M : ℝ}

/-- Kernel bound for an order zero symbol with conormal derivatives. -/
theorem norm_mul_icft_le (hm : Test m)
    (hs : ∀ k, JetBound {v | ‖v‖ ≤ ‖k‖} m k M)
    (x : 𝓡) : ‖x‖ * ‖icft m x‖ ≤ M := by
  obtain ⟨_, hr⟩ := hm.exists_short
  have h (k : 𝓡) : ‖k‖ * ‖dirDerivWithin univ 1 m k‖ ≤ M := by
    rw [← norm_smul, ← dirDerivWithin_smul_dir, smul_eq_mul, mul_one]
    exact ((hs k).cd (v := k) (le_refl ‖k‖)).norm
  have h' := norm_icft_le (hm.cd 1).whole h x
  rw [icft_dirDerivWithin hm.reg hr, map_one, mul_one, norm_mul, norm_mul, norm_neg,
    norm_cI, one_mul, norm_algebraMap, norm_one, mul_one] at h'
  exact h'

theorem norm_cmul_le_kernel (hm : Test m) (hf : Regular f)
    {C : ℝ} (hk : ∀ y, ‖y‖ * ‖icft m y‖ ≤ C)
    {z : 𝓡} (h : ∀ y, icft m y ≠ 0 → ‖f (z - y)‖ ≤ M) (hp : 0 ≤ M) :
    ‖cmul m f z‖ ≤ C * M := by
  have hC : 0 ≤ C := by simpa using hk 0
  apply norm_whole_le (hm.cmul_integrand hf z)
  intro y
  change ‖y‖ * ‖icft m y * f (z - y)‖ ≤ _
  rcases eq_or_ne (icft m y) 0 with h0 | h0
  · rw [h0, zero_mul, norm_zero, mul_zero]
    exact mul_nonneg hC hp
  · rw [norm_mul, ← mul_assoc]
    exact mul_le_mul (hk y) (h y h0) (norm_nonneg _) hC

theorem norm_cmul_le_local (hm : Test m) (hf : Regular f)
    {d : ℝ} (hb : Band m d) (hd : 0 ≤ d)
    (hs : ∀ k, JetBound {v | ‖v‖ ≤ ‖k‖} m k M)
    {x : 𝓡} (h : ∀ y, ‖y - x‖ ≤ d → ‖f y‖ ≤ A) :
    ‖cmul m f x‖ ≤ M * A := by
  refine norm_cmul_le_kernel hm hf (norm_mul_icft_le hm hs) (fun y hy => h _ ?_)
    ((norm_nonneg _).trans (h x (by simpa using hd)))
  rw [norm_sub_rev, sub_sub_cancel]
  exact le_of_not_gt fun hh => hy (hb.short_icft hm hd hh)

/-- Global sup bound. -/
theorem norm_cmul_le (hm : Test m) (hf : Regular f)
    (hs : ∀ k, JetBound {v | ‖v‖ ≤ ‖k‖} m k M)
    (hb : ∀ x, ‖f x‖ ≤ A)
    (x : 𝓡) : ‖cmul m f x‖ ≤ M * A := by
  obtain ⟨_, hd, hm'⟩ := hm.exists_band_pos
  exact norm_cmul_le_local hm hf hm' hd.le hs (fun y _ => hb y)

variable {x : 𝓡} {r : ℝ}

theorem cjet_cmul_local (hm : Test m) (hf : Regular f)
    {d : ℝ} (hb : Band m d) (hd : 0 ≤ d)
    (hs : ∀ k, JetBound {v | ‖v‖ ≤ ‖k‖} m k M) {P : Set 𝓡}
    (hj : ∀ y, ‖y - x‖ ≤ d → JetBound P f y A) :
    JetBound P (cmul m f) x (M * A) := by
  refine ⟨(hm.regular_cmul hf).regAt univ_mem, fun vs hv => ?_⟩
  rw [cds_cmul hm hf]
  exact norm_cmul_le_local hm (hf.cds uniqueDiffOn_univ _) hb hd hs
    (fun y hy => (hj y hy).bound vs hv)

/-! Pseudolocality.

Given a desired spatial scale, split the multiplier at its reciprocal.
For low frequencies pay for derivatives on the symbol. High frequencies
are local at the desired spatial scale; commute derivatives onto the input.
-/

/-- Smoothing at the reciprocal support radius. -/
theorem cjet_cmul_low (hf : Regular f) (hb : ∀ x, ‖f x‖ ≤ A)
    (hm : Test m) (hs : ∀ k, JetBound {v | ‖v‖ ≤ ‖k‖} m k M)
    (hr : Short m r) :
    JetBound {v | ‖v‖ * r ≤ 1} (cmul m f) x (M * A) := by
  refine ⟨(hm.regular_cmul hf).regAt univ_mem, fun vs hv => ?_⟩
  induction vs using List.reverseRecOn generalizing m with
  | nil => exact norm_cmul_le hm hf hs hb x
  | append_singleton vs v ih =>
    rw [cds_append, cds_singleton, dirDerivWithin_cmul hm hf, cmul_dirDerivWithin hm hf]
    have hv' : ‖v‖ * r ≤ 1 := hv v (List.mem_append_right _ List.mem_cons_self)
    have ht : Test (fun k => cI * v * k * m k) := by
      simpa only [mul_assoc] using hm.x_mul.const_mul (cI * v)
    have hs' : Short (fun k => cI * v * k * m k) r := hr.mul_left _
    refine ih ht (fun k => ?_) hs' (fun w hw => hv w (List.mem_append_left _ hw))
    rcases lt_or_ge r ‖k‖ with h | h
    · exact hs'.cjet_of_lt h (hs k).nonneg
    · have hj : JetBound {z | ‖z‖ ≤ ‖k‖} (fun y => y) k r :=
        JetBound.id h (fun _ hz => le_trans hz h)
      refine (((JetBound.const (cI * v)).mul hj.ofReal).mul (hs k)).mono ?_
      rw [norm_mul, norm_cI, one_mul, norm_algebraMap, norm_one, mul_one]
      exact mul_le_of_le_one_left (hs k).nonneg hv'

variable {L : 𝓡}

/-- Low-frequency part. -/
private def win (L : 𝓡) (m : 𝓡 → 𝓒) (k : 𝓡) : 𝓒 := (ccut L k : 𝓒) * m k

private theorem win_test (hL : 0 < L) (hm : Test m) : Test (win L m) :=
  (test_ccut hL).mul hm

private theorem win_short (hL : 0 < L) : Short (win L m) ‖L‖ :=
  ((short_ccut hL).map _ (map_zero _)).mul_right m

private theorem win_eq (hL : 0 < L) {k : 𝓡} (hk : ‖k‖ < ‖L‖) :
    win L m k = m k := by
  rw [win, ccut_eq_one_of_lt hL hk, map_one, one_mul]

private theorem win_jetNorm (hL : 0 < L) (hM : 0 ≤ M) {k : 𝓡} {s : ℝ}
    (hs : s ≤ max ‖k‖ ‖L‖)
    (h : |k| ≤ L → JetBound {v | ‖v‖ ≤ s} m k M) :
    JetBound {v | ‖v‖ ≤ s} (win L m) k M := by
  rcases le_or_gt |k| L with hk | hk
  · exact (((cjet_ccut hL k).ofReal.mono_set
      (fun _ hv => le_trans hv hs)).mul (h hk)).mono (one_mul M).le
  · refine (JetBound.zero hM).congr ?_
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hk)] with y hy
    change L < |y| at hy
    rw [win, ccut_eq_zero hL hy.le, map_zero, zero_mul]

private theorem high_band (hL : 0 < L)
    (hs : ∀ k, JetBound {v | ‖v‖ ≤ ‖k‖} m k M)
    (hz : ∀ k, ‖k‖ < ‖L‖ → m k = 0) :
    Band m ‖L‖⁻¹ := by
  refine ⟨M, fun k => ?_⟩
  rcases lt_or_ge ‖k‖ ‖L‖ with hk | hk
  · exact (JetBound.zero (hs k).nonneg).congr
      ((continuous_norm.continuousAt.eventually (gt_mem_nhds hk)).mono (fun y hy => hz y hy))
  · refine (hs k).mono_set fun v hv => le_trans ?_ hk
    exact (div_le_one (norm_pos_iff.mpr hL.ne')).mp (by rw [div_eq_mul_inv]; exact hv)

/-- Pseudolocality in jet norms. The estimate preserves a local rate even
for a nonlocal operator. -/
theorem cjet_cmul (hm : Test m) (hf : Regular f)
    (hs : ∀ k, JetBound {v | ‖v‖ ≤ ‖k‖} m k M)
    (hb : ∀ x, ‖f x‖ ≤ A)
    (hr : 0 < r)
    (hj : ∀ y, ‖y - x‖ < r → JetBound {v | ‖v‖ ≤ r} f y A) :
    JetBound {v | ‖v‖ ≤ r} (cmul m f) x (M * A) := by
  -- Recover the closed ball by saturation, so we can split at a slightly finer scale.
  apply JetBound.of_shrink_ball
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  let δ := t * r
  have hδ : 0 < δ := mul_pos ht.1 hr
  have hδ' : δ < r := mul_lt_of_lt_one_left hr ht.2
  obtain ⟨L, hL, he⟩ := exists_col_pos (inv_pos.mpr hδ)
  let lo := win L m
  have hlo := win_test hL hm
  have sl (k) : JetBound {v | ‖v‖ ≤ ‖k‖} lo k M :=
    win_jetNorm hL (hs k).nonneg (le_max_left ..) (fun _ => hs k)
  have sh (k) : JetBound {v | ‖v‖ ≤ ‖k‖} (m - lo) k M :=
    (hs k).sub_same (sl k)
  have bh : Band (m - lo) δ := by
    have h := high_band hL sh (fun _ hk => sub_eq_zero.mpr (win_eq hL hk).symm)
    rwa [he, inv_inv] at h
  have jl : JetBound {v | ‖v‖ ≤ δ} (cmul lo f) x (M * A) := by
    refine (cjet_cmul_low hf hb hlo sl (win_short hL)).mono_set fun v hv => ?_
    change ‖v‖ * ‖L‖ ≤ 1
    rwa [he, ← div_eq_mul_inv, div_le_one hδ]
  have jh : JetBound {v | ‖v‖ ≤ δ} (cmul (m - lo) f) x (M * A) :=
    cjet_cmul_local (hm.sub hlo) hf bh hδ.le sh (fun y hy =>
      (hj y (hy.trans_lt hδ')).mono_set (fun _ hv => le_trans hv hδ'.le))
  rw [← sub_add_cancel m lo, add_cmul (hm.sub hlo) hlo hf]
  exact jh.add_same jl

/-! Estimates near a carrier frequency. -/

theorem cmul_demod (hm : Test m) (hf : Regular f) (k : 𝓡) :
    (fun x => wave (-(k * x)) * cmul m f x) =
      cmul (fun ξ => m (k + ξ)) (fun z => wave (-(k * z)) * f z) := by
  funext x
  have h := cmul_modulate (hm.shift k) hf (-k) x
  simp only [neg_mul, ← add_assoc, add_neg_cancel, zero_add] at h
  exact h.symm

private theorem regular_demod (hf : Regular f) (k : 𝓡) : Regular (fun z => wave (-(k * z)) * f z) :=
  ((RegularOn.const _).mul RegularOn.id).neg.wave.mul hf

variable {d : ℝ}

theorem norm_cmul_sub_le (hm : Test m) (hf : Regular f) (hb : Band m r) (hr : 0 ≤ r)
    (hs : ∀ k, JetBound {v | ‖v‖ ≤ ‖k‖} m k M)
    (h : ∀ y, ‖y - x‖ ≤ r → ‖dirDerivWithin univ 1 f y‖ ≤ A) :
    ‖cmul m f x - m 0 * f x‖ ≤ M * (r * A) := by
  rw [← cmul_const hm (f x) x, ← Pi.sub_apply, ← cmul_sub hm hf (RegularOn.const _)]
  refine norm_cmul_le_local hm (hf.sub (RegularOn.const _)) hb hr hs fun y hy => ?_
  change ‖f y - f x‖ ≤ _
  have hA := (norm_nonneg _).trans (h x (by simpa using hr))
  have hd := hf.ni.dc_dirDerivWithin (x := x) (v := 1) (t := y - x) hf.diff (fun _ _ => trivial)
    (fun t ht => h _ (by simpa using (dc_norm_step ht).trans hy))
  rw [smul_eq_mul, mul_one, add_sub_cancel] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right hy hA)

section

variable {B k : 𝓡}
variable (hm : Test m) (hf : Regular f)
variable (hw : Band (fun z => wave (-(k * z)) * f z) d)
variable (hd : 0 < d) (hB : d < ‖B‖)
variable (hs : ∀ ξ, |ξ - k| ≤ |B| / 2 → JetBound {v | ‖v‖ ≤ ‖B‖} m ξ M)
include hm hf hw hd hB hs

private theorem carrier_window :
    ∃ n : 𝓡 → 𝓒,
      (fun x => wave (-(k * x)) * cmul m f x) =
        cmul n (fun z => wave (-(k * z)) * f z) ∧
      n 0 = m k ∧ Test n ∧ Band n ‖B‖⁻¹ ∧ ∀ ξ, JetBound {v | ‖v‖ ≤ ‖ξ‖} n ξ M := by
  let L := |B| / 2
  let p ξ := m (k + ξ)
  have hp : Test p := hm.shift k
  have hb := hd.trans hB
  have he : ‖L‖ = ‖B‖ := by
    rw [show L = _ from rfl, norm_div, norm_abs_eq_norm, norm_ofNat_col, div_one]
  have hL : 0 < L := half_pos (abs_pos.mpr (norm_pos_iff.mp hb))
  have hj (ξ) : JetBound {v | ‖v‖ ≤ max ‖ξ‖ ‖B‖} (win L p) ξ M := by
    have hM := (hs k (by simpa using hL.le)).nonneg
    refine win_jetNorm hL hM (by rw [he]) (fun hξ => ?_)
    have hsmall : ‖ξ‖ ≤ ‖B‖ := by
      simpa only [norm_abs_eq_norm, he] using norm_mono (abs_nonneg _) hξ
    rw [max_eq_right hsmall]
    exact (hs (k + ξ) (by simpa)).comp_affine k (.id ..) (fun _ hv => hv)
  refine ⟨_, ?_, ?_, win_test hL hp,
    ⟨M, fun ξ => (hj ξ).mono_set fun v hv => show ‖v‖ ≤ max ‖ξ‖ ‖B‖ from le_max_of_le_right ?_⟩,
    fun ξ => (hj ξ).mono_set (fun v hv => show ‖v‖ ≤ max ‖ξ‖ ‖B‖ from le_max_of_le_left hv)⟩
  · rw [cmul_demod hm hf]
    exact cmul_congr_of_band hp (win_test hL hp) (regular_demod hf k) hw hd
      (fun _ h => (win_eq (m := p) hL (he.symm ▸ h.trans_lt hB)).symm)
  · rw [win_eq hL (by rwa [he, norm_zero])]
    exact congrArg m (add_zero k)
  · exact (div_le_one hb).mp (by rw [div_eq_mul_inv]; exact hv)

/-- Sharp local estimate for one carrier packet. The hypothesis on m need
only hold in a window around the carrier. -/
theorem norm_cmul_carrier
    (hb : ∀ y, ‖y - x‖ ≤ ‖B‖⁻¹ → ‖f y‖ ≤ A) :
    ‖cmul m f x‖ ≤ M * A := by
  obtain ⟨n, he, _, hn, bn, jn⟩ := carrier_window hm hf hw hd hB hs
  have ht := norm_cmul_le_local hn (regular_demod hf k) bn (by positivity) jn (x := x) (A := A)
    (fun y hy => by simpa only [norm_mul, norm_wave, one_mul] using hb y hy)
  rwa [← congrFun he x, norm_mul, norm_wave, one_mul] at ht

theorem cjet_cmul_carrier {P : Set 𝓡}
    (hj : ∀ y, ‖y - x‖ ≤ ‖B‖⁻¹ → JetBound P (fun z => wave (-(k * z)) * f z) y A) :
    JetBound P (fun z => wave (-(k * z)) * cmul m f z) x (M * A) := by
  obtain ⟨_, he, _, hn, bn, jn⟩ := carrier_window hm hf hw hd hB hs
  rw [he]
  exact cjet_cmul_local hn (regular_demod hf k) bn (by positivity) jn hj

/-- Error in freezing the envelope at one point (or the symbol at the
carrier). -/
theorem norm_cmul_freeze {E : ℝ}
    (hb : ∀ y, ‖y - x‖ ≤ ‖B‖⁻¹ → ‖dirDerivWithin univ 1 (fun z => wave (-(k * z)) * f z) y‖ ≤ E) :
    ‖cmul m f x - m k * f x‖ ≤ M * (‖B‖⁻¹ * E) := by
  obtain ⟨_, he, h0, hn, bn, jn⟩ := carrier_window hm hf hw hd hB hs
  have ht := norm_cmul_sub_le hn (regular_demod hf k) bn (by positivity) jn hb
  rw [← congrFun he x, h0] at ht
  simpa only [mul_left_comm (m k), ← mul_sub, norm_mul, norm_wave, one_mul] using ht

end

end

/-! Regular parameter dependence. -/

open Function

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
variable [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {S : Set X} {m f : X → 𝓡 → 𝓒}

private theorem regular_right (hf : RegularOn (uncurry f) (S ×ˢ univ)) {x} (hx : x ∈ S) :
    Regular (f x) :=
  hf.comp ((RegularOn.const x).prod RegularOn.id) (fun _ hz => ⟨hx, hz⟩)

private theorem reg_left (hf : RegularOn (uncurry f) (S ×ˢ univ)) (hs : IsOpen S)
    {x} (hx : x ∈ S) (z : 𝓡) :
    RegularAt (fun y => f y z) x :=
  (hf.comp (RegularOn.id.prod (RegularOn.const z)) (fun _ hy => ⟨hy, trivial⟩)).regAt (hs.mem_nhds hx)

theorem Test.testOn_const {m : 𝓡 → 𝓒} (hm : Test m) (S : Set X) :
    TestOn (fun _ => m) S :=
  let ⟨_, hs⟩ := hm.exists_short
  let ⟨_, hb⟩ := hm.exists_band
  ⟨hm.reg.after RegularOn.id.snd, ⟨_, fun _ _ => hs⟩, _, fun _ _ => hb⟩

theorem TestOn.test (hm : TestOn m S) {x : X} (hx : x ∈ S) :
    Test (m x) :=
  let ⟨_, hs⟩ := hm.exists_short
  let ⟨_, hb⟩ := hm.exists_band
  ⟨regular_right hm.reg hx, ⟨_, hs x hx⟩, _, hb x hx⟩

theorem TestOn.comp (hm : TestOn m S) {T : Set Y} {φ : Y → X}
    (hφ : RegularOn φ T) (h : MapsTo φ T S) :
    TestOn (fun y => m (φ y)) T := by
  obtain ⟨_, hs⟩ := hm.exists_short
  obtain ⟨_, hb⟩ := hm.exists_band
  refine ⟨?_, ⟨_, fun _ hx => hs _ (h hx)⟩, _, fun _ hx => hb _ (h hx)⟩
  exact hm.reg.comp ((hφ.comp RegularOn.id.fst (fun _ hp => hp.1)).prod RegularOn.id.snd)
    (fun _ hp => ⟨h hp.1, hp.2⟩)

theorem TestOn.exists_band_pos (hm : TestOn m S) :
    ∃ d, 0 < d ∧ ∀ x ∈ S, Band (m x) d :=
  let ⟨d, h⟩ := hm.exists_band
  ⟨max d 1, zero_lt_one.trans_le (le_max_right ..), fun x hx => (h x hx).mono (le_max_left ..)⟩

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

theorem TestOn.cft (hm : TestOn m S) (hs : IsOpen S) :
    TestOn (fun x => cft (m x)) S := by
  obtain ⟨r, hr⟩ := hm.exists_short
  obtain ⟨d, hd, hb⟩ := hm.exists_band_pos
  refine ⟨?_, ⟨d, fun x hx => (hb x hx).short_cft (hm.test hx) hd.le⟩,
    r, fun x hx => (hr x hx).band_cft (hm.test hx).whole.ni⟩
  let F (p : X × 𝓡) (z : 𝓡) := wave (-p.2 * z) * m p.1 z
  have h : RegularOn (uncurry F) ((S ×ˢ univ) ×ˢ univ) :=
    (RegularOn.id.fst.snd.neg.mul RegularOn.id.snd).wave.mul
      (hm.reg.comp (RegularOn.id.fst.fst.prod RegularOn.id.snd) (fun _ hp => ⟨hp.1.1, hp.2⟩))
  exact RegOn.whole h (hs.prod isOpen_univ) (fun _ hp => (hr _ hp.1).mul_left _)

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
private theorem TestOn.reflect_mul (hm : TestOn m S) (a : 𝓒) :
    TestOn (fun x t => a * m x (-t)) S := by
  obtain ⟨_, hr⟩ := hm.exists_short
  obtain ⟨_, hb⟩ := hm.exists_band
  exact ⟨(RegularOn.const _).mul (hm.reg.comp (RegularOn.id.fst.prod RegularOn.id.snd.neg)
      (fun _ hp => ⟨hp.1, trivial⟩)),
    ⟨_, fun x hx => (hr x hx).reflect.mul_left _⟩,
    _, fun x hx => (Band.const _).mul (hb x hx).reflect⟩

theorem TestOn.icft (hm : TestOn m S) (hs : IsOpen S) :
    TestOn (fun x => icft (m x)) S := by
  rw [funext (fun x => icft_eq (m x))]
  exact (hm.cft hs).reflect_mul _

private theorem reg_integrandOn (hm : TestOn m S) (hf : RegularOn (uncurry f) (S ×ˢ univ))
    (hs : IsOpen S) (z : 𝓡) :
    RegularOn (uncurry fun x t => icft (m x) t * f x (z - t)) (S ×ˢ univ) :=
  (hm.icft hs).reg.mul
    (hf.comp (RegularOn.id.fst.prod ((RegularOn.const _).sub RegularOn.id.snd))
      (fun _ hp => ⟨hp.1, trivial⟩))

theorem TestOn.regularOn_cmul (hm : TestOn m S) (hf : RegularOn (uncurry f) (S ×ˢ univ))
    (hs : IsOpen S) (z : 𝓡) :
    RegularOn (fun x => cmul (m x) (f x) z) S :=
  let ⟨_, h⟩ := (hm.icft hs).exists_short
  (RegOn.whole (reg_integrandOn hm hf hs z)) hs (fun x hx => (h x hx).mul_right _)

theorem cds_cft_param (hm : TestOn m S) (hs : IsOpen S)
    (vs : List X) {x : X} (hx : x ∈ S) (ξ : 𝓡) :
    cds univ vs (fun y => cft (m y) ξ) x =
      cft (fun z => cds univ vs (fun y => m y z) x) ξ := by
  obtain ⟨_, hr⟩ := hm.exists_short
  have h : RegularOn (uncurry fun y z => wave (-ξ * z) * m y z) (S ×ˢ univ) :=
    ((RegularOn.const _).mul RegularOn.id.snd).wave.mul hm.reg
  refine (cds_whole h hs (fun y hy => (hr y hy).mul_left _) vs hx).trans ?_
  exact congrArg whole (funext fun z => (reg_left hm.reg hs hx z).cdr.cds_const_mul _ vs)

theorem cds_icft_param (hm : TestOn m S) (hs : IsOpen S)
    (vs : List X) {x : X} (hx : x ∈ S) (ξ : 𝓡) :
    cds univ vs (fun y => icft (m y) ξ) x =
      icft (fun z => cds univ vs (fun y => m y z) x) ξ := by
  simp only [icft_eq]
  rw [(reg_left (hm.cft hs).reg hs hx _).cdr.cds_const_mul, cds_cft_param hm hs vs hx]

private theorem cds_cmul_aux (hm : TestOn m S) (hf : RegularOn (uncurry f) (S ×ˢ univ))
    (hs : IsOpen S) (vs : List X) {x : X} (hx : x ∈ S) (z : 𝓡) :
    cds univ vs (fun y => cmul (m y) (f y) z) x =
      whole (fun t => cds univ vs (fun y => icft (m y) t * f y (z - t)) x) :=
  let ⟨_, h⟩ := (hm.icft hs).exists_short
  cds_whole (reg_integrandOn hm hf hs z) hs (fun y hy => (h y hy).mul_right _) vs hx

theorem cds_cmul_left (hm : TestOn m S) {f : 𝓡 → 𝓒} (hf : Regular f)
    (hs : IsOpen S) (vs : List X) {x : X} (hx : x ∈ S) (z : 𝓡) :
    cds univ vs (fun y => cmul (m y) f z) x =
      cmul (fun k => cds univ vs (fun y => m y k) x) f z := by
  rw [cds_cmul_aux (f := fun _ => f) hm (hf.after RegularOn.id.snd) hs vs hx]
  refine congrArg whole (funext fun t => ?_)
  simp only [mul_comm _ (f (z - t))]
  rw [(reg_left (hm.icft hs).reg hs hx t).cdr.cds_const_mul, cds_icft_param hm hs vs hx]

theorem cds_cmul_right {m : 𝓡 → 𝓒} (hm : Test m)
    (hf : RegularOn (uncurry f) (S ×ˢ univ)) (hs : IsOpen S)
    (vs : List X) {x : X} (hx : x ∈ S) (z : 𝓡) :
    cds univ vs (fun y => cmul m (f y) z) x =
      cmul m (fun k => cds univ vs (fun y => f y k) x) z := by
  rw [cds_cmul_aux (hm.testOn_const S) hf hs vs hx]
  exact congrArg whole (funext fun t => (reg_left hf hs hx _).cdr.cds_const_mul _ vs)

theorem Band.cds_param (hm : TestOn m S) (hs : IsOpen S) {d : ℝ}
    (hb : ∀ x ∈ S, Band (m x) d) (hd : 0 ≤ d)
    (vs : List X) {x : X} (hx : x ∈ S) :
    Band (fun k => cds univ vs (fun y => m y k) x) d := by
  let g (k) := cds univ vs (fun y => m y k) x
  obtain ⟨_, hr⟩ := hm.exists_short
  have wg : Whole g :=
    whole_cds_param hs hr vs hx (hm.reg.sliceCds_left_prod hs vs).ni
  have h : Short (cft g) d := by
    rw [← funext (cds_cft_param hm hs vs hx)]
    exact Short.cds_param hs (fun y hy => (hb y hy).short_cft (hm.test hy) hd) vs hx
  exact ((wg.test_of_short_cft h).band_iff hd).mpr h

theorem TestOn.cds (hm : TestOn m S) (hs : IsOpen S) (vs : List X) :
    TestOn (fun x k => cds univ vs (fun y => m y k) x) S := by
  obtain ⟨_, hr⟩ := hm.exists_short
  obtain ⟨_, hd, hb⟩ := hm.exists_band_pos
  exact ⟨hm.reg.sliceCds_left_prod hs vs,
    ⟨_, fun _ hx => Short.cds_param hs hr vs hx⟩, _, fun _ hx =>
      Band.cds_param hm hs hb hd.le vs hx⟩

theorem TestOn.cd (hm : TestOn m S) (hs : IsOpen S) (v : X) :
    TestOn (fun x k => dirDerivWithin univ v (fun y => m y k) x) S := hm.cds hs [v]

theorem dirDerivWithin_cmul_param (hm : TestOn m S) (hf : RegularOn (uncurry f) (S ×ˢ univ))
    (hs : IsOpen S) (v : X) {x : X} (hx : x ∈ S) (z : 𝓡) :
    dirDerivWithin univ v (fun y => cmul (m y) (f y) z) x =
      cmul (fun k => dirDerivWithin univ v (fun y => m y k) x) (f x) z +
      cmul (m x) (fun k => dirDerivWithin univ v (fun y => f y k) x) z := by
  let mt k := dirDerivWithin univ v (fun y => m y k) x
  let ft k := dirDerivWithin univ v (fun y => f y k) x
  have hft : Regular ft := regular_right (f := fun x k => dirDerivWithin univ v (fun y => f y k) x)
    (hf.sliceCds_left_prod hs [v]) hx
  have hmt : Test mt := (hm.cd hs v).test hx
  refine (cds_cmul_aux hm hf hs [v] hx z).trans ?_
  refine Eq.trans ?_ (whole_add (hmt.cmul_integrand (regular_right hf hx) z)
    ((hm.test hx).cmul_integrand hft z))
  refine congrArg whole (funext fun t => ?_)
  have h : dirDerivWithin univ v (fun y => icft (m y) t) x =
    icft mt t := cds_icft_param hm hs [v] hx t
  rw [cds_singleton, (reg_left (hm.icft hs).reg hs hx t).cdr.dirDerivWithin_mul
    (reg_left hf hs hx _).cdr, h]

/-- Kernel estimate, uniform over all parameter derivatives. -/
theorem cjet_icft_param (hm : TestOn m S) (hs : IsOpen S)
    {x : X} (hx : x ∈ S) {P : Set X} (hP : 0 ∈ P) {M : ℝ}
    (hsym : ∀ k, JetBound (P ×ˢ {v | ‖v‖ ≤ ‖k‖}) (uncurry m) (x, k) M)
    (t : 𝓡) :
    ∃ C, JetBound P (fun y => icft (m y) t) x C ∧ ‖t‖ * C ≤ M := by
  let g (vs : List X) (k : 𝓡) := cds univ vs (fun y => m y k) x
  have ht (vs) : Test (g vs) := (hm.cds hs vs).test hx
  -- Apply the symbol bound to each parameter derivative.
  have hj {vs} (hv : ∀ v ∈ vs, v ∈ P) (k) : JetBound {w | ‖w‖ ≤ ‖k‖} (g vs) k M := by
    let ws := vs.map (fun v => (v, (0 : 𝓡)))
    refine (((hsym k).cds ws ?_).right (fun _ hu => ⟨hP, hu⟩)).congr ?_
    · intro w hw
      obtain ⟨_, hv', rfl⟩ := List.mem_map.mp hw
      exact ⟨hv _ hv', by simp⟩
    · exact Eventually.of_forall fun _ =>
        (hm.reg.regAt ((hs.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)).cds_left vs
  have hreg := reg_left (hm.icft hs).reg hs hx t
  rcases eq_or_ne t 0 with rfl | hn
  · obtain ⟨r, hr⟩ := hm.exists_short
    refine ⟨max r 0 * M, ⟨hreg, fun vs hv => ?_⟩, by simpa using (hsym 0).nonneg⟩
    rw [cds_icft_param hm hs vs hx]
    exact norm_icft_le (ht vs).whole
      ((Short.cds_param hs hr vs hx).weighted_bound (fun k => (hj hv k).norm)) _
  · have hp := norm_pos_iff.mpr hn
    refine ⟨M / ‖t‖, ⟨hreg, fun vs hv => ?_⟩, (mul_div_cancel₀ M hp.ne').le⟩
    rw [cds_icft_param hm hs vs hx, le_div_iff₀' hp]
    exact norm_mul_icft_le (ht vs) (hj hv) t

theorem TestOn.cjet_cmul_kernel_short (hm : TestOn m S)
    (hf : RegularOn (uncurry f) (S ×ˢ univ))
    (hs : IsOpen S) {x : X} (hx : x ∈ S) {P : Set X} {A M : ℝ}
    (hker : ∀ t, ∃ C, JetBound P (fun y => FourierTransform.icft (m y) t) x C ∧ ‖t‖ * C ≤ M)
    (d : ℝ) (hd : 0 ≤ d) (hshort : ∀ y ∈ S, Short (FourierTransform.icft (m y)) d) (z : 𝓡)
    (hb : ∀ t, ‖t‖ ≤ d → JetBound P (fun y => f y (z - t)) x A) :
    JetBound P (fun y => cmul (m y) (f y) z) x (M * A) := by
  refine cjet_whole (reg_integrandOn hm hf hs z) hs
    (fun y hy => (hshort y hy).mul_right _) hx fun t => ?_
  have hA := (hb 0 (by simpa using hd)).nonneg
  obtain ⟨C, hj, h⟩ := hker t
  refine ⟨C * A, ?_, ?_⟩
  · rcases le_or_gt ‖t‖ d with ht | ht
    · exact hj.mul (hb _ ht)
    · refine (JetBound.zero (mul_nonneg hj.nonneg hA)).congr ?_
      filter_upwards [hs.mem_nhds hx] with y hy
      rw [hshort y hy ht, zero_mul]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h hA

theorem TestOn.cjet_cmul_kernel (hm : TestOn m S) (hf : RegularOn (uncurry f) (S ×ˢ univ))
    (hs : IsOpen S) {x : X} (hx : x ∈ S) {P : Set X} {A M : ℝ}
    (hker : ∀ t, ∃ C, JetBound P (fun y => FourierTransform.icft (m y) t) x C ∧ ‖t‖ * C ≤ M)
    (hb : ∀ t, JetBound P (fun y => f y t) x A) (z : 𝓡) :
    JetBound P (fun y => cmul (m y) (f y) z) x (M * A) := by
  obtain ⟨d, hr⟩ := (hm.icft hs).exists_short
  exact hm.cjet_cmul_kernel_short hf hs hx hker (max d 0) (le_max_right ..)
    (fun y hy => (hr y hy).mono (le_max_left ..)) z (fun _ _ => hb _)

theorem TestOn.cjet_cmul (hm : TestOn m S) (hf : RegularOn (uncurry f) (S ×ˢ univ))
    (hs : IsOpen S) {x : X} (hx : x ∈ S) {P : Set X} (hP : 0 ∈ P) {A M : ℝ}
    (hsym : ∀ k, JetBound (P ×ˢ {v | ‖v‖ ≤ ‖k‖}) (uncurry m) (x, k) M)
    (hb : ∀ t, JetBound P (fun y => f y t) x A) (z : 𝓡) :
    JetBound P (fun y => cmul (m y) (f y) z) x (M * A) :=
  hm.cjet_cmul_kernel hf hs hx (cjet_icft_param hm hs hx hP hsym) hb z

end FourierTransform

end

end OAI.Analysis.AsymptoticField
