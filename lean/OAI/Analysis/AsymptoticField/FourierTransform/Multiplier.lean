module

public import OAI.Analysis.AsymptoticField.FourierTransform.Inversion
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs

import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.DirectionalJets


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace FourierTransform
open Filter Set
open scoped Topology

variable [Scale]

variable {f g h m n : 𝓡 → 𝓒} {r d : ℝ} {L : 𝓡}

theorem Whole.conv_integrand (hf : Whole f) (hg : NearlyInternal g) (x : 𝓡) :
    Whole (fun y => f y * g (x - y)) :=
  hf.mul_right (hg.after ((NearlyInternalOn.const _).sub NearlyInternalOn.id))

theorem whole_flip (hf : Whole f) (x : 𝓡) :
    whole (fun y => f (x - y)) = whole f := by
  rw [← whole_reflect hf, ← whole_translate hf.reflect x]
  exact congrArg whole (funext fun _ => by rw [neg_sub])

private theorem short_diagonal (hf : Short f r) (hg : Short g r) (y : 𝓡) :
    Short (fun x => f y * g (x - y)) r := by
  rcases le_or_gt ‖y‖ r with h | h
  · exact ((hg.translate y).mono (max_le le_rfl h)).mul_left _
  · exact fun _ _ => by simp only [hf h, zero_mul]

theorem cconv_comm (hf : Whole f) (hg : Whole g) : cconv f g = cconv g f := by
  funext x
  rw [cconv, ← whole_flip (hf.conv_integrand hg.ni x) x]
  exact congrArg whole (funext fun _ => by rw [sub_sub_cancel, mul_comm])

theorem Short.cconv (hf : Short f r) (hg : Short g r) : Short (cconv f g) r := by
  intro x hx
  have hz : (fun y => f y * g (x - y)) = (fun _ => 0) :=
    funext fun y => short_diagonal hf hg y hx
  rw [FourierTransform.cconv, hz, whole_zero]

private theorem ni_diagonal (hf : NearlyInternal f) (hg : NearlyInternal g) :
    NearlyInternal (Function.uncurry fun x y => f y * g (x - y)) :=
  (hf.after NearlyInternalOn.id.snd).mul
    (hg.after (NearlyInternalOn.id.fst.sub NearlyInternalOn.id.snd))

theorem Whole.cconv (hf : Whole f) (hg : Whole g) : Whole (cconv f g) := by
  obtain ⟨r, hr, hs⟩ := hf.common_radius hg
  refine ⟨?_, r, hr.cconv hs⟩
  exact NearlyInternalOn.whole ((ni_diagonal hf.ni hg.ni).mono (subset_univ _))
    (fun _ _ => hr.mul_right _)

theorem whole_cconv (hf : Whole f) (hg : Whole g) :
    whole (cconv f g) = whole f * whole g := by
  obtain ⟨_, hr, hs⟩ := hf.common_radius hg
  refine (whole_swap (ni_diagonal hf.ni hg.ni) (short_diagonal hr hs)
    (fun _ => hr.mul_right _)).trans ?_
  rw [← whole_mul_const hf]
  refine congrArg whole (funext fun y => ?_)
  rw [whole_const_mul (hg.translate y), whole_translate hg]

theorem cconv_modulate (hf : Whole f) (hg : NearlyInternal g) (k x : 𝓡) :
    wave (k * x) * cconv f g x =
      cconv (fun y => wave (k * y) * f y) (fun y => wave (k * y) * g y) x := by
  rw [cconv, ← whole_const_mul (hf.conv_integrand hg x)]
  refine congrArg whole (funext fun y => ?_)
  rw [mul_mul_mul_comm, ← wave_add, ← mul_add, add_sub_cancel]

theorem cft_cconv (hf : Whole f) (hg : Whole g) : cft (cconv f g) = cft f * cft g := by
  funext ξ
  rw [cft, funext (cconv_modulate hf hg.ni (-ξ))]
  exact whole_cconv (hf.modulate _) (hg.modulate _)

theorem cconv_assoc (hf : Whole f) (hg : Whole g) (hh : NearlyInternal h) :
    cconv (cconv f g) h = cconv f (cconv g h) := by
  funext x
  let F (y z : 𝓡) := f z * g (y - z) * h (x - y)
  have hn : NearlyInternal (Function.uncurry F) :=
    (ni_diagonal hf.ni hg.ni).mul (hh.after ((NearlyInternalOn.const _).sub NearlyInternalOn.id.fst))
  obtain ⟨r, hr, hs⟩ := hf.common_radius hg
  have hx (z) : Short (fun y => F y z) r := (short_diagonal hr hs z).mul_right _
  have hy (y) : Short (F y) r := (hr.mul_right _).mul_right _
  calc
    _ = whole (fun y => whole (F y)) :=
      congrArg whole (funext fun y => (whole_mul_const (hf.conv_integrand hg.ni y) _).symm)
    _ = _ := by
      rw [whole_swap hn hx hy, cconv]
      refine congrArg whole (funext fun z => ?_)
      rw [cconv, ← whole_const_mul (hg.conv_integrand hh _),
        ← whole_translate ((hg.conv_integrand hh _).const_mul _) z]
      exact congrArg whole (funext fun y => by rw [sub_sub_sub_cancel_right, ← mul_assoc])

/-- Physical localization: the symbol's derivative rate controls kernel range. -/
theorem cmul_congr_ball (hf : Test f) (hb : Band f r) (hr : 0 ≤ r) (x : 𝓡)
    (he : ∀ y, ‖x - y‖ ≤ r → g y = h y) :
    cmul f g x = cmul f h x := by
  have hs := hb.short_icft hf hr
  simp only [cmul, cconv]
  refine congrArg whole (funext fun z => ?_)
  rcases lt_or_ge r ‖z‖ with hz | hz
  · rw [hs hz, zero_mul, zero_mul]
  · rw [he _ (by rwa [sub_sub_cancel])]

/-! Calculus for multipliers (inputs need not have bounded support). -/

theorem cmul_zero (m : 𝓡 → 𝓒) : cmul m 0 = 0 := by
  funext x
  simp only [cmul, cconv, Pi.zero_apply, mul_zero, whole_zero]

theorem zero_cmul (f : 𝓡 → 𝓒) : cmul 0 f = 0 := by
  funext x
  simp only [cmul, cconv, icft_zero, Pi.zero_apply, zero_mul, whole_zero]

theorem Test.cmul_integrand (hm : Test m) (hf : Regular f) (x : 𝓡) :
    Whole (fun y => FourierTransform.icft m y * f (x - y)) :=
  hm.icft.whole.conv_integrand hf.ni x

theorem add_cmul (hm : Test m) (hn : Test n) (hf : Regular f) :
    cmul (m + n) f = cmul m f + cmul n f := by
  funext x
  simp only [cmul, cconv, icft_add hm.whole hn.whole, Pi.add_apply, add_mul]
  exact whole_add (hm.cmul_integrand hf x) (hn.cmul_integrand hf x)

theorem smul_cmul (hm : Test m) (hf : Regular f) (c : 𝓒) :
    cmul (c • m) f = c • cmul m f := by
  funext x
  simp only [cmul, cconv, icft_smul hm.whole, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact whole_const_mul (hm.cmul_integrand hf x) c

theorem cmul_add (hm : Test m) (hf : Regular f) (hg : Regular g) :
    cmul m (f + g) = cmul m f + cmul m g := by
  funext x
  simp only [cmul, cconv, Pi.add_apply, mul_add]
  exact whole_add (hm.cmul_integrand hf x) (hm.cmul_integrand hg x)

theorem cmul_sub (hm : Test m) (hf : Regular f) (hg : Regular g) :
    cmul m (f - g) = cmul m f - cmul m g := by
  funext x
  simp only [cmul, cconv, Pi.sub_apply, mul_sub]
  exact whole_sub (hm.cmul_integrand hf x) (hm.cmul_integrand hg x)

theorem cmul_smul (hm : Test m) (hf : Regular f) (c : 𝓒) :
    cmul m (c • f) = c • cmul m f := by
  funext x
  simp only [cmul, cconv, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact whole_const_mul (hm.cmul_integrand hf x) c

theorem icft_conj_reflect (hm : Whole m) :
    icft (fun k => star (m (-k))) = star (icft m) := by
  funext y
  change icft (star (fun k => m (-k))) y = _
  simp only [icft_eq, cft_star hm.reflect, cft_reflect hm, neg_neg, Pi.star_apply,
    star_mul', FT.star_κ]

theorem cmul_star (hm : Test m) (hf : Regular f) :
    cmul m (star f) = star (cmul (fun k => star (m (-k))) f) := by
  funext x
  have hw : Whole (fun y => icft (fun k => star (m (-k))) y * f (x - y)) :=
    hm.reflect.star.cmul_integrand hf x
  simp only [cmul, cconv, Pi.star_apply]
  rw [← whole_star hw]
  simp only [star_mul', icft_conj_reflect hm.whole, Pi.star_apply, star_star]

theorem Test.shift (hm : Test m) (k : 𝓡) : Test (fun ξ => m (k + ξ)) := by
  simpa only [sub_neg_eq_add, add_comm k] using hm.translate (-k)

theorem icft_shift (hm : Whole m) (k y : 𝓡) :
    icft (fun ξ => m (k + ξ)) y = wave (-(k * y)) * icft m y := by
  simp only [icft_eq]
  have h := cft_translate hm (-k) (-y)
  simp only [sub_neg_eq_add, add_comm _ k, neg_neg, mul_neg, mul_comm y k] at h
  rw [h, mul_left_comm]

theorem cmul_modulate (hm : Test m) (hf : Regular f) (k x : 𝓡) :
    cmul m (fun z => wave (k * z) * f z) x =
      wave (k * x) * cmul (fun ξ => m (k + ξ)) f x := by
  rw [cmul, cmul, cconv_modulate (hm.shift k).icft.whole hf.ni]
  have e : (fun y => wave (k * y) * icft (fun ξ => m (k + ξ)) y) = icft m := by
    funext y
    rw [icft_shift hm.whole, ← mul_assoc, ← wave_add, add_neg_cancel, wave_zero, one_mul]
  rw [e]

theorem cmul_translate (m f : 𝓡 → 𝓒) (s x : 𝓡) :
    cmul m (fun z => f (s + z)) x = cmul m f (s + x) := by
  simp only [cmul, cconv, add_sub_assoc]

private theorem regular_integrand (hm : Test m) (hf : Regular f) :
    RegularOn (Function.uncurry fun x y => icft m y * f (x - y)) (univ ×ˢ univ) :=
  (hm.icft.reg.after RegularOn.id.snd).mul (hf.after (RegularOn.id.fst.sub RegularOn.id.snd))

theorem Test.regular_cmul (hm : Test m) (hf : Regular f) : Regular (FourierTransform.cmul m f) :=
  let ⟨_, hs⟩ := hm.icft.exists_short
  (RegOn.whole (regular_integrand hm hf)) isOpen_univ (fun _ _ => hs.mul_right _)

theorem cds_cmul (hm : Test m) (hf : Regular f) (vs : List 𝓡) :
    cds univ vs (cmul m f) = cmul m (cds univ vs f) := by
  funext x
  obtain ⟨_, hs⟩ := hm.icft.exists_short
  refine (cds_whole (regular_integrand hm hf) isOpen_univ
    (fun _ _ => hs.mul_right _) vs (mem_univ x)).trans ?_
  refine congrArg whole (funext fun y => ?_)
  have hr : Regular (fun z => f (z - y)) := hf.after (RegularOn.id.sub (RegularOn.const _))
  rw [(hr.regAt univ_mem).cdr.cds_const_mul]
  simp only [sub_eq_add_neg, add_comm _ (-y)]
  rw [(hf.regAt univ_mem).cdr.cds_after_const_add]

theorem dirDerivWithin_cmul (hm : Test m) (hf : Regular f) (v : 𝓡) :
    dirDerivWithin univ v (cmul m f) = cmul m (dirDerivWithin univ v f) := cds_cmul hm hf [v]

theorem cmul_dirDerivWithin (hm : Test m) (hf : Regular f) (v : 𝓡) :
    cmul m (dirDerivWithin univ v f) = cmul (fun k => cI * v * k * m k) f := by
  funext x
  have hg : Regular (fun y => f (x - y)) := hf.after ((RegularOn.const _).sub RegularOn.id)
  obtain ⟨_, hs⟩ := hm.icft.exists_short
  simp only [cmul, cconv, ← dirDerivWithin_icft hm.whole]
  conv_rhs => arg 1; ext y; rw [mul_comm]
  have hw : Whole (fun y => dirDerivWithin univ v (fun z => f (x - z)) y * icft m y) :=
    hm.icft.whole.mul_left (hg.cd uniqueDiffOn_univ v).ni
  rw [whole_parts hm.icft.reg hs hg, ← whole_neg hw]
  refine congrArg whole (funext fun y => ?_)
  have h := dirDerivWithin_on_affine f x (-1) y v
  simp only [neg_one_smul, ← sub_eq_add_neg] at h
  rw [h, neg_mul, neg_neg, mul_comm]

/-! Cutoffs. -/

theorem short_ccut (hL : 0 < L) : Short (ccut L) ‖L‖ :=
  fun _ hx => ccut_eq_zero_of_lt hL hx

theorem band_ccut (hL : 0 < L) : Band (fun x => ccut L x) ‖L‖⁻¹ := by
  refine ⟨1, fun x => (cjet_ccut hL x).ofReal.mono_set fun v hv => ?_⟩
  change ‖v‖ * ‖L‖⁻¹ ≤ 1 at hv
  rw [← div_eq_mul_inv, div_le_one (norm_pos_iff.mpr hL.ne')] at hv
  exact le_max_of_le_right hv

theorem test_ccut (hL : 0 < L) : Test (fun x => ccut L x) :=
  ⟨(regular_ccut L).ofReal, ⟨_, (short_ccut hL).map _ (map_zero _)⟩, _, band_ccut hL⟩

/-- Physical truncation makes a uniformly band-limited function test without
increasing its bandwidth (provided the truncation scale is sufficiently wide). -/
theorem Band.exists_test (hb : Band f d) (hf : Regular f) (hd : 0 < d) (R : ℝ) :
    ∃ g : 𝓡 → 𝓒, Test g ∧ Band g d ∧ ∀ x, ‖x‖ ≤ R → g x = f x := by
  obtain ⟨L, hL, hl⟩ := exists_col_pos_gt (max d⁻¹ R)
  obtain ⟨hl, hr⟩ := max_lt_iff.mp hl
  have hi : ‖L‖⁻¹ ≤ d := (inv_le_comm₀ (norm_pos_iff.mpr hL.ne') hd).mpr hl.le
  refine ⟨_, (test_ccut hL).mul_of_band hf hb, hb.mul ((band_ccut hL).mono hi), fun x hx => ?_⟩
  simp only [Pi.mul_apply, ccut_eq_one_of_lt hL (hx.trans_lt hr), map_one, mul_one]

/-! Consequences of inversion. -/

theorem Test.cconv (hf : Test f) (hg : Test g) : Test (cconv f g) := by
  obtain ⟨_, hs⟩ := hf.cft.exists_short
  apply (hf.whole.cconv hg.whole).test_of_short_cft
  rw [cft_cconv hf.whole hg.whole]
  exact hs.mul_right _

theorem Test.cmul (hf : Test f) (hg : Test g) : Test (cmul f g) := hf.icft.cconv hg

theorem cft_cmul (hf : Test f) (hg : Whole g) : cft (cmul f g) = f * cft g := by
  rw [cmul, cft_cconv hf.icft.whole hg, hf.cft_icft]

theorem cmul_eq (hf : Test f) (hg : Test g) :
    cmul f g = icft (f * cft g) := by
  rw [← cft_cmul hf hg.whole, (hf.cmul hg).icft_cft]

theorem icft_mul (hf : Test f) (hg : Test g) :
    icft (f * g) = cconv (icft f) (icft g) := by
  have he := cmul_eq hf hg.icft
  rw [hg.cft_icft] at he
  exact he.symm

theorem cmul_mul_ni (hf : Test f) (hg : Test g) (hh : NearlyInternal h) :
    cmul (f * g) h = cmul f (cmul g h) := by
  rw [cmul, icft_mul hf hg]
  exact cconv_assoc hf.icft.whole hg.icft.whole hh

theorem cmul_const (hm : Test m) (c : 𝓒) (x : 𝓡) :
    cmul m (fun _ => c) x = m 0 * c := by
  rw [cmul, cconv, whole_mul_const hm.icft.whole, ← cft_apply_zero, hm.cft_icft]

theorem cmul_wave (hm : Test m) (k x : 𝓡) :
    cmul m (fun z => wave (k * z)) x = m k * wave (k * x) := by
  have h := cmul_modulate hm (RegularOn.const 1) k x
  rw [cmul_const (hm.shift k)] at h
  simpa only [mul_one, add_zero, mul_comm _ (m k)] using h

/-! Frequency localization. -/

/-- Spectral formulation extends by physical truncation: a symbol
constant on the band of the signal acts as multiplication by that constant. -/
theorem cmul_const_on_band (hm : Test m) (hf : Regular f) (hb : Band f d) (hd : 0 < d)
    {c : 𝓒} (h : ∀ k, ‖k‖ ≤ d → m k = c) :
    cmul m f = c • f := by
  funext x
  obtain ⟨r, hr, bm⟩ := hm.exists_band_pos
  obtain ⟨g, hg, bg, he⟩ := hb.exists_test hf hd (max ‖x‖ r)
  have hx := le_max_left ‖x‖ r
  have cut : cmul m g x = cmul m f x :=
    cmul_congr_ball hm bm hr.le x fun y hy =>
      he y (um_stay hx (um_symm (le_max_of_le_right hy)))
  have eq : cmul m g = c • g := by
    apply (hm.cmul hg).ext_cft (hg.smul c)
    rw [cft_cmul hm hg.whole, cft_smul hg.whole]
    funext k
    rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_or_ge d ‖k‖ with hk | hk
    · rw [bg.short_cft hg hd.le hk, mul_zero, mul_zero]
    · rw [h k hk]
  rw [← cut, eq, Pi.smul_apply, he _ hx]
  rfl

theorem cmul_eq_zero_of_band (hm : Test m) (hf : Regular f) (hb : Band f d) (hd : 0 < d)
    (h : ∀ k, ‖k‖ ≤ d → m k = 0) :
    cmul m f = 0 := by
  rw [cmul_const_on_band hm hf hb hd h, zero_smul]

theorem cmul_eq_self_of_band (hm : Test m) (hf : Regular f) (hb : Band f d) (hd : 0 < d)
    (h : ∀ k, ‖k‖ ≤ d → m k = 1) :
    cmul m f = f := by
  rw [cmul_const_on_band hm hf hb hd h, one_smul]

theorem cmul_congr_of_band (hm : Test m) (hn : Test n) (hf : Regular f)
    (hb : Band f d) (hd : 0 < d)
    (h : ∀ k, ‖k‖ ≤ d → m k = n k) :
    cmul m f = cmul n f := by
  conv_lhs => rw [← sub_add_cancel m n]
  have hz : ∀ k, ‖k‖ ≤ d → (m - n) k = 0 :=
    fun k hk => sub_eq_zero.mpr (h k hk)
  rw [add_cmul (hm.sub hn) hn hf, cmul_eq_zero_of_band (hm.sub hn) hf hb hd hz, zero_add]

end FourierTransform

end

end OAI.Analysis.AsymptoticField
