module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.Crown
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Flat.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.RadialAmplitudes
import OAI.Analysis.AsymptoticField.StandardScale.FlowBounds

/-! # Calculus for cap modes

* Radial Bessel profiles for pure tones: nonnegativity and area derivative
  relations; comparability to the wall value at bounded frequencies.
* Fourier multiplier response in the bore to axial data in one angular mode,
  including unit-scale jet bounds for unit-scale data.
* The averaged drift from a rotating mode, via a skew tensor.
-/

open OAI.Analysis.AsymptoticField.FourierTransform OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Cap
open Analysis.AsymptoticField Flat Flat.Bessel Set
open scoped FastPack

variable [Scale]
attribute [local instance] anyRadius

/-! ## Radial modes -/

abbrev diff := dirDerivWithin (Y := 𝓡) univ (1 : 𝓡)

/-- Normalized radial mode with radius power factored out. -/
def radial (l : ℕ) (k a : 𝓡) := iFun l a k

/-- Factor for its derivative. -/
def jump (l : ℕ) (k : 𝓡) := k ^ 2 * Bessel.D l k

theorem jump_nonneg (l) (k) : 0 ≤ jump l k :=
  mul_nonneg (sq_nonneg _) (D_pos ..).le

/-- Below the multiplier cutoff. -/
def Pass (k : 𝓡) : Prop := ‖k‖ < ‖ExteriorPotential.Λ‖

namespace Pass

variable {k a : 𝓡} (hk : Pass k)
include hk

private theorem small : k ∈ cap ExteriorPotential.Λ :=
  let hp := ExteriorPotential.good.posΛ
  (col_abs_lt hp.le hk).trans (lt_mul_of_one_lt_left hp (by norm_num))

private theorem domain_mem (ha : a ∈ strip) : (q k a, w k) ∈ domain :=
  dom_of_small (q_cap ExteriorPotential.good (PhysicalExtension.mem_tube (s := .inner) ha) hk.small)

theorem reg (l) : RegularOn (radial l k) strip := by
  have r : RegularOn (fun a => (a, k)) strip := by fun_prop
  change RegularOn ((Function.uncurry (iFun l)) ∘ (fun a => (a, k))) strip
  exact (reg_iFun l ExteriorPotential.good).comp r fun _
    ha => ⟨PhysicalExtension.mem_tube (s := .inner) ha, hk.small⟩

theorem derivative (l) (ha : a ∈ strip) :
    HasDerivAt (radial l k) (jump l k * radial (l + 1) k a) a :=
  der_iFun l (hk.domain_mem ha)

theorem step (l) (ha : a ∈ strip) :
    radial l k a = (2 * (l + 1 : 𝓡) * radial (l + 1) k a +
      2 * a * (jump (l + 1) k * radial (l + 2) k a)) * Bessel.D l k := by
  rw [radial, recurrence_iFun l (hk.domain_mem ha), q, jump, radial, radial]
  ring

theorem diff_radial (l) (ha : a ∈ strip) :
    diff (radial l k) a = jump l k * radial (l + 1) k a :=
  dirDerivWithin_of_hasDerivAt (hk.derivative l ha)

private theorem ok (ha : a ∈ strip) : ExpOK (gap k (rad a) 1) :=
  (ExpOK.fixed _).mono (inner_gap ExteriorPotential.good
    (PhysicalExtension.mem_tube (s := .inner) ha) hk.small)

theorem nonneg (l) (ha : a ∈ areas) : 0 ≤ radial l k a := by
  rw [radial, iFun_branch l ha.2 (hk.ok ha.1), branch]
  exact mul_nonneg (cexp_nonneg _) (div_nonneg (j_pos ..).le (j_pos ..).le)

theorem norm_radial (l) (ha : a ∈ areas) :
    ‖radial l k a‖ = ‖cexp (gap k (rad a) 1)‖ :=
  norm_iFun l ha.2 (hk.ok ha.1)

theorem norm_radial_le (l) (ha : a ∈ areas) : ‖radial l k a‖ ≤ 1 :=
  (hk.norm_radial l ha).trans_le
    (ok_size (inner_gap ExteriorPotential.good
      (PhysicalExtension.mem_tube (s := .inner) ha.1) hk.small))

theorem jet_high (large : 1 < ‖k‖) (l) (ha : a ∈ areas) :
    JetBound {v | ‖v‖ ≤ ‖k‖⁻¹} (radial l k) a ‖radial l k a‖ := by
  rw [hk.norm_radial l ha]
  have h := cjet_iFun_high l ExteriorPotential.good
    (PhysicalExtension.mem_tube (s := .inner) ha.1) hk.small large
  refine h.left (fun v hv => ⟨?_, ?_⟩)
  · change ‖v‖ ≤ max 1 ‖a‖ / max 1 ‖k‖
    trop [show ‖v‖ ≤ ‖k‖⁻¹ from hv, large]
  · simp [width]

theorem screen (large : 1 < ‖k‖) (l) (ha : a ∈ strip) (small : a ≤ 1 / 4) :
    radial l k a = 0 :=
  iFun_zero l (hk.ok ha) (inner_screen small large)

private theorem force (l) (ha : a ∈ areas) :
    jump l k * radial (l + 1) k a ≤ k ^ 2 * radial l k a := by
  rw [hk.step l ha.1, jump, mul_assoc, mul_comm (Bessel.D l k)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (D_pos ..).le) (sq_nonneg _)
  exact (le_mul_of_one_le_left (hk.nonneg _ ha) (by
    linarith only [show (0 : 𝓡) ≤ l from Nat.cast_nonneg _])).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two ha.2)
        (mul_nonneg (jump_nonneg ..) (hk.nonneg _ ha))))

end Pass

section

variable {k : 𝓡} (hk : k ≼ₐ 1)
include hk

theorem pass : Pass k := (limited_real.mpr hk).norm.trans_lt ExteriorPotential.good.largeΛ

def guard (k : 𝓡) := cexp (k ^ 2)

theorem guard_limited : guard k ≼ₐ 1 :=
  limited_real.mp ((limited_real.mpr hk).pow 2).cexp

variable {a b : 𝓡}

private theorem radial_comparable (l) (ha : a ∈ areas) (hb : b ∈ areas) :
    radial l k b ≤ guard k * radial l k a := by
  have pw := pass hk
  have seg := ord_areas.uIcc_subset ha hb
  have len : |b - a| ≤ 1 := abs_sub_le_iff.mpr
    ⟨(sub_le_self _ ha.2).trans (lt_one_strip hb.1).le,
     (sub_le_self _ hb.2).trans (lt_one_strip ha.1).le⟩
  have e := gronwall_cmag_length ((pw.reg l).ni.mono fun _ hx => (seg hx).1)
    (fun x hx => (pw.derivative l (seg hx).1).hasDerivWithinAt)
    len (sq_nonneg k) (B := 0) le_rfl
    (by rw [one_mul]; exact ((limited_real.mpr hk).pow 2).exp_ok)
    (fun x hx => by
      rw [cmag_real, abs_of_nonneg (mul_nonneg (jump_nonneg ..) (pw.nonneg _ (seg hx))),
        cmag_real, abs_of_nonneg (pw.nonneg _ (seg hx)), add_zero]
      exact pw.force l (seg hx))
  rwa [cmag_real, abs_of_nonneg (pw.nonneg _ hb), cmag_real, abs_of_nonneg (pw.nonneg _ ha),
    one_mul, one_mul, add_zero] at e

theorem radial_le (l) (ha : a ∈ areas) : radial l k a ≤ guard k := by
  simpa only [radial, iFun_wall, mul_one] using radial_comparable hk l wall_areas ha

theorem radial_ge (l) (ha : a ∈ areas) : 1 ≤ guard k * radial l k a := by
  simpa only [radial, iFun_wall] using radial_comparable hk l ha wall_areas

theorem jump_limited (l) : jump l k ≼ₐ 1 := by
  have h := (pass hk).force l wall_areas
  simp only [radial, iFun_wall, mul_one] at h
  exact Arch.trans (Arch.of_le (jump_nonneg ..) h) (Arch.pow_unit hk 2)

end

/-! ## Harmonic response in one mode

Input wall flux (primitive for m=0). Output in stream or potential form,
in (area, axial) coordinates. -/

open Filter Topology

variable {Λ : 𝓡} {p : Chart} {f g : 𝓡 → 𝓒}

def response (m : ℤ) (f : 𝓡 → 𝓒) (p : Chart) : 𝓒 :=
  cmul (PhysicalExtension.symAmp .inner m p.1) f p.2

private theorem move (hf : Regular f) :
    RegularOn (Function.uncurry (fun (p : Chart) t => f (p.2 + t))) (page ×ˢ univ) :=
  hf.comp (RegularOn.id.fst.snd.add RegularOn.id.snd) (fun _ _ => trivial)

private theorem tube_mem (hp : p ∈ page) : p.1 ∈ tube .inner ExRad.R ExteriorPotential.Λ :=
  PhysicalExtension.mem_tube (s := .inner) hp.1

private theorem test (m : ℤ) (hp : p ∈ page) : Test (PhysicalExtension.symAmp .inner m p.1) :=
  PhysicalExtension.amp_test m hp.1

theorem regular_response (m : ℤ) (hf : Regular f) : RegularOn (response m f) page := by
  have hm : TestOn (fun p : Chart => PhysicalExtension.symAmp .inner m p.1) page :=
    (PhysicalExtension.amp_testOn .inner m).comp RegularOn.id.fst (fun _ hp => hp.1)
  unfold response
  simpa only [cmul_translate, add_zero] using hm.regularOn_cmul (move hf) op_page 0

theorem response_local (m : ℤ) (hp : p ∈ page)
    (e : ∀ z, ‖z - p.2‖ ≤ 1 → f z = g z) :
    response m f p = response m g p :=
  cmul_congr_ball (test m hp) (amp_band_inner ExteriorPotential.good m (tube_mem hp)) zero_le_one p.2
    (fun z hz => e z (by rwa [norm_sub_rev]))

theorem response_add (m : ℤ) (hf : Regular f) (hg : Regular g) (hp : p ∈ page) :
    response m (fun z => f z + g z) p = response m f p + response m g p :=
  congrFun (cmul_add (test m hp) hf hg) p.2

theorem response_scale (m : ℤ) (hf : Regular f) (c : 𝓒) (hp : p ∈ page) :
    response m (fun z => c * f z) p = c * response m f p :=
  congrFun (cmul_smul (test m hp) hf c) p.2

theorem response_star (m : ℤ) (hf : Regular f) (hp : p ∈ page) :
    response (-m) (fun z => star (f z)) p = star (response m f p) := by
  have e := cmul_star (test (-m) hp) hf
  simp only [PhysicalExtension.symAmp, Flat.amp_symm, Flat.star_amp] at e
  exact congrFun e p.2

theorem response_tone (m : ℤ) {k : 𝓡} (hk : Pass k) (c : 𝓒) (hp : p ∈ page) :
    response m (fun z => c * wave (k * z)) p =
      c * wave (k * p.2) * inside m k * radial (index m) k p.1 := by
  have hf : Regular (fun z => wave (k * z)) := ((RegularOn.const k).mul RegularOn.id).wave
  rw [response_scale m hf c hp, response, cmul_wave (test m hp), PhysicalExtension.symAmp,
    amp, ampSym_inner, ccut_eq_one_of_lt ExteriorPotential.good.posΛ hk, one_mul, map_mul, radial]
  ring

theorem response_const (c : 𝓒) (hp : p ∈ page) :
    response 0 (fun _ => c) p = -2 * c := by
  rw [response, cmul_const (test 0 hp), PhysicalExtension.symAmp,
    amp_stream_zero ExteriorPotential.good (tube_mem hp)]

variable {A : ℝ}

private theorem jet_cut (h : Good ExRad.R Λ) (hΛ : Λ ≤ ExteriorPotential.Λ) (m : ℤ) (hp : p ∈ page)
    (hf : Regular f) (hb : Band f 1)
    (hj : ∀ z, ‖z - p.2‖ ≤ 1 → JetBound {w | ‖w‖ ≤ 1} f z A) :
    JetBound {w | ‖w‖ ≤ ‖Λ‖⁻¹} (response m f) p A := by
  have sub {p : Chart} (hp : p ∈ page) : p.1 ∈ tube .inner ExRad.R Λ :=
    ⟨(tube_mem hp).1, (tube_mem hp).2.trans_le
      (add_le_add le_rfl ((inv_le_inv₀ ExteriorPotential.good.posΛ h.posΛ).mpr hΛ))⟩
  have ht := testOn_amp h .inner m
  have hm : TestOn (fun p : Chart => amp .inner ExRad.R Λ m p.1) page :=
    ht.comp RegularOn.id.fst (fun _ hp => sub hp)
  have sz : max 1 ‖p.1‖ / ‖Λ‖ = ‖Λ‖⁻¹ := by rw [max_eq_left (norm_strip hp.1), one_div]
  have sym := cjet_amp_crude h .inner m (sub hp)
  rw [sz] at sym
  refine ((hm.cjet_cmul_kernel_short (move hf) op_page hp (M := 1) (A := A)
    ?_ 1 zero_le_one (fun q hq =>
      (amp_band_inner h m (sub hq)).short_icft (hm.test hq) zero_le_one) 0 ?_
    ).mono (one_mul _).le).congr ?_
  · intro t
    obtain ⟨C, j, e⟩ := cjet_icft_param ht isOpen_Ioo (sub hp) (by simp) sym t
    exact ⟨C, j.comp_linear (x := p) (.fst ..) (fun w hw => (le_max_left ‖w.1‖ ‖w.2‖).trans hw), e⟩
  · intro t ht
    refine (hj (p.2 + (0 - t)) (by simpa)).comp (x := p) (f := fun q => q.2 + (0 - t))
      (.affine (x := p) (.snd ..) (0 - t) (by simp) ?_)
    intro w hw
    exact ((le_max_right ‖w.1‖ ‖w.2‖).trans hw).trans (inv_le_one_of_one_le₀ h.largeΛ.le)
  · filter_upwards [op_page.mem_nhds hp] with q hq
    rw [cmul_translate, add_zero]
    refine congrFun (cmul_congr_of_band (test m hq) (hm.test hq) hf hb zero_lt_one ?_) q.2
    intro k hk
    unfold PhysicalExtension.symAmp amp
    rw [ccut_eq_one_of_lt ExteriorPotential.good.posΛ (hk.trans_lt ExteriorPotential.good.largeΛ),
      ccut_eq_one_of_lt h.posΛ (hk.trans_lt h.largeΛ)]

/-- Jet estimate with unit-ball locality and unit derivative scale.
Use arbitrarily narrowed bandwidth for the symbol. -/
theorem jet_response (m : ℤ) (hp : p ∈ page)
    (hf : Regular f) (hb : Band f 1)
    (hj : ∀ z, ‖z - p.2‖ ≤ 1 → JetBound {w | ‖w‖ ≤ 1} f z A) :
    JetBound {w | ‖w‖ ≤ 1} (response m f) p A := by
  have h := ExteriorPotential.good
  apply JetBound.of_shrink_ball
  filter_upwards [Ioo_mem_nhdsLT (inv_lt_one_of_one_lt₀ h.largeΛ)] with r hr
  have pos := lt_trans (inv_pos.mpr (zero_lt_one.trans h.largeΛ)) hr.1
  let Λ := cpowN (Real.log r⁻¹)
  have e : ‖Λ‖ = r⁻¹ := norm_cpowN_log (inv_pos.mpr pos)
  have h₁ : Good ExRad.R Λ := ⟨h.posR, h.largeR, cpowN_pos _, by rw [e]; trop [pos, hr.2]⟩
  have h₂ : Λ ≤ ExteriorPotential.Λ := (col_lt h.posΛ.le (by trop [e, hr.1, h.largeΛ])).le
  simpa only [e, inv_inv, mul_one] using jet_cut h₁ h₂ m hp hf hb hj

end HarmonicTransfer.Cap

/-! ## Drift as divergence of a skew tensor

An axisymmetric formula then produces the stream and swirl,
starting only from pointwise algebra on the oscillatory field v.
-/

namespace HarmonicTransfer.Cap
open Analysis.AsymptoticField Set Bore Filter Topology
open scoped FastCol

variable [Scale] {v : AsymptoticVector3 → CV} {x : AsymptoticVector3}

def skew (v : AsymptoticVector3 → CV) (t : 𝓡) (i j : Fin 3) (x : AsymptoticVector3) : 𝓡 :=
  2 * t * cim (v x i * star (v x j))

theorem skew_flip (t : 𝓡) (i j : Fin 3) :
    skew v t i j x = -skew v t j i x := by
  rw [skew, skew, ← mul_neg, ← cim_star, star_mul, star_star]

theorem pair_factor {u r : 𝓒} (e : u * star u = r) (a b : 𝓒) :
    u * a * star (u * b) = r * (a * star b) := by
  rw [star_mul, mul_comm (star b), mul_mul_mul_comm, e]

theorem polar_pair (z x y : 𝓡) :
    (wave z * x) * star (wave z * y) = ↑(x * y) := by
  have e : wave z * star (wave z) = 1 := by
    rw [star_wave, ← wave_add, add_neg_cancel, wave_zero]
  rw [pair_factor e, one_mul, star_ofReal, map_mul]

theorem skew_factor {u : 𝓒} {r : 𝓡} (e : u * star u = (r : 𝓒))
    {w : CV} (h : ∀ i, v x i = u * w i) (t) (i j) :
    skew v t i j x = 2 * t * (r * cim (w i * star (w j))) := by
  rw [skew, h, h j, pair_factor e, cim_mul, cre_ofReal, cim_ofReal, zero_mul, add_zero]

theorem drift_skew (hv : RegularAt v x) (hd : cdiv univ v x = 0)
    (t : 𝓡) (i : Fin 3) :
    t * drift v x i = ∑ j, dirDerivWithin univ (asymptoticUnitVec j) (skew v t i j) x := by
  have h (j : Fin 3) :
      dirDerivWithin univ (asymptoticUnitVec j) (skew v t i j) x = 2 * t *
        cim (star (v x j) * dirDerivWithin univ (asymptoticUnitVec j) v x i +
          v x i * star (dirDerivWithin univ (asymptoticUnitVec j) v x j)) := by
    have d := hv.cdat (asymptoticUnitVec j)
    rw [mul_comm (star (v x j))]
    exact ((((d.apply i).mul (d.apply j).star).clm cim).const_mul (2 * t)).eqn
  simp only [h, ← Finset.mul_sum, ← map_sum]
  unfold cdiv at hd
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← star_sum, hd, star_zero,
    mul_zero, add_zero, drift, cre_mul, map_neg, map_neg, cre_cI, cim_cI,
    neg_zero, zero_mul, neg_one_mul, zero_sub, neg_neg, ← mul_assoc, mul_comm t 2,
    der, Finset.sum_apply]
  rfl

theorem rz_cdat (w) : HasRegularDerivAlongAt x w rz (dArea x w, w 2) :=
  (Asymptotic.CDAt.area HasRegularDerivAlongAt.id).prod (HasRegularDerivAlongAt.id.apply 2)

theorem rz_chain (f : Profile) (hf : RegularAt f (rz x)) (w : AsymptoticVector3) :
    HasRegularDerivAlongAt x w (fun y => f (rz y))
      (dArea x w * da f (rz x) + w 2 * dz f (rz x)) :=
  ((hf.cdat _).comp (rz_cdat w)).of_eq (dirDerivWithin_plane ..)

structure SkewForm (v : AsymptoticVector3 → CV) (t : 𝓡)
    (F P R : Profile) (x : AsymptoticVector3) : Prop where
  yx : skew v t 1 0 x = P (rz x)
  zx : skew v t 2 0 x = F (rz x) / 2 * x 0 - R (rz x) * x 1
  zy : skew v t 2 1 x = F (rz x) / 2 * x 1 + R (rz x) * x 0

variable {t : 𝓡}

private theorem pair {i j : Fin 3} {g : AsymptoticVector3 → 𝓡} {d : 𝓡} {w : AsymptoticVector3}
    (e : skew v t i j =ᶠ[𝓝 x] g) (hg : HasRegularDerivAlongAt x w g d) :
    dirDerivWithin univ w (skew v t i j) x = d ∧ dirDerivWithin univ w (skew v t j i) x = -d := by
  have e' : skew v t j i =ᶠ[𝓝 x] fun y => -g y := by
    filter_upwards [e] with y hy
    rw [skew_flip, hy]
  exact ⟨(cds_congr_nhds e [w]).trans hg.2, (cds_congr_nhds e' [w]).trans hg.neg.2⟩

theorem drift_vel {F P R : Profile}
    (hv : RegularAt v x) (hd : cdiv univ v x = 0)
    (hf : RegularAt F (rz x)) (hp : RegularAt P (rz x)) (hr : RegularAt R (rz x))
    (hs : ∀ᶠ y in 𝓝 x, SkewForm v t F P R y) :
    t • drift v x = vel F (fun q => da P q - dz R q) x := by
  have diag (i) : dirDerivWithin univ (asymptoticUnitVec i) (skew v t i i) x = 0 := by
    rw [show skew v t i i = fun _ => 0 from funext fun _ =>
      neg_eq_self.mp (skew_flip ..).symm, dirDerivWithin_const]
  have yx (w) := pair (i := 1) (j := 0) (v := v) (t := t)
    (hs.mono fun y h => h.yx) (rz_chain P hp w)
  have zx (w) := pair (i := 2) (j := 0) (v := v) (t := t)
    (hs.mono fun y h => h.zx)
    ((((rz_chain F hf w).div_const 2).mul (HasRegularDerivAlongAt.id.apply 0)).sub
      ((rz_chain R hr w).mul (HasRegularDerivAlongAt.id.apply 1)))
  have zy (w) := pair (i := 2) (j := 1) (v := v) (t := t)
    (hs.mono fun y h => h.zy)
    ((((rz_chain F hf w).div_const 2).mul (HasRegularDerivAlongAt.id.apply 1)).add
      ((rz_chain R hr w).mul (HasRegularDerivAlongAt.id.apply 0)))
  funext i
  rw [Pi.smul_apply, smul_eq_mul, drift_skew hv hd, vel, Fin.sum_univ_three]
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide with rfl | rfl | rfl
  · rw [diag, (yx _).2, (zx _).2, polarVec_zero]
    simp [dArea, asymptoticUnitVec]
    ring
  · rw [diag, (yx _).1, (zy _).2, polarVec_one]
    simp [dArea, asymptoticUnitVec]
    ring
  · rw [diag, (zx _).1, (zy _).1, polarVec_two]
    rw [axial, show (rz x).1 = area x from rfl, area]
    simp [dArea, asymptoticUnitVec]
    ring

end HarmonicTransfer.Cap

end

end OAI.MathematicalPhysics.NavierStokes
