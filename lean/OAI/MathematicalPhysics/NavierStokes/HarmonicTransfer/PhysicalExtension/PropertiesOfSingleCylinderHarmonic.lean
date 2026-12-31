module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.SingleCylinderHarmonic
import OAI.Analysis.AsymptoticField.Chain
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.Analysis.AsymptoticField.MVT

/-!
# Properties of a single cylinder harmonic

We prove bounds (`lossless`, etc.), support (`Joined.support`) and axis
moment identities (`moment_single`).

**Lossless estimate.**

Including one axial derivative in the input bound lets us differentiate
the vacuum amplitude without loss: just divide the symbol by `1 + ik`.
The resulting velocity estimate uses the relaxed input on the bore and
the ordinary Neumann datum on the exterior.
-/

open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalExtension

open Analysis.AsymptoticField Set Filter TrigonometricField
open scoped Topology FastCol FastPack
open SpaceNotation

section

variable [Scale]

/-! ## Dividing a multiplier of order one -/

private def elliptic (k : 𝓡) : 𝓒 := 1 + cI * k

private lemma norm_elliptic (k : 𝓡) : ‖elliptic k‖ = max 1 ‖k‖ := by
  rw [norm_eq_max, elliptic]
  simp [cre_mul, cim_mul]

private lemma ne_elliptic (k : 𝓡) : elliptic k ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_elliptic]; positivity)

private def divisor (k : 𝓡) := (elliptic k)⁻¹

private lemma regular_divisor : Regular divisor :=
  ((RegularOn.const 1).add ((RegularOn.const cI).mul RegularOn.id.ofReal)).inv
    (fun k _ => ne_elliptic k)

private lemma jet_divisor (k : 𝓡) :
    JetBound {v | ‖v‖ ≤ max 1 ‖k‖} divisor k (max 1 ‖k‖)⁻¹ := by
  have h : JetBound {v | ‖v‖ ≤ max 1 ‖k‖} (fun k => k) k (max 1 ‖k‖) :=
    .id (le_max_right ..) fun _ hv => hv
  have hw : JetBound {v | ‖v‖ ≤ max 1 ‖k‖} elliptic k (max 1 ‖k‖) :=
    ((JetBound.const 1).add ((JetBound.const cI).mul h.ofReal)).mono (by simp)
  exact hw.inv (ne_elliptic k) (norm_elliptic k).ge

private lemma band_divisor : Band divisor 1 := by
  refine ⟨1, fun k => ((jet_divisor k).mono (inv_le_one_of_one_le₀ (le_max_left ..))).mono_set ?_⟩
  intro v (hv : ‖v‖ * 1 ≤ 1)
  rw [mul_one] at hv
  exact le_max_of_le_left hv

private def fee (f : TrigonometricField zTile) := max ‖f‖ ‖pd 1 f‖

private lemma fee₀ (f : TrigonometricField zTile) : ‖f‖ ≤ fee f := le_max_left ..
private lemma fee₁ (f : TrigonometricField zTile) : ‖pd 1 f‖ ≤ fee f := le_max_right ..

private lemma multiplier_le_fee {m : 𝓡 → 𝓒} (hm : Test m)
    (hj : ∀ k, JetBound {v | ‖v‖ ≤ ‖k‖} m k (max 1 ‖k‖)) (f : TrigonometricField zTile) (z : 𝓡) :
    ‖cmul m f z‖ ≤ fee f := by
  let n := divisor * m
  have hn : Test n := hm.mul_of_band regular_divisor band_divisor
  have hi : Test (fun k => cI * k * n k) := by
    simp only [mul_assoc]
    exact hn.x_mul.const_mul _
  have he : cmul n (f + pd 1 f : TrigonometricField zTile) = cmul m f := by
    change cmul n (⇑f + ⇑(pd 1 f)) = _
    rw [cmul_add hn f.reg (pd 1 f).reg, pd_z_fun, cmul_dirDerivWithin hn f.reg]
    simp only [map_one, mul_one]
    rw [← add_cmul hn hi f.reg]
    refine congrArg (fun p => cmul p f) (funext fun k => ?_)
    change n k + cI * k * n k = _
    rw [← one_add_mul]
    exact mul_inv_cancel_left₀ (ne_elliptic k) _
  rw [← he, ← one_mul (fee f)]
  refine norm_cmul_le hn (f + pd 1 f).reg (fun k => ?_)
    (fun _ => (norm_apply_le ..).trans (IsUltrametricDist.norm_add_le_max ..)) z
  have hd : JetBound {v | ‖v‖ ≤ ‖k‖} divisor k _ :=
    (jet_divisor k).mono_set fun v hv => show ‖v‖ ≤ max 1 ‖k‖ from
      le_max_of_le_right (show ‖v‖ ≤ ‖k‖ from hv)
  exact (hd.mul (hj k)).mono
    (by rw [inv_mul_cancel₀ (by positivity)])

private lemma fee_le (f : TrigonometricField zTile) : fee f ≤ Real.exp 1 * ‖f‖ := by
  refine max_le (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp zero_le_one)) ?_
  have hv : K⁻¹ • (1 : 𝓡) ∈ zTile.cap := by
    change ‖K⁻¹ * 1‖ ≤ ‖K‖⁻¹; rw [mul_one, norm_inv]
  refine (pd_bound_of_cap _ (cpowN_pos _).ne' hv f).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [norm_cpowN, Real.exp_le_exp]
  norm_num [Ex.K]

/-! ## Radial estimates -/

variable [ExRad] {s : Side} {y : 𝓡}

private lemma symbol_dρ (m : ℤ) (hy : y ∈ strip s) (k : 𝓡) :
    JetBound {v | ‖v‖ ≤ ‖k‖}
      (fun t => y * dirDerivWithin univ 1 (fun u => symAmp s m u t) y) k (max 1 ‖k‖) := by
  let D := max 1 ‖k‖
  let R := Flat.reach ExteriorPotential.Λ y k
  have hd : 0 < min ‖ExteriorPotential.Λ‖ D := lt_min
    (zero_lt_one.trans ExteriorPotential.good.largeΛ) (by unfold D; positivity)
  have hr : 0 < R := div_pos (by positivity) hd
  have hw := Flat.norm_le_width s ExRad.R k
  have eq (t : 𝓡) : dirDerivWithin univ 1 (fun u => symAmp s m u t) y =
      dirDerivWithin univ (1, 0) (Function.uncurry (symAmp s m)) (y, t) :=
    ((amp_joint m hy t).reg.dirDerivWithin_left 1)
  simp_rw [eq]
  have h := (Flat.cjet_amp ExteriorPotential.good s m (mem_tube hy) k).dirDerivWithin_left_one hr
    (fun v hv => ⟨hv, norm_zero.trans_le ((norm_nonneg _).trans hw)⟩)
  refine ((JetBound.const _).mul
    (h.right fun v hv => ⟨norm_zero.trans_le hr.le, le_trans hv hw⟩)).mono ?_
  rw [norm_algebraMap', ← mul_div_assoc, mul_one]
  exact le_trans ((div_le_iff₀ hr).mpr (by
    rw [show R = max 1 ‖y‖ / min ‖ExteriorPotential.Λ‖ D by rfl, mul_div_cancel₀ _ hd.ne']
    exact le_max_right ..)) (min_le_right ..)

private lemma rho_dρ (s : Side) (m : ℤ) (f : TrigonometricField zTile) :
    ‖rho * Dρ (amp s m f)‖ ≤ fee f := by
  refine norm_le fun (z, y) hp => ?_
  have h := ((amp_testOn s m).cd (areaTile s).isOpen 1).test hp.2
  rw [TrigonometricField.mul_apply, rho_apply hp, dρ_amp _ _ hp.2, ← smul_eq_mul,
      ← Pi.smul_apply, ← smul_cmul h f.reg]
  exact multiplier_le_fee (h.const_mul _) (symbol_dρ m hp.2) f z

private lemma amp_fee (s : Side) (m : ℤ) (f : TrigonometricField zTile) : ‖amp s m f‖ ≤ fee f :=
  (norm_amp ..).trans (fee₀ _)

private lemma dz_fee (s : Side) (m : ℤ)
    (f : TrigonometricField zTile) : ‖Dz (amp s m f)‖ ≤ fee f := by
  rw [dz_amp]; exact (norm_amp ..).trans (fee₁ _)

private lemma profile_bound (s : Side) (m : ℤ) (f : TrigonometricField zTile) :
    ‖profile s m (feed s m f)‖ ≤ fee f := by
  by_cases h : Stream s m
  · obtain ⟨rfl, rfl⟩ := h
    rw [profile_stream]
    exact (norm_primitive _).trans (um_smul_left (by simp) (dz_fee ..))
  rw [profile_eq h]
  refine (norm_amp ..).trans ?_
  cases s with
  | inner => exact fee₀ _
  | outer =>
    rw [feed, flux_apply]
    split
    · exact fee₁ _
    · exact fee₀ _

private lemma vertical_bound (s : Side) (m : ℤ) (f : TrigonometricField zTile) :
    ‖vertical s m f‖ ≤ fee f := by
  by_cases h : Stream s m
  · obtain ⟨rfl, rfl⟩ := h
    rw [vertical_stream, current]
    exact um_add (amp_fee ..) (rho_dρ ..)
  · rw [vertical_eq _ h]
    exact dz_fee ..

/-! ## Estimates of transverse gradient -/

variable {m : ℤ}

private lemma polar_cost {q : Orbit} (hq : q.2 ∈ strip s) (hp : 0 < q.2)
    (f : TrigonometricField zTile) :
    ‖dilation (single s m f) (point q)‖ ≤ Real.sqrt ‖q.2‖ * fee f ∧
    ‖rotation (single s m f) (point q)‖ ≤ Real.sqrt ‖q.2‖ * fee f := by
  have hs := single_tracks s m f
  rw [hs.radial_deriv q hq hp, hs.azimuth_deriv, TrigonometricField.smul_apply, hs q hq hp]
  by_cases h : Stream s m
  · obtain ⟨rfl, rfl⟩ := h
    constructor
    · have hy : (q.1.1, q.2) ∈ (ringTile .inner).dom := ⟨trivial, hq⟩
      rw [factorAt_zero, one_mul, euler_stream, TrigonometricField.neg_apply,
        norm_neg, TrigonometricField.mul_apply, rho_apply hy]
      refine norm_mul_le_of_le ?_ ((norm_apply_le ..).trans (dz_fee ..))
      rw [norm_algebraMap']
      exact Real.le_sqrt_of_sq_le (pow_le_of_le_one (norm_nonneg _) (norm_mem_inner hq) (by decide))
    · rw [Int.cast_zero, mul_zero, zero_smul, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) ((norm_nonneg _).trans (fee₀ _))
  have ha := (norm_factorAt m hq hp.le).2 h
  rw [profile_eq h]
  constructor
  · refine norm_mul_le_of_le ha ((norm_apply_le ..).trans ?_)
    rw [euler, mul_assoc, two_mul]
    exact um_add (um_add (rho_dρ ..) (rho_dρ ..)) (um_mul_left
      (IsUltrametricDist.norm_natCast_le_one _ _) (amp_fee ..))
  · refine um_smul_left ?_ (norm_mul_le_of_le ha ((norm_apply_le ..).trans (amp_fee ..)))
    exact um_mul_left norm_cI.le (IsUltrametricDist.norm_intCast_le_one _ _)

/-- Control all velocity components. Use weighted transverse estimates on
dilation and rotation, canceling a radius near or far. -/
lemma lossless (s : Side) (m : ℤ) (i : Fin 3) (f : TrigonometricField zTile) :
    ‖speed s m i f‖ ≤ max ‖f‖ ‖pd 1 f‖ := by
  by_cases hi : i = 2
  · subst i
    exact (vertical_tracks s m f).norm_le.trans (vertical_bound ..)
  refine norm_orbit_le fun q hq hp => ?_
  have hx : point q ∈ (cartTile s).dom := polar_mem hq hp.le ..
  obtain ⟨d, e⟩ := decode_mul (point q) (dilation_apply (single s m f) hx).symm
    (rotation_apply _ hx).symm
  obtain ⟨hd, he⟩ := polar_cost (m := m) hq hp f
  have hz := area_point q hp.le
  have coord {j : Fin 3} (hj : j ≠ 2) :
      ‖(point q j : 𝓒)‖ ≤ Real.sqrt ‖q.2‖ := by
    rw [norm_algebraMap', ← hz]
    exact Real.le_sqrt_of_sq_le (sq_le_area _ hj)
  have hr : ‖((2 * area (point q) : 𝓡) : 𝓒)‖ = ‖q.2‖ := by simp [hz]
  rw [← mul_le_mul_iff_right₀ (hr.trans_gt (norm_pos_iff.mpr hp.ne')), ← norm_mul,
      hr, ← Real.mul_self_sqrt (norm_nonneg q.2), mul_right_comm _ (Real.sqrt _)]
  have hx₀ := coord (j := 0) (by decide)
  have hx₁ := coord (j := 1) (by decide)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [speed_X, d]
    exact um_sub (norm_mul_le_of_le hd hx₀) (norm_mul_le_of_le he hx₁)
  · rw [speed_Y, e]
    exact um_add (norm_mul_le_of_le hd hx₁) (norm_mul_le_of_le he hx₀)

lemma norm_speed (s : Side) (m : ℤ) (i : Fin 3) (f : TrigonometricField zTile) :
    ‖speed s m i f‖ ≤ Real.exp 1 * ‖f‖ :=
  (lossless ..).trans (fee_le _)

lemma norm_relative (s : Side) (m : ℤ) (f : TrigonometricField zTile) :
    ‖relative s m f‖ ≤ Real.exp 1 * ‖f‖ := by
  rw [relative_eq]
  refine le_trans ?_ ((profile_bound s m f).trans (fee_le _))
  exact um_sub (single_tracks _ _ _).norm_le ((norm_pull_le ..).trans (norm_slice_le ..))

end

/-!
## Localization

For high axial carrier packets the field vanishes away from the interface
and stays near the support in the axial direction. Here the statements
are exact in the scale field.
-/

section

variable [Scale]

lemma Carrier.band {f : 𝓡 → 𝓒} (hf : Carrier f) :
    ∃ k, 1 < ‖k‖ ∧ Band (fun z => wave (-(k * z)) * f z) 1 := by
  obtain ⟨k, M, hk, h⟩ := hf
  exact ⟨k, hk, M, fun z => (h z).mono_set fun v hv =>
    (show ‖v‖ ≤ 1 by simpa using hv)⟩

lemma Carrier.const_mul {f : 𝓡 → 𝓒} (hf : Carrier f) (c : 𝓒) :
    Carrier (fun z => c * f z) := by
  obtain ⟨k, M, hk, h⟩ := hf
  refine ⟨k, ‖c‖ * M, hk, fun z => ?_⟩
  exact ((JetBound.const c).mul (h z)).congr (Eventually.of_forall fun _ => mul_left_comm ..)

variable {s : Side} {M : ℝ} {y z : 𝓡} {f : TrigonometricField zTile}

def Remote (y : 𝓡) : Prop := y ≤ 1 / 4 ∨ 1 ≤ y

variable [ExRad]

private lemma inner_remote (hy : y ∈ strip .inner) (hr : Remote y) : y ≤ 1 / 4 := by
  have h := hy.2.sub_lt (d := 1 / 2) (by norm_num) (by rw [norm_half]; exact depth_lt)
  have h' : y < 1 := (sub_lt_iff_lt_add.mp h).trans_eq (by ring)
  exact hr.resolve_right h'.not_ge

private lemma outer_remote (hy : y ∈ strip .outer) (hr : Remote y) : 1 ≤ y := by
  have h := hy.1.sub_lt (d := 1 / 4) (by norm_num) (by simpa using depth_lt)
  have h' := sub_lt_comm.mp h
  norm_num at h'
  exact hr.resolve_left h'.not_ge

lemma amp_remote (hf : Carrier f) (hy : y ∈ strip s) (hr : Remote y)
    (m : ℤ) (z : 𝓡) : amp s m f (z, y) = 0 := by
  obtain ⟨k, hk, hb⟩ := hf.band
  rw [amp_apply m f hy, ← norm_le_zero_iff, ← zero_mul ‖f‖]
  refine norm_cmul_carrier (amp_test m hy) f.reg hb zero_lt_one hk (fun ξ hξ => ?_)
    (fun _ _ => norm_apply_le _ _)
  have hh : 1 < ‖ξ‖ := by rwa [Flat.norm_eq_of_close hξ]
  refine ((JetBound.const 0).mono (by simp)).congr ?_
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hh)] with r hh
  cases s with
  | inner => exact Flat.amp_eq_zero ExteriorPotential.good m (mem_tube hy) (inner_remote hy hr) hh
  | outer => exact Flat.amp_eq_zero_outer ExteriorPotential.good m (mem_tube hy) (outer_remote hy hr) hh

private lemma amp_far (hf : Carrier f) (hM : 1 ≤ M) (hs : ∀ z, M < ‖z‖ → f z = 0)
    (m : ℤ) (hy : y ∈ strip s) (hz : M < ‖z‖) :
    amp s m f (z, y) = 0 := by
  obtain ⟨k, hk, hb⟩ := hf.band
  rw [amp_apply _ _ hy, ← norm_le_zero_iff, ← one_mul (0 : ℝ)]
  refine norm_cmul_carrier (amp_test m hy) f.reg hb zero_lt_one hk (fun ξ hξ => ?_) ?_
  · rw [← Flat.norm_eq_of_close hξ]
    exact amp_jet m hy ξ
  intro w hw
  rw [hs, norm_zero]
  refine lt_of_not_ge fun he => ?_
  exact hz.not_ge (um_pass (um_symm (hw.trans ((inv_le_one_of_one_le₀ hk.le).trans hM))) he)

section

variable {m : ℤ} (hf : Carrier f) (hM : 1 ≤ M) (hs : ∀ z, M < ‖z‖ → f z = 0)
include hf hM hs

private lemma vanishes (hy : y ∈ strip s) (hz : M < ‖z‖ ∨ Remote y) : amp s m f (z, y) = 0 :=
  hz.elim (amp_far hf hM hs m hy) (fun hr => amp_remote hf hy hr m z)

private lemma dz_vanishes (hy : y ∈ strip s) (hz : M < ‖z‖ ∨ Remote y) :
    Dz (amp s m f) (z, y) = 0 := by
  rw [← slice_here hy, ← pd_slice]
  have h : ∀ᶠ w in 𝓝 z, M < ‖w‖ ∨ Remote y := by
    rcases hz with hz | hz
    · exact (continuous_norm.continuousAt.eventually (lt_mem_nhds hz)).mono fun _ => .inl
    · exact Eventually.of_forall fun _ => .inr hz
  refine pd_germ_zero (show z ∈ zTile.dom from trivial) ?_ _
  filter_upwards [h] with w hw
  rw [slice_here hy]; exact vanishes hf hM hs hy hw

private lemma profile_support (hy : y ∈ strip s) (hz : M < ‖z‖ ∨ Remote y) :
    profile s m (feed s m f) (z, y) = 0 := by
  by_cases hm : Stream s m
  · obtain ⟨rfl, rfl⟩ := hm
    rw [profile_stream, feed, ContinuousLinearMap.id_apply, primitive_apply _ hy]
    trans intervalIntegral 0 y (fun _ => (0 : 𝓒))
    · refine intervalIntegral_congr fun r hr => ?_
      have h := (ordConnected_strip _).uIcc_subset zero_strip hy hr
      have hv : M < ‖z‖ ∨ Remote r :=
        hz.imp_right (fun hz => .inl (hr.2.trans (max_le (by norm_num) (inner_remote hy hz))))
      rw [TrigonometricField.smul_apply, dz_vanishes hf hM hs h hv, smul_zero]
    · rw [intervalIntegral_const, smul_zero]
  rw [profile_eq hm]
  cases s with
  | inner => exact vanishes hf hM hs hy hz
  | outer =>
    rw [feed, flux_apply]
    split
    · rw [← dz_amp]
      exact dz_vanishes hf hM hs hy hz
    · exact vanishes hf hM hs hy hz

end

omit [ExRad] in
private lemma equal_of_pd_zero (a : TrigonometricField zTile) (ha : pd 1 a = 0) (z w : 𝓡) :
    a z = a w := by
  refine (a.reg.ni.mono (subset_univ (uIcc w z))).eq_of_deriv_zero fun t _ => ?_
  have h := a.along (hasDerivAt_id' t) trivial
  rw [ha] at h
  exact h.hasDerivWithinAt

lemma Joined.support {m : ℤ} {p : TrigonometricField zTile} (h : Joined s m f p) (hf : Carrier f)
    (hM : 1 ≤ M) (hs : ∀ z, M < ‖z‖ → f z = 0) (hs' : ∀ z, M < ‖z‖ → p z = 0)
    {x} (hx : x ∈ (cartTile s).dom)
    (hfar : M < ‖x 2‖ ∨ area x ≤ 1 / 4 ∨ 1 ≤ area x) :
    total s m f p x = 0 := by
  obtain ⟨θ, hθ⟩ := exists_polar x
  -- Carrier hypothesis kills bias, so gap is constant in z.
  have hb : bias s m (feed s m f) = 0 := by
    by_cases hm : Stream s m
    · obtain ⟨rfl, rfl⟩ := hm
      rw [bias_stream]
      refine TrigonometricField.ext fun z _ => ?_
      rw [slice_here zero_strip]
      exact amp_remote hf zero_strip (.inl (by norm_num)) 0 z
    · exact bias_eq hm _
  have hg : gap s m f p = 0 := by
    obtain ⟨w, hw⟩ := NormedField.exists_lt_norm 𝓡 M
    refine TrigonometricField.ext fun z _ => ?_
    rw [equal_of_pd_zero _ (h.integral.trans hb) z w, gap, TrigonometricField.sub_apply, hs' w hw,
        slice_here (half_mem_strip _), profile_support hf hM hs (half_mem_strip _) (.inl hw),
        sub_zero, TrigonometricField.zero_apply]
  rw [total_eq, hg, map_zero, add_zero, ← hθ]
  exact (single_point _ _ ((x 2, θ), area x) hx (area_nonneg x)).trans
    (by rw [profile_support hf hM hs hx hfar, mul_zero])

end

/-!
## Jets of one angular harmonic

The cylinder probe symbols are elementary once the extension of a flat
mode is known. This file gives the algebra: for a harmonic potential in
angular mode `m`, all lanes at the axis are explicit multiples of axial
derivatives of the leading radial Taylor datum.

The potential moments `Q(j,k) = ∂z^k ∂x^j φ` obey this recurrence at the
axis (`j ≥ 1`):

```
(j²-m²) Q(j,k) = -j(j-1) Q(j-2,k+2).
```

This follows by eliminating y-derivatives using rotation and the
Laplacian. Hence the only pivots are `j = |m|`. We keep the recurrence
itself for the rational coefficients (all of norm ≤ 1). Lanes with
one y derivative use the infinitesimal rotation identity again.

In fact we work throughout with the velocity, so `Q` (`pivot` below)
is defined even without supplying an axial primitive for the bias. We
never need `Q(0,0)`, setting it formally to `Q(0,1)` for convenience.
-/

/-- Radial jet recursion coefficient, normalized to one at `j = n`. -/
def wt (n : ℕ) : ℕ → ℚ
  | 0 => if 0 = n then 1 else 0
  | j + 1 => if j + 1 = n then 1 else -(j + 1) * j * wt n (j - 1) / ((j + 1) ^ 2 - (n : ℚ) ^ 2)
termination_by j => j

lemma wt_diag (n : ℕ) : wt n n = 1 := by
  cases n <;> rw [wt, ite_eq_left rfl]

lemma wt_one : wt 0 1 = 0 := by rw [wt]; simp

lemma wt_lt (n : ℕ) : ∀ j, j < n → wt n j = 0
  | 0, h => by rw [wt, ite_eq_right h.ne]
  | j + 1, h => by rw [wt, ite_eq_right h.ne, wt_lt n (j - 1) (by omega), mul_zero, zero_div]
termination_by j => j

variable [Scale] {d : ℕ}

/-- Lane order after removing the leading transverse factor. In mode
zero we express everything in terms of axial velocity, hence `max 1`. -/
def order (l : ObsKey d) (n : ℕ) := (l.p + 1 + l.k) - max 1 n

omit [Scale] in
lemma order_diag (l : ObsKey d) : order l l.mode = l.k := by
  unfold order ObsKey.mode
  split
  · rename_i h; rw [l.axial h]; omega
  · omega

/-- Lane weight for observations. -/
def factor (l : ObsKey d) (m : ℤ) : 𝓒 :=
  (if l.i = 1 then cI * m / (l.mode : 𝓒) else 1) * wt m.natAbs l.mode

lemma factor_tri (l : ObsKey d) {m : ℤ} (h : l.mode < m.natAbs) :
    factor l m = 0 := by
  rw [factor, wt_lt _ _ h, Rat.cast_zero, mul_zero]

lemma factor_diag (l : ObsKey d) :
    factor l l.mode = if l.i = 1 then cI else 1 := by
  rw [factor, Int.natAbs_natCast, wt_diag, Rat.cast_one, mul_one, Int.cast_natCast]
  split
  · rename_i h
    rw [mul_div_cancel_right₀]
    exact_mod_cast (show l.mode ≠ 0 by simp [ObsKey.mode, h])
  · rfl

lemma norm_factor (l : ObsKey d) (m : ℤ) : ‖factor l m‖ ≤ 1 := by
  let z : ℂ :=
    (if l.i = 1 then Complex.I * m / (l.mode : ℂ) else 1) * wt m.natAbs l.mode
  have : fixedHom z = factor l m := by
    rw [factor]
    unfold z
    rw [map_mul, map_ratCast]
    split
    · rw [map_div₀, map_mul, map_natCast, map_intCast]
      rfl
    · rw [map_one]
  rw [← this]
  exact norm_fixed_le _

lemma wt_rec {j n : ℕ} (h : j + 1 ≠ n) :
    (wt n (j + 1) : 𝓒) = -(j + 1) * j * (wt n (j - 1) : 𝓒) / ((j + 1) ^ 2 - (n : 𝓒) ^ 2) := by
  rw [wt, ite_eq_right h]
  push_cast
  rfl

/-! ## Moments in the bore -/

variable [ExRad]

/-- Moment `∂z^k ∂x^j` at zero. -/
def moment (j k : ℕ) : TrigonometricField (cartTile .inner) →L[𝓒] 𝓒 :=
  evL 0 ∘L pdn (asymptoticUnitVec 2) k ∘L pdn (asymptoticUnitVec 0) j

lemma moment_x (j k : ℕ) (f : TrigonometricField (cartTile .inner)) :
    moment (j + 1) k f = moment j k (DX f) := by
  simp only [moment, ContinuousLinearMap.comp_apply, pdn_succ]

lemma moment_z (j k : ℕ) (f : TrigonometricField (cartTile .inner)) :
    moment j (k + 1) f = moment j k (DZ f) := by
  simp only [moment, ContinuousLinearMap.comp_apply, pdn_succ, pdn_pd]

lemma moment_mul_base {w : TrigonometricField (cartTile .inner)} (w0 : w 0 = 0) (wz : DZ w = 0)
    (k : ℕ) (f : TrigonometricField (cartTile .inner)) :
    moment 0 k (w * f) = 0 := by
  induction k generalizing f with
  | zero => change w 0 * f 0 = 0; rw [w0, zero_mul]
  | succ k ih => rw [moment_z, pd_mul, wz, zero_mul, zero_add, ih]

lemma moment_X (j k : ℕ) (g : TrigonometricField (cartTile .inner)) :
    moment j k (X * g) = j * moment (j - 1) k g := by
  have hm := moment_mul_base (w := X) (by rw [X_apply cart_zero_mem]; simp) dz_X k
  cases j with
  | zero => rw [hm, Nat.cast_zero, zero_mul]
  | succ j =>
    change moment 0 k (pdn (asymptoticUnitVec 0) (j + 1) (X * g)) = _
    rw [pdn_affine (by rw [dx_X]; exact pd_const _ _), dx_X, map_add, hm, map_smul, one_mul,
        zero_add, Nat.succ_sub_one, Nat.cast_succ]
    rfl

lemma moment_Y (j k : ℕ) (g : TrigonometricField (cartTile .inner)) : moment j k (Y * g) = 0 := by
  induction j generalizing g with
  | zero => exact moment_mul_base (by rw [Y_apply cart_zero_mem]; simp) dz_Y k g
  | succ j ih => rw [moment_x, pd_mul, dx_Y, zero_mul, zero_add, ih]

lemma moment_dilation (j k : ℕ) (g : TrigonometricField (cartTile .inner)) :
    moment (j + 1) k (dilation g) = (j + 1) * moment (j + 1) k g := by
  rw [dilation, map_add, moment_X, moment_Y, add_zero, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      moment_x j k g]

lemma moment_base (m : ℤ) (j k : ℕ) (g : TrigonometricField (cartTile .inner)) :
    moment j k (base m * g) = j * moment (j - 1) k g := by
  rw [base, add_mul, smul_mul_assoc, map_add, map_smul, moment_X, moment_Y, smul_zero, add_zero]

lemma moment_base_pow (m : ℤ) (n k : ℕ) (g : TrigonometricField (cartTile .inner)) :
    moment n k (base m ^ n * g) = n.factorial * moment 0 k g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, moment_base, Nat.succ_sub_one, ih, Nat.factorial_succ,
        Nat.cast_mul, mul_assoc]

/-- Bridge the observation definition and static Cartesian field moments. -/
lemma observe_eq_moment (u : Fin 3 → TrigonometricField (cartTile .inner))
    {g : AsymptoticVector3 → Fin 3 → 𝓒}
    (hg : g =ᶠ[𝓝 0] (fun x i => u i x)) (l : ObsKey d) :
    observe d g 0 l = moment l.p l.k (u l.i) := by
  have hr : RegularAt (fun x i => u i x) 0 := RegularAt.pi fun i => ((u i).jet cart_zero_mem).reg
  rw [observe, cds_congr_nhds hg, ← hr.cdr.cds_apply, ObsKey.word, List.map_append,
      List.map_replicate, List.map_replicate, cds_append]
  change cds _ _ (cds _ _ (u l.i)) _ = pdn (asymptoticUnitVec 2) l.k
    (pdn (asymptoticUnitVec 0) l.p (u l.i)) 0
  rw [pdn_apply _ _ _ cart_zero_mem]
  refine cds_congr_nhds ?_ _
  filter_upwards [(cartTile .inner).isOpen.mem_nhds cart_zero_mem] with x hx using
    (pdn_apply _ _ _ hx).symm

private lemma moment_fill (a : TrigonometricField (ringTile .inner)) (k : ℕ) :
    moment 0 k (fillBore a) = pdn 1 k (slice 0 a) 0 := by
  induction k generalizing a with
  | zero =>
    change fillBore a 0 = slice 0 a 0
    have h : area 0 = 0 := by simp [area]
    rw [fillBore_apply _ cart_zero_mem, h, slice_apply _ zero_strip (show 0 ∈ zTile.dom from trivial)]
    rfl
  | succ k ih => rw [moment_z, dz_fill, ih, pdn_succ, pd_slice]

/-! ## The recurrence -/

variable (m : ℤ) (f : TrigonometricField zTile)

local notation "φ" => single Side.inner m f
local notation "u(" i ")" => speed Side.inner m i f

/-- Potential moment via velocity (dummy at (0,0)). -/
private def pivot : ℕ → ℕ → 𝓒
  | 0, k => moment 0 (k - 1) u(2)
  | j + 1, k => moment j k u(0)

private lemma pivot_z (j k : ℕ) : pivot m f j (k + 1) = moment j k u(2) := by
  cases j with
  | zero => rw [pivot, Nat.add_sub_cancel]
  | succ j => rw [pivot, moment_z, moment_x, single_curl]

private lemma pivot_x (j k : ℕ) : pivot m f (j + 1) k = moment (j + 1) k φ := by
  rw [pivot, speed_X, moment_x]

private lemma moment_angular (j k : ℕ) :
    ((j + 1 : ℕ) : 𝓒) * moment j k u(1) = (cI * m) * pivot m f (j + 1) k := by
  have h := congrArg (moment (j + 1) k) (single_tracks .inner m f).azimuth_deriv
  rw [rotation, map_sub, moment_X, moment_Y, sub_zero, Nat.add_sub_cancel, map_smul] at h
  rw [speed_Y, pivot_x]
  exact h

private lemma recurrence (j k : ℕ) :
    pivot m f (j + 1) k * ((j + 1) ^ 2 - (m : 𝓒) ^ 2) =
      -(j + 1) * j * pivot m f (j - 1) (k + 2) := by
  have hd := single_div .inner m f
  rw [speed_X, speed_Y] at hd
  have he := congrArg (moment (j + 1) k) (weighted_div φ u(2))
  rw [hd, mul_zero, map_zero, (single_tracks .inner m f).rot_rot,
      map_add, map_add, map_smul, smul_eq_mul, moment_dilation, moment_dilation,
      add_mul (X ^ 2), map_add, sq X, sq Y, mul_assoc Y, moment_Y, add_zero,
      mul_assoc X, moment_X, Nat.add_sub_cancel, moment_X, Nat.cast_add, Nat.cast_one] at he
  rw [pivot_x, pivot_z, moment_z]
  linear_combination he

private def leading (k : ℕ) : 𝓒 :=
  m.natAbs.factorial * pdn 1 k (slice 0 (amp .inner m f)) 0

private lemma pivot_top (k : ℕ) :
    pivot m f m.natAbs k = leading m f (m.natAbs + k - max 1 m.natAbs) := by
  by_cases hm : m = 0
  · rw [hm, Int.natAbs_zero, pivot, speed_stream, moment_fill, slice_current_zero, leading]
    simp
  have he : pivot m f m.natAbs k = moment m.natAbs k φ := by
    rw [show m.natAbs = m.natAbs - 1 + 1 by omega, pivot_x]
  rw [he, single_bore, moment_base_pow, moment_fill, profile_eq (by simp [Stream, hm]), leading,
      show m.natAbs + k - max 1 m.natAbs = k by omega]

private lemma pivot_zero (hm : m ≠ 0) (k : ℕ) : pivot m f 0 k = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, m.natAbs = j + 1 := ⟨m.natAbs - 1, by omega⟩
  rw [pivot, speed_nonzero _ hm, ← moment_z, single_bore, hj, pow_succ', mul_assoc, moment_base,
      Nat.cast_zero, zero_mul]

private lemma moment_formula (j k : ℕ) :
    pivot m f j k = wt m.natAbs j * leading m f (j + k - max 1 m.natAbs) := by
  induction j using Nat.strong_induction_on generalizing k with
  | h j ih =>
    by_cases hjm : j = m.natAbs
    · rw [hjm, pivot_top, wt_diag, Rat.cast_one, one_mul]
    cases j with
    | zero => rw [pivot_zero _ _ (by omega), wt, ite_eq_right hjm, Rat.cast_zero, zero_mul]
    | succ j =>
      have hne : ((j : 𝓒) + 1) ^ 2 - (m.natAbs : 𝓒) ^ 2 ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast (show (j + 1) ^ 2 ≠ m.natAbs ^ 2 from
          fun e => hjm ((Nat.pow_left_strictMono (by decide : 2 ≠ 0)).injective e))
      rw [wt_rec hjm, div_mul_eq_mul_div, eq_div_iff hne, sq_natAbs, recurrence,
          ih (j - 1) (by omega) (k + 2), ← mul_assoc]
      cases j with
      | zero => simp
      | succ j =>
        rw [show j + 1 - 1 + (k + 2) = j + 2 + k by omega]

private lemma probe_formula (l : ObsKey d) :
    moment l.p l.k u(l.i) = factor l m * leading m f (order l m.natAbs) := by
  rw [factor, order]
  by_cases hz : l.i = 2
  · rw [ObsKey.mode, hz, l.axial hz, ite_eq_left rfl, ite_eq_right (by decide), one_mul,
        ← pivot_z, moment_formula]
    congr 3
    omega
  rw [ObsKey.mode, ite_eq_right hz]
  by_cases hy : l.i = 1
  · rw [ite_eq_left hy, hy, mul_assoc, ← moment_formula]
    have hn : ((l.p + 1 : ℕ) : 𝓒) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l.p
    rw [div_mul_eq_mul_div, eq_div_iff hn, mul_comm]
    exact moment_angular m f l.p l.k
  rw [ite_eq_right hy, show l.i = 0 by omega, one_mul,
      ← pivot, moment_formula]

/-- Axis moment as an axial multiplier. -/
lemma moment_single (l : ObsKey d) :
    moment l.p l.k (speed .inner m l.i f) =
      factor l m * m.natAbs.factorial *
        cds univ (List.replicate (order l m.natAbs) 1) (cmul (symAmp .inner m 0) f) 0 := by
  refine (probe_formula m f l).trans ?_
  rw [leading, pdn_apply _ _ _ (show 0 ∈ zTile.dom from trivial),
      slice_amp m f zero_strip, mul_assoc]

end HarmonicTransfer.PhysicalExtension

end

end OAI.MathematicalPhysics.NavierStokes
