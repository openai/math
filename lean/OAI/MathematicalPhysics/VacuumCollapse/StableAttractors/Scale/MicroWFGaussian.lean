module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFFields
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FBI.FifthPurifyFBI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFWindows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFDetect -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords -- internal
import Mathlib.MeasureTheory.Integral.Prod -- internal
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Gaussian compatibility of power wavefront tests

For a coherent-state transform at scale r, window width 1 / √r,
frequency normalized (actual frequency r κ). As with compactly
supported windows, with no power loss in detection. We give both the
pointwise and L² versions.

In one direction (`hitLo_of_gaussian`), truncate the Gaussian at a suitable
threshold: thanks to the spatial decay, the truncated window is an aperture
(we use a smooth cutoff, not an indicator). In the other direction, start
from a compact-window test, and insert the Gaussian centered anywhere in a
corresponding spatial box. We can absorb its reciprocal in the test.
Thus, throughout the box we have an ordinary hit of the
Gaussian-windowed field. The Fourier transform and Fourier energy lower
bounds now give `HitLo.gaussian` and `HitLo.gaussian_mass` respectively.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff Accelerate FastAdditive

open scoped Dominance Price

variable {K : Scale} {d : ℕ} {r : ℋ ℝ} {a b : ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {u : ℋ (X d → E)} {x ξ : ℋ (X d)} {z : ℋ (X d × X d)}

-- begin internal

private def quad (z : X d) := (-(1/2) : ℝ) * Axes.dot z z
private def bell (z : X d) := Real.exp (quad z)

private def freqScale (r : ℝ) (_ : Fin d) := √r

private def gau (r : ℝ) (x y : X d) : ℂ :=
  bell (Axes.zoom (freqScale r) x y)

private theorem bell_decay (K : Scale) (x : ℋ (X d)) (n : ℕ) :
    K.Bd 0 (bell x * (1 + ‖x‖)^n) := by
  have h : Ev (bell x * Real.exp (1 + ‖x‖) ≤ Real.exp 2) := by
    evt []
    rw [bell, ← Real.exp_add, Real.exp_le_exp, quad, Axes.dot_pi, ← len_sq_dot]
    nlinarith only [norm_le_len x, sq_nonneg (len x - 1)]
  have hp : Ev ((1 + ‖x‖)^n / n.factorial ≤ Real.exp (1 + ‖x‖)) :=
    Ev.all (Real.pow_div_factorial_le_exp _ (by positivity) n)
  have hb : Ev (0 < bell x) := Ev.all (Real.exp_pos _)
  have hn : 0 < (n.factorial : ℝ) := by positivity
  dominance only [h, hp, hb, hn]

private theorem bell_sym (K : Scale) (x : ℋ (X d)) :
    K.g.Sym ⊤ bell x (fun _ => 1) 1 := by
  have hi : K.g.Sym ⊤ id x (fun _ => 1) (1 + ‖x‖) := by
    apply Gauge.Drift.sym
    · exact Gauge.Drift.of_linear (.id ℝ _) fun i => by dominance only
    · change K.g.Dom x (1 + ‖x‖)
      dominance only
  have hd : K.g.Sym ⊤ quad x (fun _ => 1) ((1 + ‖x‖) * (1 + ‖x‖)) := by
    refine (hi.bilinear hi ((-(1/2) : ℝ) • Axes.dotL (X d))).congr ?_
    exact Ev.all (Filter.Eventually.of_forall fun z => by
      simp only [smul_apply, Axes.dotL_apply, smul_eq_mul, id_eq, quad])
  have hd' : K.g.Drift ⊤ quad x (fun _ => (1 + ‖x‖)^2) 1 := by
    refine ⟨hd.uc, fun w hne hw _ => (hd.bound w hw).trans ?_⟩
    simp only [List.map_const', List.prod_replicate, one_pow, mul_one, one_mul]
    dominance only [List.length_pos_of_ne_nil hne]
  have he : K.g.Sym ⊤ bell x (fun _ => (1 + ‖x‖)^2) (bell x) := hd'.exp .refl
  refine ⟨he.uc, fun w hw _ => (he.bound w hw).trans ?_⟩
  simp only [List.map_const', List.prod_replicate, one_pow, one_mul, ← pow_mul]
  dominance only [bell_decay K x (2*w.length)]

private theorem gau_sym (K : Scale) (r : ℋ ℝ) (x y : ℋ (X d)) :
    K.g.Sym ⊤ (gau r x) y (freqScale r) 1 :=
  ((bell_sym K _).comp (drift_zoom K (freqScale r) x y).fits_one).clm Complex.ofRealCLM

private theorem gau_near {y : ℋ (X d)} (hr : K.Res (freqScale (d := d) r))
    (h : K.Lo b (gau r x y)) : K.XNear (freqScale r) x y := by
  apply (xNear_iff hr).mpr
  by_contra hn
  obtain ⟨c, hc, hl⟩ := not_bd_iff.mp hn
  let z : ℋ (X d) := Axes.zoom (freqScale r) x y
  have he : Ev (‖gau r x y‖ = ‖bell z‖) := Ev.all (Complex.norm_real _)
  obtain ⟨n, hn⟩ := exists_nat_gt (-b/c)
  rw [div_lt_iff₀ hc] at hn
  change K.Lo c z at hl
  dominance only [he, h, hl, hn, bell_decay K z n]

private theorem gau_res (hr : Ev (0 < r)) (hm : K.Mag a r) :
    K.Res (freqScale (d := d) r) := by
  unfold freqScale
  exact .of_mag (fun _ => hr.mono fun hr => Real.sqrt_pos.mpr hr) (fun _ => a/2)
    (fun _ => by dominance only [hr, hm])

private theorem kernel_eq {r : ℝ} (hr : 0 < r) (x ξ y : X d) :
    FBI.kernel r (x, ξ) y =
      Axes.wave (r • ξ) x * (Axes.wave (-(r • ξ)) y * gau r x y) := by
  have he : Axes.zoom (freqScale r) x y = √r • (y-x) := rfl
  simp only [FBI.kernel, ← Axes.dot_pi, Axes.dot_sub, gau, he, bell, quad, Axes.wave,
    Complex.ofReal_exp, ← Complex.exp_add, Axes.neg_dot, Axes.smul_dot, Axes.dot_smul]
  rw [← mul_sub (√r), ← mul_assoc (√r), Real.mul_self_sqrt hr.le]
  congr 1
  push_cast
  ring

omit [FiniteDimensional ℂ E] in
private theorem window_eq {r : ℝ} (hr : 0 < r) (u : X d → E) (x ξ : X d) :
    ‖FBI.window r u (x, ξ)‖ = ‖Axes.test (gau r x) u (r • ξ)‖ := by
  have he : FBI.window r u (x, ξ) =
      Axes.wave (r • ξ) x • Axes.test (gau r x) u (r • ξ) := by
    simp only [FBI.window, kernel_eq hr, Axes.test, Axes.ft, ← integral_smul, smul_smul]
  rw [he, norm_smul, Axes.norm_wave, one_mul]

-- end internal

/-- Wavefront hit from a large Gaussian observation. -/
theorem hitLo_of_gaussian (h : K.Lo b (FBI.window r u z))
    (hr : Ev (0 < r)) (hm : K.Mag a r)
    (hu : K.FieldOK u) (hs : K.SuppMod u) :
    K.HitLo (fun _ => √r) u z.1 (r • z.2) b := /-impl-/ by
  have m := gau_res (d := d) hr hm
  let f : ℋ (X d → ℂ) := gau r z.1
  let θ : ℋ (X d) := r • z.2
  -- Get a support volume bound. It lets us work with a crude truncation.
  obtain ⟨_, _, r', _, hc⟩ := hs.cover m
  obtain ⟨p, hp⟩ := r'.extract_vol
  have hv : K.Bd p (volume.real (tsupport u)) :=
    .of_dom ((vol_xnear r' _ hc).trans hp.bd.dom)
  -- Truncate with an aperture equal to one on this set:
  let s : ℋ (Set (X d)) := {y | K.val ^ (b-p-1) ≤ ‖f y • u y‖}
  have hs' (y : ℋ (X d)) (hy : Ev (y ∈ s)) : K.XNear (freqScale r) z.1 y := by
    obtain ⟨q, hq⟩ := (hu y).val
    change Ev (K.val ^ (b-p-1) ≤ ‖f y • u y‖) at hy
    have : K.Lo (b-p-1-q) (f y) := by dominance only [hq, hy]
    exact gau_near m this
  obtain ⟨χ, ha, he⟩ := exists_aperture m s hs'
  have ha' : K.Aperture (freqScale r) z.1 (χ * f) :=
    ha.mul m fun y _ => gau_sym K r z.1 y
  have hl : K.Lo b (Axes.test f u θ) :=
    h.mono_left (hr.mono fun hr => (window_eq hr u z.1 z.2).le)
  refine ⟨_, ha', ?_⟩
  change K.Lo b (Axes.test (χ * f) u θ)
  by_contra hn
  -- If truncation lost the signal, the discrepancy `G` would be large
  -- somewhere; by choice of threshold that point is in `s`.
  let G : ℋ (X d → E) := fun y => Axes.wave (-θ) y • (1 - χ y) • f y • u y
  have heq : Ev ((∫ y, G y) = Axes.test f u θ - Axes.test (χ * f) u θ) := by
    evt [hl.ne_zero, ha'.tester_int m hu.tame] with hn hi
    unfold Axes.test Axes.ft at hn ⊢
    rw [← integral_sub (of_not_not (fun h => hn (integral_undef h))) (hi θ)]
    simp only [G, Pi.mul_apply, sub_smul, one_smul, smul_sub, mul_smul]
  have hlo : K.Lo b (∫ y, G y) := by dominance only [hl, hn, heq]
  obtain ⟨y, hy, hlo⟩ := hlo.extract_set (tsupport u)
    (hs.compact.mono fun hc => ⟨(isClosed_tsupport _).measurableSet, hc.measure_lt_top.ne⟩)
    (fun y hy => hy.mono fun hg => subset_closure (fun hu => hg (by simp [G, hu]))) hv
  have hw : Ev (‖Axes.wave (-θ) y‖ = 1) := Ev.all (Axes.norm_wave ..)
  unfold G at hlo
  have hl : K.Lo (b-p) (f y • u y) := by dominance only [hw, hlo, (ha.sym y).val]
  have hmem : Ev (y ∈ s) := hl _ (by price only)
  obtain ⟨_, hmem, he, hy⟩ := Filter.Eventually.exists (hmem.and (he.and hy))
  exact hy (by simp [G, (he y hmem).self_of_nhds])

theorem HitBd.gaussian (h : K.HitBd (fun _ => √r) u z.1 (r • z.2) b)
    (hr : Ev (0 < r)) (hm : K.Mag a r)
    (hu : K.FieldOK u) (hs : K.SuppMod u) :
    K.Bd b (FBI.window r u z) := /-impl-/ by
  by_contra hn
  obtain ⟨_, hc, hl⟩ := not_bd_iff.mp hn
  exact hc.not_ge ((hitLo_of_gaussian hl hr hm hu hs).le h)

-- begin internal
-- Compactly supported window divided by Gaussian, in a bounded range of
-- Gaussian centers (in zoom coordinates).

private theorem ratio_aperture (m : K.Res (freqScale (d := d) r))
    (f : X d → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {c y : ℋ (X d)} (hy : Ev (‖Axes.zoom (freqScale r) c y‖ ≤ 1)) :
    K.Aperture (freqScale r) c (fun z => f (Axes.zoom (freqScale r) c z) * (gau r y z)⁻¹) := by
  let N : ℋ (Fin d → ℝ) := freqScale r
  have ha := aperture_zoom m c f hf hc
  refine ⟨fun z => ?_, fun hz => ha.near (hz.mono fun hz => left_ne_zero_of_mul hz)⟩
  by_cases hz : Ev (Axes.zoom N c z ∈ tsupport f)
  · have hc := (hc.isCompact.prod (isCompact_closedBall (0 : X d) 1)).image
      (continuous_fst.sub continuous_snd)
    have hs : K.g.Sym ⊤ (fun z => (gau r y z)⁻¹) z N 1 := by
      have hi : ContDiff ℝ ∞ fun z : X d => (bell z : ℂ)⁻¹ := by
        have hb : ContDiff ℝ ∞ (bell (d := d)) :=
          (contDiff_const.mul ((Axes.contDiff_dot _).comp (contDiff_id.prodMk contDiff_id))).exp
        exact (Complex.ofRealCLM.contDiff.comp hb).inv (fun z =>
          Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      refine (drift_zoom K N y z).smooth (fun _ _ => hi.contDiffAt)
        (.of_compact hc ?_)
      evt [hz, hy] with hz hy
      refine ⟨(Axes.zoom N c z, Axes.zoom N c y), ⟨hz, mem_closedBall_zero_iff.mpr hy⟩, ?_⟩
      funext i
      simp only [Pi.sub_apply, Axes.zoom, ← mul_sub, ← map_sub, sub_sub_sub_cancel_right]
    exact ((ha.sym z).mul hs).mono (by simp only [one_mul]; exact .refl)
  · refine Gauge.Sym.zero.congr ?_
    evt [Ev.not_iff.mpr hz] with hz
    have he := (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto
      (zoom_continuous N c).continuousAt
    exact he.mono fun z hz => mul_eq_zero_of_left hz _

private theorem gau_local (h : K.HitLo (freqScale r) u x ξ b)
    (hr : Ev (0 < r)) (hm : K.Mag a r) (hu : K.FieldOK u) (hs : K.SuppMod u) :
    ∃ c : ℋ (X d), ∀ y : ℋ (X d), Ev (y ∈ Metric.closedBall c (√r)⁻¹) →
      K.XNear (freqScale r) x y ∧
      K.HitLo (freqScale r) (fun z => gau r y z • u z) x ξ b ∧
      K.FieldOK (fun z => gau r y z • u z) ∧ K.SuppMod (fun z => gau r y z • u z) := by
  obtain ⟨f, hf, hc, hne⟩ := exists_cube_window (Fin d)
  have hne : f ≠ 0 := fun hzero => by simpa [hzero] using hne 0 (by simp)
  have m := gau_res (d := d) hr hm
  obtain ⟨c, η, hx, hξ, hl⟩ := h.window m hu.tame f hf hc hne
  refine ⟨c, fun y hy => ?_⟩
  have hy : Ev (‖Axes.zoom (freqScale r) c y‖ ≤ 1) := by
    evt [hy, hr] with hy hr
    change ‖√r • (y-c)‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy) (by positivity)).trans
      (mul_inv_cancel₀ (by positivity)).le
  have hy' : K.XNear (freqScale r) c y :=
    (xNear_iff m).mpr (.of_le (by simpa only [Real.rpow_zero]))
  refine ⟨hx.trans hy', ?_, ?_, ?_⟩
  · refine HitLo.move ⟨_, ratio_aperture m f hf hc hy, hl.congr ?_⟩ m hx.symm hξ.symm
    evt []
    unfold Axes.test
    congr 1
    funext z
    have hn : gau r y z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    rw [mul_smul, inv_smul_smul₀ hn]
    rfl
  · exact fun z => (JetMod.of_sym (gau_sym K r y z) m.mod
      (by dominance only)).csmul (hu z)
  · exact fun _ _ hz hz' => hs _ _ (hz.mono fun h => right_ne_zero_of_smul h)
      (hz'.mono fun h => right_ne_zero_of_smul h)

-- end internal

/-- Detection with Gaussian window, within tolerances. -/
theorem HitLo.gaussian (h : K.HitLo (fun _ => √r) u x ξ b)
    (hr : Ev (0 < r)) (hm : K.Mag a r)
    (hu : K.FieldOK u) (hs : K.SuppMod u) :
    ∃ z : ℋ (X d × X d), K.XNear (fun _ => √r) x z.1 ∧
      K.FNear (fun _ => √r) ξ (r • z.2) ∧ K.Lo b (FBI.window r u z) := /-impl-/ by
  obtain ⟨c, hc⟩ := gau_local h hr hm hu hs
  obtain ⟨hx, hl, hf, hs⟩ := hc c (Ev.all (Metric.mem_closedBall_self (by positivity)))
  obtain ⟨η, hn, hl⟩ := hl.ft (gau_res hr hm) hf hs
  have he : Ev (r • r⁻¹ • η = η) := hr.mono fun hr => smul_inv_smul₀ hr.ne' _
  refine ⟨(c, r⁻¹ • η), hx, fun i => ?_, hl.mono_left ?_⟩
  · refine (hn i).congr ?_
    evt [he] with he
    simp only [he]
  · evt [he, hr] with he hr
    rw [window_eq hr, he]
    exact le_rfl

-- begin internal

private theorem integral_lo_on {X : Type} [MeasureSpace X] [Nonempty X]
    {F : ℋ (X → ℝ)} {p : ℝ}
    (s : ℋ (Set X)) (h : Ev (Integrable F ∧ ∀ y, 0 ≤ F y))
    (hs : Ev (MeasurableSet s)) (hv : K.Lo p (volume.real s))
    (hb : ∀ y : ℋ X, Ev (y ∈ s) → K.Lo b (F y)) :
    K.Lo (b+p) (∫ y, F y) := by
  -- Reuse density extraction: if the integral were small, somewhere in
  -- the set the value would be too small.
  by_contra hn
  obtain ⟨c, hc, hmass⟩ := not_lo_iff.mp hn
  let g : ℋ (X → ℝ) := s.indicator (fun _ => 1)
  have hl : K.Lo p (∫ y, g y) := hv.congr (by
    evt [hs] with hs; simp only [g, integral_indicator_const _ hs, smul_eq_mul, mul_one])
  obtain ⟨y, hy, hd⟩ := hl.extract_density F h hmass
  have hy : Ev (y ∈ s) := hy.mono fun h => not_not.mp fun hn => h (Set.indicator_of_notMem hn _)
  have he : Ev (g y = 1) := hy.mono fun h => Set.indicator_of_mem h _
  dominance only [hb y hy, hd, he, hc]

omit [FiniteDimensional ℂ E] in
private theorem window_cont (r : ℝ) {u : X d → E} (hu : Continuous u)
    (hc : HasCompactSupport u) : Continuous (FBI.window r u) := by
  have h : Continuous (Function.uncurry (fun z y => FBI.kernel r z y • u y)) := by
    unfold Function.uncurry FBI.kernel dotProduct
    fun_prop
  refine (continuous_parametric_integral_of_continuous (μ := volume) h hc).congr fun z =>
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)
  rw [image_eq_zero_of_notMem_tsupport hy, smul_zero]

-- end internal

/-- Energy lower bound on any bounded measurable set containing the resolution
class in position and normalized frequency. -/
theorem HitLo.gaussian_mass (h : K.HitLo (fun _ => √r) u x ξ b)
    (hr : Ev (0 < r)) (hm : K.Mag a r)
    (hu : K.FieldOK u) (hs : K.SuppMod u)
    {D : ℋ (Set (X d × X d))} (hD : Ev (MeasurableSet D)) (hb : Ev (Bornology.IsBounded D))
    (hi : ∀ z : ℋ (X d × X d), K.XNear (fun _ => √r) x z.1 →
      K.FNear (fun _ => √r) ξ (r • z.2) → Ev (z ∈ D)) :
    K.Lo (2*b - d*a) (∫ z in D, ‖FBI.window r u z‖^2) := /-impl-/ by
  obtain ⟨c, hc⟩ := gau_local h hr hm hu hs
  have m := gau_res (d := d) hr hm
  obtain ⟨p, hp⟩ := m.extract_vol
  let s : ℋ (Set (X d)) := Metric.closedBall c (√r)⁻¹
  have he : Ev (volume.real s = 2^d * Axes.vol (freqScale (d := d) r)) := by
    evt []
    have h0 : 0 ≤ (√r)⁻¹ := by positivity
    rw [Measure.real, Real.volume_pi_closedBall _ h0, ENNReal.toReal_ofReal (by positivity)]
    simp [Axes.vol, freqScale, abs_of_nonneg (Real.sqrt_nonneg r), mul_pow, inv_pow]
  have hv : K.Lo p (volume.real s) := by dominance only [hp, he]
  let F : ℋ (X d × X d → ℝ) := D.indicator (fun z => ‖FBI.window r u z‖^2)
  let G : ℋ (X d → ℝ) := fun y => ∫ θ, F (y, θ)
  have hf : Ev (Integrable F (volume.prod volume)) := by
    evt [hD, hb, hu.smooth 0, hs.compact] with hD hb hu hs
    have hw := window_cont r hu.continuous hs
    exact (integrable_indicator_iff hD).mpr
      (((hw.norm.pow 2).continuousOn.integrableOn_compact
        hb.isCompact_closure).mono_set subset_closure)
  -- On each slice of interest, insert the frequency scaling Jacobian.
  have hslice (y : ℋ (X d)) (hy : Ev (y ∈ s)) : K.Lo (2*b - d*a - p) (G y) := by
    obtain ⟨hxy, hl, hw, hs⟩ := hc y hy
    let S : ℋ (Set (X d)) := {η | (y, r⁻¹ • η) ∈ D}
    have hS (η : ℋ (X d)) (hn : K.FNear (freqScale r) ξ η) : Ev (η ∈ S) := by
      refine hi (y, r⁻¹ • η) hxy (fun i => (hn i).congr ?_)
      evt [hr] with hr
      simp only [smul_inv_smul₀ hr.ne']
    let g : ℋ (X d → ℝ) := fun η => ‖Axes.test (gau r y) u η‖^2
    have hSm : Ev (MeasurableSet S) := hD.mono fun hD => hD.preimage (by fun_prop)
    have hlo : K.Lo (2*b-p) (∫ η in S, g η) := hl.ft_energy m hw hs hp S hSm hS
    have he : Ev ((∫ η in S, g η) = r^d * G y) := by
      evt [hr, hSm] with hr hm'
      have e := volume.integral_comp_inv_smul_of_nonneg (fun θ => F (y, θ)) hr.le
      rw [show Module.finrank ℝ (X d) = d by simp [X], smul_eq_mul] at e
      unfold G
      rw [← integral_indicator hm', ← e]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      simpa only [F, Function.comp_def, window_eq hr, smul_inv_smul₀ hr.ne'] using!
        Set.indicator_comp_right (fun η => (y, r⁻¹ • η)) (x := η) (s := D)
          (g := fun z => ‖FBI.window r u z‖^2)
    dominance only [hm, he, hlo]
  -- Put back the spatial volume.
  have hlo : K.Lo (2*b - d*a - p + p) (∫ y, G y) := by
    refine integral_lo_on s ?_ ?_ hv hslice
    · evt [hf] with hf
      exact ⟨hf.integral_prod_left, fun y => integral_nonneg fun θ =>
        Set.indicator_nonneg (fun _ _ => sq_nonneg _) _⟩
    · exact Ev.all Metric.isClosed_closedBall.measurableSet
  rw [sub_add_cancel] at hlo
  refine hlo.congr ?_
  evt [hf, hD] with hf hd
  rw [← integral_indicator hd]
  exact (integral_prod F hf).symm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
