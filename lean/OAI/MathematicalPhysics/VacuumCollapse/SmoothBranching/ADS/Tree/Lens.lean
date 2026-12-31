module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.FGCovariance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIBulkIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIDistFlow

/-!
# Plane-wave packets and the wall exchange formula

We use waves of TT polarization (with possibly complex radial momentum).
This file builds the basic packet API, including wall jets and the free
equation.

In particular, for spacelike frequencies the probe is the decaying wave.
Its cubic jet carries precisely the response multiplier; this is also the
only part of wall frequency space contributing to the exchange formula.
We compactify the probe by showing it's rapidly decaying (with a cutoff
on the nonphysical side).

For timelike frequencies and the external legs we use standing waves,
with momentum parametrized spinorially. We give both the odd and even
combinations, reusing a single-chirality building block (`solo`) with
fixed choice of radial sign and fixed polarization convention. The
odd combination, with an amplitude factor involving radial momentum,
reproduces the external-leg packets and gives matching with the corner
polarization. The even combination probes the timelike TT contribution
(its corner vanishes). These results depend on the `Polishing` lemma
provided separately (regularity through the horizon).

Finally we extend the wall exchange formula across grazing by an
elementary cutoff argument; see the second part of the file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Lens

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Function Filter Set MeasureTheory Matrix
open Plane Ward RSec
open scoped Matrix.Norms.Elementwise ContDiff Real Topology ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastComplex CartVolume

sb_fix_matrix

/-! ## Wave profile -/

open _root_.Complex (I)

def head (b : ℂ) (u : ℝ) := Complex.exp ((I * b) * u)

def shape (b : ℂ) (u : ℝ) := head b u * (1 - (I * b) * u)

theorem wave_pt (k : V 3) (b : ℂ) (a : CM 3) (u Y) :
    wave (k, b, a) (pt u Y) =
      (cis (k ⬝ᵥ Y) * shape b u) • embed a := by
  change (Complex.exp (I * ((k ⬝ᵥ Y : ℝ) : ℂ) + b * (I * u)) * (1 - b * (I * u))) • _ = _
  rw [Complex.exp_add, ← mul_assoc b, mul_comm b, mul_assoc]
  rfl

section
open Cal
variable (b : ℂ)

theorem head_d (u : ℝ) : HasDerivAt (head b) (head b u * (I * b)) u := by
  have h := (((hasDerivAt_id' u).ofReal_comp).const_mul (I * b)).cexp
  simp at h
  exact h

theorem shape_d :
    Cal.dot (shape b) = fun u => u • (head b u * b ^ 2) := by
  funext u
  rw [dot_real]
  unfold shape
  have h := (head_d b u).mul
    ((((hasDerivAt_id' u).ofReal_comp).const_mul (I * b)).const_sub 1)
  refine h.deriv.trans ?_
  rw [Complex.real_smul, Complex.ofReal_one]
  linear_combination - (u : ℂ) * head b u * b ^ 2 * Complex.I_sq

theorem nice_head : niceAt (head b) 0 :=
  niceAt_real.mpr (.of_contDiff (contDiff_const.mul lin_cast.contDiff).cexp)

theorem nice_shape : niceAt (shape b) 0 :=
  (nice_head b).mul (niceAt_real.mpr
    (.of_contDiff (contDiff_const.sub (contDiff_const.mul lin_cast.contDiff))))

end

def scroll (b : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => b ^ 2 / 2
  | _ + 3 => I * b ^ 3 / 3

open Cal in
theorem shape_jet (b) {n : ℕ} (hn : n ≤ 3) : coeff n (shape b) 0 = scroll b n := by
  have h := (nice_head b).mul (niceAt.const (b ^ 2))
  interval_cases n
  · simp [scroll, coeff_zero, shape, head]
  · rw [coeff_succ, shape_d, coeff_zero, zero_smul, zero_div, scroll]
  · rw [coeff_succ, shape_d, coeff_succ_id_smul h, coeff_zero, scroll]
    norm_num [head]
  · rw [coeff_succ, shape_d, coeff_succ_id_smul h, zero_smul, zero_add,
      coeff_mul_const (nice_head b), coeff_succ, coeff_zero, dot_real, (head_d b 0).deriv,
      scroll]
    simp [head]
    ring

open Cal in
theorem wave_jet (k b a) (Y) {n : ℕ} (hn : n ≤ 3) :
    jet n (wave (k, b, a)) Y = embed ((cis (k ⬝ᵥ Y) * scroll b n) • a) := by
  ext i j
  simp only [jet, coeffM, of_apply, wave_pt, embed_smul, Matrix.smul_apply, smul_eq_mul]
  rw [coeff_mul_const ((niceAt.const _).mul (nice_shape b)), coeff_const_mul _ (nice_shape b),
    shape_jet b hn]

/-! ## Superposition -/

section
open Cal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasureSpace E] [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]

theorem mixed_coeff {f : E → ℝ → ℂ} (hf : WaveIntegral f) (n : ℕ) :
    Mixed volume (coeff n (fun u => ∫ p, f p u) 0) (fun p => coeff n (f p) 0) := by
  induction n generalizing f with
  | zero => simp only [coeff_zero]; exact hf.mixed volume 0
  | succ n ih =>
    have he : Cal.dot (fun u => ∫ p, f p u) = fun u => ∫ p, deriv (f p) u := by
      rw [dot_real]
      exact funext fun u => hf.fderiv_apply volume u 1
    simp only [coeff_succ, he, dot_real, div_eq_inv_mul]
    exact (ih (hf.diff_apply 1)).smul _

theorem mixed_coeffM {f : E → ℝ → CM 4} (hf : WaveIntegral f) (n : ℕ) :
    Mixed volume (coeffM n (fun u => ∫ p, f p u) 0) (fun p => coeffM n (f p) 0) := by
  refine Mixed.pi fun i => Mixed.pi fun j => ?_
  let L := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  change Mixed _ (coeff n (fun u => L (∫ p, f p u)) _) _
  simp_rw [← L.integral_comp_comm (hf.integrable volume _)]
  exact mixed_coeff (hf.post L) _

theorem mixed_jet {f : E → Field4} (hf : WaveIntegral f) (n : ℕ) (Y : V 3) :
    Mixed volume (jet n (fun X => ∫ p, f p X) Y) (fun p => jet n (f p) Y) :=
  mixed_coeffM (hf.pre (g := fun u => pt u Y)
    (lin_pt.contDiff.comp₂ contDiff_id contDiff_const)) _

theorem dS_integral {f : E → Field4} (hf : WaveIntegral f) (X : V 4) :
    WAction.dS r 1 Plane.bg (fun Z => ∫ p, f p Z) X =
      ∫ p, WAction.dS r 1 Plane.bg (f p) X := by
  have h := WAction.Raw.dT_linear .den (WAction.data r 1 Plane.bg X)
  have hh := Lin.of_linear ((IsLinearMap.mk' _ h).restrictScalars ℝ)
  exact hf.dT volume _ _ _ _ _ hh

end

def Vac (h : Field4) := ∀ X, WAction.dS r 1 Plane.bg h X = 0

theorem Vac.zero : Vac 0 :=
  fun _ => (WAction.dT_slot ..).zero

theorem Vac.add {h k} (vh : Vac h) (vk : Vac k) (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k) :
    Vac (h + k) := by
  intro X
  rw [WAction.dS, (WAction.dT_slot ..).add (Cal.niceM_real.mpr (.of_contDiff hh))
    (Cal.niceM_real.mpr (.of_contDiff hk)), ← WAction.dS, ← WAction.dS, vh X, vk X, add_zero]

def window : CM 4 →L[ℝ] CM 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => a.submatrix Fin.succ Fin.succ
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Score (k : E → V 3) (b : E → ℂ) (a : E → CM 3) : Prop where
  smooth_k : ContDiff ℝ ∞ k
  smooth_b : ContDiff ℝ ∞ b
  test : Test univ a
  good : ∀ p, a p ≠ 0 → GoodLeg (k p, b p, a p)

variable {k : E → V 3} {b : E → ℂ} {a : E → CM 3}

theorem wave_zero (k b) : wave (k, b, (0 : CM 3)) = 0 := by
  funext X
  simp [wave, Leg.A]

theorem Score.waves (hs : Score k b a) :
    WaveIntegral (fun p => wave (k p, b p, a p)) :=
  ⟨smooth_uncurry_comp (f := wave) smooth_wave
    ((hs.smooth_k.prodMk (hs.smooth_b.prodMk hs.test.smooth)).comp contDiff_fst) contDiff_snd,
    tsupport a, hs.test.compact,
    fun p hp => by rw [hs.test.on_tsupport.out hp, wave_zero]⟩

theorem Score.trace (hs : Score k b a) (p) : tr (a p) = 0 := by
  by_cases hp : a p = 0
  · rw [hp, tr_zero]
  exact (hs.good p hp).tt.tf

variable [MeasureSpace E]

def chord (k : E → V 3) (b : E → ℂ) (a : E → CM 3) : Field4 :=
  fun X => ∫ p, wave (k p, b p, a p) X

def leaf (k : E → V 3) (b : E → ℂ) (a : E → CM 3) (n : ℕ) (Y : V 3) :=
  ∫ p, (cis (k p ⬝ᵥ Y) * scroll (b p) n) • a p

variable [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]

theorem mixed_embed {f : E → CM 3} {x : CM 4} (hm : Mixed volume x (fun p => embed (f p))) :
    x = embed (∫ p, f p) ∧ Mixed volume (∫ p, f p) f := by
  have h : Mixed volume (window x) f := hm.post window
  rw [← h.eq]
  exact ⟨hm.eq.trans (h.lin lin_embed).eq.symm, h⟩

namespace Score

theorem smooth (hs : Score k b a) : ContDiff ℝ ∞ (chord k b a) :=
  hs.waves.contDiff volume

theorem symm (hs : Score k b a) (X) : (chord k b a X).IsSymm := by
  have h := hs.waves.mixed volume X
  let L := (transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℂ).toLinearMap.toContinuousLinearMap
  refine (h.post L).eq.trans (integral_congr_ae (.of_forall (fun p => ?_)))
  change (wave (k p, b p, a p) X)ᵀ = _
  by_cases hp : a p = 0
  · simp [hp, wave_zero]
  exact wave_symm (hs.good p hp) _

theorem vac [AlgAPI] (hs : Score k b a) : Vac (chord k b a) := by
  intro X
  have h (p) : WAction.dS r 1 Plane.bg (wave (k p, b p, a p)) X = 0 := by
    by_cases hp : a p = 0
    · rw [hp, wave_zero]; exact Vac.zero _
    exact AlgAPI.wave_eq (hs.good p hp) X
  unfold chord
  rw [dS_integral hs.waves, funext h, integral_zero]

theorem pt_eq (hs : Score k b a) (u Y) :
    chord k b a (pt u Y) = embed (∫ p, (cis (k p ⬝ᵥ Y) * shape (b p) u) • a p) := by
  have h : Mixed volume (chord k b a (pt u Y)) (fun p => wave (k p, b p, a p) (pt u Y)) :=
    hs.waves.mixed volume _
  simp_rw [wave_pt, ← embed_smul] at h
  exact (mixed_embed h).1

theorem jets (hs : Score k b a) {n} (hn : n ≤ 3) (Y) :
    jet n (chord k b a) Y = embed (leaf k b a n Y) ∧
      Mixed volume (leaf k b a n Y) (fun p => (cis (k p ⬝ᵥ Y) * scroll (b p) n) • a p) := by
  have h := mixed_jet hs.waves n Y
  simp_rw [wave_jet _ _ _ _ hn] at h
  exact mixed_embed h

theorem jet_one (hs : Score k b a) (Y) : jet 1 (chord k b a) Y = 0 := by
  rw [(hs.jets (by decide : 1 ≤ 3) Y).1]
  simp [leaf, scroll]

theorem leaf_tf (hs : Score k b a) {n} (hn : n ≤ 3) (Y) :
    tr (leaf k b a n Y) = 0 := by
  have h := ((hs.jets hn Y).2.post (trL.restrictScalars ℝ)).eq
  simpa [tr_smul, hs.trace] using h

end Score
end

/-! ## Spacelike frequencies -/

namespace Decay

def tail (x : ℝ) := Real.smoothTransition (x + 2) * Real.exp (-x)

theorem tail_eq {x} (h : -1 ≤ x) : tail x = Real.exp (-x) := by
  rw [tail, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem smooth_tail : ContDiff ℝ ∞ tail :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul contDiff_id.neg.exp

theorem rapid_tail : Rapid tail := by
  refine rapid_of_schwartz ⟨tail, smooth_tail, fun k n => ?_⟩
  have hc := (continuous_id.norm.pow k).mul (smooth_tail.continuous_iteratedDeriv
    (m := n) (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).norm
  obtain ⟨C, hc⟩ := (isCompact_Icc (a := -2) (b := 0)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C k.factorial, fun x => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rcases lt_or_ge x (-2) with h|h
  · have he : tail =ᶠ[𝓝 x] 0 := by
      filter_upwards [ge_mem_nhds h] with y hy
      rw [tail, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, Pi.zero_apply]
    rw [he.iteratedDeriv_eq]
    exact le_max_of_le_right (by simp)
  rcases le_total x 0 with hx|hx
  · exact le_max_of_le_left ((le_abs_self _).trans (hc x ⟨h, hx⟩))
  have he : tail =ᶠ[𝓝 x] fun y => Real.exp (-y) :=
    (eventually_ge_nhds (show -1 < x by linarith)).mono fun _ => tail_eq
  apply le_max_of_le_right
  have hh (m) : iteratedDeriv m Real.exp = Real.exp := by
    induction m with
    | zero => rw [iteratedDeriv_zero]
    | succ m ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
  rw [Real.norm_of_nonneg hx, he.iteratedDeriv_eq, iteratedDeriv_comp_neg, hh, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), mul_comm, ← div_le_iff₀ (by positivity)]
  exact Real.pow_div_factorial_le_exp x hx k

def slope (x : ℝ) : ℂ := ↑(tail x * (1 + x))

theorem slope_eq {u s} (h : -1 ≤ u * s) :
    slope (u * s) = shape (I * s) u := by
  rw [shape, head, ← mul_assoc, Complex.I_mul_I, neg_one_mul, slope, tail_eq h]
  push_cast
  rw [neg_mul, mul_comm (s : ℂ), sub_neg_eq_add]

theorem rapid_slope [SchAPI] : Rapid slope :=
  (rapid_tail.mul_temp ((HasTemperateGrowth.const _).add .id)).post Complex.ofRealCLM

/-- A global smooth substitute for the square root, bounded above and below. -/
structure Speed (v : V 3 → ℝ) : Prop where
  temp : HasTemperateGrowth v
  pos (p) : 0 < v p
  bound : ∃ C, 0 < C ∧ ∀ p, v p ≤ C ∧ (v p)⁻¹ ≤ C

theorem speed {K : Set (V 3)} (hk : IsCompact K) (hs : K ⊆ space) :
    ∃ v, Speed v ∧ ∀ p ∈ K, v p = √(minkSq p) := by
  obtain ⟨χ, hc, hb, he⟩ := test_cutoff hk isOpen_space hs
  let v := fun p => 1 + χ p * (√(minkSq p) - 1)
  have hp (p) : 0 < v p := by
    by_cases hz : χ p = 0
    · simp [v, hz]
    have hq := Real.sqrt_pos.mpr (hc.sub (subset_tsupport _ hz))
    unfold v
    nlinarith [(hb p).2, lt_of_le_of_ne (hb p).1 (Ne.symm hz)]
  have ht : HasTemperateGrowth v := by
    refine (HasTemperateGrowth.const _).add (test_rapid (hc.smul_right ?_)).hasTemperateGrowth
    exact fun _ h => (smooth_minkSq.contDiffAt.sqrt (space_clear h)).sub contDiffAt_const
  refine ⟨v, ⟨ht, hp, ?_⟩, fun p h => by simp [v, (he p h).eq_of_nhds]⟩
  have hv := ht.1.continuous
  obtain ⟨C, hC⟩ := (show IsCompact (tsupport χ) from hc.compact).exists_bound_of_continuousOn
    (hv.max (hv.inv₀ (fun _ => (hp _).ne'))).continuousOn
  refine ⟨max 1 C, by positivity, fun p => ?_⟩
  rw [← max_le_iff]
  by_cases hm : p ∈ tsupport χ
  · exact le_max_of_le_right ((le_abs_self _).trans (hC p hm))
  · simp [v, hc.on_tsupport.out hm]

def sweep (v : V 3 → ℝ) (x : ℝ × V 3) :=
  (x.1 * v x.2, x.2)

variable {v : V 3 → ℝ}

theorem temp_sweep (hv : Speed v) : HasTemperateGrowth (sweep v) := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ (V 3)).hasTemperateGrowth
  have h2 := (ContinuousLinearMap.snd ℝ ℝ (V 3)).hasTemperateGrowth
  have h3 := ((ContinuousLinearMap.inl ℝ ℝ (V 3)).hasTemperateGrowth.comp
    (h1.mul (hv.temp.comp h2))).add
    ((ContinuousLinearMap.inr ℝ ℝ (V 3)).hasTemperateGrowth.comp h2)
  convert h3 using 1
  funext x; simp [sweep]

theorem sweep_grows (hv : Speed v) :
    ∃ (k : ℕ) (C : ℝ), ∀ x, ‖x‖ ≤ C * (1 + ‖sweep v x‖) ^ k := by
  obtain ⟨C, hc, hb⟩ := hv.bound
  refine ⟨1, max C 1, fun x => ?_⟩
  rw [pow_one, Prod.norm_def]
  have hr : ‖x.1‖ = (v x.2)⁻¹ * ‖(sweep v x).1‖ := by
    simp only [sweep, norm_mul, Real.norm_of_nonneg (hv.pos _).le]
    rw [mul_comm _ (v _), inv_mul_cancel_left₀ (hv.pos _).ne']
  have he : ‖x.2‖ = 1 * ‖(sweep v x).2‖ := (one_mul _).symm
  apply max_le
  · rw [hr]
    gcongr
    · exact le_max_of_le_left (hb _).2
    · exact (norm_fst_le _).trans (by simp)
  · rw [he]
    gcongr
    · exact le_max_right ..
    · exact (norm_snd_le _).trans (by simp)

def taper (v : V 3 → ℝ) (a : V 3 → CM 3) (z : ℝ × V 3) :=
  slope (z.1 * v z.2) • a z.2

def halfFT (f : ℝ × V 3 → CM 3) (z : ℝ × V 3) :=
  fWall (fun p => f (z.1, p)) z.2

def windowed (v : V 3 → ℝ) (a : V 3 → CM 3) (X : V 4) :=
  embed (halfFT (taper v a) (r X, y X))

def radial (v : V 3 → ℝ) (p : V 3) := I * v p

variable {a : V 3 → CM 3}

section
variable [SchAPI]

theorem rapid_taper (hv : Speed v) (ha : Rapid a) : Rapid (taper v a) := by
  rw [rapid_matrix]
  intro i j
  exact (rapOp_comp (temp_sweep hv) (sweep_grows hv)).rapid
    (rapid_slope.tensor_mul (rapid_matrix.mp ha i j))

theorem rapid_halfFT {f : ℝ × V 3 → CM 3} (hf : Rapid f) : Rapid (halfFT f) := by
  rw [rapid_matrix]
  intro i j
  simp only [halfFT, fWall_entry (hf.slice _), fft_eq]
  exact (rapOp_iSFT.innerOp.rapid (rapid_matrix.mp hf i j)).smul cab

theorem rapid_window (hv : Speed v) (ha : Rapid a) : Rapid (windowed v a) :=
  ((rapid_halfFT (rapid_taper hv ha)).comp_inj ry_injective).post lin_embed.clm

theorem symm_window (hv : Speed v) (ha : Rapid a) (hs : ∀ p, (a p).IsSymm)
    (X) : (windowed v a X).IsSymm := by
  refine embed_symm (.ext fun i j => ?_)
  rw [halfFT, fWall_entry ((rapid_taper hv ha).slice _),
    fWall_entry ((rapid_taper hv ha).slice _)]
  simp only [taper, Matrix.smul_apply, (hs _).apply j i]

end

theorem window_eq (hv : Speed v) (ha : Score id (radial v) a)
    {X} (hx : 0 ≤ r X) :
    windowed v a =ᶠ[𝓝 X] chord id (radial v) a := by
  obtain ⟨C, hc, hb⟩ := hv.bound
  have hr : Continuous (fun x => r x * C) :=
    (continuous_apply (0 : Fin 4)).mul continuous_const
  have hj : -1 < r X * C := neg_one_lt_zero.trans_le (mul_nonneg hx hc.le)
  filter_upwards [hr.continuousAt.eventually (le_mem_nhds hj)] with Z hz
  have h (p) : -1 ≤ r Z * v p := by
    rcases le_total 0 (r Z) with h|h
    · exact neg_one_lt_zero.le.trans (mul_nonneg h (hv.pos _).le)
    · exact le_trans hz (mul_le_mul_of_nonpos_left (hb _).1 h)
  rw [← pt_r_y Z, ha.pt_eq, windowed, r_pt, y_pt]
  simp only [halfFT, fWall, taper, slope_eq (h _), smul_smul, radial, id_eq]

theorem window_jet (hv : Speed v) (ha : Score id (radial v) a) (n Y) :
    jet n (windowed v a) Y = jet n (chord id (radial v) a) Y := by
  have hc : Continuous (fun u => pt u Y) :=
    (lin_pt.contDiff (n := ∞)).continuous.comp (continuous_id.prodMk continuous_const)
  refine (Cal.coeffM_congr (nice_radial ha.smooth _) ?_ n).symm
  rw [Cal.hoodAt_real]
  exact (hc.tendsto 0).eventually (window_eq hv ha (by simp)).symm

theorem probe_decay [Dia.API] [Collar.Theory] [WAction.Theory] [GreenTheory] [SchAPI] [AlgAPI]
    (hv : Speed v) (ha : Score id (radial v) a) {c} (hc : Rapid c)
    (he : ∀ p, scroll (radial v p) 3 • a p = c p) :
    Probe a c := by
  have hr := test_rapid ha.test
  have hs (p) : (a p).IsSymm := by
    by_cases hp : a p = 0
    · rw [hp]; exact isSymm_zero
    exact (ha.good p hp).tt.symm
  obtain ⟨H, hh⟩ := wrap (rapid_window hv hr) (symm_window hv hr hs)
  have hf : Free H := by
    refine hh.free fun X hx => ?_
    rw [WAction.dS, (WAction.dT_slot ..).congr (hh.nice _) (window_eq hv ha
      (show 0 < r X from hx).le)]
    exact ha.vac X
  have jets (n) (hn : n ≤ 3) (Y) :=
    (window_jet hv ha n Y).trans (ha.jets hn Y).1
  have h0 (Y) : windowed v a (pt 0 Y) = embed (fWall a Y) := by
    simpa [leaf, scroll, fWall, jet_zero] using jets 0 (by decide) Y
  obtain ⟨hg, ht⟩ := hh.gentle_jet h0
    (fun Y => (window_jet hv ha 1 Y).trans (ha.jet_one Y))
    (jets 2 (by decide)) (jets 3 le_rfl) (ha.leaf_tf le_rfl)
  refine probe_of_solution hr hc hg hh.deckEven hf (hh.wallOf_of h0) ?_
  rw [crest_eq ht]
  funext Y
  simp only [leaf, ← smul_smul, he, fWall, id_eq]

end Decay

open Decay in
theorem readsOn_space [Dia.API] [Collar.Theory] [WAction.Theory] [GreenTheory] [SchAPI] [AlgAPI] :
    ReadsOn space := by
  intro a ha hs
  apply returns_projected (ha.mono space_clear) hs
  obtain ⟨v, hv, he⟩ := speed ha.compact ha.sub
  have hd : ContDiff ℝ ∞ (Decay.radial v) := contDiff_const.mul (lin_cast.contDiff.comp hv.temp.1)
  have ht := test_projected ha (fun _ h => space_clear h)
  have hz {p} (hp : p ∉ tsupport a) : projected a p = 0 := by
    rw [projected, ha.on_tsupport.out hp, transverse_zero]
  have hsc : Score id (Decay.radial v) (projected a) := by
    refine ⟨contDiff_id, hd, ht.univ, fun p hp => ?_⟩
    have hm : p ∈ tsupport a := of_not_not fun hn => hp (hz hn)
    have h : 0 < minkSq p := ha.sub hm
    refine ⟨transverse_tt h.ne' (hs p), ?_⟩
    simp [Leg.k, Leg.b, Decay.radial, he p hm, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt h.le]
  have h3 (p) : scroll (Decay.radial v p) 3 • projected a p = reply a p := by
    by_cases hm : p ∈ tsupport a
    · rw [reply, response, scroll, Decay.radial, he p hm, projected, smul_smul,
        mul_pow, ← mul_assoc, ← pow_succ', Complex.I_pow_four, one_mul, div_eq_inv_mul]
    · simp [hz hm, reply, ha.on_tsupport.out hm]
  refine probe_decay hv hsc ?_ h3
  rw [← funext h3]
  exact test_rapid (ht.smul_left fun _ _ =>
    ((contDiff_const.mul (hd.pow 3)).div_const _).contDiffAt)

/-! ## Chiral packets -/

namespace Chiral

def note (o : Bool) (z : V 4) := negate o (tang z)

def bass (r : Bool) (z : V 4) := negate r (rad z)

def high (r : Bool) (z : V 4) : ℂ := bass r z

def polarize (a : GravOsc) (z : V 4) : CM 3 := a z • zsq z

def solo (o r : Bool) (a : GravOsc) := chord (note o) (high r) (polarize a)

def pm (odd : Bool) : ℂ := negate odd 1

def duet (odd o : Bool) (a : GravOsc) : Field4 :=
  solo o false a + pm odd • solo o true a

theorem smooth_note (o) : ContDiff ℝ ∞ (note o) :=
  (lin_negate o).contDiff.comp qua_tang.contDiff

theorem smooth_bass (r) : ContDiff ℝ ∞ (bass r) :=
  (lin_negate r).contDiff.comp qua_rad.contDiff

theorem smooth_high (r) : ContDiff ℝ ∞ (high r) := lin_cast.contDiff.comp (smooth_bass r)

theorem high_true (z) : high true z = -high false z := Complex.ofReal_neg _

theorem null (o r z) : (minkSq (note o z) : ℂ) + high r z ^ 2 = 0 := by
  have hn (p) : minkSq (-p) = minkSq p := by
    rw [minkSq, minkSq, (bil_mink.left _).map_neg, (bil_mink.right _).map_neg, neg_neg]
  cases o <;> cases r <;> simp [note, hn, high, bass, minkSq_tang]

theorem tt (o z) : TT (note o z) (zsq z) := by
  cases o
  · exact tt_zsq z
  · exact (tt_zsq z).neg_k

def verse (o : Bool) (a : GravOsc) (Y : V 3) :=
  ∫ z, (a z * cis (note o z ⬝ᵥ Y)) • zsq z

variable {a : GravOsc}

theorem score (ha : Test univ a) (o r) : Score (note o) (high r) (polarize a) :=
  ⟨smooth_note o, smooth_high r, ha.smul_right (fun _ _ => smooth_zsq.contDiffAt),
    fun z _ => ⟨(tt o z).smul _, null ..⟩⟩

theorem solo_edge (ha : Test univ a) (o r Y) :
    solo o r a (pt 0 Y) = embed (verse o a Y) := by
  rw [solo, (score ha o r).pt_eq]
  simp [polarize, verse, shape, head, smul_smul, mul_comm _ (cis _)]

theorem solo_tilt (ha : Test univ a) (o r X) :
    tilt Dia.radial (solo o r a X) = solo o r a X := by
  rw [solo, ← pt_r_y X, (score ha ..).pt_eq, tilt_radial_embed]

theorem solo_flip (ha : Test univ a) (o X) :
    solo o false a (flipR X) = solo o true a X := by
  rw [solo, solo, flipR, (score ha ..).pt_eq]
  conv_rhs => rw [← pt_r_y X, (score ha ..).pt_eq]
  simp only [shape, head, high_true, Complex.ofReal_neg, mul_neg, neg_mul]

theorem smooth_duet (ha : Test univ a) (p o) : ContDiff ℝ ∞ (duet p o a) :=
  (score ha ..).smooth.add (contDiff_const.smul (score ha ..).smooth)

theorem symm_duet (ha : Test univ a) (p o X) : (duet p o a X).IsSymm :=
  ((score ha ..).symm X).add (((score ha o true).symm X).smul (pm p))

theorem duet_tilt (ha : Test univ a) (p o X) :
    tilt Dia.radial (duet p o a X) = duet p o a X := by
  simp only [duet, Pi.add_apply, Pi.smul_apply, (lin_tilt _).map_add, tilt_smul, solo_tilt ha]

theorem duet_flip (ha : Test univ a) (p o X) :
    duet p o a X = pm p • duet p o a (flipR X) := by
  have hf : flipR (flipR X) = X := by simp [flipR]
  rw [duet, Pi.add_apply, Pi.smul_apply, Pi.add_apply, Pi.smul_apply,
    solo_flip ha, ← solo_flip ha _ (flipR X), hf, smul_add,
    smul_smul, show pm p * pm p = 1 by cases p <;> simp [pm], one_smul, add_comm]

theorem vac_duet [AlgAPI] (ha : Test univ a) (p o) : Vac (duet p o a) := by
  have h := (score ha o true).smooth
  refine (score ha o false).vac.add ?_ (score ha ..).smooth (contDiff_const.smul h)
  intro X
  rw [WAction.dS, solo, (WAction.dT_slot ..).smul _ (Cal.niceM_real.mpr (.of_contDiff h)),
    ← WAction.dS, (score ha o true).vac, smul_zero]

theorem odd_eq (ha : Test univ a) (o) :
    duet true o a = mirrorGap (solo o false a) := by
  funext X
  simp [duet, pm, mirrorGap, solo_flip ha, solo_tilt ha, sub_eq_add_neg]

/-- Extension through the horizon in the unturned frame. -/
def Polished (h : Field4) : Prop :=
  ∃ H : TDisk, ContDiff ℝ ∞ H ∧ ∀ x, Dia.dscale x ≠ 0 →
    H x = tilt (rotor * Dia.dlor x) (h (rotor *ᵥ Dia.dcoord x))

def Polishing : Prop :=
  ∀ ⦃a⦄, Test univ a → ∀ o r, Polished (solo o r a)

theorem Polishing.duet_link (hp : Polishing) (ha : Test univ a) (p o) :
    ∃ H, Linked p (duet p o a) H := by
  obtain ⟨F, hf, ef⟩ := hp ha o false
  obtain ⟨G, hg, eg⟩ := hp ha o true
  refine ⟨_, smooth_duet ha .., symm_duet ha p o, hf.add
    ((contDiff_const (c := pm p)).smul hg), fun x hx => ?_⟩
  change F x + pm p • G x = _
  rw [ef x hx, eg x hx, ← tilt_smul, ← (lin_tilt _).map_add]
  change tilt _ (duet p o a _) = _
  rw [sign, frame, coord, negate_tilt]
  cases lap x
  · rw [Bool.and_false, negate_false, one_smul]; rfl
  · have e : turn true = Dia.radial * rotor := (radial_mul_turn false).symm
    rw [Bool.and_true, e, mul_assoc, ← mulVec_mulVec, radial_mul, ← tilt_tilt (J := Dia.radial),
      duet_tilt ha, ← tilt_smul]
    exact congrArg _ (duet_flip ha p o _)

theorem Polishing.probe [Dia.API] [Collar.Theory] [WAction.Theory] [GreenTheory] [SchAPI] [AlgAPI]
    (hp : Polishing) (ha : Test univ a) (o) {b} (hb : Rapid b)
    (he : ∀ Y, (2 : ℂ) • verse o a Y = fWall b Y) : Probe b 0 := by
  obtain ⟨H, hh⟩ := hp.duet_link ha false o
  obtain ⟨hg, hc⟩ := hh.gentle_even fun Y => .of_forall fun u => by
    constructor
    · simpa [pm, flipR] using duet_flip ha false o (pt (-u) Y)
    · intro i
      simp only [duet, Pi.add_apply, Pi.smul_apply, solo, (score ha ..).pt_eq,
        Matrix.add_apply, Matrix.smul_apply, embed_zero_left, smul_zero, add_zero]
  refine probe_of_zero hb hg hh.deckEven (hh.free (fun X _ => vac_duet ha _ _ X))
    (hh.wallOf_of fun Y => ?_) hc
  rw [duet, Pi.add_apply, Pi.smul_apply, solo_edge ha, solo_edge ha, pm,
    negate_false, one_smul, ← he, embed_smul, two_smul]

/-! ## The external legs -/

def live : Set (V 4) := {z | rad z ≠ 0}

def swell (o : Bool) (a : GravOsc) (z : V 4) :=
  amp o a (mirror o z)

def boost (o : Bool) (a : GravOsc) (z : V 4) :=
  ((high false z) ^ 3)⁻¹ * swell o a z

theorem high_ne {z} (hz : z ∈ live) : high false z ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hz

theorem test_mirror {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} (hf : Test live f) (o) :
    Test live (f ∘ mirror o) := by
  refine (hf.pre (ortho_mirror o).equiv).mono fun z hz => ?_
  change rad (mirror o z) ≠ 0 at hz
  rwa [← abs_ne_zero, abs_rad_mirror, abs_ne_zero] at hz

theorem test_swell (ha : Test live a) (o) : Test live (swell o a) := by
  apply test_mirror
  cases o
  · exact ha
  · exact ha.conj

theorem test_boost (ha : Test live a) (o) : Test univ (boost o a) :=
  ((test_swell ha o).mul_left (fun _ hz =>
    ((smooth_high false).contDiffAt.pow 3).inv (pow_ne_zero _ (high_ne hz)))).univ

theorem plane_index (o r : Bool) (z) :
    plane o r (mirror (r ^^ o) z) =
      (note o z, high r z, ((high r z) ^ 3)⁻¹ • zsq z) := by
  have h : (negate o (rad (mirror (r ^^ o) z)) : ℝ) = bass r z := by
    cases r <;> cases o <;> simp [bass]
  simp [plane, h, high, note]

theorem power_r (r z) :
    ((high r z) ^ 3)⁻¹ = pm r * ((high false z) ^ 3)⁻¹ := by
  cases r <;> simp [high_true, pm, Odd.neg_pow (by decide : Odd 3)]

theorem solo_packet (o r X) :
    (∫ z, amp o a (mirror r z) • wave (plane o r z) X) =
      pm r • solo o r (boost o a) X := by
  rw [← (ortho_mirror (r ^^ o)).integral, solo, chord, ← integral_smul]
  have hm (z) : mirror r (mirror (r ^^ o) z) = mirror o z := by
    rw [mirror_xor, mirror_mirror]
  simp only [hm, plane_index, wave, Leg.k, Leg.b, Leg.A, polarize, embed_smul,
    power_r r, boost, swell, smul_smul]
  congr 1; funext z; congr 1; ring

theorem packet_eq (o) :
    packet o a = duet true o (boost o a) := by
  funext X
  rw [packet, Fintype.sum_bool, solo_packet, solo_packet, show pm false = 1 by rfl, one_smul,
    add_comm]
  rfl

def peak (o : Bool) (a : GravOsc) (Y : V 3) :=
  (2 : ℂ) • leaf (note o) (high false) (polarize (boost o a)) 3 Y

theorem pure_packet (ha : Test live a) (o) :
    PureCube (packet o a) (peak o a) := by
  have hs := score (test_boost ha o) o false
  rw [packet_eq, odd_eq (test_boost ha o), solo]
  constructor
  · intro n hn Y
    rw [mirrorGap_jet hs.smooth]
    by_cases he : n = 1
    · rw [he, hs.jet_one, tilt_zero, smul_zero, sub_self]
    · have : (-1 : ℂ) ^ n = 1 := by interval_cases n <;> simp_all
      rw [(hs.jets hn.le Y).1, tilt_radial_embed, this, one_smul, sub_self]
  · intro Y
    rw [mirrorGap_jet hs.smooth, (hs.jets le_rfl Y).1, tilt_radial_embed,
      show (-1 : ℂ) ^ 3 = -1 by norm_num, neg_one_smul, sub_neg_eq_add,
      peak, embed_smul, two_smul]

theorem peak_eq (ha : Test live a) (o Y) :
    peak o a Y = (2 * I / 3) • verse o (swell o a) Y := by
  rw [peak, verse, leaf, ← integral_smul, ← integral_smul]
  congr 1; funext z
  simp only [polarize, boost, scroll, smul_smul]
  congr 1
  by_cases hz : z ∈ live
  · have h := high_ne hz
    field_simp
  · simp [(test_swell ha o).out hz]

def bar : CM 3 ≃L[ℝ] CM 3 :=
  Complex.conjAe.toLinearEquiv.mapMatrix.toContinuousLinearEquiv

theorem bar_smul (c : ℂ) (A) : bar (c • A) = conj c • bar A :=
  Matrix.ext fun _ _ => map_mul (starRingEnd ℂ) _ _

theorem bar_tilt (J A) : bar (tilt J A) = tilt J (bar A) := by
  change ((cm J)ᵀ * A * cm J).map (starRingEnd ℂ) = _
  have he : (cm J).map (starRingEnd ℂ) = cm J := ext fun _ _ => Complex.conj_ofReal _
  rw [Matrix.map_mul, Matrix.map_mul, transpose_map, he]
  rfl

theorem bar_zsq (z) : zsq (mirror true z) = bar (zsq z) := by
  rw [mirror_true, zsq_flip]
  conv_lhs => rw [← zsq_transpose]
  rfl

theorem verse_out (Y) : verse true (swell true a) Y = bar (wallPol a Y) := by
  rw [verse, ← (ortho_mirror true).integral, wallPol, ← bar.integral_comp_comm]
  simp [swell, note, amp, bar_smul, bar_zsq, cis, ← Complex.exp_conj]

variable [Dia.API] [Collar.Theory] [WAction.Theory] [AlgAPI]

theorem Polishing.leg (hp : Polishing) (ha : Test live a) (o) :
    ∃ H, Linked true (packet o a) H ∧ OpenLeg H ∧ ∀ p, 0 < Dia.wallScale p →
      corner H p = (2 * I / 3 * ((Dia.wallScale p : ℂ) ^ 3)⁻¹) •
        tilt (Dia.wallLor p) (verse o (swell o a) (Dia.wallMap p)) := by
  have hb := test_boost ha o
  obtain ⟨H, hh⟩ := hp.duet_link hb true o
  have hf := hh.free (fun _ _ => vac_duet hb ..)
  rw [← packet_eq] at hh
  obtain ⟨hn, hc⟩ := hh.normal (pure_packet ha o) (fun _ => by
    rw [peak, tr_smul, (score hb ..).leaf_tf le_rfl, mul_zero])
  refine ⟨H, hh, ⟨hn, hh.deckOdd, hf⟩, fun p h => ?_⟩
  rw [hc p h.ne', touch, width_zero, abs_of_pos h, sign_pos _ (pier_zero p ▸ h), one_mul,
    peak_eq ha, tilt_smul, smul_smul, Complex.ofReal_inv, inv_pow, mul_comm]

theorem Polishing.incoming (hp : Polishing) (ha : Test live a) :
    ∃ H, Matches a H ∧ Linked true (packet false a) H := by
  obtain ⟨H, hh, hl, hc⟩ := hp.leg ha false
  exact ⟨H, ⟨hl, hc⟩, hh⟩

theorem Polishing.outgoing (hp : Polishing) (ha : Test live a) :
    ∃ H, OutMatch a H ∧ Linked true (packet true a) H := by
  obtain ⟨H, hh, hl, hc⟩ := hp.leg ha true
  refine ⟨H, ⟨hl, fun p h => ?_⟩, hh⟩
  change corner H p = -bar ((2 * I / 3 * ((Dia.wallScale p : ℂ) ^ 3)⁻¹) •
    tilt (Dia.wallLor p) (wallPol a (Dia.wallMap p)))
  rw [hc p h, verse_out, bar_smul, bar_tilt]
  simp [neg_div, map_ofNat]

end Chiral

namespace Chiral
open SmoothBranching.Extensions

/-! ## Timelike frequencies

On the live spin region, `note` is a submersion onto one of the timelike
components. To test a projected wall amplitude, lift it by multiplying
with a scalar right inverse density for the pushforward. Then use the
pointwise helicity expansion of the transverse projection. The two
helicities are interchanged by `mirror` so a single chiral standing
packet suffices.
-/

theorem note_sub (o) : Submerses live (note o) := by
  have h : Submerses live tang :=
    ⟨isOpen_ne_fun (qua_rad.contDiff (n := ∞)).continuous continuous_const,
      qua_tang.contDiff.contDiffOn, fun _ hx => surj_tang hx⟩
  cases o
  · exact h
  · exact (Submerses.clm (-ContinuousLinearMap.id ℝ (V 3))
      (fun x => ⟨-x, neg_neg x⟩) isOpen_univ).comp h (mapsTo_univ ..)

theorem early_sub : early ⊆ note false '' live := by
  intro p hp
  obtain ⟨z, hz, h⟩ := tang_exists hp.1 hp.2.le
  exact ⟨z, h.ne', hz⟩

theorem minus_mass (p) : minkSq (-p) = minkSq p := by
  rw [minkSq, minkSq, (bil_mink.left _).map_neg, (bil_mink.right _).map_neg, neg_neg]

theorem late_sub : late ⊆ note true '' live := by
  intro p hp
  obtain ⟨z, hz, he⟩ := early_sub (show -p ∈ early from
    ⟨(minus_mass _).symm ▸ hp.1, neg_lt_zero.mpr hp.2⟩)
  exact ⟨z, hz, (congrArg Neg.neg he).trans (neg_neg p)⟩

variable {o : Bool}

theorem note_mass {p} (hp : p ∈ note o '' live) : minkSq p < 0 := by
  obtain ⟨z, hz, rfl⟩ := hp
  change rad z ≠ 0 at hz
  cases o <;> simp [note, minus_mass, minkSq_tang, sq_pos_of_ne_zero hz]

theorem mirror_note (o z) : note o (mirror true z) = note o z := by simp [note]

theorem sym_weight [SchAPI] {K : Set (V 3)} (hk : IsCompact K) (hs : K ⊆ note o '' live) :
    ∃ w : V 4 → ℝ, Test live w ∧ (∀ z, w (mirror true z) = w z) ∧
      ∀ p ∈ K, pushD (note o) w p = 1 := by
  have h := note_sub o
  obtain ⟨w, hw, he⟩ := h.exists_push_one hk hs
  have hm := test_mirror hw true
  have heq : pushD (note o) (w ∘ mirror true) = pushD (note o) w := by
    have heq := h.push_pre hw (ortho_mirror true).equiv (ortho_mirror true).mp
    have hcomp : note o ∘ (ortho_mirror true).equiv = note o := funext (mirror_note o)
    rw [hcomp] at heq
    exact heq
  refine ⟨_, (hw.add hm).smul (2 : ℝ)⁻¹, fun z => by simp [add_comm], fun p hp => ?_⟩
  rw [h.push_smul (hw.add hm), h.push_add hw hm, heq,
    Pi.smul_apply, Pi.add_apply, he p hp, smul_eq_mul]
  norm_num

def link (z : V 4) := 2 * (rad z : ℂ) ^ 2

theorem link_ne {z} (hz : z ∈ live) : link z ≠ 0 :=
  mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hz))

theorem mirror_link (z) : link (mirror true z) = link z := by simp [link]

def split (o) (a : V 3 → CM 3) (z : V 4) :=
  (link z ^ 2)⁻¹ * dot (zsq (mirror true z)) (a (note o z))

theorem note_zz (o z) : cmink (vec (note o z)) (zz z) = 0 := by
  have h : cmink (vec (tang z)) (zz z) = 0 := by
    rw [cmink_comm]; exact cmink_zz_tang z
  cases o
  · exact h
  · change cmink (vec (-_)) _ = 0
    rw [lin_vec.map_neg, cmink, neg_dotProduct, ← cmink, h, neg_zero]

variable {a : V 3 → CM 3}

theorem split_eq {z} (hz : z ∈ live) (ha : ∀ p, (a p).IsSymm) (o) :
    projected a (note o z) =
      split o a z • zsq z + split o a (mirror true z) • zsq (mirror true z) := by
  have he : cmink (zz z) (zz (mirror true z)) = link z := by
    rw [mirror_true, zz_flip, cmink_zz_star]; rfl
  rw [projected, transverse_polarized (note_mass (mem_image_of_mem _ hz)).ne (ha _)
    (note_zz _ _) ((mirror_note _ _) ▸ note_zz o (mirror true z))
    (cmink_zz_self _) (cmink_zz_self _) (he.symm ▸ link_ne hz),
    he, smul_add, smul_smul, smul_smul, split, split, mirror_link, mirror_note, mirror_mirror]
  rfl

theorem smooth_split (ha : ContDiff ℝ ∞ a) (o) {z} (hz : z ∈ live) :
    ContDiffAt ℝ ∞ (split o a) z := by
  have h : ContDiff ℝ ∞ link :=
    contDiff_const.mul ((lin_cast.contDiff.comp qua_rad.contDiff).pow 2)
  exact ((h.pow 2).contDiffAt.inv (pow_ne_zero _ (link_ne hz))).mul
    (smooth_bil bil_pair
      (smooth_zsq.comp (lin_mirror true).contDiff).contDiffAt
      (ha.comp (smooth_note o)).contDiffAt)

theorem dual_weight [SchAPI] {w : V 4 → ℝ} (hw : Test live w)
    {f : V 3 → CM 3} (hf : Continuous f)
    (he : ∀ p, f p ≠ 0 → pushD (note o) w p = 1) :
    (∫ p, f p) = ∫ z, w z • f (note o z) := by
  have h := (note_sub o).dual_clm hw
    ((ContinuousLinearMap.lsmul ℝ ℝ).flip.continuous.comp hf)
  refine Eq.trans ?_ h.symm
  congr 1; funext p
  change f p = pushD (note o) w p • f p
  by_cases hp : f p = 0
  · rw [hp, smul_zero]
  · rw [he p hp, one_smul]

theorem smooth_phase (o Y) : ContDiff ℝ ∞ (fun z => cis (note o z ⬝ᵥ Y)) :=
  (contDiff_const.mul (lin_cast.contDiff.comp ((smooth_note o).dotProduct contDiff_const))).cexp

variable [SchAPI] [Dia.API] [Collar.Theory] [WAction.Theory] [GreenTheory] [AlgAPI]

theorem Polishing.timelike (hp : Polishing) (o) : ReadsOn (note o '' live) := by
  intro a ha hs
  have hs' : note o '' live ⊆ clear := fun _ h => (note_mass h).ne
  refine returns_projected (ha.mono hs') hs ?_
  have hproj := test_projected ha (fun _ h => hs' h)
  have hr : reply a = 0 := by
    funext p
    by_cases hm : p ∈ note o '' live
    · simp [reply, response, Real.sqrt_eq_zero_of_nonpos (note_mass hm).le]
    · simp [reply, ha.out hm]
  obtain ⟨w, hw, hm, he⟩ := sym_weight hproj.compact hproj.sub
  let b : GravOsc := fun z => w z • split o a z
  have hb : Test live b := hw.smul_right (fun _ hz => smooth_split ha.smooth o hz)
  rw [hr]
  refine hp.probe hb.univ o (test_rapid hproj) fun Y => ?_
  have hc : Continuous (fun p => cis (p ⬝ᵥ Y) • projected a p) :=
    (continuous_cis.comp (continuous_id.dotProduct continuous_const)).smul hproj.smooth.continuous
  rw [fWall, dual_weight (o := o) hw hc
    (fun p h => he p (by by_contra hn; exact h (by rw [hproj.on_tsupport.out hn, smul_zero])))]
  let g z := (b z * cis (note o z ⬝ᵥ Y)) • zsq z
  have hg : Test live g :=
    (hb.mul_right (fun _ _ => (smooth_phase o Y).contDiffAt)).smul_right
      (fun _ _ => smooth_zsq.contDiffAt)
  have hpoint (z) :
      w z • cis (note o z ⬝ᵥ Y) • projected a (note o z) = g z + (g ∘ mirror true) z := by
    dsimp only [g, b, Function.comp_apply]
    rw [hm, mirror_note]
    by_cases hz : z ∈ live
    · rw [split_eq hz hs, ← Complex.coe_smul (w z)]
      simp only [Complex.real_smul]
      module
    · simp [hw.out hz]
  simp_rw [hpoint]
  rw [integral_add hg.integrable (test_mirror hg true).integrable]
  change _ = (∫ z, g z) + ∫ z, g (mirror true z)
  rw [(ortho_mirror true).integral, two_smul]
  rfl

theorem Polishing.clear (hp : Polishing) : ReadsOn clear :=
  readsOn_clear readsOn_space
    (fun _ h => hp.timelike false (h.mono early_sub))
    (fun _ h => hp.timelike true (h.mono late_sub))

end Chiral

/-!
# Through grazing

Extend the probe exchange identity across the (nonzero) light cone.
The response is integrable there though possibly singular like the
inverse square root in a transverse coordinate. We must also rule out
a discrepancy supported on the cone between this multiplier and the
wall charge functional. We exploit that the latter is bounded against
half a derivative of the amplitude (by the weighted L² bound for the
corner). In particular it tends to zero against a cutoff shrinking
onto the cone. We give an elementary proof using scaled Parseval.
-/
open scoped ENNReal NNReal

/-! ## Transverse frequency coordinate -/

theorem dminkSq (p v : V 3) : fderiv ℝ minkSq p v = 2 * mink p v := by
  have h := ((bil_mink.bounded.hasFDerivAt (p, p)).comp (f := fun x => (x, x)) p
    ((hasFDerivAt_id p).prodMk (hasFDerivAt_id p))).fderiv
  change fderiv ℝ minkSq p = _ at h
  rw [h, two_mul, mink_comm p v]
  simp [IsBoundedBilinearMap.deriv_apply, mink_comm p v]

theorem sub_minkSq : Submerses punct minkSq := by
  refine ⟨isOpen_ne_fun continuous_id continuous_const, smooth_minkSq.contDiffOn, fun p hp => ?_⟩
  change Surjective (fderiv ℝ minkSq p).toLinearMap
  refine LinearMap.surjective_iff_ne_zero.mpr fun h => hp ?_
  funext i
  have he : fderiv ℝ minkSq p (Pi.single i 1) = 0 :=
    congrArg (fun L : V 3 →ₗ[ℝ] ℝ => L (Pi.single i 1)) h
  rw [dminkSq, mink_def] at he
  fin_cases i <;> simpa [Pi.single_apply] using he

section
variable [SchAPI] {K : Set (V 3)}

theorem measure_sliver (hk : IsCompact K) (hs : K ⊆ punct) :
    ∃ C, ∀ e : ℝ, 0 < e → volume.real (K ∩ minkSq ⁻¹' Icc (-2 * e) (2 * e)) ≤ C * e := by
  obtain ⟨C, h⟩ := sub_minkSq.lintegral_comp_le hk hs
  refine ⟨(C : ℝ) * 4, fun e he => ?_⟩
  let A := Icc (-2 * e) (2 * e)
  have hh := h (show Measurable (A.indicator fun _ => 1) from
    measurable_const.indicator measurableSet_Icc)
  have hm : MeasurableSet (minkSq ⁻¹' A) :=
    measurableSet_Icc.preimage smooth_minkSq.continuous.measurable
  change (∫⁻ x in K, (minkSq ⁻¹' A).indicator (fun _ => 1) x) ≤ _ at hh
  rw [lintegral_indicator hm, lintegral_one, Measure.restrict_apply_univ,
    Measure.restrict_apply hm, inter_comm, lintegral_indicator measurableSet_Icc,
    setLIntegral_one, Real.volume_Icc, show 2 * e - -2 * e = 4 * e by ring] at hh
  have h' := ENNReal.toReal_mono (by finiteness) hh
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity),
    ← mul_assoc] at h'

theorem integrable_sing (hk : IsCompact K) (hs : K ⊆ punct) :
    IntegrableOn (fun p => (√(minkSq p))⁻¹) K := by
  obtain ⟨C, h⟩ := sub_minkSq.lintegral_comp_le hk hs
  obtain ⟨b, hb⟩ := (hk.image smooth_minkSq.continuous).bddAbove
  let w := (Ioc 0 b).indicator fun x => x ^ (-(1 / 2) : ℝ)
  have hw : Measurable w := (measurable_id.pow measurable_const).indicator measurableSet_Ioc
  have hi : Integrable w := (integrable_indicator_iff measurableSet_Ioc).mpr
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).1
  have hh : IntegrableOn (w ∘ minkSq) K :=
    ⟨(hw.comp smooth_minkSq.continuous.measurable).aestronglyMeasurable,
      lt_of_le_of_lt (h hw.enorm) (ENNReal.mul_lt_top ENNReal.coe_lt_top hi.2)⟩
  refine hh.congr_fun (fun p hp => ?_) hk.measurableSet
  dsimp only [w, Function.comp_apply]
  by_cases hq : 0 < minkSq p
  · have hp' : minkSq p ∈ Ioc 0 b := ⟨hq, hb (mem_image_of_mem _ hp)⟩
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hq.le]
    rw [indicator_of_mem hp']
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hq), _root_.inv_zero]
    rw [indicator_of_notMem (fun h => hq h.1)]

end

def numer (p : V 3) :=
  (minkSq p : ℂ) • ceta3 - vecMulVec (vec p) (vec p)

def slab (p : V 3) (a : CM 3) :=
  numer p * ceta3 * a * ceta3 * numer p - (dot (numer p) a / 2) • numer p

theorem response_eq (p : V 3) (a : CM 3) :
    response p a = ((√(minkSq p) : ℂ)⁻¹) • slab p a := by
  by_cases h : 0 < minkSq p
  swap
  · simp [response, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h)]
  have he : numer p = (minkSq p : ℂ) • screen p := by
    rw [screen, smul_sub, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne'), one_smul]
    rfl
  let r : ℂ := √(minkSq p)
  have hr : (minkSq p : ℂ) = r ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h.le]
  have hn : r ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne'
  have hs : slab p a = r ^ 4 • transverse p a := by
    simp only [slab, he, transverse, hr, Matrix.mul_smul, Matrix.smul_mul, smul_dot]
    module
  rw [response, hs, smul_smul, pow_succ' r 3, inv_mul_cancel_left₀ hn]

theorem continuous_dot {a b : V 3 → CM 3} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun p => dot (a p) (b p)) := by
  have h := (bil_pair.contDiff (n := ∞)).continuous.comp (ha.prodMk hb)
  exact h

theorem continuous_slab {a : V 3 → CM 3} (ha : Continuous a) :
    Continuous (fun p => slab p (a p)) := by
  have hv := (lin_vec.contDiff (n := ∞)).continuous
  have ho := (bil_outer.contDiff (n := ∞)).continuous.comp (hv.prodMk hv)
  have hn : Continuous numer :=
    ((Complex.continuous_ofReal.comp smooth_minkSq.continuous).smul continuous_const).sub ho
  exact ((((hn.mul continuous_const).mul ha).mul continuous_const).mul hn).sub
    (((continuous_dot hn ha).div_const _).smul hn)

section
variable [SchAPI] {a b : V 3 → CM 3}

theorem integrable_response (ha : Test punct a) (hb : Continuous b) :
    Integrable (fun p => dot (b p) (response p (a (-p)))) := by
  have hi : Integrable (fun p => dot (b (-p)) (response p (a p))) := by
    rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport a)]
    swap
    · intro p hp
      by_contra h
      exact hp (by simp [ha.on_tsupport.out h])
    have hk := show IsCompact (tsupport a) from ha.compact
    have hc := continuous_dot (hb.comp continuous_neg) (continuous_slab ha.smooth.continuous)
    obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
    have hh := (integrable_sing hk ha.sub).ofReal (𝕜 := ℂ) |>.bdd_mul hc.aestronglyMeasurable
      ((ae_restrict_mem hk.measurableSet).mono hC)
    refine hh.congr (.of_forall (fun p => ?_))
    dsimp only
    rw [response_eq, dot_smul, mul_comm, ← Complex.ofReal_inv]
    rfl
  simpa [response_neg] using hi.comp_neg

theorem integrable_reply (ha : Test punct a) (hb : Continuous b) :
    Integrable (fun p => dot (b p) (reply a (-p))) := by
  simp only [reply, response_neg, dot_smul]
  exact (integrable_response ha hb).const_mul _

end

/-! ## Strip cutoff -/

namespace Grazing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def mask (e : ℝ) (p : V 3) := stripe (minkSq p / e)

def band (e : ℝ) (a : V 3 → E) (p : V 3) := mask e p • a p

variable {e : ℝ} {a : V 3 → E}

theorem smooth_mask : ContDiff ℝ ∞ (mask e) :=
  stripe.contDiff.comp (smooth_minkSq.div_const _)

theorem test_band {s : Set (V 3)} (ha : Test s a) : Test s (band e a) :=
  ha.smul_left fun _ _ => smooth_mask.contDiffAt

theorem test_cut (ha : Test punct a) : Test clear (a - band e a) := by
  refine (ha.subtract (test_band ha)).on_tsupport.mono fun p hp he => ?_
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hp
  have hm : Tendsto (fun q => minkSq q / e) (𝓝 p) (𝓝 0) := by
    simpa [he] using (smooth_minkSq.continuous.tendsto p).div_const e
  filter_upwards [hm.eventually stripe.eventuallyEq_one] with q hq
  simp [band, mask, hq]

theorem mask_bound (p) : ‖mask e p‖ ≤ 1 :=
  (Real.norm_of_nonneg stripe.nonneg).trans_le stripe.le_one

theorem mask_off (he : 0 < e) {p} (hp : 2 * e ≤ |minkSq p|) : mask e p = 0 := by
  apply stripe.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos he, le_div_iff₀ he]
  exact hp

theorem small : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ e ≤ 1 :=
  Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one))

theorem eventually_off {p} (hp : minkSq p ≠ 0) : ∀ᶠ e in 𝓝[>] (0 : ℝ), mask e p = 0 := by
  have h := ge_mem_nhds (half_pos (abs_pos.mpr hp))
  filter_upwards [small, mem_nhdsWithin_of_mem_nhds h] with e he he'
  exact mask_off he.1 (by rwa [mul_comm, ← le_div_iff₀ (by norm_num)])

theorem band_supp (ha : Test punct a) (he : 0 < e) :
    tsupport (band e a) ⊆ tsupport a ∩ minkSq ⁻¹' Icc (-2 * e) (2 * e) := by
  refine subset_inter (test_band ha.on_tsupport).sub (closure_minimal (fun p hp => ?_)
    (isClosed_Icc.preimage smooth_minkSq.continuous))
  rw [mem_preimage, neg_mul, mem_Icc, ← abs_le]
  by_contra! h
  exact hp (by rw [band, mask_off he h.le, zero_smul])

def diff (e : ℝ) (a : V 3 → E) (v : V 3) (p : V 3) :=
  e • fderiv ℝ (band e a) p v

theorem test_diff (ha : Test punct a) (v : V 3) :
    Test (tsupport (band e a)) (diff e a v) :=
  ((test_band ha).on_tsupport.fderiv_apply v).smul_left fun _ _ => contDiffAt_const

theorem diff_eq (ha : Test punct a) (he : 0 < e) (v p) :
    diff e a v p =
      (e * mask e p) • fderiv ℝ a p v +
      (deriv stripe (minkSq p / e)) • ((2 * mink p v) • a p) := by
  have hf := (stripe.contDiff (n := ⊤)).differentiable (by simp)
  have hq : HasFDerivAt (fun p => minkSq p / e) (e⁻¹ • fderiv ℝ minkSq p) p := by
    simp only [div_eq_inv_mul]
    exact (smooth_minkSq.differentiable (by simp) p).hasFDerivAt.const_mul _
  have hd := HasDerivAt.comp_hasFDerivAt p (hf _).hasDerivAt hq
  have h := (hd.smul (ha.smooth.differentiable (by simp) p).hasFDerivAt).fderiv
  change fderiv ℝ (band e a) p = _ at h
  simp [diff, h, dminkSq, mask, smul_add, smul_smul]
  congr 1
  field_simp

theorem band_bound (ha : Test punct a) :
    ∃ C, ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ p, ‖band e a p‖ ≤ C := by
  refine ⟨spn 0 a, .of_forall fun e p => ?_⟩
  rw [band, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mask_bound _)).trans ((test_rapid ha).norm_le _ _)

theorem diff_bound (ha : Test punct a) (v) :
    ∃ C, ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ p, ‖diff e a v p‖ ≤ C := by
  let b := fun p => (2 * mink p v) • a p
  have hb : Rapid b := test_rapid (ha.smul_left (fun _ _ =>
    (contDiff_const.mul ((bil_mink.left v).contDiff)).contDiffAt))
  have hd : Rapid (deriv stripe) :=
    (rapid_of_compact stripe.contDiff stripe.hasCompactSupport).fderiv_apply 1
  refine ⟨spn 0 (fun p => fderiv ℝ a p v) + spn 0 (deriv stripe) * spn 0 b, ?_⟩
  filter_upwards [small] with e he p
  rw [diff_eq ha he.1]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_mul, Real.norm_of_nonneg he.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) he.2).trans (mask_bound _))).trans
        ((test_rapid (ha.fderiv_apply v)).norm_le _ _)
  · rw [norm_smul]
    exact mul_le_mul (hd.norm_le _ _) (hb.norm_le _ _) (norm_nonneg _) (spn_nonneg ..)

end Grazing

namespace Grazing

/-! ## Scaled H¹ energy of a band -/

def Costs (g : ℝ → V 3 → ℝ) :=
  ∃ C, ∀ᶠ e in 𝓝[>] (0 : ℝ), Integrable (g e) ∧ (∫ Y, g e Y) ≤ C * e

theorem Costs.plus {g h} (hg : Costs g) (hh : Costs h) :
    Costs (fun e Y => g e Y + h e Y) := by
  obtain ⟨C, hc⟩ := hg
  obtain ⟨D, hd⟩ := hh
  refine ⟨C + D, ?_⟩
  filter_upwards [hc, hd] with e hc hd
  rw [integral_add hc.1 hd.1, add_mul]
  exact ⟨hc.1.add hd.1, add_le_add hc.2 hd.2⟩

theorem integrable_sq {f : V 3 → ℂ} (hf : Rapid f) :
    Integrable (fun Y => ‖f Y‖ ^ 2) := by
  simp_rw [sq]
  exact hf.integrable.norm.bdd_mul hf.continuous.norm.aestronglyMeasurable
    (.of_forall fun Y => by rw [norm_norm]; exact hf.norm_le 0 _)

def bulk (e : ℝ) (Y : V 3) :=
  1 + ∑ i, (e * Y i) ^ 2

section
variable [SchAPI] {a : V 3 → ℂ}

theorem fft_energy (ha : Rapid a) :
    (∫ Y, ‖fft a Y‖ ^ 2) = ‖cab‖ ^ 2 * ∫ p, ‖a p‖ ^ 2 := by
  rw [← integral_neg_eq_self]
  simp only [fft_eq, norm_mul, mul_pow, neg_neg, integral_const_mul]
  rw [← norm2_sq, ha.norm2_SFT, norm2_sq]

theorem fft_cost (ha : Test punct a) {f : ℝ → V 3 → ℂ}
    (hf : ∀ e, Test (tsupport (band e a)) (f e))
    (hb : ∃ C, ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ p, ‖f e p‖ ≤ C) :
    Costs (fun e Y => ‖fft (f e) Y‖ ^ 2) := by
  obtain ⟨D, hb⟩ := hb
  obtain ⟨C, hc⟩ := measure_sliver ha.compact ha.sub
  refine ⟨‖cab‖ ^ 2 * (D ^ 2 * C), ?_⟩
  filter_upwards [small, hb] with e he hd
  let S := tsupport a ∩ minkSq ⁻¹' Icc (-2 * e) (2 * e)
  have hm : volume S < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_left) (IsCompact.measure_lt_top ha.compact)
  refine ⟨integrable_sq (rapid_fft (test_rapid (hf e))), ?_⟩
  rw [fft_energy (test_rapid (hf e)), mul_assoc, mul_assoc]
  gcongr
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)]
  swap
  · intro p hp
    have h := ((hf e).mono (band_supp ha he.1)).out hp
    simp [h]
  refine le_trans (le_abs_self _) (le_trans
    (norm_setIntegral_le_of_norm_le_const (C := D ^ 2) (f := fun x => ‖f e x‖ ^ 2) hm (fun p _ => ?_))
    (mul_le_mul_of_nonneg_left (hc e he.1) (sq_nonneg _)))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hd p) _

theorem fft_diff (ha : Test punct a) (e) (i : Fin 3) (Y) :
    (e * Y i) ^ 2 * ‖fft (band e a) Y‖ ^ 2 =
      ‖fft (diff e a (Pi.single i 1)) Y‖ ^ 2 := by
  have hb := test_rapid (test_band (e := e) ha)
  unfold diff
  simp only [Complex.real_smul]
  rw [fft_mul (fun p => fderiv ℝ (band e a) p (Pi.single i 1)), fft_eq, fft_eq, hb.SFT_fderiv]
  simp [pairing_pi, mul_pow, Real.norm_eq_abs]
  ring

theorem band_energy (ha : Test punct a) :
    Costs (fun e Y => bulk e Y * ‖fft (band e a) Y‖ ^ 2) := by
  simp only [bulk, add_mul, one_mul, fft_diff ha, Fin.sum_univ_three]
  have h (v) := fft_cost ha (f := fun e => diff e a v) (fun _ => test_diff ha _) (diff_bound ha v)
  exact (fft_cost ha (fun _ => (test_band ha).on_tsupport) (band_bound ha)).plus
    (((h _).plus (h _)).plus (h _))

end

def heat (a : CM 3) := ∑ i, ∑ j, ‖a i j‖ ^ 2

theorem heat_le (a : CM 3) : ‖a‖ ^ 2 ≤ heat a := by
  have row (i) (j) : ‖a i j‖ ^ 2 ≤ ∑ k, ‖a i k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖a i k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have col (i) : (∑ k, ‖a i k‖ ^ 2) ≤ heat a :=
    Finset.single_le_sum (f := fun i => ∑ k, ‖a i k‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (Finset.mem_univ _)
  have h : 0 ≤ heat a := by unfold heat; positivity
  rw [← Real.le_sqrt (norm_nonneg _) h, Matrix.norm_le_iff (Real.sqrt_nonneg _)]
  exact fun i j => (Real.le_sqrt (norm_nonneg _) h).mpr ((row i j).trans (col i))

theorem Costs.sum {f : Fin 3 → ℝ → V 3 → ℝ} (hf : ∀ i, Costs (f i)) :
    Costs (fun e Y => ∑ i, f i e Y) := by
  simp only [Fin.sum_univ_three]
  exact ((hf _).plus (hf _)).plus (hf _)

theorem heat_band [SchAPI] {a : V 3 → CM 3} (ha : Test punct a) :
    Costs (fun e Y => bulk e Y * heat (fWall (band e a) Y)) := by
  simp only [heat, Finset.mul_sum, fWall_entry (test_rapid (test_band ha))]
  apply Costs.sum
  intro i
  apply Costs.sum
  intro j
  exact band_energy (ha.post (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap)

/-! ## Leak against a corner -/

def leak (H : TDisk) (e : ℝ) (Y : V 3) :=
  e / bulk e Y * ‖crest H Y‖ ^ 2

variable {H : TDisk} {e : ℝ}

theorem unit_bulk (e Y) : 1 ≤ bulk e Y := by
  rw [bulk, le_add_iff_nonneg_right]
  positivity

theorem bulk_pos (e Y) : 0 < bulk e Y := zero_lt_one.trans_le (unit_bulk ..)

theorem leak_bound (he : 0 < e) (heu : e ≤ 1) (Y) :
    ‖leak H e Y‖ ≤ 2 * (‖crest H Y‖ ^ 2 / (1 + ‖Y‖)) := by
  have hy : ‖e • Y‖ ≤ bulk e Y := by
    refine (pi_norm_le_iff_of_nonneg (bulk_pos ..).le).mpr fun i => ?_
    have h : (e * Y i) ^ 2 ≤ ∑ j, (e * Y j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (e * Y j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    rw [bulk, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (e * Y i - 1), sq_nonneg (e * Y i + 1)]
  rw [norm_smul, Real.norm_of_nonneg he.le] at hy
  have hp := bulk_pos e Y
  rw [leak, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, ← mul_div_assoc,
    div_le_div_iff₀ hp (by positivity), mul_right_comm, mul_right_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith [unit_bulk e Y]) (sq_nonneg _)

theorem continuousBulk : Continuous (fun x : ℝ × V 3 => bulk x.1 x.2) := by
  unfold bulk
  fun_prop

section
variable [Dia.API] [GreenTheory]

theorem continuous_leak (hh : Gentle H) : Continuous (leak H e) :=
  (continuous_const.div (continuousBulk.comp (continuous_const.prodMk continuous_id))
    (fun _ => (bulk_pos ..).ne')).mul ((continuous_crest hh).norm.pow 2)

theorem integrable_leak (hh : Gentle H) (he : 0 < e) (heu : e ≤ 1) :
    Integrable (leak H e) :=
  ((crest_half hh).const_mul 2).mono' (continuous_leak hh).aestronglyMeasurable
    (.of_forall (leak_bound he heu))

theorem tendsto_leak (hh : Gentle H) :
    Tendsto (fun e => ∫ Y, leak H e Y) (𝓝[>] 0) (𝓝 0) := by
  have h (Y) : Tendsto (fun e => leak H e Y) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun e => leak H e Y :=
      (continuous_id.div (continuousBulk.comp (continuous_id.prodMk continuous_const))
        (fun _ => (bulk_pos ..).ne')).mul continuous_const
    simpa [leak] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using tendsto_integral_filter_of_dominated_convergence (f := fun _ => 0) _
    (.of_forall fun _ => (continuous_leak hh).aestronglyMeasurable)
    (small.mono fun _ he => .of_forall (leak_bound he.1 he.2))
    ((crest_half hh).const_mul 2) (.of_forall h)

end

theorem young (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    x * y ≤ x ^ 2 / t + t * y ^ 2 := by
  field_simp
  nlinarith [sq_nonneg (x - t * y), sq_nonneg x, sq_nonneg (t * y)]

theorem leak_dot (K : ℝ) (hk : ∀ a b, ‖dot a b‖ ≤ K * ‖a‖ * ‖b‖)
    {d : ℝ} (hd : 0 < d) (he : 0 < e) (Y) (a) :
    ‖dot (crest H Y) a‖ ≤
      (K ^ 2 / d) * leak H e Y + (d / e) * (bulk e Y * heat a) := by
  have hp := bulk_pos e Y
  refine (hk _ _).trans ((young _ _ (t := d / e * bulk e Y) (by positivity)).trans ?_)
  refine add_le_add (le_of_eq ?_) ?_
  · unfold leak; field_simp
  · rw [← mul_assoc]
    gcongr
    exact heat_le _

theorem readout_band [Dia.API] [GreenTheory] [SchAPI] (hh : Gentle H)
    {a : V 3 → CM 3} (ha : Test punct a) :
    Tendsto (fun e => readout H (band e a)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, -, hk⟩ := bil_pair.bounded.bound
  obtain ⟨C, hc⟩ := heat_band ha
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d, hd, hd'⟩ : ∃ d, 0 < d ∧ d * C < ε / 2 :=
    (small.and ((continuousWithinAt_id.mul_const C).eventually
      (gt_mem_nhds (by simpa using half_pos hε)))).exists.imp fun _ h => ⟨h.1.1, h.2⟩
  have hl : ∀ᶠ e in 𝓝[>] 0, K ^ 2 / d * (∫ Y, leak H e Y) < ε / 2 :=
    ((tendsto_leak hh).const_mul _).eventually (gt_mem_nhds (by simpa using half_pos hε))
  filter_upwards [small, hc, hl] with e he hc hl
  have h1 := (integrable_leak hh he.1 he.2).const_mul (K ^ 2 / d)
  have h2 := hc.1.const_mul (d / e)
  rw [dist_zero_right]
  refine (norm_integral_le_of_norm_le (h1.add h2) (.of_forall fun Y =>
    leak_dot K hk hd he.1 Y _)).trans_lt ?_
  simp only [Pi.add_apply]
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
  refine (add_lt_add hl (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hc.2 (div_nonneg hd.le he.1.le)) ?_)).trans_eq (add_halves ε)
  rwa [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ he.1.ne']

/-! ## Limit across grazing -/

variable {a b : V 3 → CM 3}

theorem reply_cut (p : V 3) :
    reply (a - band e a) p = ((1 - mask e p : ℝ) : ℂ) • reply a p := by
  have h : (a - band e a) p = ((1 - mask e p : ℝ) : ℂ) • a p := by
    rw [Complex.coe_smul, sub_smul, one_smul]
    rfl
  rw [reply, h, response_smul, smul_comm]
  rfl

theorem reply_limit [SchAPI] (ha : Test punct a) (hb : Continuous b) :
    Tendsto (fun e => ∫ p, dot (b p) (reply (a - band e a) (-p))) (𝓝[>] 0)
      (𝓝 (∫ p, dot (b p) (reply a (-p)))) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun e => (integrable_reply (ha.subtract (test_band ha)) hb).1)
    (.of_forall fun e => .of_forall fun p => ?_)
    (integrable_reply ha hb).norm (.of_forall fun p => ?_)
  · rw [reply_cut, dot_smul, norm_mul, Complex.norm_real, mask,
      Real.norm_of_nonneg (sub_nonneg.mpr stripe.le_one)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ stripe.nonneg)
  · refine tendsto_const_nhds.congr' ?_
    by_cases hp : minkSq (-p) = 0
    · exact .of_forall fun e => by simp [reply, response, hp]
    · filter_upwards [eventually_off hp] with e he
      simp [reply_cut, he]

end Grazing

open Grazing

theorem readsOn_punct [Dia.API] [GreenTheory] [SchAPI] (hc : ReadsOn clear) : ReadsOn punct := by
  intro a ha hs
  refine ⟨test_rapid ha, fun hb => integrable_reply ha hb.continuous, ?_⟩
  intro b H hb hh eh fh wh
  have h := ((reply_limit ha hb.continuous).const_mul ((2 * (π : ℂ)) ^ 3)).add
    (readout_band hh ha)
  rw [add_zero] at h
  refine tendsto_nhds_unique tendsto_const_nhds (h.congr (fun e => ?_))
  have hr := hc (test_cut (e := e) ha) (fun p => (hs p).sub ((hs p).smul (mask e p)))
  rw [← Probe.test hr hb hh eh fh wh, ← readout_add hh (test_rapid (test_cut ha))
    (test_rapid (test_band ha)), sub_add_cancel]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Lens
