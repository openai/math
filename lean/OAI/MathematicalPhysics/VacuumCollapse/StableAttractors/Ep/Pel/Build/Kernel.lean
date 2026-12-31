module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Build.Base
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Core
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassGauge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFFields
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Core
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobIntegralDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTransform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPrincipal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBump
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFWindows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFDetect
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFAlgebra

/-!
# Elliptic symbols

Letter and kernel estimates for one shell of `Pel.core`. Integrals
on boxes and power estimates. The crucial localization: the kernel
outside the truncation radius is negligible due to smooth frequency
cut with costs better than the truncation radius by a power.

Then:

* The truncated action of each shell has local cap estimates by
  integrating on a fixed box with variable point.
* For compactly supported data, by these tail estimates the shell
  agrees up to negligible errors with an oscillatory representation
  using frozen symbol.
* For improved bounds on the division and defect, we use this with
  data localized to the reach of a single shell. Comparing the
  oscillatory representation with a fully frozen one (exact elliptic
  division), at the jet we gain an extra `m - z - 5δ` on the error
  since the symbol varies slowly! See `Site.comparison`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Build

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price VDom

open Filter MeasureTheory Torus
open scoped ComplexConjugate Topology
open scoped Accelerate ContDiff

/-! ## Grid -/

lemma δ_pos [Epoch] : 0 < δ := by
  unfold δ
  exact mul_pos (by norm_num) (Epoch.tiny_pos _)

section

variable [Epoch]

lemma level_ge (n : ℕ) : e ≤ level n := le_add_of_nonneg_right
  (mul_nonneg (Nat.cast_nonneg _) δ_pos.le)

lemma level_step (n : ℕ) : level (n+1) - δ = level n := by
  simp only [level, Nat.cast_add, Nat.cast_one]
  ring

lemma level_end : 0.2 ≤ level ⌈(0.2 - e)/δ⌉₊ := by
  unfold level
  linarith only [(div_le_iff₀ δ_pos).mp (Nat.le_ceil ((0.2 - e)/δ))]

variable [Ladder]

lemma level_le {n : ℕ} (hn : n ∈ grid) : level (n+1) ≤ 0.21 := by
  have h := (lt_div_iff₀ δ_pos).mp (Nat.lt_ceil.mp (Finset.mem_range.mp hn))
  unfold level
  push_cast
  linarith only [h, show δ < 0.01 by price]

lemma order_le (b : Pel) {m : ℝ} (hm : e ≤ m) : order b m ≤ 0 := by
  cases b
  case S => exact le_rfl
  case W =>
    change gap m ≤ 0
    price [hm]

end

/-! ## Shared helpers (also used in wavefront and motion estimates) -/

section
variable [Epoch]

abbrev zoom : ℋ (Fin 4 → ℝ) := fun _ => K.val ^ (2*z)

lemma resolution : K.Res zoom := K.res_pow (fun _ => 2*z)

lemma near {x y : ℋ (X 4)} : K.XNear zoom x y ↔ K.Bd (-(2*z)) (x-y) :=
  Scale.xNear_mag (fun _ => by unfold zoom; vdom)

end

/-! ## Boxes -/

lemma box_compact [Cur] (x : X 4) (m : ℝ) : IsCompact (box x m) := isCompact_closedBall ..

lemma box_meas [Cur] (x : X 4) (m : ℝ) : MeasurableSet (box x m) :=
  (box_compact x m).measurableSet

lemma box_volume (x : ℋ (X 4)) (m : ℝ) :
    K.Bd (4*m) (volume.real (box x m)) := by
  have fin : Module.finrank ℝ (X 4) = 4 := by simp [X]
  simp (disch := exact Real.rpow_nonneg K.pos.le _) only [box, Measure.addHaar_real_closedBall, fin]
  vdom +npow [K.const_bd (volume.real (Metric.ball (0 : X 4) 1))]

lemma box_bd {x y : ℋ (X 4)} {m : ℝ} (h : Ev (y ∈ box x m)) : K.Bd m (y-x) := by
  simp only [box, Metric.mem_closedBall, dist_eq_norm] at h
  vdom [h]

lemma box_zero {y : ℋ (X 4)} {m : ℝ} (h : Ev (y ∈ box 0 m)) : K.Bd m y := by
  simpa only [sub_zero] using box_bd h

lemma box_of {x y : ℋ (X 4)} {a b : ℝ} (h : K.Bd a (y-x)) (hab : a < b) :
    Ev (y ∈ box x b) := by
  simp only [box, Metric.mem_closedBall, dist_eq_norm]
  exact h b hab

lemma box_zero_of {y : ℋ (X 4)} {a b : ℝ} (h : K.Bd a y) (hab : a < b) :
    Ev (y ∈ box 0 b) :=
  box_of (by simpa only [sub_zero]) hab

lemma boxes (x : ℋ (X 4)) (m : ℝ) : Ev (IsCompact (box x m)) := by
  evt []
  exact box_compact ..

lemma box_sym {f : ℋ (X 4 → X 4 → ℂ)} {x : ℋ (X 4)} {m d : ℝ} {w : ℋ ℝ}
    (hc : ∀ t : ℋ (X 4), Ev (t ∈ box 0 m) → UCAt ⊤ (Function.uncurry f) (x, t))
    (hf : ∀ t : ℋ (X 4), Ev (t ∈ box 0 m) →
      K.g.Sym ⊤ (fun x => f x t) x (fun _ => K.val ^ d) w) :
    K.g.Sym ⊤ (fun x => ∫ t in box 0 m, f x t) x (fun _ => K.val ^ d)
      (w * K.val ^ (4*m)) := by
  exact (Gauge.sym_integral_compact (μ := volume) (boxes ..) hc hf).mono
    (by vdom [box_volume 0 m])

/-! ## Fixed smooth cutoffs -/

lemma bump_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {x : E} (h : 1 ≤ ‖x‖) : bump E x = 0 :=
  (bump E).zero_of_le_dist (by simpa)

lemma angular_small (b : Pel) {x : ℝ} (h : |x| ≤ 1/2) : angular b x = 0 := by
  have : bump ℝ x = 1 := (bump ℝ).one_of_mem_closedBall (by simpa [Metric.mem_closedBall])
  cases b <;> simp [angular, this]

lemma angular_identity (x : ℝ) : x * angular W x = angular S x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [angular_small]
  simp only [angular]
  field_simp

lemma angular_zero (b : Pel) {x : ℝ} (h : |x| < 1/2) :
    angular b =ᶠ[𝓝 x] 0 := by
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with y hy
  exact angular_small b hy.le

lemma angular_smooth (b : Pel) : ContDiff ℝ ∞ (angular b) := by
  have h : ContDiff ℝ ∞ (angular S) := contDiff_const.sub (bump ℝ).contDiff
  cases b
  case S => exact h
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact contDiffAt_const.congr_of_eventuallyEq (angular_zero _ (by norm_num))
  · exact h.contDiffAt.mul (contDiffAt_id.inv hx)

lemma angular_sym (b : Pel) (x : ℋ ℝ) : K.Sym 0 0 (angular b) x := by
  have h : K.Sym 0 0 (angular S) x :=
    (Gauge.Sym.kfixed (1:ℝ)).sub
      (K.sym_cutoff (bump ℝ).hasCompactSupport (bump ℝ).contDiff x)
  cases b
  case S => exact h
  by_cases hsmall : Ev (|x| < 1/2)
  · exact Gauge.Sym.zero.congr (by evt [hsmall]; exact angular_zero _ hsmall)
  have hx : Ev (1/2 ≤ |x|) := by simpa only [not_lt] using Ev.not_iff.mpr hsmall
  have did := Gauge.Drift.kid (d := 0) (K := K) x
  have wid := did.mono (show K.g.Dom (K.val ^ (-(0:ℝ))) ‖x‖ by vdom [hx])
  have sid := wid.sym (by vdom)
  have hinv := sid.inv (by vdom) (by vdom [hx])
  exact h.kmul₀ (hinv.mono (by vdom [hx]))

section

lemma low_even [Cur] (m : ℝ) (ξ : X 4) : low m (-ξ) = low m ξ := by
  rw [low, smul_neg, (bump _).neg]; rfl

lemma low_out [Cur] {m : ℝ} {ξ : X 4} (h : ξ ∉ box 0 m) :
    low m ξ = 0 := by
  simp only [box, Metric.mem_closedBall, dist_zero_right, not_le] at h
  apply bump_zero
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg K.pos.le _),
    Real.rpow_neg K.pos.le]
  exact (one_le_inv_mul₀ (Real.rpow_pos_of_pos K.pos m)).mpr h.le

lemma low_one {m : ℝ} {ξ : ℋ (X 4)} (h : ¬ K.Lo m ξ) :
    Ev (low m ξ = 1) := by
  have hf : K.Fine (-m) (ξ - 0) := by unfold Scale.Fine; simpa
  simpa only [low, sub_zero] using Scale.Bump.one (bump _) hf

lemma low_sym (m : ℝ) (ξ : ℋ (X 4)) : K.Sym (-m) 0 (low m) ξ := by
  simpa only [sub_zero] using! Scale.Bump.sym K (bump _) (-m) 0 ξ

lemma low_smooth [Cur] (m : ℝ) : ContDiff ℝ ∞ (low m) :=
  (bump (X 4)).contDiff.comp (contDiff_id.const_smul (K.val ^ (-m)))

end

lemma box_mono [Cur] (x : X 4) {m n : ℝ} (h : m ≤ n) : box x m ⊆ box x n :=
  Metric.closedBall_subset_closedBall (Real.rpow_le_rpow_of_exponent_le K.one_lt.le h)

/-! ## Symbol on one shell -/

variable [Epoch]

section

variable [Cur] (b : Pel) (m : ℝ)

lemma letter_even (q : Mat 4) (ξ : X 4) :
    letter b m q (-ξ) = letter b m q ξ := by
  simp only [letter, principal, low_even, Mat.bil_neg_left, Mat.bil_neg_right, neg_neg]

lemma letter_conj (q : Mat 4) (ξ : X 4) :
    conj (letter b m q ξ) = letter b m q ξ :=
  Complex.conj_ofReal _

lemma letter_out (q : Mat 4) {ξ : X 4} (h : ξ ∉ box 0 m) :
    letter b m q ξ = 0 := by
  have h' : ξ ∉ box 0 (m-δ) := fun hx => h (box_mono _ (sub_le_self _ δ_pos.le) hx)
  simp [letter, low_out h, low_out h']

lemma letter_support (q : Mat 4) : Function.support (letter b m q) ⊆ box 0 m :=
  fun _ hn => by_contra fun h => hn (letter_out b m q h)

lemma letter_identity (q : Mat 4) (ξ : X 4) :
    principal q ξ • letter W m q ξ = letter S m q ξ := by
  simp only [letter, order, Real.rpow_zero, one_mul, Complex.real_smul,
    ← Complex.ofReal_mul, ← angular_identity (K.val ^ gap m * principal q ξ)]
  congr 1
  ring

lemma letter_smooth :
    ContDiff ℝ ∞ (Function.uncurry (letter b m)) := by
  have h : ContDiff ℝ ∞ (fun p : Mat 4 × X 4 => principal p.1 p.2) :=
    (Mat.smooth_bil.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_snd))).neg
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    ((((low_smooth m).sub (low_smooth _)).comp contDiff_snd).mul
      ((angular_smooth b).comp (contDiff_const.mul h))))

lemma letter_cont (q : Mat 4) : Continuous (letter b m q) :=
  (letter_smooth b m).continuous.uncurry_left q

lemma letter_compact (q : Mat 4) : HasCompactSupport (letter b m q) :=
  .of_support_subset_isCompact (box_compact 0 m) (letter_support ..)

lemma letter_integrable (q : Mat 4) : Integrable (letter b m q) :=
  (letter_cont b m q).integrable_of_hasCompactSupport (letter_compact ..)

end

section

variable {b : Pel} {m : ℝ} {x : ℋ (X 4)} {Q : ℋ (X 4 → Mat 4)}
  {ξ : ℋ (X 4 → X 4)} {d : ℝ}

/-- Raising cap by 5δ, can take derivatives in q or ξ. -/
lemma letter_sym (hq : K.Sym d 0 Q x) (hw : K.Wander d m ξ x) :
    K.Sym (d + 5*δ) (order b m) (fun y => letter b m (Q y) (ξ y)) x := by
  refine Gauge.Sym.of_tsupport fun hx => ?_
  have hξ : K.Sym d m ξ x := by
    refine hw.ksym (box_zero ?_)
    evt [hx, hw.uc 0 le_top] with hx hc
    rw [← (box_compact _ _).isClosed.closure_eq]
    exact hc.continuousAt.continuousWithinAt.mem_closure hx
      (fun y hy => letter_support _ _ (Q y) hy)
  have can : d ≤ d + 5*δ := by price [δ_pos]
  have hp : K.Sym d (2*m) (fun y => principal (Q y) (ξ y)) x :=
    ((hq.bil hξ hξ).neg).mono (by vdom)
  have hg : K.Wander (d + 5*δ) (-0) (fun y => K.val ^ gap m * principal (Q y) (ξ y)) x := by
    have hc := Gauge.Sym.kconst (x := x) (d := d)
      (show K.Bd (gap m) (K.val ^ gap m) by vdom)
    exact (hc.kmul hp).drift.kpay can (by price)
  have hr (c : ℝ) (hc : m - δ ≤ c) :
      K.Sym (d+5*δ) 0 (fun y => low c (ξ y)) x :=
    (hw.kpay can (by price [hc, δ_pos])).kthen (low_sym _ _)
  have hrad := (hr m (by price [δ_pos])).sub (hr (m-δ) le_rfl)
  have hc := Gauge.Sym.kconst (x := x) (d := d+5*δ)
    (show K.Bd (order b m) (K.val ^ order b m) by vdom)
  exact ((hc.kmul (hrad.kmul (hg.kthen (angular_sym b _)))).kmono (by price)).clm Complex.ofRealCLM

end

/-- `x`-derivatives of the symbol with `ξ` frozen. Angular cutoff costs 5δ extra. -/
lemma letter_x {x : ℋ (X 4)} {Q : ℋ (X 4 → Mat 4)} {d : ℝ}
    (b : Pel) (m : ℝ) (hq : K.Sym d 0 Q x) (ξ : ℋ (X 4)) :
    K.Sym (d+5*δ) (order b m) (fun y => letter b m (Q y) ξ) x :=
  letter_sym hq (Gauge.Drift.const _)

/-- Frequency derivatives. Same loss; each still gains `m-5δ`. -/
lemma letter_freq (b : Pel) (m : ℝ) {q : ℋ (Mat 4)} (hq : K.Bd 0 q) (ξ : ℋ (X 4)) :
    K.Sym (-m+5*δ) (order b m) (letter b m q) ξ :=
  letter_sym (Gauge.Sym.kconst hq) ((Gauge.Drift.kid ξ).kmono (by price))

/-! ## Kernel via Fourier transform -/

omit [Epoch] in
lemma wave_bd (w ξ : ℋ (X 4)) : K.Bd 0 (wave w ξ) :=
  (K.const_bd (1:ℝ)).mono_left (by evt []; simp)

section

variable [Cur] (b : Pel) (m : ℝ)

def atom (qw : Mat 4 × X 4) (ξ : X 4) : ℂ :=
  cvol 4 • (wave (-qw.2) ξ * letter b m qw.1 ξ)

lemma atom_smooth : ContDiff ℝ ∞ (Function.uncurry (atom b m)) :=
  (contDiff_const (c := cvol 4)).smul
    ((contDiff_wave contDiff_fst.snd.neg contDiff_snd).mul ((letter_smooth b m).comp
      (f := fun p : (Mat 4 × X 4) × X 4 => (p.1.1, p.2)) (contDiff_fst.fst.prodMk contDiff_snd)))

lemma atom_cont (qw : Mat 4 × X 4) : Continuous (atom b m qw) :=
  (atom_smooth b m).continuous.uncurry_left qw

lemma kernel_eq (q : Mat 4) (w : X 4) :
    kernel b m q w = ∫ ξ in box 0 m, atom b m (q, w) ξ := by
  simp only [kernel, atom, integral_smul, ft]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  exact fun ξ h => by rw [letter_out b m q h, mul_zero]

lemma kernel_smooth : ContDiff ℝ ∞ (Function.uncurry (kernel b m)) := by
  have h : Function.uncurry (kernel b m) = fun z => ∫ ξ in box 0 m, atom b m z ξ :=
    funext fun (q, w) => kernel_eq b m q w
  rw [h, contDiff_iff_contDiffAt]
  intro z
  change CAt ⊤ _ _
  let : Axes (Mat 4) (Fin (Module.finrank ℝ (Mat 4))) :=
    Axes.ofBasis (Module.finBasis ℝ (Mat 4))
  exact cAt_integral_compact (box_compact ..) fun _ _ => (atom_smooth b m).contDiffAt

lemma kernel_cont (q : Mat 4) : Continuous (kernel b m q) := by
  unfold kernel
  exact (continuous_ft (letter_integrable b m q)).const_smul (cvol 4)

lemma kernel_real (q : Mat 4) (w : X 4) : conj (kernel b m q w) = kernel b m q w := by
  have he := congrFun (ft_reflect (letter b m q)) w
  simp only [letter_even] at he
  have hr := congrFun (ft_conj (letter b m q)) (-w)
  simp only [letter_conj, neg_neg, ← he] at hr
  simp [kernel, Complex.real_smul, ← hr]

end

/-- `x`-derivatives of the kernel at fixed offset: integrate over frequencies.
Need joint regularity to pass under integral; `Sym` only needed in `x`. -/
lemma kernel_x {x : ℋ (X 4)} {Q : ℋ (X 4 → Mat 4)} {d : ℝ}
    (b : Pel) (m : ℝ) (hq : K.Sym d 0 Q x) (w : ℋ (X 4)) :
    K.Sym (d+5*δ) (order b m + 4*m) (fun y => kernel b m (Q y) w) x := by
  simp only [kernel_eq]
  apply Gauge.Sym.mono
  · apply box_sym (w := K.val ^ order b m)
    · intro ξ _ n hn
      evt [hq.uc n hn] with q
      have q₁ := q.comp (f := Prod.fst) (x, ξ) contDiffAt_fst
      have ht := ((atom_smooth b m).of_le (WithTop.coe_le_coe.mpr hn)).comp_contDiffAt (x, ξ)
        ((q₁.prodMk (contDiffAt_const (c := w))).prodMk contDiffAt_snd)
      exact ht
    · intro ξ _
      simp only [atom]
      exact (Gauge.Sym.kfixed (cvol 4)).ksmul₀
        ((Gauge.Sym.kconst (wave_bd _ _)).kmul₀ (letter_x b m hq ξ))
  · vdom

/-! ## Decay off the reach -/

section
omit [Epoch]

lemma wave_axes : (Axes.wave : X 4 → X 4 → ℂ) = wave := by
  funext x y
  rw [Axes.wave, wave, Axes.dot_pi]

lemma ft_axes (f : X 4 → ℂ) (x : X 4) : Axes.ft f x = ft f x := by
  simp only [Axes.ft, ft, wave_axes, smul_eq_mul]

lemma fnear {d : ℝ} {x y : ℋ (X 4)} :
    K.FNear (fun _ => K.val ^ d) x y ↔ K.Bd d (x-y) := by
  rw [Scale.fNear_const, K.bd_iff_dom]

lemma jetMod {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : ℋ (X 4 → V)} {x : ℋ (X 4)} {a d : ℝ}
    (h : K.Sym d a u x) : K.JetMod u x :=
  Scale.JetMod.of_sym h (by intro; vdom) (by vdom)

lemma ft_freq {u : ℋ (X 4 → ℂ)} {a d : ℝ} (h : ∀ x : ℋ (X 4), K.Sym d a u x)
    (hs : K.SuppMod u) {ξ : ℋ (X 4)} (hn : ¬ K.Negl (ft u ξ)) :
    K.Bd d ξ := by
  simp only [← ft_axes] at hn
  have hr := K.res_pow (fun _ : Fin 4 => d)
  obtain ⟨x, hx⟩ := Scale.hit_of_ft hr (fun y => jetMod (h y)) hs hn
  simpa only [sub_zero] using fnear.mp
    (hx.freq hr hr (by intro; vdom) a (fun y _ => h y))

end

/-- Away from the origin (relative to shell reach), kernel negligible.
This uses principal boundedness for the frequency derivatives of
the symbol. -/
lemma kernel_tail (b : Pel) (m : ℝ) {q : ℋ (Mat 4)} (hq : K.Bd 0 q)
    {w : ℋ (X 4)} (hw : Ev (w ∉ box 0 (radius m))) :
    K.Negl (kernel b m q w) := by
  have hsupp : K.SuppMod (letter b m q) := by
    refine Scale.SuppMod.of_modt (fun x hx => (box_zero (m := m) ?_).modt)
    evt [hx]; exact letter_support _ _ _ hx
  have h : K.Negl (ft (letter b m q) w) := by
    by_contra hn
    exact Ev.not_iff.mp hw (box_zero_of
      (ft_freq (letter_freq b m hq) hsupp hn) (by price [δ_pos]))
  unfold kernel
  vdom [h]

/-! ## Truncated action on a single shell -/

lemma slice_apply [Cur] (b : Pel) (m : ℝ) (q : Mat 4) (u : X 4 → ℂ) :
    slice b m q u = (zone m).read (u * kernel b m q) := rfl

lemma slice_real [Cur] (b : Pel) (m : ℝ) (q : Mat 4) (u : X 4 → ℂ) :
    slice b m q (star u) = conj (slice b m q u) := by
  rw [slice_apply, slice_apply, ← Integral.star_read]
  refine congrArg _ (funext fun w => ?_)
  simp only [Pi.mul_apply, map_mul, kernel_real]
  rfl

lemma zone_eq_near [Cur] {m : ℝ} {f : X 4 → X 4 → ℂ} {x : X 4}
    (h : ∀ y ∈ box 0 (radius m), CAt (0:ℕ) (Function.uncurry f) (x, y)) :
    (fun x => (zone m).read (f x)) =ᶠ[𝓝 x] (fun x => ∫ y in box 0 (radius m), f x y) := by
  let S := box 0 (radius m)
  have hs : IsCompact S := box_compact ..
  have he : ∀ᶠ z in 𝓝 x, ∀ y ∈ S, CAt (0:ℕ) (Function.uncurry f) (z, y) :=
    hs.eventually_forall_of_forall_eventually fun y hy => (h y hy).ev_nat
  filter_upwards [he] with z hz
  have hc : ContinuousOn (f z) S := by
    intro y hy
    exact (ContinuousAt.comp (f := fun y => (z, y)) (hz y hy).continuousAt
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  exact (zone m).eq (hc.integrableOn_compact hs)

lemma zone_sym {m d : ℝ} {w : ℋ ℝ} {x : ℋ (X 4)} {f : ℋ (X 4 → X 4 → ℂ)}
    (hc : ∀ y : ℋ (X 4), Ev (y ∈ box 0 (radius m)) →
      UCAt ⊤ (Function.uncurry f) (x, y))
    (hf : ∀ y : ℋ (X 4), Ev (y ∈ box 0 (radius m)) →
      K.g.Sym ⊤ (fun x => f x y) x (fun _ => K.val ^ d) w) :
    K.g.Sym ⊤ (fun x => (zone m).read (f x)) x (fun _ => K.val ^ d)
      (w * K.val ^ (4 * radius m)) := by
  refine (box_sym hc hf).congr ?_
  have h : Ev (∀ y ∈ box 0 (radius m), CAt (0:ℕ) (Function.uncurry f) (x, y)) :=
    Ev.forall_imp.mpr fun y hy => hc y hy 0 le_top
  evt [h]
  exact zone_eq_near h

/-- Shell action preserves the cap: differentiate at fixed offset in the truncated
integral. Volume costs `4*(-m+10δ)` here after `4*m` in `kernel_x`, net `40δ`. -/
lemma slice_sym (b : Pel) {m d r : ℝ} {w : ℋ ℝ} {x : ℋ (X 4)} {Q : ℋ (X 4 → Mat 4)}
    {u : ℋ (X 4 → ℂ)} (hq : K.Sym d 0 Q x) (hr : d + 5*δ ≤ r)
    (h : ∀ y : ℋ (X 4), Ev (y ∈ box 0 (radius m)) →
      K.g.Sym ⊤ u (x+y) (fun _ => K.val ^ r) w) :
    K.g.Sym ⊤ (fun x => slice b m (Q x) (fun y => u (x+y))) x (fun _ => K.val ^ r)
      (w * K.val ^ (order b m + 40*δ)) := by
  simp only [slice_apply]
  refine (zone_sym (w := w * K.val ^ (order b m + 4*m)) ?_ ?_).mono (by vdom)
  · intro y hy n hn
    evt [(h y hy).uc n hn, hq.uc n hn] with hu q
    exact (hu.comp (f := fun p => p.1+p.2) (x, y) (contDiffAt_fst.add contDiffAt_snd)).mul
      (((kernel_smooth b m).of_le (WithTop.coe_le_coe.mpr hn)).comp_contDiffAt (x, y)
        ((q.comp (f := Prod.fst) (x, y) contDiffAt_fst).prodMk contDiffAt_snd))
  · intro y hy
    exact (h y hy).translate.mul ((kernel_x b m hq y).kcost hr)

/-! ## Removing spatial truncation -/

def full [Cur] (b : Pel) (m : ℝ) (q : Mat 4) (U : X 4 → ℂ) (x : X 4) :=
  ∫ y, U y * kernel b m q (y-x)

lemma full_alt [Cur] (b : Pel) (m : ℝ) (q : Mat 4) (U : X 4 → ℂ) (x : X 4) :
    full b m q U x = ∫ w, U (w+x) * kernel b m q w := by
  simpa only [full, add_sub_cancel_right] using
    (integral_add_right_eq_self (fun y => U y * kernel b m q (y-x)) x (μ := volume)).symm

lemma slice_tail [Cur] (b : Pel) (m : ℝ) (q : Mat 4) {U u : X 4 → ℂ} {x : X 4}
    (hU : Integrable (fun w => U (w+x) * kernel b m q w))
    (h : ∀ y ∈ box x (radius m), u y = U y) :
    full b m q U x - slice b m q (fun w => u (x+w)) =
      ∫ w in (box 0 (radius m))ᶜ, U (w+x) * kernel b m q w := by
  let F : X 4 → ℂ := (fun w => u (x+w)) * kernel b m q
  have he : F =ᵐ[volume.restrict (box 0 (radius m))]
      (fun w => U (w+x) * kernel b m q w) := by
    filter_upwards [ae_restrict_mem (box_meas ..)] with w hw
    change u (x+w) * _ = _
    have hw' : x+w ∈ box x (radius m) := by
      simpa only [box, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    rw [h _ hw', add_comm x w]
  have hi : IntegrableOn F (box 0 (radius m)) := hU.integrableOn.congr he.symm
  rw [full_alt, slice_apply, (zone m).eq hi, integral_congr_ae he]
  exact sub_eq_of_eq_add' (integral_add_compl (box_meas ..) hU).symm

lemma slice_full (b : Pel) {m : ℝ} {q : ℋ (Mat 4)} (hq : K.Bd 0 q)
    {s : ℋ ℝ} {U u : ℋ (X 4 → ℂ)} {x : ℋ (X 4)}
    (hU : K.g.MassDom volume U s)
    (h : ∀ y : ℋ (X 4), Ev (y ∈ box x (radius m)) → Ev (u y = U y))
    (a : ℝ) :
    K.g.Dom (slice b m q (fun w => u (x+w)) - full b m q U x) (s * K.val ^ a) := by
  have hv : K.g.MassDom volume (fun w => U (w+x)) s := by
    constructor
    · evt [hU.int] with hi
      exact hi.comp_add_right x
    · refine hU.bound.mono_left ?_
      evt []
      rw [integral_add_right_eq_self (fun y => ‖U y‖)]
  let F : ℋ (X 4 → ℂ) := fun w => U (w+x) * kernel b m q w
  have hF : K.g.MassDom volume F (s * K.val ^ (order b m + 4*m)) :=
    hv.scale _ (by
      evt [hv.int] with hi
      exact hi.aestronglyMeasurable.mul (kernel_cont ..).aestronglyMeasurable)
      (by
        intro w
        dsimp [F]
        vdom [(kernel_x (x := 0) (d := 0) b m (Gauge.Sym.kconst hq) w).kval])
  have ht : K.g.MassDom (volume.restrict (box 0 (radius m))ᶜ) F (s * K.val ^ a) := by
    apply (hv.restrict _).scale_on _ (p := fun w => w ∉ box 0 (radius m))
    · evt [hF.int] with hi
      exact hi.restrict.aestronglyMeasurable
    · evt []
      exact ae_restrict_mem (box_meas ..).compl
    · intro w hw
      dsimp [F]
      vdom [kernel_tail b m hq hw]
  refine ht.dom.mono_left ?_
  have he : Ev (∀ y ∈ box x (radius m), u y = U y) :=
    Ev.forall_imp.mpr h
  evt [he, hF.int] with he hi
  rw [norm_sub_rev, slice_tail b m q hi he]

/-! ## Untruncated (oscillatory) representation and equation -/

structure Nice (U : X 4 → ℂ) : Prop where
  int : Integrable U
  smooth : ContDiff ℝ ∞ (ft U)

omit [Epoch] in
lemma nice {S : Set (X 4)} (hs : IsCompact S)
    {U : X 4 → ℂ} (hi : Integrable U) (hu : Function.support U ⊆ S) :
    Nice U := by
  refine ⟨hi, contDiff_infty.2 fun n => contDiff_ft ?_⟩
  apply (integrableOn_iff_integrable_of_support_subset (s := S) ?_).mp
  · exact hi.integrableOn.continuousOn_smul (continuous_br.pow n).continuousOn hs
  · intro x hx
    exact hu (show U x ≠ 0 from fun h => hx (by simp [h]))

section

variable [Cur]

/-- Symbol multiplied by activation mask. -/
def signal (b : Pel) (m : ℝ) (q : Mat 4) (s : ℝ) (ξ : X 4) :=
  s • letter b m q ξ

/-- Inverse FT integrand (no symbol). -/
def tone (U : X 4 → ℂ) (x ξ : X 4) :=
  wave ξ x * (cvol 4 • ft U ξ)

def mode (b : Pel) (m : ℝ) (q : Mat 4) (s : ℝ) (U : X 4 → ℂ) (x ξ : X 4) :=
  signal b m q s ξ * tone U x ξ

/-- Oscillatory representation: integrate the tone multiplied by the symbol at
the point of evaluation. No spatial truncation. See `osc_full`. -/
def osc (b : Pel) (m : ℝ) (Q : X 4 → Mat 4) (μ : X 4 → ℝ) (U : X 4 → ℂ) (x : X 4) :=
  ift (fun ξ => signal b m (Q x) (μ x) ξ * ft U ξ) x

lemma osc_mode {b : Pel} {m : ℝ} {Q : X 4 → Mat 4} {μ : X 4 → ℝ} {U : X 4 → ℂ}
    {S : Set (X 4)} (hs : box 0 m ⊆ S) :
    osc b m Q μ U = (fun x => ∫ ξ in S, mode b m (Q x) (μ x) U x ξ) := by
  funext x
  rw [osc, ift, ← integral_smul, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_congr_ae (Eventually.of_forall fun ξ => by
      simp only [mode, tone, Complex.real_smul]; ring)
  · intro ξ hξ
    have h' : ξ ∉ box 0 m := fun hx => hξ (hs hx)
    simp [mode, signal, letter_out b m (Q x) h']

lemma osc_box (b : Pel) (m : ℝ) (Q : X 4 → Mat 4) (μ : X 4 → ℝ) (U : X 4 → ℂ) :
    osc b m Q μ U = (fun x => ∫ ξ in box 0 m, mode b m (Q x) (μ x) U x ξ) :=
  osc_mode (Set.Subset.refl _)

lemma osc_full {b : Pel} {m : ℝ} {Q : X 4 → Mat 4} {μ : X 4 → ℝ} {U : X 4 → ℂ}
    (h : Integrable U) (x : X 4) :
    osc b m Q μ U x = μ x • full b m (Q x) U x := by
  have hi : Integrable (signal b m (Q x) (μ x)) := (letter_integrable b m (Q x)).smul (μ x)
  rw [osc, ift_mul_ft hi h, full, ← integral_smul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  unfold signal
  simp only [ift_eq, ft_smul, Pi.smul_apply, neg_sub]
  rw [smul_comm (cvol 4) (μ x), mul_comm (U y), smul_mul_assoc, kernel]

omit [Epoch] [Cur] in
lemma tone_smooth {U : X 4 → ℂ} (h : Nice U) : ContDiff ℝ ∞ (Function.uncurry (tone U)) :=
  (contDiff_wave contDiff_snd contDiff_fst).mul ((h.smooth.comp contDiff_snd).const_smul _)

lemma mode_int (b : Pel) (m : ℝ) (q : Mat 4) (s : ℝ) {U : X 4 → ℂ} (h : Nice U) (x : X 4)
    {S : Set (X 4)} (hs : IsCompact S) :
    IntegrableOn (mode b m q s U x) S :=
  (((letter_cont b m q).const_smul s).mul
    ((tone_smooth h).continuous.uncurry_left x)).continuousOn.integrableOn_compact hs

/-- Oscillatory formula with coefficients frozen gives exact division. -/
lemma osc_top (m : ℝ) (q : Mat 4) (s : ℝ) {U : X 4 → ℂ} (h : Integrable U) (x : X 4) :
    ∑ i, ∑ j, q i j • pds [i, j] (osc W m (fun _ => q) (fun _ => s) U) x =
      osc S m (fun _ => q) (fun _ => s) U x := by
  unfold osc
  rw [principal_ift]
  · refine congrArg (fun f => ift f x) (funext fun ξ => ?_)
    rw [← smul_mul_assoc, signal, signal, ← letter_identity, smul_comm]
    rfl
  · exact ((letter_cont ..).const_smul s).mul (continuous_ft h)
  · have hs : HasCompactSupport (signal W m q s) :=
      (letter_compact W m q).smul_left (f := fun _ => s)
    exact hs.mul_right

end

/-! ## Application at one point -/

/-- Jet with weight `w`, derivative cost `f` and additional size `a`. -/
abbrev Local (x : ℋ (X 4)) (w : ℋ ℝ) (f a : ℝ) (u : ℋ (X 4 → ℂ)) :=
  K.g.Sym ⊤ u x (fun _ => K.val ^ f) (w * K.val ^ a)

/-- Actual operator for this shell (including mask and spatial truncation). -/
def part [Cur] (b : Pel) (m : ℝ) (Q : X 4 → Mat 4) (μ : X 4 → ℝ)
    (u : X 4 → ℂ) (x : X 4) :=
  μ x • slice b m (Q x) (fun y => u (x+y))

structure Control (Q : ℋ (X 4 → Mat 4)) (μ : ℋ (X 4 → ℝ)) (x : ℋ (X 4)) : Prop where
  q : K.Sym z 0 Q x
  mask : K.Sym z 0 μ x

section

variable {x : ℋ (X 4)} {Q : ℋ (X 4 → Mat 4)} {μ : ℋ (X 4 → ℝ)}
variable {U u : ℋ (X 4 → ℂ)} {w : ℋ ℝ} {a m f : ℝ}

lemma Control.signal_sym (h : Control Q μ x) (b : Pel) (m : ℝ) (ξ : ℋ (X 4)) :
    K.Sym (z+5*δ) (order b m) (fun y => signal b m (Q y) (μ y) ξ) x :=
  (h.mask.kcost (by price [δ_pos])).ksmul₀ (letter_x b m h.q ξ)

lemma Control.frozen (h : Control Q μ x) :
    Control (fun _ => Q x) (fun _ => μ x) x :=
  ⟨Gauge.Sym.kconst h.q.kval, Gauge.Sym.kconst h.mask.kval⟩

lemma Control.part_sym (h : Control Q μ x) (b : Pel) (hf : z + 5*δ ≤ f)
    (hu : ∀ y : ℋ (X 4), Ev (y ∈ box 0 (radius m)) → Local (x+y) w f a u) :
    Local x w f (a + order b m + 40*δ) (part b m Q μ u) := by
  have hs := slice_sym b h.q hf hu
  exact ((h.mask.kcost (by price [hf, δ_pos])).smul hs).mono (by vdom)

omit [Epoch] in
lemma wave_sym {ξ : ℋ (X 4)} (h : K.Bd m ξ) : K.Sym m 0 (wave ξ) x := by
  have near : K.FNear (fun _ => K.val ^ m) ξ 0 := fnear.mpr (by simpa)
  simp only [Scale.Sym, Real.rpow_zero, ← wave_axes]
  exact near.wave_sym _

omit [Epoch] in
lemma ft_dom (h : K.g.MassDom volume U w) (ξ : ℋ (X 4)) :
    K.g.Dom (ft U ξ) w :=
  h.bound.mono_left (by
    evt []
    exact (norm_ft_le U ξ).trans (le_abs_self _))

omit [Epoch] in
lemma tone_sym (h : K.g.MassDom volume U w) {ξ : ℋ (X 4)} (hξ : K.Bd m ξ) :
    K.g.Sym ⊤ (fun y => tone U y ξ) x (fun _ => K.val ^ m) w := by
  have hd : K.g.Dom (cvol 4 • ft U ξ) w := by vdom [ft_dom h ξ]
  exact ((wave_sym hξ).mul (Gauge.Sym.const hd)).mono (by vdom)

lemma Control.mode_c (h : Control Q μ x) (hU : Ev (Nice U)) (b : Pel) (m : ℝ)
    (ξ : ℋ (X 4)) :
    UCAt ⊤ (fun p => mode b m (Q p.1) (μ p.1) U p.1 p.2) (x, ξ) := by
  intro n hn
  evt [h.q.uc n hn, h.mask.uc n hn, hU] with q p hg
  have hn' := WithTop.coe_le_coe.mpr hn
  exact ((p.comp (f := Prod.fst) (x, ξ) contDiffAt_fst).smul
    (((letter_smooth b m).of_le hn').comp_contDiffAt (x, ξ)
      ((q.comp (f := Prod.fst) (x, ξ) contDiffAt_fst).prodMk contDiffAt_snd))).mul
        ((tone_smooth hg).of_le hn').contDiffAt

/-- By differentiation at fixed frequency in the oscillatory formula, jet bounds
with cost `m` independent of the input cap. -/
lemma Control.osc_sym (h : Control Q μ x) (b : Pel) (hm : z+5*δ ≤ m)
    (hU : Ev (Nice U)) (hi : K.g.MassDom volume U (w * K.val ^ a)) :
    Local x w m (a + order b m + 4*m) (osc b m Q μ U) := by
  simp only [osc_box]
  refine (box_sym (w := K.val ^ order b m * (w * K.val ^ a)) ?_ ?_).mono (by vdom)
  · exact fun ξ _ => h.mode_c hU b m ξ
  · exact fun ξ hξ => ((h.signal_sym b m ξ).kcost hm).mul (tone_sym hi (box_zero hξ))

/-- And freezing coefficients here incurs a smaller error: in the subtracted
symbol, value vanishes exactly at `x`, while derivatives have cost `z+5δ`
rather than `m`. -/
lemma Control.osc_freeze (h : Control Q μ x) (b : Pel) (hm : z+5*δ ≤ m)
    (hU : Ev (Nice U)) (hi : K.g.MassDom volume U (w * K.val ^ a)) :
    Local x w m (a + order b m + 4*m + (z + 5*δ - m))
      (osc b m Q μ U - osc b m (fun _ => Q x) (fun _ => μ x) U) := by
  simp only [osc_box]
  let df : ℋ (X 4 → X 4 → ℂ) := fun y ξ =>
    mode b m (Q y) (μ y) U y ξ - mode b m (Q x) (μ x) U y ξ
  have hc (ξ : ℋ (X 4)) (_ : Ev (ξ ∈ box 0 m)) :
      UCAt ⊤ (Function.uncurry df) (x, ξ) := by
    intro n hn
    evt [h.mode_c hU b m ξ n hn, h.frozen.mode_c hU b m ξ n hn] with h₁ h₂
    exact h₁.sub h₂
  let cost := order b m + z + 5*δ - m
  have hd (ξ : ℋ (X 4)) (hξ : Ev (ξ ∈ box 0 m)) :
      K.g.Sym ⊤ (fun y => df y ξ) x (fun _ => K.val ^ m)
        (K.val ^ cost * (w * K.val ^ a)) := by
    simp only [df, mode, ← sub_mul]
    have hf := (h.signal_sym b m ξ).sub (h.frozen.signal_sym b m ξ)
    apply Gauge.Sym.mul _ (tone_sym hi (box_zero hξ))
    apply Gauge.Drift.ksym (hf.drift.kpay hm (by unfold cost; price))
    simp only [sub_self]
    vdom
  refine ((box_sym hc hd).mono (by unfold cost; vdom)).congr ?_
  evt [hU]
  refine Eventually.of_forall fun y => (integral_sub ?_ ?_).symm
  all_goals exact mode_int _ _ _ _ hU _ (box_compact ..)

/-- Value difference between `part` and `osc` negligible relative to weight,
by localization of the kernel. Only need matching input on the reach. -/
lemma Control.truncate (h : Control Q μ x) (b : Pel)
    (hi : K.g.MassDom volume U (w * K.val ^ a))
    (he : ∀ y : ℋ (X 4), Ev (y ∈ box x (radius m)) → Ev (u y = U y))
    (p : ℝ) :
    K.g.Dom (part b m Q μ u x - osc b m Q μ U x) (w * K.val ^ p) := by
  have hs := slice_full b h.q.kval hi he (p-a)
  refine ((h.mask.val.smul hs).trans (by vdom)).congr ?_
  evt [hi.int] with hu
  rw [smul_sub, osc_full hu]; rfl

end

/-! ## Local one-shell defects -/

namespace Local
omit [Epoch]

variable {x : ℋ (X 4)} {w : ℋ ℝ} {u : ℋ (X 4 → ℂ)} {f a : ℝ}

private lemma weight (f a : ℝ) (w : ℋ ℝ) (v : List (Fin 4)) :
    Ev ((w * K.val ^ a) * (v.map (fun _ => K.val ^ f)).prod =
      w * K.val ^ (a + f * v.length)) := by
  evt []
  simp [List.map_const', Real.rpow_add K.pos, Real.rpow_mul K.pos.le, mul_assoc]

lemma word (h : Local x w f a u) (v : List (Fin 4)) :
    K.g.Dom (pds v u x) (w * K.val ^ (a + f * v.length)) :=
  (h.bound v le_top).trans (by vdom [weight f a w v])

lemma rapid
    (h : ∀ y : ℋ (X 4), K.Bd (-f) (y-x) → Local y w f a u)
    (hb : ∀ y : ℋ (X 4), K.Bd (-f) (y-x) → ∀ p : ℝ, K.g.Dom (u y) (w * K.val ^ p))
    (d p : ℝ) :
    Local x w d p u := by
  have hh (p : ℝ) : Local x w f p u := by
    have small (z : ℋ (X 4)) (hz : K.g.Box (fun _ => K.val ^ f) z 1) : K.Bd (-f) z :=
      K.bd_iff_dom.mpr (Gauge.Dom.of_coord (by intro i; vdom [hz i]))
    apply Gauge.renew_box (by intro; vdom)
    · exact ⟨a-p, fun y hy => (h y (small _ hy)).mono (by vdom)⟩
    · exact fun y hy => hb y (small _ hy) p
  refine ⟨(hh p).uc, fun v _ _ => ?_⟩
  exact ((hh (p + d * v.length - f * v.length)).word v).trans
    (by vdom [weight d p w v])

lemma raise (h : Local x w f a u) {b d : ℝ} (hd : f ≤ d) (hb : a ≤ b) :
    Local x w d b u :=
  (h.cost (fun _ => by vdom [hd])).mono (by vdom [hb])

lemma of_sub {v : ℋ (X 4 → ℂ)} (h : Local x w f a (u-v)) (hv : Local x w f a v) :
    Local x w f a u := by simpa only [Pi.sub_apply, sub_add_cancel] using! h.add hv

end Local

omit [Epoch] in
lemma mass_support {w : ℋ ℝ} {S : ℋ (Set (X 4))} {U : ℋ (X 4 → ℂ)}
    (hs : Ev (IsCompact S)) {a b : ℝ} (hv : K.Bd b (volume.real S))
    (hi : Ev (Integrable U)) (hsu : Ev (Function.support U ⊆ S))
    (h : ∀ y : ℋ (X 4), Ev (y ∈ S) → K.g.Dom (U y) (w * K.val ^ a)) :
    K.g.MassDom volume U (w * K.val ^ (a+b)) :=
  (Gauge.MassDom.of_support (μ := volume) (by evt [hs]; exact hs.measurableSet)
    (by evt [hs]; exact hs.measure_lt_top.ne) (by evt [hi]; exact hi.aestronglyMeasurable)
    hsu h).trans (by vdom [hv])

omit [Epoch] in
lemma indicator_packet {w : ℋ ℝ} {S : ℋ (Set (X 4))} {u : ℋ (X 4 → ℂ)}
    (hs : Ev (IsCompact S)) {a b : ℝ} (hv : K.Bd b (volume.real S))
    (hc : Ev (ContinuousOn u S))
    (h : ∀ y : ℋ (X 4), Ev (y ∈ S) → K.g.Dom (u y) (w * K.val ^ a)) :
    Ev (Nice (S.indicator u)) ∧ K.g.MassDom volume (S.indicator u) (w * K.val ^ (a+b)) := by
  have hi : Ev (Integrable (S.indicator u)) := by
    evt [hc, hs]
    exact (integrable_indicator_iff hs.measurableSet).mpr (hc.integrableOn_compact hs)
  have hsu : Ev (Function.support (S.indicator u) ⊆ S) := by
    evt []
    exact Set.support_indicator_subset
  constructor
  · evt [hs, hi, hsu]
    exact nice hs hi hsu
  refine mass_support hs hv hi hsu ?_
  intro y hy
  exact (h y hy).mono_left (by evt [hy]; rw [Set.indicator_of_mem hy])

/-- Input assumptions near a point, for one shell. -/
structure Site (m f a : ℝ) (x : ℋ (X 4)) (w : ℋ ℝ) (Q : ℋ (X 4 → Mat 4))
    (μ : ℋ (X 4 → ℝ)) (u : ℋ (X 4 → ℂ)) : Prop where
  level : e ≤ m
  cap : z + 5*δ ≤ f
  ctrl (y : ℋ (X 4)) : K.Bd (-m+12*δ) (y-x) → Control Q μ y
  data (y : ℋ (X 4)) : K.Bd (-m+12*δ) (y-x) → Local y w f a u

namespace Site

variable {m f a : ℝ} {x : ℋ (X 4)} {Q : ℋ (X 4 → Mat 4)} {w : ℋ ℝ}
  {μ : ℋ (X 4 → ℝ)} {u : ℋ (X 4 → ℂ)} (h : Site m f a x w Q μ u)

include h

lemma here : Control Q μ x := h.ctrl x (by vdom)

variable [Ladder]

/-- Freeze one shell on an input localized to the reach. The resulting
oscillatory model has exact division at `x` by `osc_top`. Both the actual
operator and the error have jet bounds at shell cost `m`, with a further
gain for the error. Hence the actual division has small first derivatives
and incurs a small defect (next lemmas). -/
lemma comparison :
    ∃ U : ℋ (X 4 → ℂ), Ev (Nice U) ∧ ∀ b : Pel,
      Local x w m (a + order b m + 48*δ) (part b m Q μ u) ∧
      Local x w m (a + order b m + 48*δ + (z+5*δ-m))
        (part b m Q μ u - osc b m (fun _ => Q x) (fun _ => μ x) U) := by
  -- fixed data box around x
  let R := -m+12*δ
  let S : ℋ (Set (X 4)) := box x R
  let U : ℋ (X 4 → ℂ) := S.indicator u
  have hc : Ev (ContinuousOn u S) := by
    change Ev (∀ y ∈ S, ContinuousWithinAt u S y)
    refine Ev.forall_imp.mpr fun y hy => ?_
    evt [(h.data y (box_bd hy)).uc 0 le_top] with hh
    exact hh.continuousAt.continuousWithinAt
  obtain ⟨hU, hi⟩ : Ev (Nice U) ∧ K.g.MassDom volume U (w * K.val ^ (a + 4 * R)) :=
    indicator_packet (boxes x R) (box_volume x R) hc fun y hy => (h.data y (box_bd hy)).val
  refine ⟨U, hU, ?_⟩
  intro b
  have hm : z+5*δ ≤ m := by price [h.level]
  have ho := h.here.osc_sym b hm hU hi
  -- truncation error negligible relative to weight, also after differentiation
  have hn (p : ℝ) : Local x w m p (part b m Q μ u - osc b m Q μ U) := by
    have ctrl (y : ℋ (X 4)) (hy : K.Bd (-max f m) (y-x)) : Control Q μ y :=
      h.ctrl y (hy.mono (by price))
    apply Local.rapid (f := max f m) (a := a + order b m + 48*δ)
    · intro y hy
      have hc' := ctrl y hy
      have hp : Local y w f (a + order b m + 40*δ) (part b m Q μ u) :=
        hc'.part_sym b h.cap fun t ht => h.data _ (by vdom [hy, box_zero ht])
      exact (hp.raise (le_max_left ..) (by price)).sub
        ((hc'.osc_sym b hm hU hi).raise (le_max_right ..) (by unfold R; price))
    · intro y hy p
      apply (ctrl y hy).truncate b hi _ p
      intro t ht
      have hv : Ev (t ∈ S) := box_of (a := radius m) (by vdom [hy, box_bd ht])
        (by unfold R; price)
      evt [hv]
      exact (Set.indicator_of_mem hv _).symm
  -- combine with oscillatory estimates
  constructor
  · exact (hn _).of_sub (ho.raise le_rfl (by unfold R; price))
  refine ((hn _).add ((h.here.osc_freeze b hm hU hi).raise le_rfl
    (by unfold R; price))).congr ?_
  evt []
  exact Eventually.of_forall fun y => by simp only [Pi.sub_apply, sub_add_sub_cancel]

lemma pd_gain (i : Fin 4) :
    K.g.Dom (pd i (part W m Q μ u) x) (w * K.val ^ (a - 0.5*e)) := by
  obtain ⟨_, _, h'⟩ := h.comparison
  have h1 := (h' W).1.word [i]
  simp only [order, List.length_singleton, Nat.cast_one] at h1
  exact h1.trans (by vdom [h.level])

omit h [Epoch] [Ladder] in
private lemma defect_sub (q : Mat 4) (x : X 4) (P F : Pel → X 4 → ℂ)
    (h₁ : CAt (2:ℕ) (P W) x) (h₂ : CAt (2:ℕ) (P W - F W) x)
    (h₃ : (∑ i, ∑ j, q i j • pds [i, j] (F W) x) = F S x) :
    (∑ i, ∑ j, q i j • pds [i, j] (P W) x) - P S x =
    (∑ i, ∑ j, q i j • pds [i, j] (P W - F W) x) - (P S - F S) x := by
  have hF : CAt (2:ℕ) (F W) x := by
    simpa only [Pi.sub_apply, sub_sub_cancel] using! h₁.sub h₂
  have hp (i j) :
      pds [i, j] (P W - F W) x = pds [i, j] (P W) x - pds [i, j] (F W) x :=
    pds_sub _ h₁ hF
  simp only [hp, smul_sub, Finset.sum_sub_distrib, h₃, Pi.sub_apply]
  abel

lemma defect :
    K.g.Dom
      ((∑ i, ∑ j, Q x i j • pds [i, j] (part W m Q μ u) x) - part S m Q μ u x)
      (w * K.val ^ (a - 0.5*e)) := by
  obtain ⟨U, hU, hb⟩ := h.comparison
  let P : ℋ (Pel → X 4 → ℂ) := fun b => part b m Q μ u
  let F : ℋ (Pel → X 4 → ℂ) := fun b => osc b m (fun _ => Q x) (fun _ => μ x) U
  have hd : K.g.Dom
      ((∑ i, ∑ j, Q x i j • pds [i, j] (P W - F W) x) - (P S - F S) x)
      (w * K.val ^ (a - 0.5*e)) := by
    apply Gauge.Dom.sub
    · refine Gauge.Dom.sum _ fun i _ => Gauge.Dom.sum _ fun j _ => ?_
      have he := (hb W).2.word [i, j]
      simp only [order, List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one] at he
      exact (((h.here.q.apply i).apply j).val.smul he).trans (by vdom [h.level])
    · exact (hb S).2.val.trans (by simp only [order]; vdom [h.level])
  refine hd.mono_left ?_
  evt [hU, (hb W).1.uc 2 le_top, (hb W).2.uc 2 le_top] with hU h₁ h₂
  exact (congrArg norm (defect_sub (Q x) x P F h₁ h₂ (osc_top m _ _ hU.int x))).le

end Site

/-! ## Opening the operator -/

section

variable [Cur]

lemma core_eq (T : Pel) (q : Mat 4) (u : X 4 → ℂ) :
    T.core q u = ∑ n ∈ grid, slice T (level (n+1)) q u := by
  exact LinearMap.sum_apply ..

lemma op_eq (T : Pel) (Q : X 4 → Mat 4) (μ : X 4 → ℝ) (u : X 4 → ℂ) :
    T.op Q μ u = fun x => ∑ n ∈ grid, part T (level (n+1)) Q μ u x := by
  funext x
  rw [op_apply, core_eq, Finset.smul_sum]
  rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Build
