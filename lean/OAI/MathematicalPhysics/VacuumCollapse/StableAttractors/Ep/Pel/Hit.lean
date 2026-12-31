module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Core
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Build.Kernel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFDetect -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFWindows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave

-- internal

/-!
# Wavefront of elliptic cutoff remainder (Beam)

The cutoff runs from exponent `e` to `.2`. Strictly in between
(in powers), a gap of unit order after directional normalization
(on either side of characteristic) suffices for its symbol to equal
one, where fully activated. We leave a margin at high frequency,
stating results for input cap ≤ .1 and resolution `K^(2*z)`.

Test through all spectral slices at once, detecting a hit of one
integrand of the combined remainder symbol. That symbol is slow:
we can identify the input frequency within resolution.
And it cancels in the elliptic directions under full activation.

The frequency slices here are a standard finite sum (as in the defect
calculation), with spacing much smaller than resolution exponent.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel

noncomputable section
open scoped Price VDom
set_option autoImplicit false

open scoped Accelerate

-- begin internal

section
namespace Build

open Filter MeasureTheory Torus

variable [Epoch]

omit [Epoch] in
lemma testing (χ f : X 4 → ℂ) (ξ : X 4) :
    Axes.test χ f ξ = ∫ y in tsupport χ, wave (-ξ) y * χ y * f y := by
  simp only [Axes.test, Axes.ft, wave_axes, smul_eq_mul, ← mul_assoc]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
  rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_mul]

omit [Epoch] in
lemma test_fold {χ f : X 4 → ℂ} (ξ : X 4) {b : X 4 → X 4 → ℂ} {s : Set (X 4)}
    (hc : IsCompact (tsupport χ)) (hχ : Continuous χ)
    (hf : ContinuousOn f (tsupport χ)) (hs : IsCompact s)
    (hb : ContinuousOn (Function.uncurry b) (tsupport χ ×ˢ s)) :
    Axes.test χ f ξ - (∫ η in s, Axes.test χ (fun y => b y η) ξ) =
      ∫ y in tsupport χ, wave (-ξ) y * χ y * (f y - ∫ η in s, b y η) := by
  have ha : Continuous fun y => wave (-ξ) y * χ y := by fun_prop
  have hi : Integrable (Function.uncurry fun y η => wave (-ξ) y * χ y * b y η)
      ((volume.restrict (tsupport χ)).prod (volume.restrict s)) := by
    rw [Measure.prod_restrict]
    exact (((ha.comp continuous_fst).continuousOn).mul hb).integrableOn_compact (hc.prod hs)
  simp only [testing, mul_sub, ← integral_const_mul]
  rw [← integral_integral_swap hi]
  exact (integral_sub ((ha.continuousOn.mul hf).integrableOn_compact hc)
    hi.integral_prod_left).symm

/-- A significant test, computed to negligible errors by an integral over
a moderate box, detects a hit of one integrand. -/
lemma detect {x ξ : ℋ (X 4)} {χ f : ℋ (X 4 → ℂ)} (hχ : K.Aperture zoom x χ)
    (hf : Ev (ContinuousOn f (tsupport χ))) (ht : ¬ K.Negl (Axes.test χ f ξ))
    {b : ℋ (X 4 → X 4 → ℂ)}
    (hb : Ev (ContinuousOn (Function.uncurry b) (tsupport χ ×ˢ box 0 1)))
    (he : ∀ y : ℋ (X 4), Ev (y ∈ tsupport χ) →
      K.Negl (f y - ∫ η in box 0 1, b y η)) :
    ∃ η : ℋ (X 4), K.Hit zoom (fun y => b y η) x ξ := by
  have hc : Ev (IsCompact (tsupport χ)) := (hχ.suppMod resolution).compact
  have hcχ : Ev (Continuous χ) := ((hχ.field resolution).smooth 0).mono fun h => h.continuous
  have hv : K.Modt (volume.real (tsupport χ)) := by
    obtain ⟨a, ha⟩ := resolution.vol.1
    exact ⟨a, .of_dom ((hχ.volume resolution).trans ha.dom)⟩
  have hn : K.Negl (∫ y in tsupport χ,
      wave (-ξ) y * χ y * (f y - ∫ η in box 0 1, b y η)) :=
    .setIntegral (hc.mono fun h => h.measure_lt_top) hv fun y hy => by
      vdom [wave_bd (-ξ) y, (hχ.sym y).val, he y hy]
  by_contra! no
  have hn' : K.Negl (∫ η in box 0 1, Axes.test χ (fun y => b y η) ξ) :=
    .setIntegral (.all measure_closedBall_lt_top) (box_volume _ _).modt fun η _ =>
      by_contra fun h => no η (Scale.hit_iff.mpr ⟨χ, hχ, h⟩)
  refine ht ((hn.add hn').congr ?_)
  evt [hc, hcχ, hf, hb]
  rw [← test_fold ξ hc hcχ hf (box_compact _ _) hb, sub_add_cancel]

/-! ### Combined remainder symbol -/

section
variable [Cur]

def residual (q : Mat 4) (s : ℝ) (η : X 4) : ℂ :=
  1 - ∑ n ∈ grid, signal S (level (n+1)) q s η

def beam (Q : X 4 → Mat 4) (μ : X 4 → ℝ) (U : X 4 → ℂ) (y η : X 4) : ℂ :=
  residual (Q y) (μ y) η * tone U y η

lemma beam_cont {Q : X 4 → Mat 4} {μ : X 4 → ℝ} {U : X 4 → ℂ} {y : X 4}
    (hq : ContinuousAt Q y) (hm : ContinuousAt μ y) (hU : Nice U) (η : X 4) :
    ContinuousAt (Function.uncurry (beam Q μ U)) (y, η) := by
  unfold Function.uncurry beam residual
  refine (continuousAt_const.sub ?_).mul (tone_smooth hU).continuous.continuousAt
  refine tendsto_finsetSum _ ?_
  intro n _
  exact (hm.comp (x := (y, η)) continuousAt_fst).smul
    ((letter_smooth S _).continuous.continuousAt.comp
      ((hq.comp (x := (y, η)) continuousAt_fst).prodMk continuousAt_snd))

lemma integrate [Ladder] (Q : X 4 → Mat 4) (μ : X 4 → ℝ)
    {U : X 4 → ℂ} (h : Nice U) (y : X 4) :
    (∫ η in box 0 1, beam Q μ U y η) = (∫ η in box 0 1, tone U y η) -
      ∑ n ∈ grid, osc S (level (n+1)) Q μ U y := by
  have ht : IntegrableOn (tone U y) (box 0 1) :=
    ((tone_smooth h).continuous.uncurry_left y).continuousOn.integrableOn_compact
      (box_compact _ _)
  have hm (n : ℕ) (_ : n ∈ grid) := mode_int S (level (n+1)) (Q y) (μ y) h y (box_compact 0 1)
  simp only [beam, residual, sub_mul, one_mul, Finset.sum_mul]
  refine (integral_sub ht (integrable_finsetSum _ hm)).trans ?_
  rw [integral_finsetSum _ hm]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  exact (congrFun (osc_mode (box_mono _ (by price [level_le hn]))) y).symm

end

variable {x y ξ η : ℋ (X 4)} {Q : ℋ (X 4 → Mat 4)} {μ : ℋ (X 4 → ℝ)}
variable {u U χ ψ : ℋ (X 4 → ℂ)}

lemma Control.residual_sym [Ladder] (h : Control Q μ y) (η : ℋ (X 4)) :
    K.Sym (2*z) 0 (fun y => residual (Q y) (μ y) η) y := by
  unfold residual
  refine Gauge.Sym.sub (Gauge.Sym.kconst (by vdom)) (Gauge.Sym.sum _ fun n _ => ?_)
  exact (h.signal_sym S _ η).kcost (by price)

/-- One integrand detects significant FT, and its frequency, and an active
remainder symbol. -/
lemma beam_hit [Ladder] (h : ∀ y : ℋ (X 4), K.XNear zoom x y → Control Q μ y)
    (hit : K.Hit zoom (fun y => beam Q μ U y η) x ξ) (hu : K.Modt (ft U η)) :
    ¬ K.Negl (ft U η) ∧ K.FNear zoom ξ η ∧
      ∃ y : ℋ (X 4), K.XNear zoom x y ∧ ¬ K.Negl (residual (Q y) (μ y) η) := by
  obtain ⟨y, hy, hn⟩ := hit.val resolution
  unfold beam tone at hn
  refine ⟨fun h0 => hn ?_, ?_, y, hy, fun h0 => hn (by vdom [wave_bd η y, h0, hu])⟩
  · vdom [((h y hy).residual_sym η).kval, wave_bd η y, h0]
  have demod : K.Hit zoom
      (fun y => residual (Q y) (μ y) η * (cvol 4 • ft U η)) x (ξ - η) := by
    apply (Scale.hit_wave_iff η).mp
    refine hit.change fun y _ => ?_
    evt []
    rw [wave_axes, smul_eq_mul, beam, tone, mul_left_comm]
  obtain ⟨a, ha⟩ := hu
  have hc : K.Bd a (cvol 4 • ft U η) := by vdom [ha]
  have hf := demod.freq resolution resolution (fun _ => .refl) (0+a)
    (fun y hy => ((h y hy).residual_sym η).kmul (Gauge.Sym.kconst hc))
  simpa only [Scale.FNear, sub_zero] using hf

/-! ### Cut the input on larger aperture -/

variable {a : ℝ}

lemma larger [Ladder] (hχ : K.Aperture zoom x χ) :
    ∃ ψ : ℋ (X 4 → ℂ), K.Aperture zoom x ψ ∧
      ∀ y t : ℋ (X 4), Ev (y ∈ tsupport χ) → K.Bd (-0.8*e) (t-y) → Ev (ψ t = 1) := by
  have allnear (t : ℋ (X 4)) (ht : Ev (t ∈ {t | ∃ y ∈ tsupport χ, t ∈ box y (-0.7*e)})) :
      K.XNear zoom x t := by
    simp only [Set.mem_ofPred_eq, Ev.exists_iff, Ev.and_iff] at ht
    obtain ⟨y, hy, ht⟩ := ht
    exact (hχ.tsupp resolution hy).trans (near.mpr (by vdom [box_bd ht]))
  obtain ⟨ψ, hψ, he⟩ := Scale.exists_aperture resolution _ allnear
  refine ⟨ψ, hψ, fun y t hy ht => ?_⟩
  have ht' := box_of ht (by price : -0.8*e < -0.7*e)
  evt [he, hy, ht']
  exact (he t ⟨y, hy, ht'⟩).eq_of_nhds

omit [Epoch] in
structure Packet (U : ℋ (X 4 → ℂ)) : Prop where
  cap : ∃ a, ∀ y : ℋ (X 4), K.Sym 0.1 a U y
  supp : K.SuppMod U

lemma packet [Ladder] (hp : K.Aperture zoom x ψ)
    (hu : ∀ y : ℋ (X 4), K.XNear zoom x y → K.Sym 0.1 a u y) :
    Packet (fun y => ψ y * u y) := by
  refine ⟨⟨0+a, fun y => ?_⟩, hp.supp_smul resolution u⟩
  by_cases hy : K.XNear zoom x y
  · have hs : K.Sym (2*z) 0 ψ y := (hp.sym y).mono (by vdom)
    exact (hs.kcost (by price)).kmul (hu y hy)
  · have hs : K.Sym 0.1 (0+a) (fun _ => (0:ℂ)) y := Gauge.Sym.kconst (by vdom)
    refine hs.congr ?_
    evt [hp.off resolution hy] with he
    filter_upwards [he] with t ht
    rw [ht, Pi.zero_apply, zero_mul]

section
omit [Epoch]

lemma Packet.freq (h : Packet U) (hn : ¬ K.Negl (ft U η)) : K.Bd 0.1 η := by
  obtain ⟨_, hc⟩ := h.cap
  exact ft_freq hc h.supp hn

lemma Packet.fieldOK (h : Packet U) : K.FieldOK U := by
  obtain ⟨_, hc⟩ := h.cap
  exact fun t => jetMod (hc t)

lemma Packet.good (h : Packet U) : Ev (Nice U) := by
  evt [h.supp.compact, h.fieldOK.integrable_ev h.supp] with hc hi
  exact nice hc hi (subset_tsupport _)

lemma Packet.mass (h : Packet U) : ∃ b : ℝ, K.g.MassDom volume U (1 * K.val ^ b) := by
  obtain ⟨a, hc⟩ := h.cap
  obtain ⟨x, b, hb⟩ := h.supp.ball
  refine ⟨a + 4*b, mass_support (boxes x b) (box_volume x b) ?_ ?_ (fun y _ => ?_)⟩
  · evt [h.good] with hg; exact hg.int
  · evt [hb]; exact (subset_tsupport _).trans hb
  · vdom [(hc y).kval]

lemma Packet.inversion (h : Packet U) (y : ℋ (X 4)) :
    K.Negl (U y - ∫ η in box 0 1, tone U y η) := by
  simpa only [tone, mul_smul_comm, integral_smul, cvol, Fintype.card_fin,
    wave_axes, ft_axes, smul_eq_mul] using
    h.fieldOK.inversion_cut h.supp (box 0 1) (by evt []; exact box_meas _ _)
      (fun η hn => box_zero_of (h.freq (by simpa only [ft_axes] using hn)) (by price)) y

end

variable [Ladder]

lemma Control.approximate (h : Control Q μ y) (hU : Packet U)
    (he : ∀ t : ℋ (X 4), K.Bd (-0.8*e) (t-y) → Ev (u t = U t)) :
    K.Negl ((u - S.op Q μ u) y - ∫ η in box 0 1, beam Q μ U y η) := by
  obtain ⟨a, ha⟩ := hU.mass
  have hop : K.Negl (S.op Q μ u y - ∑ n ∈ grid, osc S (level (n+1)) Q μ U y) := by
    simp only [op_eq, ← Finset.sum_sub_distrib]
    intro p
    refine K.bd_iff_dom.mpr (Gauge.Dom.sum _ fun n _ => ?_)
    simpa only [one_mul] using h.truncate S (m := level (n+1)) ha
      (fun t ht => he t ((box_bd ht).mono (by price [level_ge (n+1)]))) p
  refine ((hU.inversion y).sub hop).congr ?_
  evt [hU.good, he y (by vdom)] with hg he'
  rw [integrate Q μ hg y, Pi.sub_apply, he']
  abel

/-! ### Detection on ready views -/

variable {d : View K (X 4)}

omit [Ladder] in
lemma place (h : Ready (1.04*z) d Q μ) (hx : d.has x) (hy : K.XNear zoom x y) : d.has y :=
  (h.ball hx ((near.mp hy.symm).mono (by price [show 0 < z from Epoch.tiny_pos _]))).1

omit [Ladder] in
lemma control (h : Ready (1.04*z) d Q μ) (hx : d.has x) (hy : K.XNear zoom x y) : Control Q μ y :=
  ⟨h.principal.bare_sym (by price [show 0 < z from Epoch.tiny_pos _]) _ (place h hx hy),
    h.mask.bare_sym (by price [show 0 < z from Epoch.tiny_pos _]) _ (place h hx hy)⟩

/-- Pass any hit through a cutoff remainder. It requires an active remainder
symbol at some nearby pair of point and frequency. -/
lemma pass (h : Ready (1.04*z) d Q μ) (hx : d.has x) (hu : d.bare.Cap 0.1 u)
    (hit : K.Hit zoom (u - S.op Q μ u) x ξ) :
    K.Hit zoom u x ξ ∧ ∃ y η : ℋ (X 4), K.XNear zoom x y ∧
      K.Bd (2*z) (ξ - η) ∧ K.Bd 0.1 η ∧ ¬ K.Negl (residual (Q y) (μ y) η) := by
  obtain ⟨χ, hχ, ht⟩ := Scale.hit_iff.mp hit
  obtain ⟨ψ, hp, he⟩ := larger hχ
  let U : ℋ (X 4 → ℂ) := fun y => ψ y * u y
  have hU : Packet U := by
    obtain ⟨_, hu⟩ := hu
    exact packet hp fun y hy => hu.bare_sym (by norm_num) _ (place h hx hy)
  have hc (y : ℋ (X 4)) (hy : Ev (y ∈ tsupport χ)) : Control Q μ y :=
    control h hx (hχ.tsupp resolution hy)
  have hb : ∃ η : ℋ (X 4), K.Hit zoom (fun y => beam Q μ U y η) x ξ := by
    refine detect hχ ?_ ht ?_ ?_
    · have hd := hu.sub (h.bare.op_cap S (by price) hu)
      refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
      evt [(hd.uc y (place h.bare hx (hχ.tsupp resolution hy))).continuous] with hc'
      exact hc'.continuousWithinAt
    · simp only [ContinuousOn, Prod.forall, Set.mem_prod, Ev.forall_iff,
        Ev.imp_iff, Ev.and_iff]
      rintro y η ⟨hy, _⟩
      evt [(hc y hy).q.uc.continuous, (hc y hy).mask.uc.continuous, hU.good] with hq hm hg
      exact (beam_cont hq hm hg η).continuousWithinAt
    · refine fun y hy => (hc y hy).approximate hU (fun t ht' => ?_)
      evt [he y t hy ht'] with he'
      exact (by simp only [U, he', one_mul])
  obtain ⟨η, hb⟩ := hb
  obtain ⟨_, hmass⟩ := hU.mass
  obtain ⟨hn, hξη, y, hy, ha⟩ :=
    beam_hit (fun _ => control h hx) hb (by vdom [ft_dom hmass η])
  have hitη : K.Hit zoom u x η :=
    Scale.hit_iff.mpr ⟨ψ, hp, by simpa only [Axes.test, ft_axes, smul_eq_mul] using hn⟩
  exact ⟨hitη.move resolution (.refl _) hξη.symm, y, η, hy,
    fnear.mp hξη, hU.freq hn, ha⟩

/-! ### Radial cancellation in elliptic directions -/

section

variable {q q' : ℋ (Mat 4)} {m : ℝ}

variable (hq : K.Bd 0 q) (hq' : K.Bd (-z) (q'-q))
  (hg : K.Lo 0 (q.bil ξ ξ / ‖ξ‖ ^ 2)) (hn : K.Bd (2*z) (ξ-η))

include hq hq' hg hn

/-- If the radial factor matters, the perturbed quadratic form opens
the angular cutoff. -/
lemma angular_open (hm : e ≤ m)
    (hb : K.Bd m η) (hl : K.Lo (m-δ) η) :
    Ev (angular S (K.val ^ gap m * principal q' η) = 1) := by
  have hb' : K.Bd m ξ := by vdom [hb, hn, hm]
  have hl' : K.Lo (m-δ) ξ := by vdom [hl, hn, hm]
  have h0 : K.Lo (2*m-2*δ) (q.bil ξ ξ) := by
    have hp := hl'.norm.pow 2
    refine ((hg.mul hp).mono (by price)).congr ?_
    have hne : Ev (‖ξ‖ ^ 2 ≠ 0) := by vdom [hp]
    evt [hne]
    exact div_mul_cancel₀ _ hne
  have h1 : K.Bd (2*m-z) (q'.bil η η - q.bil ξ ξ) := by
    have ha := hq'.bil hb hb
    have hb1 := hq.bil hn hb
    have hb2 := hq.bil hb' hn
    simp only [Mat.sub_bil, Mat.bil_sub_left, Mat.bil_sub_right] at ha hb1 hb2
    vdom [ha, hb1, hb2, hm]
  have h2 : Ev (1 ≤ ‖K.val ^ gap m * principal q' η‖) := by
    unfold principal
    vdom [h0, h1]
  evt [h2]
  rw [angular, bump_zero h2, sub_zero]

lemma radial (hm : e ≤ m) :
    Ev (letter S m q' η = Complex.ofReal (low m η) - Complex.ofReal (low (m-δ) η)) := by
  have hδ : m-δ ≤ m := by price
  simp only [letter, order, Real.rpow_zero, one_mul, ← Complex.ofReal_sub]
  by_cases hl : K.Lo (m-δ) η
  swap
  · evt [low_one hl, low_one (m := m) (fun h => hl (h.mono hδ))] with h₁ h₂
    rw [h₁, h₂, sub_self, zero_mul]
  by_cases hb : Ev (η ∈ box 0 m)
  · evt [angular_open hq hq' hg hn hm (box_zero hb) hl] with he
    rw [he, mul_one]
  · evt [Ev.not_iff.mpr hb] with he
    rw [low_out he, low_out (fun h => he (box_mono _ hδ h)), sub_self, zero_mul]

lemma telescope (hξ : ¬ K.Bd e ξ) (hb : K.Bd 0.1 η) :
    Ev (∑ n ∈ grid, letter S (level (n+1)) q' η = 1) := by
  have hr : Ev (∀ n ∈ grid, letter S (level (n+1)) q' η =
      Complex.ofReal (low (level (n+1)) η) - Complex.ofReal (low (level n) η)) := by
    unfold Ev
    rw [Filter.eventually_all_finset]
    intro n _
    simpa only [level_step, Ev] using radial hq hq' hg hn (level_ge (n+1))
  have hend : Ev (low (level ⌈(0.2-e)/δ⌉₊) η = 1) :=
    low_one (fun h => by vdom [hb, h, level_end])
  have hout : Ev (η ∉ box 0 (level 0)) := by
    simp only [level, Nat.cast_zero, zero_mul, add_zero]
    exact Ev.not_iff.mpr (fun h => hξ (by vdom [hn, box_zero h]))
  evt [hr, hend, hout]
  rw [Finset.sum_congr rfl hr, grid,
    Finset.sum_range_sub (fun n => Complex.ofReal (low (level n) η)),
    low_out hout, hend, Complex.ofReal_zero, Complex.ofReal_one, sub_zero]

end

omit [Ladder] in
lemma principal_variation (h : Ready (1.04*z) d Q μ) (hx : d.has x) (hy : K.XNear zoom x y) :
    K.Bd (-z) (Q y - Q x) := by
  have hv := (near.mp hy.symm).wander_lip
    (fun _ ht => (control h hx (near.mpr ht).symm).q.drift)
  exact hv.mono (by price)

omit [Ladder] in
lemma pi_iff {ι : Type} [Fintype ι] {v : ℋ (X 4 → ι → ℂ)}
    (h : Ready (1.04*z) d Q μ) (hx : d.has x) (hv : d.bare.Cap 0.1 v) :
    K.Hit zoom v x ξ ↔ ∃ i, K.Hit zoom (fun y => v y i) x ξ := by
  obtain ⟨_, hv⟩ := hv
  exact Scale.hit_pi_iff resolution (fun _ hy =>
    jetMod (hv.bare_sym (by norm_num) _ (place h hx hy)))

end Build
end

-- end internal

/-! ## Wavefront conclusions -/

public section

open Build -- internal

namespace Ready

variable [Epoch] [Ladder]
variable {Q : ℋ (X 4 → Mat 4)} {μ : ℋ (X 4 → ℝ)}
variable {x ξ : ℋ (X 4)} {d : View K (X 4)}
variable {ι : Type} [Fintype ι]

section

variable {u : ℋ (X 4 → ℂ)}

/-- `(1-S)` does not add to the hit set at this resolution. -/
theorem op_hit (h : Ready (1.04*z) d Q μ) (hx : d.has x) (hu : d.bare.Cap 0.1 u)
    (hit : K.Hit (fun _ => K.val ^ (2*z)) (u - S.op Q μ u) x ξ) :
    K.Hit (fun _ => K.val ^ (2*z)) u x ξ := /-impl-/ by
  exact (Build.pass h hx hu hit).1

/-- `(1-S)` removes hits above `K^e` in elliptic directions wherever the
mask is fully active (up to negligible) on a resolution ball. -/
theorem op_elliptic (h : Ready (1.04*z) d Q μ) (hx : d.has x) (hu : d.bare.Cap 0.1 u)
    (hμ : ∀ y : ℋ (X 4), K.Bd (-2*z) (y - x) → K.Negl (μ y - 1))
    (hit : K.Hit (fun _ => K.val ^ (2*z)) (u - S.op Q μ u) x ξ) :
    K.Bd e ξ ∨ ¬ K.Lo 0 ((Q x).bil ξ ξ / ‖ξ‖ ^ 2) := /-impl-/ by
  refine or_iff_not_imp_left.mpr fun hξ hg => ?_
  obtain ⟨y, η, hy, hn, hb, ha⟩ := (pass h hx hu hit).2
  have ht := telescope (control h hx (.refl _)).q.kval
    (principal_variation h hx hy) hg hn hξ hb
  have he : K.Negl ((1 - μ y) • (1 : ℂ)) := by
    vdom [hμ y ((near.mp hy.symm).mono (by price))]
  refine ha (he.congr ?_)
  evt [ht]
  simp only [Build.residual, signal, ← Finset.smul_sum, ht, sub_smul, one_smul]

end

section

variable {u : ℋ (X 4 → ι → ℂ)}

theorem pi_hit (h : Ready (1.04*z) d Q μ) (hx : d.has x) (hu : d.bare.Cap 0.1 u)
    (hit : K.Hit (fun _ => K.val ^ (2*z)) (u - S.pi Q μ u) x ξ) :
    K.Hit (fun _ => K.val ^ (2*z)) u x ξ := /-impl-/ by
  have hc := hu.sub (h.bare.pi_cap S (by price) hu)
  obtain ⟨i, hi⟩ := (Build.pi_iff h hx hc).mp hit
  exact (Build.pi_iff h hx hu).mpr ⟨i, h.op_hit hx (hu.eval i) hi⟩

theorem pi_elliptic (h : Ready (1.04*z) d Q μ) (hx : d.has x) (hu : d.bare.Cap 0.1 u)
    (hμ : ∀ y : ℋ (X 4), K.Bd (-2*z) (y - x) → K.Negl (μ y - 1))
    (hit : K.Hit (fun _ => K.val ^ (2*z)) (u - S.pi Q μ u) x ξ) :
    K.Bd e ξ ∨ ¬ K.Lo 0 ((Q x).bil ξ ξ / ‖ξ‖ ^ 2) := /-impl-/ by
  have hc := hu.sub (h.bare.pi_cap S (by price) hu)
  obtain ⟨i, hi⟩ := (Build.pi_iff h hx hc).mp hit
  exact h.op_elliptic hx (hu.eval i) hμ hi

end

end Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel
