module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.ResonantWave.Profile.HarmonicPhaseWaveForResonantHold
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.RiggingBasic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FrameAnalysis
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Lights
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Cube


open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.ResonantWave

open Set Filter VortexLayer
open scoped ContDiff FastVector Real Topology

open Resonance _root_.MeasureTheory

/-- Time interval of the area measurement. -/
abbrev Fast (d : Rigging) := Icc release d.g

/-- Full spectator replay interval; we only need the impulse through g. -/
abbrev Span (d : Rigging) := Icc start d.f

structure Setup (d : Rigging) (w : Resonance) : Prop where
  hd : d.OK
  hw : w.OK d

/-- Velocity amplitude in the hold. -/
def A (d : Rigging) := d.p.r / d.Sc
attribute [scoped trop_rule] A.eq_1

section
variable (d : Rigging) (w : Resonance)

/-- Impulse in spectator labels (longitudinal covector coefficient). -/
def source (x : R3) := A d * w.τ * w.a₂ * Profile.f d (w.read x)

/-- Nominal impulse by push-forward as a covector. -/
def m (t : ℝ) := Blueprint.init d.spec d.L t (source d w)

/-- Sample by cell means of the exact passive impulse at the start. -/
def ripple : Ripple where
  m := m d w
  enabled := {x | x ∈ d.p.sites .spectator ∧ ∃ y ∈ Ripple.siteCube d x, m d w start y ≠ 0}
  sample x := (d.p.strength .spectator * d.p.pitch .spectator ^ 3)⁻¹ •
    ∫ y in Ripple.siteCube d x, m d w start y

end

lemma read_ez (w : Resonance) : w.read ez = w.a₂ • ez :=
  matDiag_unitVec ![w.a₀, w.a₁, w.a₂] 2

namespace Setup
variable {d : Rigging} {w : Resonance} (s : Setup d w)
variable {t : ℝ} {x y : R3}
include s

/-! ## Setup, clocks and resonance basics -/

lemma span : Icc start d.g ⊆ Span d := Icc_subset_Icc_right s.hd.gf

lemma fast : Fast d ⊆ Span d :=
  Icc_subset_Icc (by norm_num [start, release]) s.hd.gf

lemma data : Fast d ⊆ Icc release d.s := Icc_subset_Icc_right s.hd.gs

lemma initial : start ∈ Span d :=
  left_mem_Icc.mpr (le_trans (by norm_num [start, release]) s.hd.rf)

lemma joint : d.joint ⊆ Fast d :=
  Icc_subset_Icc s.hd.timing.timeline.1 s.hd.timing.timeline.2.2.1

lemma hold_joint : w.hold ⊆ d.joint :=
  Icc_subset_Icc (sub_nonneg.mp s.hw.times.left.1) (sub_nonneg.mp s.hw.times.right.1)

lemma hold : w.hold ⊆ Fast d := s.hold_joint.trans s.joint

lemma scale : w.τ ≤ d.p.tierBudget 98200 / d.q ∧ (d.p.tierBudget 98200 * d.q)⁻¹ ≤ w.τ := by
  constructor <;> payfund [s.hw.units.scale.1, s.hw.units.scale.2, s.hd.q]

lemma τ_pos : 0 < w.τ := by payfund [s.scale, s.hd.q]

lemma A_pos : 0 < A d := by payfund [s.hd.pitch]

lemma inv_units : w.a₀ ≠ 0 ∧ w.a₁ ≠ 0 ∧ w.a₂ ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · payfund [s.hw.units.a₀.2]
  · payfund [s.hw.units.a₁.2]
  · payfund [s.hw.units.a₂.2, s.hd.q]

lemma label_read (x) : w.label (w.read x) = x := by
  obtain ⟨h0, h1, h2⟩ := s.inv_units
  ext i; fin_cases i <;> simp [label, Resonance.read, diag_apply, h0, h1, h2]

lemma read_label (x) : w.read (w.label x) = x := by
  have h : Function.LeftInverse _ w.read.toLinearMap := s.label_read
  exact h.rightInverse_of_surjective (LinearMap.injective_iff_surjective.mp h.injective) x

lemma periodic {E : Type} {f : R3 → E} (h : ZPer (2 * π) f) :
    ZPer w.c.per (fun x => f (w.read x)) := by
  obtain ⟨k, hk⟩ := s.hw.units.tunes
  intro x
  beta_reduce
  rw [map_add, map_smul, read_ez, smul_smul, mul_comm, hk, mul_comm _ (k : ℝ)]
  simpa using h.eq (w.read x) (k : ℤ)

lemma striped {E : Type} {f : R3 → E} (h : ZPer (2 * π) f) :
    ZPer d.spec.per (fun x => f (w.read x)) := by
  rw [← s.hw.placement.same_period]; exact s.periodic h

lemma hot_label (h : Profile.f d (w.read x) ≠ 0 ∨ Profile.g d (w.read x) ≠ 0) :
    d.specBase.hot x = 1 := by
  obtain ⟨h0, h1⟩ := Profile.source d h
  simpa only [s.label_read] using s.hw.placement.wave _ h0 h1

lemma quiet (hx : x ∉ tsupport d.specBase.hot) :
    Profile.f d (w.read x) = 0 ∧ Profile.g d (w.read x) = 0 := by
  rw [← not_not (a := _ = _), ← not_not (a := Profile.g _ _ = _), ← not_or]
  intro h
  exact hx (subset_tsupport _ ((s.hot_label h).trans_ne one_ne_zero))

/-! ## Extension

We use general chart machinery for extending a label field periodically,
including by zero outside the tube (`Blueprint`).
-/

lemma print_spec (ht : t ∈ Span d) :
    Blueprint d.spec (Span d) d.p.geo d.L t (tsupport d.specBase.hot) (source d w) where
  chart := s.hd.chartSpec.chart
  fits := s.hd.chartSpec.fits
  mem := ht
  interior := s.hd.chartSpec.interior
  support := by
    intro x hx
    by_contra h
    exact hx (by simp [source, (s.quiet h).1])
  periodic := (s.striped (f := Profile.f d) (fun x => (Profile.periods d x).1)).post _

section

lemma m_eq (ht : t ∈ Span d) (hx : d.spec.LabelAt d.L t y x) :
    m d w t y = source d w x • transp (fderiv ℝ (d.spec.F t) x).inverse ez :=
  s.hd.chartSpec.fits.push_labelAt ht (s.print_spec ht).descends hx

lemma label (ht : t ∈ Span d) (h : m d w t y ≠ 0) :
    ∃ x, d.spec.LabelAt d.L t y x ∧ Profile.f d (w.read x) ≠ 0 := by
  have hi : y ∈ d.spec.inside d.L t (tsupport d.specBase.hot) := by
    by_contra hy; exact h ((s.print_spec ht).outside hy).self_of_nhds
  obtain ⟨x, _, hx⟩ := hi
  exact ⟨x, hx, fun he => h (by simp [s.m_eq ht hx, source, he])⟩

lemma inside (ht : t ∈ Span d) (h : m d w t y ≠ 0) :
    d.spec.push d.L t d.specBase.hot y = 1 := by
  obtain ⟨x, hx, hf⟩ := s.label ht h
  rw [s.hd.chartSpec.fits.push_labelAt ht s.hd.chartSpec.hot_per.descends hx]
  exact s.hot_label (.inl hf)

lemma m_axes (ht : t ∈ Span d) (hx : d.spec.LabelAt d.L t y x) :
    m d w t y = (source d w x * (d.W t ^ 2)⁻¹) • transp (d.spec.L t x).inverse ez := by
  rw [s.m_eq ht hx, (s.print_spec ht).inv_seed hx.1, smul_smul]; rfl

lemma m_reg : CxPer ∞ d.L (m d w) (Span d) := by
  have hc : ContDiff ℝ ∞ (source d w) :=
    contDiff_const.mul ((Profile.smooth_f d).comp w.read.contDiff)
  exact ⟨(s.print_spec s.initial).cx hc, fun _ ht => (s.print_spec ht).per⟩

/-! ## Replay

The label covector stays fixed; here we check this gives the classical
impulse equation (also through the edge of the zero extension).
We reuse the same trajectory/matrix calculus used for moving-frame
estimates in the physical argument (`VorticityPreparation.VortexLayer.Chart.Thread`).
-/

open Phys.LP

lemma passive : Impulses 0 d.H 0 (m d w) (Span d) := by
  have dry : Wick.Dry d d.specBase d.spec (Span d) :=
    ⟨s.hd.chartSpec, s.hd.coarse, convex_Icc _ _, fun t _ => spec_cap s.hd t⟩
  refine dry.drifts (fun x => source d w x • ez) (s.m_reg.toSpatialContDiffOn.of_le (by simp)) ?_ ?_
  · intro t ht x y hx
    rw [s.m_eq ht hx, map_smul]
  · intro t ht y h
    by_contra hv
    obtain ⟨x, hx, _⟩ := s.label ht hv
    exact h ⟨x, hx⟩

end

/-! ## Sampling

At start the spectator strand is stored at its deep level (depth `d.W start`).
This gains two powers in our covector (`m_axes`). We sample low enough for
writing access, high enough for cubature against mildly oscillating tests.

`hot`: the support is well in the hot zone and the cubes are small enough
that the whole cube stays hot. `cell`: freeze a test across each cube.
`silent`: outside the sampling cubes the wave at start vanishes exactly.
-/

open Metric

attribute [local trop_rule] TierBudgets.strength.eq_2 TierBudgets.pitch.eq_1 TierBudgets.hb.eq_1 TierBudgets.Tb.eq_2

local notation "σ" => d.p.strength Store.spectator
local notation "Δ" => d.p.pitch Store.spectator

private lemma cube_fits (hx : x ∈ (ripple d w).enabled) :
    cube x Δ ⊆ perBox d.L := by
  intro y hy
  apply ball_subset_perBox
  have h := norm_sub_of_mem_cube (d.p.cube_sites_subset .spectator x hx.1 hy)
  refine (dist_triangle y (d.p.depot .spectator) 0).trans_lt ?_
  rw [dist_eq_norm, dist_zero_right, TierBudgets.norm_depot_spec]
  payfund [s.hd.length_lower, h]

private lemma storage :
    d.W start ≤ d.p.geo * d.p.Rt₀ ∧ d.p.Rt₀ / d.p.geo ≤ d.W start := by
  rw [s.hd.timing.storage _ (by norm_num [start, release])]
  exact ⟨s.hd.timing.tune_storage.1, by payfund [s.hd.timing.tune_storage.2]⟩

private lemma start_size : ‖m d w start y‖ ≤ σ * d.p.tierBudget 113000 := by
  by_cases h : m d w start y = 0
  · rw [h, norm_zero]; payfund []
  obtain ⟨x, hx, _⟩ := s.label s.initial h
  have hc := s.hd.chartSpec.chart.norm_inverse_L s.initial hx.1
  rw [s.m_axes s.initial hx, source, norm_smul]
  refine (mul_le_mul_of_nonneg_left
    ((transp (d.spec.L start x).inverse).le_opNorm _) (norm_nonneg _)).trans ?_
  rw [norm_ez, norm_transp, norm_mul, norm_mul,
    Real.norm_of_nonneg (by payfund [s.hd.pitch, s.τ_pos, s.hw.units.a₂.2, s.hd.q]),
    Real.norm_of_nonneg (show 0 ≤ (d.W start ^ 2)⁻¹ by positivity)]
  payfund [hc, s.hw.units.a₂.1, s.hw.units.a₂.2, s.storage, s.scale, s.hd.pitch, s.hd.q,
    Profile.f_size d (w.read x)]

private lemma sample_size (x) : ‖(ripple d w).sample x‖ ≤ d.p.Rf := by
  change ‖(σ * Δ ^ 3)⁻¹ • (∫ y in cube x Δ, m d w start y)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by payfund [])]
  refine (mul_le_mul_of_nonneg_left
    (norm_setIntegral_le_of_norm_le_const (volume_cube_lt_top ..) (fun _ _ => s.start_size))
    (by payfund [])).trans ?_
  rw [volume_real_cube _ (by payfund [])]
  payfund []

private lemma hot (hx : x ∈ (ripple d w).enabled) (hy : y ∈ cube x Δ) :
    0.9999 ≤ d.spec.push d.L start d.specBase.hot y := by
  obtain ⟨_, z, hz, h⟩ := hx
  have hl := s.hd.chartSpec.fire_lipschitz s.initial z y
  rw [s.inside s.initial h, s.hd.spec_base] at hl
  replace hl := (abs_le.mp hl).2.trans (show _ ≤ 0.0001 by
    have hd := norm_sub_le_norm_sub_add_norm_sub z x y
    rw [norm_sub_rev x] at hd
    change _ * d.W start / 1 * ‖z - y‖ ≤ _
    payfund [hd, s.storage, norm_sub_of_mem_cube hy, norm_sub_of_mem_cube hz])
  linarith

variable {a J : R3 → R3}

private lemma cell_mean (ha : (ripple d w).Reads d a) (hx : x ∈ (ripple d w).enabled) :
    ‖∫ y in cube x Δ, (a y - m d w start y)‖ ≤ σ * d.p.Ts ^ (-0.003 : ℝ) * Δ ^ 3 := by
  have h :
      ‖(σ * Δ ^ 3)⁻¹ • (∫ y in cube x Δ, a y) -
        (σ * Δ ^ 3)⁻¹ • (∫ y in cube x Δ, m d w start y)‖ ≤ _ :=
    ha.mean x hx
  have hc := (s.m_reg.contDiff s.initial).continuous
  rw [← smul_sub, ← integral_sub
    (ha.continuous.continuousOn.integrableOn_compact (isCompact_cube ..))
    (hc.continuousOn.integrableOn_compact (isCompact_cube ..)), norm_smul,
    Real.norm_of_nonneg (by payfund []), inv_mul_le_iff₀ (by payfund [])] at h
  rwa [mul_right_comm]

private lemma cell (ha : (ripple d w).Reads d a) (hx : x ∈ (ripple d w).enabled)
    (hc : ContDiff ℝ 1 J) (hs : ∀ z, ‖J z‖ ≤ 1)
    (hg : ∀ z, ‖fderiv ℝ J z‖ ≤ d.p.V ^ (0.46 : ℝ)) :
    ‖∫ y in cube x Δ, dot (a y - m d w start y) (J y)‖ ≤
      (σ * d.p.Ts ^ (-0.0025 : ℝ)) * Δ ^ 3 := by
  let T : R3 →L[ℝ] _ := (dotCLM ℝ).flip
  have hT z : ‖T z‖ ≤ ‖z‖ := (T z).opNorm_le_bound (norm_nonneg _) fun u => by
    rw [mul_comm]; exact norm_dot_le u z
  refine (test_cube (x := x) (L := fun y => T (J y))
    (A := σ * d.p.Ts ^ 131) (B := d.p.V ^ (0.46 : ℝ) * (2 * Δ))
    (by payfund [])
    (ha.continuous.sub (s.m_reg.contDiff s.initial).continuous).continuousOn
    (T.continuous.comp hc.continuous).continuousOn ?_ ?_ ((hT _).trans (hs x))
    (s.cell_mean ha hx)).trans (by payfund [])
  · intro y hy
    refine (norm_sub_le ..).trans ((add_le_add (ha.size x hx y hy) s.start_size).trans ?_)
    payfund []
  · intro y hy
    rw [← map_sub]
    exact (hT _).trans ((convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hc.differentiable one_ne_zero z) (fun z _ => hg z)
      (mem_univ x) (mem_univ y)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_of_mem_cube hy) (by payfund [])))

private lemma silent (hy : y ∈ perBox d.L)
    (ho : ∀ x ∈ (ripple d w).enabled, y ∉ cube x Δ) : m d w start y = 0 := by
  by_contra h
  obtain ⟨z, hz, _⟩ := s.label s.initial h
  have hd : dist y (d.p.depot .spectator) ≤ d.p.grid := by
    obtain ⟨hz', rfl⟩ := (s.hd.chartSpec.fits.labelAt_of_mem s.initial hy).mp hz
    exact (s.hd.depot z hz').trans (by payfund [])
  obtain ⟨x, hx, hxy⟩ := d.p.site_cover .spectator hd
  exact ho x ⟨hx, y, hxy, h⟩ hxy

lemma samples : (ripple d w).Samples d where
  sub _ h := h.1
  hot _ hx _ hy := s.hot hx hy
  bound x _ := s.sample_size x
  read a ha J hc hs hg := by
    have sep : CubeSep (ripple d w).enabled Δ :=
      (d.p.cubeSep_sites .spectator).mono (fun _ h => h.1)
    have hv := volume_perBox_lt_top (d := 3) d.L
    have hi : Continuous (fun y => dot (a y - m d w start y) (J y)) :=
      ((dotCLM ℝ).continuous.comp
        (ha.continuous.sub (s.m_reg.contDiff s.initial).continuous)).clm_apply hc.continuous
    refine (sep.estimate (δ := (d.p.bond 19000)⁻¹)
      (by payfund []) (by payfund []) (by payfund [])
      hv (fun _ => s.cube_fits) hv (fun _ => s.cube_fits)
      (continuous_integrableOn_perBox (hf := hi) _) (fun _ hx => s.cell ha hx hc hs hg) ?_).trans ?_
    · intro y hy ho
      rw [s.silent hy ho, sub_zero]
      exact (norm_dot_le ..).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hs y)).trans (ha.quiet y hy ho))
    · rw [real_volume_perBox s.hd.chartSpec.fits.pos]
      payfund [s.hd.lengthShort, s.hd.length_lower]

end Setup
end VorticityPreparation.LayerGeneration.ResonantWave

end

end OAI.MathematicalPhysics.NavierStokes
