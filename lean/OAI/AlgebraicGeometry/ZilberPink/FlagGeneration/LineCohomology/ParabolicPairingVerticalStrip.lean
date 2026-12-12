module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingBoundaryEstimates
public import Mathlib.Analysis.Complex.Periodic

/-!
# The high half-plane; decay on vertical strips

Inverse parameter calculation cf. G.Lattice.Budget.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairing
open Topology Filter Set FiberVariation
open scoped Matrix.Norms.Operator

variable {n Y : Type} [DecidableEq n] [Fintype n] {C : FiberVariation n Y}

def sky : Filter ℂ := comap Complex.im atTop
def plane (c : ℝ) : Set ℂ := {z | c < z.im}

lemma sky_basis : sky.HasBasis (fun _ => True) plane :=
  atTop_basis_Ioi.comap _

lemma in_sky (c : ℝ) : plane c ∈ sky := sky_basis.mem_of_mem trivial

lemma plane_open (c : ℝ) : IsOpen (plane c) :=
  isOpen_lt continuous_const Complex.continuous_im

lemma plane_convex (c : ℝ) : Convex ℝ (plane c) :=
  convex_halfSpace_gt Complex.imCLM.isLinear _

lemma plane_nonempty (c : ℝ) : (plane c).Nonempty :=
  ⟨⟨0, c+1⟩, lt_add_one c⟩

lemma sky_now {p : ℂ → Prop} (h : ∀ᶠ z in sky, p z) : ∀ᶠ z in sky, ∀ᶠ w in 𝓝 z, p w := by
  obtain ⟨c,-,hc⟩ := sky_basis.mem_iff.mp h
  exact mem_of_superset (in_sky c) (fun z hz =>
    mem_of_superset ((plane_open c).mem_nhds hz) hc)

lemma sky_im : Tendsto Complex.im sky atTop := tendsto_comap

lemma sky_one : Tendsto (fun z => z+1) sky sky := by
  rw [sky, tendsto_comap_iff]
  simpa [Function.comp_def, sky] using sky_im

def level (z : ℂ) : ℕ := ⌊z.im⌋₊

lemma level_top : Tendsto level sky atTop :=
  tendsto_nat_floor_atTop.comp sky_im

def strip (b : ℝ) : Filter ℂ := sky ⊓ 𝓟 {z | |z.re| ≤ b}

lemma strip_le (b) : strip b ≤ sky := inf_le_left

lemma strip_mono : Monotone strip :=
  fun _ _ h => inf_le_inf le_rfl (principal_mono.mpr (fun _ hz => le_trans hz h))

lemma strip_iff {p : ℂ → Prop} {b} : (∀ᶠ z in strip b, p z) ↔ ∀ᶠ z in sky, |z.re| ≤ b → p z :=
  eventually_inf_principal

def τ : ℂ := 2 * Real.pi * Complex.I

lemma τ_ne : τ ≠ 0 := Complex.two_pi_I_ne_zero

def q (z : ℂ) := Complex.exp (τ * z)

lemma q_ne (z : ℂ) : q z ≠ 0 := Complex.exp_ne_zero _

lemma q_add_one (z : ℂ) : q (z+1) = q z := by
  simp [q, mul_add, τ, Complex.exp_add]

lemma q_der (z : ℂ) : HasDerivAt q (q z * τ) z := by
  simpa only [mul_one] using! ((hasDerivAt_id' z).const_mul τ).cexp

open Function.Periodic

lemma q_param : q = qParam 1 := by ext; simp [q, τ, qParam]

lemma q_punct : Tendsto q sky (𝓝[≠] 0) := q_param ▸ qParam_tendsto zero_lt_one

lemma q_zero : Tendsto q sky (𝓝 0) := q_punct.mono_right nhdsWithin_le_nhds

lemma q_full : map q (strip 1) = 𝓝[≠] 0 := by
  refine le_antisymm (q_punct.mono_left (strip_le _)) ?_
  have h : Tendsto (invQParam 1) (𝓝[≠] 0) (strip 1) := by
    rw [strip, tendsto_inf, tendsto_principal]
    refine ⟨invQParam_tendsto zero_lt_one, .of_forall fun w => ?_⟩
    change |(invQParam 1 w).re| ≤ 1
    have e : (invQParam 1 w).re = w.arg / (2 * Real.pi) := by
      rw [invQParam, Complex.ofReal_one, one_div, mul_inv_rev, Complex.inv_I]
      simp [Complex.log_im, div_eq_inv_mul]
    rw [e, abs_div, abs_of_pos (show 0 < 2 * Real.pi by positivity),
      div_le_one (by positivity)]
    linarith [Complex.abs_arg_le_pi w, Real.pi_pos]
  have e : q ∘ invQParam 1 =ᶠ[𝓝[≠] 0] id := by
    rw [q_param]
    exact eventually_mem_nhdsWithin.mono (fun _ hw => qParam_right_inv one_ne_zero hw)
  have g := map_mono (m := q) h
  rwa [map_map, map_congr e, Filter.map_id] at g

variable {E V : Type} [SeminormedAddCommGroup E] [SeminormedAddCommGroup V]
  {f : ℂ → E} {g : ℂ → V} {b : ℝ}

def DecaysOnStrip (b : ℝ) (f : ℂ → E) : Prop :=
  ∃ r K : ℝ, 0 < r ∧ r < 1 ∧ 0 ≤ K ∧
    ∀ᶠ z in strip b, ‖f z‖ ≤ K * r ^ level z

lemma DecaysOnStrip.mono {a} (h : DecaysOnStrip b f) (le : a ≤ b) : DecaysOnStrip a f := by
  obtain ⟨_,_,hr,h1,hK,hf⟩ := h
  exact ⟨_,_,hr,h1,hK,hf.filter_mono (strip_mono le)⟩

lemma DecaysOnStrip.of_mul (h : DecaysOnStrip b f) (c : ℝ)
    (le : ∀ᶠ z in strip b, ‖g z‖ ≤ c * ‖f z‖) : DecaysOnStrip b g := by
  obtain ⟨r,K,hr,h1,hK,hf⟩ := h
  refine ⟨r, |c| * K, hr,h1,by positivity, ?_⟩
  filter_upwards [le, hf] with z hz hf
  rw [mul_assoc]
  exact hz.trans (mul_le_mul (le_abs_self c) hf (norm_nonneg _) (abs_nonneg _))

lemma DecaysOnStrip.zero (h : DecaysOnStrip b f) : Tendsto f (strip b) (𝓝 0) := by
  obtain ⟨r,K,hr,h1,-,hf⟩ := h
  refine squeeze_zero_norm' hf ?_
  simpa only [Function.comp_def, mul_zero] using
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le h1).comp
      (level_top.mono_left (strip_le b))).const_mul K)
