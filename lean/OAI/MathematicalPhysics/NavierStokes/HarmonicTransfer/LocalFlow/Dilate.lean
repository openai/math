module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LocalFlow.SmoothFlows
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Statement
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.NormEstimates.Triangle
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# From jets to a polynomial history

Paper II, subsection balls:dilate. Main conclusion: `dilate`.

With spatial dilation ℓ growing as a small power of n, emit the
degree-d command to a sufficiently high degree m. In the new frame we
then have uniform error ≤ C(m) M / ℓ^m (on a fixed ball), via
harmonic Taylor tails. Here M is a power of ℓ independent of m,
and the crude jet bound to our required (fixed) order is at most
a power of M independent of m; thus get approximation in joint
jet norm by interpolation. For convenience we use also a fixed
time dilation, so we need interpolate only away from time endpoints.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.LocalFlow

open Set Filter Metric
open scoped ContDiff Topology FastNormed FastVector FastRealJet

/-! ## Information from single-layer emission -/

theorem tails_of_decay {f : Q → R3} (hf : Smooth f)
    (hd : Decays (fun t x ↦ f (t, x)) times) : Tails f := by
  choose C hC using hd
  intro k
  use ∑ j ∈ Finset.range (k + 1), jetWeight 2 1 j * |C j|
  intro z hz
  refine ⟨(hf z hz).of_le (nat_le_infty k), ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (jetWeight_nonneg ..)
  exact (hC j z.1 hz.1 z.2).trans (weight_weak ..)

theorem accel {u : Q → R3} {z} (hu : DifferentiableAt ℝ u z) :
    fderiv ℝ u z (1, u z) =
      dt u z + advect (fun x ↦ u (z.1, x)) (fun x ↦ u (z.1, x)) z.2 := by
  rw [advect_eq_fderiv]
  exact fderiv_uncurry_add (f := fun t x ↦ u (t, x)) (p := z.1) (x := z.2) hu 1 (u z)

/-- The subset of emission properties we need in this section. -/
structure Pulse (k : ℕ) (ℓ M a : ℝ) where
  b : Q → R3
  p : Q → ℝ
  f : Q → R3
  v : R3
  large : 4 ≤ ℓ
  larger : ℓ ≤ M
  smoothB : Smooth b
  smoothP : Smooth p
  smoothF : Smooth f
  div : ∀ z ∈ slab, divX b z = 0
  momentum : ∀ z ∈ slab, fderiv ℝ b z (1, b z) + gradX p z = f z
  vac : ∀ z ∈ slab, M < ‖z.2‖ ∨ ‖z.2 + z.1 • v‖ ≤ 1 / 2 →
    curlX b z = 0 ∧ f z = 0
  tails : Tails b
  costB : JetBoundOn k 2 1 b slab M
  costF : JetBoundOn k 2 1 f slab a
  costV : ‖v‖ ≤ M

namespace Pulse

variable {k : ℕ} {ℓ M a : ℝ}

/- In the moving frame before scaling; relevant on the radius-1/2 ball. -/
def localField (B : Pulse k ℓ M a) (t : ℝ) (x : R3) : R3 :=
  B.b (t, x - t • B.v) + B.v

def Hits {m} (B : Pulse k ℓ M a) (target : ℝ → VJet m) : Prop :=
  ∀ t ∈ times, ‖VJet.taylor m (B.localField t) 0 - target t‖ ≤ a

theorem of_emits {m} {target : ℝ → VJet m} {c}
    (h : Emits target k c a) (hℓ : 4 ≤ ℓ) (hM : ℓ ≤ M) (hc : c ≤ M) :
    ∃ B : Pulse k ℓ M a, B.Hits target := by
  obtain ⟨b, p, f, S, v, hs, -, hd, hl, he, -, -, hf, ho, hr, hv, hb, -⟩ := h
  have hsb : Smooth (Function.uncurry b) := fun _ hz ↦ hs.u_smooth _ hz.1 _
  refine ⟨⟨_, Function.uncurry p, Function.uncurry f, v, hℓ, hM, hsb,
    fun _ hz ↦ hs.p_smooth _ hz.1 _, fun _ hz ↦ hs.f_smooth _ hz.1 _,
    fun _ hz ↦ hs.div _ hz.1 _, ?_, ?_, tails_of_decay hsb hd,
    (hb.weaken hc).mono le_rfl (by norm_num) le_rfl,
    hf.mono le_rfl (by norm_num) le_rfl, hv.trans hc⟩, fun t ht ↦ ?_⟩
  · intro z hz
    rw [accel (hsb.diff hz)]
    exact hs.momentum _ hz.1 _
  · rintro ⟨t, x⟩ ⟨ht, -⟩ hh
    have hx : x ∉ S t := by
      intro hxs
      rcases hh with hh | hh
      · exact hh.not_ge ((mem_closedBall_zero_iff.mp (hr t ht hxs)).trans hc)
      · exact disjoint_left.mp (he t ht) hxs (by simpa [mem_closedBall, dist_eq_norm] using hh)
    exact ⟨not_not.mp fun hne ↦ hx (interior_subset (hl.vort t ht hne)),
      not_not.mp fun hne ↦ hx (interior_subset (hl.force t ht hne))⟩
  · have h := ho 0 (Nat.zero_le k) t ht
    rw [iteratedDerivWithin_zero] at h
    exact h

/-! ## The new frame -/

def τ (t : ℝ) : ℝ := (t + 1) / 4

def wide : Set ℝ := Icc (-1) 2

theorem times_wide : times ⊆ wide :=
  Icc_subset_Icc (by norm_num) (by norm_num)

theorem τ_mem {t} (ht : t ∈ wide) : τ t ∈ times := by
  obtain ⟨h₁, h₂⟩ := ht
  unfold τ
  constructor <;> linarith

variable (B : Pulse k ℓ M a)

def Z (z : Q) : Q := (τ z.1, ℓ⁻¹ • z.2 - τ z.1 • B.v)

def u (z : Q) : R3 := (ℓ / 4) • (B.b (B.Z z) + B.v)
-- Pressure; we add the kinetic term for `frame` below.
def pressure (z : Q) : ℝ := (ℓ / 4) ^ 2 • B.p (B.Z z)
def g (z : Q) : R3 := (ℓ / 16) • B.f (B.Z z)

-- Linear part of Z; in particular this intertwines
-- the material derivatives (`slope_action`).
open ContinuousLinearMap in
def slope : Q →L[ℝ] Q :=
  let T := (1 / 4 : ℝ) • fst ℝ ℝ R3
  T.prod (ℓ⁻¹ • snd ℝ ℝ R3 - T.smulRight B.v)

include B

theorem one : 1 ≤ ℓ := (by norm_num : (1 : ℝ) ≤ 4).trans B.large
theorem pos : 0 < ℓ := zero_lt_one.trans_le B.one

theorem oneM : 1 ≤ M := B.one.trans B.larger
theorem four : 4 ≤ M := B.large.trans B.larger
theorem posM : 0 < M := zero_lt_one.trans_le B.oneM

theorem Z_mem {z : Q} (hz : z.1 ∈ wide) : B.Z z ∈ slab :=
  ⟨τ_mem hz, trivial⟩

theorem affine : B.Z = fun z ↦ B.Z 0 + B.slope z := by
  funext z
  apply Prod.ext <;> simp [Z, slope, τ]
  · ring
  · module

theorem smoothZ : ContDiff ℝ ∞ B.Z := by
  rw [B.affine]
  exact contDiff_const.add B.slope.contDiff

theorem smoothPull {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Q → E} (c : ℝ) (hf : Smooth f) :
    Smooth (fun z ↦ c • f (B.Z z)) :=
  fun z hz ↦ ((hf _ (B.Z_mem (times_wide hz.1))).comp z B.smoothZ.contDiffAt).const_smul c

theorem smoothU : Smooth B.u := B.smoothPull _ (B.smoothB.add (.const _))
theorem smoothPressure : Smooth B.pressure := B.smoothPull _ B.smoothP
theorem smoothG : Smooth B.g := B.smoothPull _ B.smoothF

theorem op_pull {E F} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D} {L : Fin 3 → E →L[ℝ] F}
    (hD : IsDiffOp D L) (f : Q → E) (c : ℝ) (z : Q) :
    opX D (fun z ↦ c • f (B.Z z)) z = (c * ℓ⁻¹) • opX D f (B.Z z) := by
  rw [opX, hD.const_smul, mul_smul]
  let g := fun x ↦ f (τ z.1, x)
  let b := -(τ z.1 • B.v)
  simp only [opX, Z, sub_eq_add_neg]
  rw [hD.comp_smul (fun x ↦ g (x + b)), hD.comp_add_right]

theorem op_u {F} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D} {L : Fin 3 → R3 →L[ℝ] F} (hD : IsDiffOp D L)
    {z : Q} (hz : z ∈ slab) :
    opX D B.u z = (ℓ / 4 * ℓ⁻¹) • opX D B.b (B.Z z) := by
  have hz' := B.Z_mem (times_wide hz.1)
  rw [show B.u = fun z ↦ (ℓ / 4) • (B.b (B.Z z) + B.v) from rfl,
    B.op_pull hD (fun z ↦ B.b z + B.v),
    (first_opX hD).add (B.smoothB.diff hz') (differentiableAt_const _),
    (first_opX hD).const, add_zero]

theorem slope_action (z : Q) :
    B.slope (1, B.u z) = (1 / 4 : ℝ) • ((1, B.b (B.Z z)) : Q) := by
  apply Prod.ext
  · rfl
  · change ℓ⁻¹ • B.u z - (1 / 4 * 1 : ℝ) • B.v = (1 / 4 : ℝ) • B.b (B.Z z)
    rw [u, smul_smul, show ℓ⁻¹ * (ℓ / 4) = 1 / 4 by field_simp [B.pos.ne'], mul_one, smul_add,
      add_sub_cancel_right]

theorem momentum_u {z : Q} (hz : z ∈ slab) :
    fderiv ℝ B.u z (1, B.u z) + gradX B.pressure z = B.g z := by
  have hz' := B.Z_mem (times_wide hz.1)
  have hZ : HasFDerivAt B.Z B.slope z := by
    rw [B.affine]
    exact B.slope.hasFDerivAt.const_add _
  have hd : HasFDerivAt B.u _ z :=
    (((B.smoothB.diff hz').hasFDerivAt.comp z hZ).add_const B.v).const_smul (ℓ / 4)
  have hp : gradX B.pressure z = _ := B.op_pull grad_op B.p ((ℓ / 4) ^ 2) z
  rw [hd.fderiv, smul_apply, ContinuousLinearMap.comp_apply, B.slope_action, map_smul, hp, g,
    ← B.momentum _ hz', smul_smul, show (ℓ / 4) ^ 2 * ℓ⁻¹ = ℓ / 16 by field_simp [B.pos.ne']; ring,
    show ℓ / 4 * (1 / 4) = ℓ / 16 by ring, ← smul_add]
  rfl

theorem vac_u {z : Q} (hz : z ∈ slab)
    (h : M < ‖(B.Z z).2‖ ∨ ‖ℓ⁻¹ • z.2‖ ≤ 1 / 2) :
    curlX B.u z = 0 ∧ B.g z = 0 := by
  obtain ⟨hc, hf⟩ := B.vac _ (B.Z_mem (times_wide hz.1)) (by simpa [Z] using h)
  have hu : curlX B.u z = (ℓ / 4 * ℓ⁻¹) • curlX B.b (B.Z z) := B.op_u curl_op hz
  simp [hu, g, hc, hf]

theorem radius {z : Q} (hz : z ∈ slab) :
    ‖z.2‖ ≤ M * (‖(B.Z z).2‖ + M) := by
  have ht := τ_mem (times_wide hz.1)
  have hv : ‖τ z.1 • B.v‖ ≤ M := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans B.costV
  calc
    _ = ℓ * ‖(B.Z z).2 + τ z.1 • B.v‖ := by
      simp [Z, norm_smul, abs_of_pos B.pos, B.pos.ne']
    _ ≤ _ := mul_le_mul B.larger
      ((norm_add_le ..).trans (by gcongr)) (norm_nonneg _) B.posM.le

theorem far : Vacuous B.u B.g {x | 2 * M ^ 2 < ‖x‖} := by
  intro z hz
  have hz' : z ∈ slab := ⟨hz.1, trivial⟩
  apply B.vac_u hz'
  left
  by_contra! h
  have hb : M * (‖(B.Z z).2‖ + M) ≤ M * (M + M) :=
    mul_le_mul_of_nonneg_left (by gcongr) B.posM.le
  rw [show M * (M + M) = 2 * M ^ 2 by ring] at hb
  exact (show 2 * M ^ 2 < ‖z.2‖ from hz.2).not_ge ((B.radius hz').trans hb)

theorem near {R} (h : R ≤ ℓ / 2) : Vacuous B.u B.g (closedBall 0 R) := by
  intro z hz
  apply B.vac_u ⟨hz.1, trivial⟩
  right
  rw [norm_smul, norm_inv, Real.norm_of_nonneg B.pos.le, inv_mul_le_iff₀ B.pos,
    mul_one_div]
  exact (mem_closedBall_zero_iff.mp hz.2).trans h

def frame : Flow where
  u := B.u
  P z := KE B.u z + B.pressure z
  g := B.g
  smooth_u := B.smoothU
  smooth_P := B.smoothU.ke.add B.smoothPressure
  smooth_g := B.smoothG
  div z hz :=
    (B.op_u coordDivergence_op hz).trans (by
      change _ • divX B.b (B.Z z) = _
      rw [B.div _ (B.Z_mem (times_wide hz.1)), smul_zero])
  momentum := by
    rintro ⟨t, x⟩ hz
    rw [← B.momentum_u hz, accel (B.smoothU.diff hz), adv_energy B.smoothU hz.1,
      first_grad.add (B.smoothU.ke.diff hz) (B.smoothPressure.diff hz)]
    abel
  supp := ⟨_, B.far⟩

/-! ## Costs in the frame -/

open ContinuousLinearMap in
theorem norm_slope : ‖B.slope‖ ≤ M := by
  rw [slope, opNorm_prod]
  refine max_le ?_ ((norm_sub_le ..).trans ?_)
  · rw [norm_smul, norm_fst, mul_one, Real.norm_of_nonneg (by norm_num)]
    linarith [B.oneM]
  · rw [norm_smul, norm_smulRight_apply, norm_smul, norm_fst, norm_snd, mul_one, mul_one,
      norm_inv, Real.norm_of_nonneg B.pos.le, Real.norm_of_nonneg (by norm_num)]
    linarith [B.four, B.costV, inv_le_one_of_one_le₀ B.one]

theorem jet_pull {i} {f : Q → R3} {z A} (hf : JetBoundAt i 2 1 f (B.Z z) A) (c : ℝ)
    (hc : ‖c‖ ≤ M) :
    JetBoundAt i 2 1 (fun z ↦ c • f (B.Z z)) z (M ^ (i + 1) * A) := by
  rw [B.affine] at hf ⊢
  have h := (hf.scale B.oneM).pull B.slope (r := 1) (by simpa using B.norm_slope)
  rw [pow_succ', mul_assoc]
  exact (h.const_smul c).weaken (mul_le_mul_of_nonneg_right hc h.nonneg)

theorem quarter : ‖ℓ / 4‖ ≤ M := by
  rw [Real.norm_eq_abs, abs_of_pos (by have := B.pos; positivity)]
  linarith [B.larger, B.pos]

theorem costU {z : Q} (hz : z.1 ∈ wide) :
    JetBoundAt k 2 1 B.u z (M ^ (k + 3)) := by
  have hb := (B.costB _ (B.Z_mem hz)).add (.const B.v)
  have hb' := B.jet_pull (hb.weaken (show M + ‖B.v‖ ≤ M ^ 2 by
    nlinarith [B.costV, B.four])) _ B.quarter
  rw [← pow_add] at hb'
  exact hb'

theorem tails_u : Tails (fun z ↦ B.u z - (ℓ / 4) • B.v) := by
  simp only [u, smul_add, add_sub_cancel_right]
  intro i
  obtain ⟨A, ha, hb⟩ := B.tails.bound i
  have hM := B.posM
  use M ^ (i + 1) * A * mass (M ^ 2 + 1)
  intro z hz
  have h : weight (B.Z z).2 ≤ mass (M ^ 2 + 1) * weight z.2 := by
    apply shift_weight (by positivity)
    have hm : M ≤ M ^ 2 + 1 := by nlinarith
    nlinarith [B.radius hz, norm_nonneg (B.Z z).2]
  apply (B.jet_pull (hb _ (B.Z_mem (times_wide hz.1))) _ B.quarter).weaken
  rw [mul_assoc _ (mass _), mul_assoc _ A]
  gcongr

theorem light : Light k B.g (M ^ (k + 7) * a) := by
  have hu : JetBoundOn k 2 1 B.g slab (M ^ (k + 1) * a) := by
    intro z hz
    apply B.jet_pull (B.costF _ (B.Z_mem (times_wide hz.1)))
    rw [Real.norm_eq_abs, abs_of_pos (by have := B.pos; positivity)]
    linarith [B.larger, B.pos]
  apply (Light.of_ball (R := 2 * M ^ 2) (by positivity) B.smoothG
    (fun z hz hx ↦ (B.far z ⟨hz.1, hx⟩).2)
    (hu.subset fun _ hz ↦ ⟨hz.1, trivial⟩)).weaken
  rw [show k + 7 = k + 1 + 6 by omega, pow_add _ (k + 1), mul_right_comm _ _ a]
  apply mul_le_mul_of_nonneg_left _ (hu.nonneg ⟨(0, 0), by simp [slab, times]⟩)
  calc
    _ ≤ (1 + 2 * M ^ 2) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num)
    _ ≤ (M ^ 3) ^ 2 := by
      rw [Real.rpow_two]
      gcongr
      nlinarith [B.four, sq_nonneg M]
    _ = _ := by ring

end Pulse

/-! ## Resized polynomial commands -/

variable {k d m : ℕ} {ℓ M : ℝ} {p : ℝ → VJet d}

/-- Evaluation of a polynomial history. -/
@[expose] public def field (p : ℝ → VJet d) (z : Q) : R3 := (p z.1).eval z.2

theorem field_contDiff [HarmTheory] (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (field p) :=
  (((VJet.contDiff_evalL d).of_le le_top).comp contDiff_snd).clm_apply (hp.comp contDiff_fst)

namespace Pulse

def resize (m : ℕ) (ℓ : ℝ) : VJet d →L[ℝ] VJet m :=
  (4 / ℓ) • (VJet.cut m).comp (VJet.scale ℓ)

-- The polynomial command for the single-layer emission,
-- pulled back by the inverse scaling of space, time, and velocity.
def command (p : ℝ → VJet d) (m : ℕ) (ℓ : ℝ) (t : ℝ) : VJet m :=
  resize m ℓ (p (4 * t - 1))

theorem norm_resize (hℓ : 4 ≤ ℓ) : ‖resize (d := d) m ℓ‖ ≤ ℓ ^ d := by
  have h1 : 1 ≤ ℓ := by linarith
  have hp : 0 < ℓ := by linarith
  have h := VJet.norm_scale_le d ℓ
  rw [abs_of_pos hp, max_eq_right h1] at h
  rw [resize, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hp).mpr hℓ)).trans
    (comp_bound_right (opNorm_le_one_iff.mpr fun _ ↦ VJet.norm_cut_le _ _) h)

theorem eval_command (hd : d ≤ m) (hℓ : 0 < ℓ) (z : Q) :
    field p z = (ℓ / 4) • (command p m ℓ (τ z.1)).eval (ℓ⁻¹ • z.2) := by
  rw [command, show 4 * τ z.1 - 1 = z.1 by unfold τ; ring, resize, smul_apply,
    ContinuousLinearMap.comp_apply, VJet.eval, map_smul, smul_smul,
    show ℓ / 4 * (4 / ℓ) = 1 by field_simp, one_smul, ← VJet.eval,
    VJet.eval_cut _ hd, VJet.eval_scale, smul_inv_smul₀ hℓ.ne']
  rfl

theorem command_contDiff (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (command p m ℓ) :=
  (resize m ℓ).contDiff.comp (hp.comp (by fun_prop))

theorem growth (hp : ContDiff ℝ ∞ p) (m j : ℕ) :
    ∃ C, 0 < C ∧ ∀ ℓ : ℝ, 4 ≤ ℓ → ∀ t ∈ times,
      ‖iteratedDerivWithin j (command p m ℓ) times t‖ ≤ C * ℓ ^ d := by
  have h : ContDiff ℝ ∞ (fun t ↦ p (4 * t - 1)) := hp.comp (by fun_prop)
  obtain ⟨A, ha, hb⟩ := jet_compact (S := times) isCompact_Icc (fun _ _ ↦ h.contDiffAt) j
  refine ⟨A * (j.factorial : ℝ) ^ 2, by positivity, fun ℓ hℓ t ht ↦ ?_⟩
  have hj : JetBoundAt j 2 1 (command p m ℓ) t (ℓ ^ d * A) :=
    ((hb t ht).map (resize m ℓ)).weaken
      (mul_le_mul_of_nonneg_right (norm_resize hℓ) ha.le)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hj.smooth ht,
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (hj.iter_le one_pos le_rfl).trans_eq ?_
  rw [max_eq_right (by norm_num : (1 : ℝ) ≤ 2), Real.rpow_two]
  ring

def accuracy (m : ℕ) (ℓ : ℝ) : ℝ := (ℓ ^ (m + 1))⁻¹

theorem exists_pulse (he : SingleLayerEmission) (hp : ContDiff ℝ ∞ p) (k : ℕ) :
    ∃ m ≥ d, ∀ L : ℝ, ∃ ℓ M, L ≤ ℓ ∧ M ^ (k + 10) ≤ ℓ ^ m ∧
      ∃ B : Pulse k ℓ M (accuracy m ℓ), B.Hits (command p m ℓ) := by
  obtain ⟨η, C, hη, -, he⟩ := he
  let δ := η / (d + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ * d ≤ η := by
    have h : δ * (d + 1) = η := div_mul_cancel₀ _ (by positivity)
    linarith
  -- We'll take ℓ = n^δ, M = n^D.
  let D := max δ (C k)
  obtain ⟨m, hm⟩ := exists_nat_gt (max (d : ℝ) (D * ((k + 10 : ℕ) : ℝ) / δ))
  refine ⟨m, by exact_mod_cast ((le_max_left ..).trans hm.le), fun L ↦ ?_⟩
  have hm' : D * ((k + 10 : ℕ) : ℝ) ≤ δ * m := by
    rw [mul_comm δ, ← div_le_iff₀ hδ]
    exact (le_max_right ..).trans hm.le
  let r (n : ℕ) := (n : ℝ) ^ δ
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  specialize he m (fun n ↦ command p m (r n)) (fun _ ↦ (command_contDiff hp).contDiffOn)
    (fun j ↦ by
      obtain ⟨A, ha, hg⟩ := growth hp m j
      use A
      filter_upwards [eventually_ge_atTop 1, hr.eventually (eventually_ge_atTop 4)]
        with n hn h4 t ht
      refine (hg _ h4 t ht).trans (mul_le_mul_of_nonneg_left ?_ ha.le)
      unfold r
      rw [← Real.rpow_mul_natCast (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hd)
    (δ * ((m + 1 : ℕ) : ℝ)) k
  obtain ⟨n, ⟨he', hn⟩, hL⟩ :=
    ((he.and (eventually_ge_atTop 1)).and (hr.eventually (eventually_ge_atTop (max 4 L)))).exists
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.rpow_neg (by positivity), Real.rpow_mul_natCast (by positivity)] at he'
  obtain ⟨h4, hL⟩ := max_le_iff.mp hL
  refine ⟨r n, (n : ℝ) ^ D, hL, ?_, of_emits he' h4
    (Real.rpow_le_rpow_of_exponent_le hn' (le_max_left ..))
    (Real.rpow_le_rpow_of_exponent_le hn' (le_max_right ..))⟩
  unfold r
  rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hn' hm'

variable [HarmTheory]

/-! ## Low (uniform) error estimate by harmonic Taylor tails -/

theorem pot {a} (B : Pulse k ℓ M a) {t} (ht : t ∈ times) :
    IsPotentialOn (B.localField t) (ball 0 (1 / 2)) := by
  intro x hx
  have hp : IsPotentialAt (fun y ↦ B.b (t, y)) (-(t • B.v) + x) := by
    refine ⟨((B.smoothB.space ht).of_le ?_).contDiffAt,
      Eventually.of_forall (fun y ↦ B.div (t, y) ⟨ht, trivial⟩), ?_⟩
    · exact_mod_cast nat_le_infty 2
    · have hx' : ‖-(t • B.v) + x + t • B.v‖ < 1 / 2 := by
        rw [add_comm _ x, neg_add_cancel_right]
        exact mem_ball_zero_iff.mp hx
      filter_upwards [(continuous_id.add (continuous_const (y := t • B.v))).norm.continuousAt
        (gt_mem_nhds hx')] with y hy
      exact (B.vac (t, y) ⟨ht, trivial⟩ (.inr (le_of_lt hy))).1
  refine (hp.comp_add_left.add (.const B.v x)).congr (Eventually.of_forall fun y ↦ ?_)
  rw [localField, sub_eq_add_neg, add_comm y]

theorem low_error (p : ℝ → VJet d) (k : ℕ) (hd : d ≤ m) {R} (hR : 0 < R) :
    ∃ C : ℝ, ∀ {ℓ M}, 4 * R ≤ ℓ →
      ∀ B : Pulse k ℓ M (accuracy m ℓ), B.Hits (command p m ℓ) →
      ∀ z ∈ wide ×ˢ closedBall 0 R, ‖field p z - B.u z‖ ≤ C * M / ℓ ^ m := by
  obtain ⟨C, -, htail⟩ := VJet.taylor_tail m
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : R3) 1).exists_bound_of_continuousOn
    (VJet.contDiff_evalL m).continuous.continuousOn
  refine ⟨2 * C * (2 * R) ^ (m + 1) + D, ?_⟩
  intro ℓ M hℓ B hhit z hz
  let t := τ z.1
  let v := B.localField t
  let q := command p m ℓ t
  let T := VJet.taylor m v 0
  let x := ℓ⁻¹ • z.2
  have ht : t ∈ times := τ_mem hz.1
  have hp := B.pos
  have hM := B.posM
  have hx : x ∈ closedBall 0 (R / ℓ) := by
    unfold x
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hp.le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz.2) (by positivity)
  have hs : R / ℓ ≤ (1 / 2) / 2 := by rw [div_le_iff₀ hp]; linarith
  have hb (y) : ‖v y‖ ≤ 2 * M := (norm_add_le ..).trans <|
    (add_le_add (B.costB _ ⟨ht, trivial⟩).norm_le B.costV).trans_eq (two_mul _).symm
  have h1 : ‖v x - T.eval x‖ ≤ 2 * C * (2 * R) ^ (m + 1) * M / ℓ ^ (m + 1) := by
    have h := htail (by positivity) hs (B.pot ht) (fun y _ ↦ hb y) x hx
    rw [zero_add] at h
    refine h.trans_eq ?_
    rw [show R / ℓ / (1 / 2) = 2 * R / ℓ by ring, div_pow]
    ring
  have h2 : ‖T.eval x - q.eval x‖ ≤ D * M / ℓ ^ (m + 1) := by
    rw [VJet.eval, VJet.eval, ← map_sub, div_eq_mul_inv]
    refine (VJet.evalL x).le_of_opNorm_le_of_le ?_ (hhit t ht)
    have h := hD x (closedBall_subset_closedBall (hs.trans (by norm_num)) hx)
    exact h.trans (le_mul_of_one_le_right ((norm_nonneg _).trans h) B.oneM)
  rw [eval_command hd hp z, norm_sub_rev]
  change ‖(ℓ / 4) • v x - (ℓ / 4) • q.eval x‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul (by linarith : ℓ / 4 ≤ ℓ)
    (err_link h1 h2) (norm_nonneg _) hp.le).trans_eq ?_
  rw [← add_div, ← add_mul, pow_succ ℓ]
  field_simp

end Pulse

open Pulse

/-! ## Conclusion, by interpolation -/

/-- Dilate a single-layer emission to approximate a given polynomial
history on a ball by a flow (which may include a uniform stream). -/
public theorem dilate [HarmTheory] (he : SingleLayerEmission)
    (hp : ContDiff ℝ ∞ p) (k : ℕ) {R ε} (hR : 0 < R) (hε : 0 < ε) :
    ∃ (F : Flow) (v : R3), Tails (fun z ↦ F.u z - v) ∧
      Light k F.g ε ∧ Vacuous F.u F.g (closedBall 0 R) ∧
      JetBoundOn k 2 1 (fun z ↦ field p z - F.u z) (times ×ˢ closedBall 0 R) ε := by
  obtain ⟨m, hd, h⟩ := exists_pulse he hp (2 * k)
  obtain ⟨C, hlow⟩ := low_error p (2 * k) hd (R := R + 1) (by positivity)
  let X := wide ×ˢ closedBall (0 : R3) (R + 1)
  have hX : IsCompact X := isCompact_Icc.prod (isCompact_closedBall ..)
  obtain ⟨D, -, hhi⟩ := jet_compact hX (fun _ _ ↦ (field_contDiff hp).contDiffAt) (2 * k)
  -- Make ℓ (and M) large depending also on the constant C using m.
  obtain ⟨ℓ, M, hL, hm, B, hhit⟩ :=
    h (max (4 * (R + 1)) (max (max C D) (max (interpCost 2 ^ (2 * k)) ε⁻¹)))
  obtain ⟨hr, hL⟩ := max_le_iff.mp hL
  have hM := hL.trans B.larger
  simp only [max_le_iff] at hM
  obtain ⟨⟨hC, hD⟩, hi, hε'⟩ := hM
  have hl := B.pos
  have hM := B.posM
  have hε'' : M⁻¹ ≤ ε := (inv_le_comm₀ hM hε).mpr hε'
  refine ⟨B.frame, _, B.tails_u, (B.light.order (by omega)).weaken (le_trans ?_ hε''),
    B.near (by linarith only [hr, hR]), ?_⟩
  · -- Small forcing in new frame.
    rw [accuracy, ← div_eq_mul_inv, ← one_div M, div_le_div_iff₀ (by positivity) hM,
      ← pow_succ, one_mul]
    exact ((pow_le_pow_right₀ B.oneM (by omega)).trans hm).trans
      (pow_le_pow_right₀ B.one (by omega))
  -- Joint error through order k: interpolate the low bound
  -- with the crude jet cost at order 2k.
  have hu : JetBoundOn (2 * k) 2 1 (fun z ↦ field p z - B.u z) X (M ^ (2 * k + 4)) := by
    intro z hz
    apply ((hhi z hz).sub (B.costU hz.1)).weaken
    have hd' : D ≤ M ^ (2 * k + 3) :=
      hD.trans (le_self_pow₀ B.oneM (by omega))
    rw [pow_succ M (2 * k + 3)]
    nlinarith only [hd', B.four, pow_pos hM (2 * k + 3)]
  intro z hz
  have hsub : closedBall z 1 ⊆ X := by
    intro y hy
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le] at hy
    obtain ⟨⟨h₁, h₂⟩, hx⟩ := hz
    exact ⟨⟨by linarith only [h₁, hy.1.1], by linarith only [h₂, hy.1.2]⟩, mem_closedBall.mpr <|
      (dist_triangle ..).trans ((add_le_add hy.2 (mem_closedBall.mp hx)).trans_eq
        (add_comm ..))⟩
  apply ((hu.subset hsub).interp_half one_pos
    (fun y hy ↦ hlow hr B hhit y (hsub hy))).weaken
  calc
    _ ≤ M * √(M * M / ℓ ^ m * M ^ (2 * k + 4)) := by gcongr
    _ ≤ M * √(M * M / M ^ (2 * k + 10) * M ^ (2 * k + 4)) := by gcongr
    _ = M * √((M⁻¹ / M) ^ 2) := by congr 2; field_simp; ring
    _ ≤ _ := by rwa [Real.sqrt_sq (by positivity), mul_div_cancel₀ _ hM.ne']

end HarmonicTransfer.LocalFlow

end

end OAI.MathematicalPhysics.NavierStokes
