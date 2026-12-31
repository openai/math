module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Masker.Shutter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbonJac

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Patch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Reading the spool

Ci2. Pointwise Fourier inversion modulo negligible errors for the kernel,
then against data.

We set up the image plane (`Platen`):
wide shutters, charts and tapers. Attach times and label/transverse
coordinates (`Pilot`). The key intermediate kernel is a compactly
supported function of the input label (`Prompt.tape`). Its FFT
is negligible unless the relative band cutoff is fully on
(`Pilot.lit_frequency`).

Given a spool representing this transform with the band cutoff on
(`NegativeTape`), we can play the data (`Platen.playback`).
The actual localization and stationary phase which build a matching
spool aren't treated here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Masker

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Ultra Param Bichar EAlg Ch
open Filter
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

local notation "yc" => Budget.level YY

open scoped SchwartzMap FourierTransform Real
open MeasureTheory
open Micro (cis)

/-! ## Fourier inversion

We use only polynomial control on the first derivative of the compact
physical kernel. Suppose its FFT agrees up to negligible pointwise
errors with some supplied continuous function of limited support.
Then the kernel itself agrees up to negligible errors with the inverse
transform of that function. Indeed choose a uniform error bound,
positive but negligible; Fourier-cut both sides at the reciprocal of
its square root. The supplied transform isn't cut, and the physical
kernel pays its Lipschitz bound times a negligible length.
See `invert`, used for the beam formula in `unspool`.
-/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Positive Fourier transform at angular frequency. -/
def fft (f : ℝ → E) (ξ : ℝ) : E :=
  ∫ u, Micro.cis (ξ * u) • f u

private theorem decomposition {f g : ℝ → E}
    (cf : Continuous f) (hf : HasCompactSupport f) (cg : Continuous g)
    (φ : 𝓢(ℝ, ℂ)) (hp : HasCompactSupport (φ : ℝ → ℂ)) (hp0 : φ 0 = 1)
    {Ω : ℝ} (p : 0 < Ω) (u : ℝ)
    (flat : ∀ x, g (2 * π * Ω * x) ≠ 0 → φ x = 1) :
    f u - (2 * π)⁻¹ • (∫ ξ, cis (-ξ * u) • g ξ) =
      (∫ z, (𝓕 φ) z • (f u - f (u - Ω⁻¹ * z))) +
      Ω • ∫ x, φ x • cis (-(2 * π * Ω * x) * u) • (fft f (2 * π * Ω * x) - g (2 * π * Ω * x)) := by
  let A (x : ℝ) := cis (-(2 * π * Ω * x) * u)
  let G (x y : ℝ) := cis (-2 * π * x * (Ω * (u - y))) • φ x • f y
  have hi : Integrable (Function.uncurry G) (volume.prod volume) :=
    (φ.integrable.smul_prod (cf.integrable_of_hasCompactSupport hf)).bdd_smul 1
      ((Micro.continuous_cis.comp (by fun_prop)).aestronglyMeasurable)
      (.of_forall fun _ => (Micro.norm_cis _).le)
  have h1 (x : ℝ) : ∫ y, G x y = φ x • A x • fft f (2 * π * Ω * x) := by
    rw [fft, ← integral_smul, ← integral_smul]
    congr 1; ext y
    dsimp [G, A]
    rw [smul_comm _ (φ x), smul_smul (cis _) (cis _), ← Micro.cis_add]
    ring_nf

  have h2 (y : ℝ) : ∫ x, G x y = (𝓕 φ) (Ω * (u - y)) • f y := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
      ← integral_smul_const]
    congr 1; ext x
    dsimp [G]
    rw [smul_smul, Micro.cis, mul_comm Complex.I]
  have h3 : Ω • (∫ y, ∫ x, G x y) = ∫ z, (𝓕 φ) z • f (u - Ω⁻¹ * z) := by
    have hh := Measure.integral_comp_mul_left (fun y => ∫ x, G x (u - y)) Ω⁻¹
    rw [integral_sub_left_eq_self (fun y => ∫ x, G x y), inv_inv, abs_of_pos p] at hh
    simp only [h2, sub_sub_cancel, mul_inv_cancel_left₀ p.ne'] at hh ⊢
    exact hh.symm
  have ie : (∫ z, (𝓕 φ) z) = 1 := by
    have hm : (𝓕⁻ (𝓕 φ)) 0 = 1 := by simpa using hp0
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hm
    simpa using hm
  have hb (x : ℝ) : φ x • A x • g (2 * π * Ω * x) =
      cis (-(2 * π * Ω * x) * u) • g (2 * π * Ω * x) := by
    by_cases e : g (2 * π * Ω * x) = 0
    · simp [e]
    · rw [flat x e, one_smul]
  simp only [smul_sub]
  change _ = _ + Ω • ∫ x, (φ x • A x • _ - φ x • A x • _)
  simp_rw [← h1]
  obtain ⟨c, hc⟩ := hf.exists_bound_of_continuous cf
  have iz : Integrable (fun z => (𝓕 φ) z • f (u - Ω⁻¹ * z)) :=
    (𝓕 φ).integrable.smul_bdd c
      ((cf.comp (by fun_prop)).aestronglyMeasurable) (.of_forall fun _ => hc _)
  have ig : Integrable (fun x => φ x • A x • g (2 * π * Ω * x)) := by
    refine (φ.continuous.smul ?_).integrable_of_hasCompactSupport hp.smul_right
    exact (Micro.continuous_cis.comp (by fun_prop)).smul (cg.comp (by fun_prop))
  have ii : Integrable (fun x => ∫ y, G x y) := hi.integral_prod_left
  rw [integral_sub ((𝓕 φ).integrable.smul_const _) iz, integral_smul_const, ie, one_smul,
    integral_sub ii ig, smul_sub, integral_integral_swap hi, h3, sub_add_sub_cancel]
  simp_rw [hb]
  rw [Measure.integral_comp_mul_left (fun ξ => cis (-ξ * u) • g ξ) (2 * π * Ω),
    abs_of_pos (by positivity), smul_smul, mul_inv_rev _ Ω, mul_inv_cancel_left₀ p.ne']

private theorem test_exists :
    ∃ φ : 𝓢(ℝ, ℂ), HasCompactSupport (φ : ℝ → ℂ) ∧ (∀ x, |x| ≤ 1 → φ x = 1) := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have h := f.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨h.toSchwartzMap (Complex.ofRealCLM.contDiff.comp f.contDiff), h, ?_⟩
  intro x hx
  change (f x : ℂ) = _
  rw [f.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using hx), Complex.ofReal_one]

private theorem invert {b : Budget} {f g : Hy (ℝ → E)}
    (cf : Ev (Continuous f)) (hf : Ev (HasCompactSupport f))
    (cg : Ev (Continuous g)) (band : ∀ x : Hy ℝ, Ev (g x ≠ 0) → x ≲[b] 1)
    (err : ∀ ξ : Hy ℝ, ‖fft f ξ - g ξ‖ ≺[b] 1)
    (u : Hy ℝ) (lip : ∀ x : Hy ℝ, ‖f u - f (u - x)‖ ≲[b] x) :
    ‖f u - (2 * π)⁻¹ • (∫ ξ, cis (-ξ * u) • g ξ)‖ ≺[b] 1 := by
  obtain ⟨a, ha, pa, e⟩ := b.uniform_little (fun _ => True)
    (fun ξ => ‖fft f ξ - g ξ‖) (fun _ => 1) (fun ξ _ => (err ξ).little)
  let Ω : Hy ℝ := (√a)⁻¹
  have p : Ev (0 < Ω) := pa.mono (fun h => inv_pos.mpr (Real.sqrt_pos.mpr h))
  have tiny : Ω⁻¹ ≺[b] 1 := by unfold Ω; ugrow [ha, pa]

  obtain ⟨φ, hp, h1⟩ := test_exists
  have flat : Ev (∀ x, g (2 * π * Ω * x) ≠ 0 → φ x = 1) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have : Ev (|x| ≤ 1) := by ugrow [p, tiny, band _ hx, Ev.of_forall Real.pi_pos]
    exact this.mono fun h => h1 _ h
  refine Budget.Bound.trans_strict (.norm_ev_eq (filter_all _ =>
    decomposition ¡cf ¡hf ¡cg φ hp (h1 0 (by norm_num)) ¡p u ¡flat)) (.norm_add ?_ ?_)
  · refine Budget.Bound.trans_strict (.norm_integral_weight (a := Ω⁻¹)
      (.of_forall ((𝓕 φ).integrable_pow_mul volume 1)) ?_) ?_
    · intro z
      simp only [norm_smul, pow_one]
      ugrow [lip (Ω⁻¹ * z)]
    · exact Budget.Bound.trans_strict (.mul_left (.const _) .rfl) tiny
  · simp only [norm_smul]
    refine Budget.Bound.trans_strict (.mul .rfl (.norm_integral_weight (a := a)
      (.of_forall (φ.integrable.norm)) ?_)) ?_
    · intro x
      simp only [norm_smul, Micro.norm_cis, one_mul]
      exact Budget.Bound.mul .rfl (Budget.Bound.of_le (.of_forall (norm_nonneg _))
        (e.mono (fun h => by simpa using h _ trivial)))
    · unfold Ω
      ugrow [ha, pa]

end

section
variable [Scale]

omit [Scale] in
private theorem ct_pack {α : Type} [TopologicalSpace α] {q v : α → ℝ} {X Y : α → V 3}
    (hq : Continuous q) (hv : Continuous v) (hx : Continuous X) (hy : Continuous Y) :
    Continuous (fun t => Pass.pack (q t) (v t) (X t) (Y t)) := by
  refine continuous_pi fun i => ?_
  cases i with
  | q => exact hq
  | v => exact hv
  | src i => exact (continuous_apply i).comp hx
  | dst i => exact (continuous_apply i).comp hy

theorem unspool {f : Hy (ℝ → Proc)} {K D δ v : Hy ℝ} {X Y : Hy (V 3)} {B : Hy Spool}
    (cf : Ev (Continuous f)) (hf : Ev (HasCompactSupport f))
    (lip : ∀ u u' : Hy ℝ, ‖f u - f u'‖ ≲[powb] u - u')
    (pk : Ev (0 < K)) (bk : K ≲[powb] 1) (hb : SpoolOK B)
    (fit : ∀ q : Hy ℝ,
      ‖fft f (K * q) - D • cis (K * q * (v + δ)) • B (Pass.pack q v X Y)‖ ≺[powb] 1)
    (u : Hy ℝ) : ‖f u - D • beam K δ B v Y u X‖ ≺[powb] 1 := by
  let g : Hy (ℝ → Proc) := fun ξ => D • cis (ξ * (v + δ)) • B (Pass.pack (ξ / K) v X Y)
  have cg : Ev (Continuous g) :=
    hb.smooth.mono fun h => (continuous_const (y := D)).smul <|
      (Micro.continuous_cis.comp (continuous_id'.mul continuous_const)).smul <|
      h.continuous.comp (ct_pack (continuous_id'.div_const K)
        continuous_const continuous_const continuous_const)
  refine Budget.Bound.trans_strict (.norm_ev_eq ?_) (invert cf hf cg ?_ ?_ u ?_)
  · filter_upwards [pk] with i hp
    congr 1
    have eq := Measure.integral_comp_mul_left (fun ξ => cis (-ξ * u) • g ξ) K
    have e (q : ℝ) : cis (-(K * q) * u) • g (K * q) =
        D • cis (K * q * (v + δ - u)) • B (Pass.pack q v X Y) := by
      dsimp [g]
      rw [smul_comm _ D, smul_smul, ← Micro.cis_add, mul_div_cancel_left₀ _ hp.ne']
      ring_nf
    simp only [e, integral_smul, abs_of_pos (inv_pos.mpr hp)] at eq
    rw [beam, smul_comm D, eq, smul_smul, div_mul_eq_mul_div,
      mul_inv_cancel₀ hp.ne', one_div]
  · intro ξ h
    obtain ⟨r, hr, hb⟩ := hb.supp
    have : Ev (|ξ / K| ≤ r) := by
      filter_upwards [hb, h] with _ hb h
      dsimp [g] at h
      refine (norm_le_pi_norm (Pass.pack _ v X Y) .q).trans (hb.2 _ ?_).1
      exact fun e => h (by rw [e, smul_zero, smul_zero])
    ugrow [pk, bk, this, (powb_powers.std_ok hr)]
  · intro ξ
    refine Budget.Bound.trans_strict (.norm_ev_eq ?_) (fit (ξ / K))
    filter_upwards [pk] with _ hp
    rw [mul_div_cancel₀ _ hp.ne']
  · intro x
    simpa using lip u (u - x)

end

/-! ## Compact error propagation -/

section

variable {E : Type} [NormedAddCommGroup E]
  {f : Hy (V 3 → E)} {b : Budget}

private def SmallSupport (b : Budget) (f : Hy (V 3 → E)) :=
  ∀ x : Hy (V 3), Ev (f x ≠ 0) → ‖x‖ ≲[b] 1

private theorem ball_support (h : SmallSupport b f) :
    ∃ r : Hy ℝ, r ≲[b] 1 ∧ Ev (0 < r) ∧
      Ev (∀ x ∉ Metric.closedBall (0 : V 3) r, f x = 0) := by
  obtain ⟨r, hr, p, he⟩ := b.uniform (fun x => f x ≠ 0) (‖·‖) (fun _ => 1) h
  refine ⟨r, by ugrow [hr], p, ?_⟩
  exact he.mono fun he x hx => by_contra fun ne => hx (by simpa using he x ne)

private theorem compact_support (h : SmallSupport b f) : Ev (HasCompactSupport f) := by
  obtain ⟨_, _, _, he⟩ := ball_support h
  exact he.mono (compact_zero (isCompact_closedBall _ _))

variable [NormedSpace ℝ E]

private theorem fade (h : SmallSupport b f)
    (tiny : ∀ x : Hy (V 3), ‖f x‖ ≺[b] 1) : ‖∫ x, f x‖ ≺[b] 1 := by
  obtain ⟨r, hr, pr, he⟩ := ball_support h
  have hv : volume.real (Metric.closedBall (0 : V 3) r) ≲[b] 1 :=
    Budget.Bound.trans (.of_ev_eq (pr.mono fun p =>
      volume.addHaar_real_closedBall 0 p.le)) (by
      rw [Module.finrank_pi, Fintype.card_fin]
      ugrow [hr])
  obtain ⟨C, c, _, hf⟩ := b.uniform_little (fun _ => True) (fun x => ‖f x‖) (fun _ => 1)
    (fun x _ => (tiny x).little)
  refine Budget.Bound.trans_strict (.norm_integral
    (.of_forall (isCompact_closedBall _ _).measure_lt_top) he ?_) c
  intro x _
  exact hv.mul_left (.norm_of_le (hf.mono (fun hh => by simpa using hh x trivial)) .rfl)
end

private theorem mulVec_bound {b : Budget} (M : Hy Proc) (v : Hy (Ten ℂ)) :
    ‖M *ᵥ v‖ ≲[b] ‖M‖ * ‖v‖ := by
  let A : Proc →L[ℂ] Ten ℂ →L[ℂ] Ten ℂ :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℂ ℂ))
  exact Budget.Bound.norm_of_le (.of_forall (A.le_opNorm₂ M v))
    (.mul (.mul_left (.const _) .rfl) .rfl)

theorem gap_eq {E : Type} [SeminormedAddCommGroup E] {b : Budget} {x y : Hy E}
    (e : Ev (x = y)) : ‖x - y‖ ≺[b] 1 := by
  have hz : Ev (x - y = 0) := e.mono sub_eq_zero.mpr
  vgrow [hz]

variable [Scale]
open Ch.SpK

private theorem crop {κ : Hy SpK} (hn : Ev κ.Nice) {f : Hy VecFld} (hf : Audible f)
    {x : Hy (V 3)} {s : Hy (Set (V 3))} (hs : Ev (MeasurableSet s))
    (h : ∀ y : Hy (V 3), 1 ≲[powb] ‖κ x y‖ → Ev (y ∈ s)) :
    ‖κ.send f x - (∫ y in s, κ x y *ᵥ f y)‖ ≺[powb] 1 := by
  let v : Hy VecFld := fun y => κ x y *ᵥ f y
  have e : Ev (κ.send f x - (∫ y in s, v y) = ∫ y, sᶜ.indicator v y) := by
    filter_upwards [hn, hf.continuous, hs] with _ hn cf hs
    have hi : Integrable v :=
      ((hn.ct continuous_const continuous_id').matrix_mulVec cf)
        |>.integrable_of_hasCompactSupport (compact_zero compact_disk (fun y hy =>
          by rw [hn.right hy, Matrix.zero_mulVec]))
    rw [integral_indicator hs.compl, hn.send_eq cf, sub_eq_iff_eq_add, add_comm,
      integral_add_compl hs hi]
  have support (y : Hy (V 3)) (hy : Ev (sᶜ.indicator v y ≠ 0)) :
      Ev (y ∉ s ∧ ‖y‖ ≤ 0.5) := by
    filter_upwards [hn, hy] with _ hn hy
    by_cases hm : y ∈ sᶜ
    · rw [Set.indicator_of_mem hm] at hy
      refine ⟨hm, mem_disk.mp (hn.support (x := x) ?_).2⟩
      intro hp
      exact hy (by dsimp [v]; rw [hp, Matrix.zero_mulVec])
    · exact False.elim (hy (Set.indicator_of_notMem hm _))
  refine Budget.Bound.trans_strict (.norm_ev_eq e) (fade ?_ ?_)
  · exact fun y hy => Budget.Bound.norm_of_le ((support y hy).mono (·.2)) (.const 0.5)
  intro y
  by_cases hy : Ev (sᶜ.indicator v y = 0)
  · vgrow [hy]
  have hs := support y (ev_not.mpr hy)
  have gap : ‖κ x y‖ ≺[powb] 1 := fun bad => (ev_not.mp (hs.mono (·.1))) (h y bad)
  have mod := hf.moderate y (hs.mono fun u => u.2.trans (by norm_num))
  refine Budget.Bound.trans_strict (.norm_ev_eq (hs.mono fun u =>
    Set.indicator_of_mem (show y ∈ sᶜ from u.1) _)) <|
    (mulVec_bound (κ x y) (f y)).trans_strict ?_
  ugrow [gap, mod]

theorem hear_kernel {κ : Hy SpK} (hn : Ev κ.Nice) {f : Hy VecFld} (hf : Audible f)
    {x : Hy (V 3)} (h : 1 ≲[powb] ‖κ.send f x‖) :
    ∃ y : Hy (V 3), 1 ≲[powb] ‖κ x y‖ := by
  by_contra! bad
  have c := crop (x := x) hn hf (.of_forall MeasurableSet.empty) (fun y e => (bad y e).elim)
  simp only [setIntegral_empty, sub_zero] at c
  exact c h

def cell (η : ℝ) := Metric.closedBall (0 : V 3) (η / 10)

section

variable (S : Scan) (I : Image) (s t v : ℝ) (y : V 2)

def slice := S.ker I s t (S.dst.pos t (tx v y))

def projector (z : V 3) :=
  S.src.xjac s z • slice S I s t v y (S.src.pos s z)

def strip (z : V 3) := S.D • beam S.K S.δ I.B v (tx t y) (z 0) (tx s (sp z))

end

/-- After pulling into the chart on a cell, `projector` is the chain kernel
including the volume Jacobian, while `strip` is the kernel synthesized
from the spool. We will need pointwise matching (including off-cell,
where projector is cut off). Here we specify this and other properties
for insertion into the data. -/
structure Matte (S : Hy Scan) (I : Hy Image) (η s t v : Hy ℝ) (y : Hy (V 2)) : Prop where
  radius : η ≲[powb] 1
  nice : Ev ((S.ker I s t).Nice)
  spool : SpoolOK I.B
  chart : Ev (∀ z ∈ cell η, ContDiffAt ℝ 1 (S.src.pos s) z)
  inj : Ev (Set.InjOn (S.src.pos s) (cell η))
  active (x : Hy (V 3)) : 1 ≲[powb] ‖slice S I s t v y x‖ →
    Ev (x ∈ (S.src.pos s) '' cell η)

  value (z : Hy (V 3)) : Ev (z ∈ cell η) → ‖projector S I s t v y z‖ ≲[powb] 1
  matches_strip (z : Hy (V 3)) :
    ‖(cell η).indicator (projector S I s t v y) z - strip S I s t v y z‖ ≺[powb] 1

namespace Matte
open SmoothBranching.Extensions

variable {S : Hy Scan} {I : Hy Image} {η s t v : Hy ℝ} {y : Hy (V 2)}
  (h : Matte S I η s t v y)
include h

private theorem ct_strip : Ev (Continuous (strip S I s t v y)) := by
  obtain ⟨r, _, hr⟩ := h.spool.supp
  filter_upwards [hr, h.spool.smooth] with _ hr cb
  let w (z : V 3) (q : ℝ) := cis (S.K * q * (v + S.δ - z 0)) •
    I.B (Pass.pack q v (tx s (sp z)) (tx t y))
  have cw : Continuous (Function.uncurry w) :=
    (Micro.continuous_cis.comp ((continuous_const.mul continuous_snd).mul
      (continuous_const.sub ((continuous_apply _).comp continuous_fst)))).smul
      (cb.continuous.comp <| ct_pack continuous_snd continuous_const
        (continuous_const.tx (continuous_sp.comp continuous_fst)) continuous_const)
  unfold strip beam
  refine (continuous_const (y := S.D)).smul ((continuous_const (y := S.K / (2 * π))).smul <|
    (continuous_parametric_integral_of_continuous (μ := volume)
      cw (isCompact_closedBall (0 : ℝ) r)).congr ?_)
  intro z
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_
  dsimp [w]
  apply smul_eq_zero_of_right
  by_contra n
  exact hq (by simpa [Pass.pack] using (norm_le_pi_norm _ .q).trans (hr.2 _ n).1)

theorem send {f : Hy VecFld} {g : Hy Source}
    (hf : Audible f) (hg : Reads S s η f g) :
    ‖(S.ker I s t).send f (S.dst.pos t (tx v y)) - S.synth I s t g v y‖ ≺[powb] 1 := by
  let X : Hy (V 3 → V 3) := S.src.pos s
  let F : Hy VecFld := (cell η).indicator (fun z => projector S I s t v y z *ᵥ f (X z))
  let G : Hy VecFld := fun z => strip S I s t v y z *ᵥ g (z 0) (sp z)
  have iF : Ev (Integrable F) := by
    filter_upwards [h.chart, h.nice, hf.continuous] with _ ch hn cf
    refine (integrable_indicator_iff measurableSet_closedBall).mpr <|
      ContinuousOn.integrableOn_compact (isCompact_closedBall ..) (fun z hz => ?_)
    have cj : ContinuousAt (S.src.xjac s) z :=
      (((ch z hz).jacmat (r := 0) (by simp)).matrix_det).continuousAt.abs
    have cx : ContinuousAt X z := (ch z hz).continuousAt
    have cs : Continuous (slice S I s t v y) := hn.ct continuous_const continuous_id'
    have cw : ContinuousAt (projector S I s t v y) z := cj.smul (cs.continuousAt.comp cx)
    have m : Continuous (fun p : Proc × Ten ℂ => p.1 *ᵥ p.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    exact (m.continuousAt.comp (cw.prodMk (cf.continuousAt.comp cx))).continuousWithinAt
  have mh : Ev (MeasurableSet (X '' cell η)) :=
    h.chart.mono fun ch => ((isCompact_closedBall ..).image_of_continuousOn
      (fun z hz => (ch z hz).continuousAt.continuousWithinAt)).measurableSet
  refine (crop h.nice hf mh h.active).norm_gap_trans ?_

  have sG : SmallSupport powb G := by
    intro z hz
    have hm := hg.supp (z 0) (sp z) (hz.mono (fun e hp => e
      (by dsimp [G]; rw [hp, Matrix.mulVec_zero])))
    refine Budget.Bound.norm_of_le (.of_forall ?_) hm
    intro
    calc
      ‖z‖ = max ‖z 0‖ ‖sp z‖ := by rw [← norm_tx, tx_sp]
      _ ≤ _ := max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
  have iG : Ev (Integrable G) := by
    filter_upwards [h.ct_strip, hg.continuous, compact_support sG] with _ cs cg hp
    exact (cs.matrix_mulVec (cg.comp ((continuous_apply _).prodMk continuous_sp)))
      |>.integrable_of_hasCompactSupport hp
  refine Budget.Bound.trans_strict (.norm_ev_eq ?_) (fade (f := fun z => F z - G z) ?_ ?_)
  · filter_upwards [h.chart, h.inj, iF, iG] with _ ch hi iF iG
    rw [integral_sub iF iG]
    congr 1
    · have ms : MeasurableSet (cell η) := measurableSet_closedBall
      rw [integral_image_eq_integral_abs_det_fderiv_smul volume ms
        (fun z hz => ((ch z hz).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
        hi]
      dsimp [F, projector, Face.xjac]
      rw [integral_indicator ms]
      simp only [Matrix.smul_mulVec, FaceJac.fderiv_det_eq]
      rfl
    · rw [integral_tx iG]
      simp only [Scan.synth, G, strip, sp_tx, tx_zero, Matrix.smul_mulVec, integral_smul]
  · intro z hz
    by_cases m : Ev (z ∈ cell η)
    · have l : Ev (‖z‖ ≤ η / 10) := m.mono (fun h => by simpa [cell] using h)
      ugrow [l, h.radius, Ev.of_forall (norm_nonneg z)]
    · apply sG
      filter_upwards [hz, ev_not.mpr m] with _ hz m
      exact fun e => hz (by dsimp [F]; rw [Set.indicator_of_notMem m, e, sub_self])
  intro z
  refine Budget.StrictBound.norm_gap_trans
    (g := (cell η).indicator (projector S I s t v y) z *ᵥ g (z 0) (sp z)) ?_ ?_
  · by_cases m : Ev (z ∈ cell η)
    · have hm := hg.data (z 0) (sp z) (m.mono (fun h => by
        rw [← Real.norm_eq_abs, ← max_le_iff, ← norm_tx, tx_sp]
        simpa [cell] using h))
      simp only [tx_sp] at hm
      refine Budget.Bound.trans_strict (.norm_ev_eq ?_)
        ((mulVec_bound (projector S I s t v y z) 
          (f (S.src.pos s z) - g (z 0) (sp z))).trans_strict ?_)
      · filter_upwards [m] with _ m
        dsimp [F]
        rw [Set.indicator_of_mem m, Set.indicator_of_mem m, Matrix.mulVec_sub]
      · ugrow [h.value z m, hm]

    · have e : Ev (F z = (cell η).indicator (projector S I s t v y) z *ᵥ g (z 0) (sp z)) := by
        filter_upwards [ev_not.mpr m] with _ m
        dsimp [F]
        rw [Set.indicator_of_notMem m, Set.indicator_of_notMem m, Matrix.zero_mulVec]
      exact gap_eq e
  · simp only [G, ← Matrix.sub_mulVec]
    refine (mulVec_bound ..).trans_strict ?_
    ugrow [h.matches_strip z, hg.moderate (z 0) (sp z)]
end Matte

/-! ## Patch geometry and open frequency cutoff

The mixed test gives a derivative resonance. On a sufficiently small
chart through the input mark the label tangent pairs positively with
the direction at the entrance aperture, by low-order chart control and
the exact derivative pairing with the label differential at that point.
Thus the mixed-test frequency must lie in a fixed annulus (`Tunnel`).
-/

section
omit [Scale]

def track (f : Face) (s : ℝ) (x : V 2) (u : ℝ) := f.pos s (tx u x)
def jac (f : Face) (s : ℝ) (x : V 2) (u : ℝ) := f.xjac s (tx u x)

open FacePatch in
private theorem contact {f : Hy Face} (h : SharpFace f)
    {s u : Hy ℝ} {x : Hy (V 2)} {p : Hy Phase}
    (hz : ‖tx s (tx u x)‖ ≺[yc] 1) (hp : sightGap f p ≺[yc] 1) :
    Ev (0 < deriv (track f s x) u ⬝ᵥ sky p.2) ∧
      deriv (track f s x) u ⬝ᵥ sky p.2 ≐[yc] 1 := by
  let z : Hy (V 4) := tx s (tx u x)
  let k : Hy (V 3) := covGrad f ((f.loc z) 0) (sp (f.loc z))
  let k₀ : Hy (V 3) := covGrad f (f.center 0) (sp f.center)
  have ks : ‖k₀‖ ≐[yc] 1 := h.covGrad.center
  have gap : Adj k k₀ := h.covGrad_close (h.loc_small hz)
  have gap' : Adj (sky k) (sky p.2) :=
    .trans (.symm (show Adj _ _ from sky_fine ks gap.symm.tiny)) <|
      (show Adj (normed p) (normed (sp f.center, k₀)) from hp).symm.snd

  have hz' : Adj z 0 := by simpa only [Adj, z, sub_zero] using hz
  have jtPos : JetAt yc 1 1 (fun y => f.pos (y 0) (sp y)) z :=
    (h.pos.halo hz'.tiny).of_le one_le_J
  simp only [norm_tx (n := 3)] at hz
  have pull : JetAt yc 1 1 (tx s) (tx u x) :=
    jet_tx (JetAt.const <| Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (le_max_left _ _))) hz.bound)
      (JetAt.id <| Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (le_max_right _ _))) hz.bound)
  have pos : JetAt yc 1 1 (f.pos s) (tx u x) := by
    simpa only [tx_zero, sp_tx] using pull.comp_left jtPos (.const _)
  let d : Hy (V 3) := deriv (track f s x) u
  have de : Ev (d = pd 0 (f.pos s) (tx u x)) :=
    pos.cd.mono fun hd => (hasDerivAt_tx_left (hd.differentiableAt (by norm_num))).deriv
  have mod : ‖d‖ ≲[yc] 1 :=
    Budget.Bound.trans (.norm_ev_eq de) (pos.pd (k := 0) 0).val
  have hm : Ev (d ⬝ᵥ sky k = (rad k)⁻¹) := by
    filter_upwards [h.covGrad_jac.halo hz'.tiny, de] with _ hg de
    have dot := congrFun hg 0
    dsimp [z] at dot
    simp only [sky, dotProduct_smul, de, dotProduct_comm _ k,
      show k ⬝ᵥ pd 0 (f.pos s) (tx u x) = 1 from by
        simpa only [k, z, Face.time_loc, Face.sp_loc, tx_zero, sp_tx, Matrix.vecMul,
          jacmat_apply, Pi.single_eq_same] using dot,
      smul_eq_mul, mul_one]
  have ig : (rad k)⁻¹ - d ⬝ᵥ sky p.2 ≺[yc] 1 := by
    have est : Ev (|(rad k)⁻¹ - d ⬝ᵥ sky p.2| ≤
        ((3 : ℕ) : ℝ) * ‖d‖ * ‖sky k - sky p.2‖) := by
      filter_upwards [hm] with _ e
      rw [← e, ← dotProduct_sub]
      exact norm_dotProduct_le ..
    ugrow [est, mod, gap'.tiny]
  have kn : ‖k‖ ≐[yc] 1 := by vgrow! [ks, gap.tiny]
  have nn : Ev (0 ≤ rad k) := .of_forall ((norm_nonneg k).trans (norm_le_rad _))
  change Ev (0 < d ⬝ᵥ sky p.2) ∧ d ⬝ᵥ sky p.2 ≐[yc] 1
  constructor <;> ugrow [ig, kn, nn, rad_same k]

private theorem thicken (p : Hy (ℝ → Prop)) (h : ∀ r : Hy ℝ,
    Ev (0 < r) → r ≺[yc] 1 → Ev (p r)) :
    ∃ r : Hy ℝ, Width r ∧ Ev (p r) := by
  obtain ⟨r, _, sr, _, pr, e⟩ := OnPatch.uniform (d := id) (p := fun r => 0 < r → p r)
    (a := fun _ => 1) (k := YY)
    (fun r hr => ⟨ev_imp.mpr (fun hp => h r hp hr), .rfl⟩)
  refine ⟨r, ⟨sr, pr⟩, ?_⟩
  filter_upwards [pr, e] with _ pr e
  exact (e r (abs_of_pos pr).le).1 pr

/-- Frequency forced by the trace derivative restriction. -/
def Tunnel (f : Face) (K R r : ℝ) : Prop :=
  ∀ (s u : ℝ) (x : V 2) (p : Phase) (q : ℝ), ‖tx s (tx u x)‖ ≤ r → sightGap f p ≤ r →
    ‖p.2‖ / K ∈ Set.Icc (R⁻¹ / 2) (2 * R) →
    |(K * q - deriv (track f s x) u ⬝ᵥ p.2) / ‖p.2‖| ≤ r →
      q ∈ Set.Icc r r⁻¹

theorem tunnel {f : Hy Face} (h : SharpFace f) {K R : Hy ℝ} (pk : Ev (0 < K)) (hr : Width R) :
    ∃ r : Hy ℝ, Width r ∧ Ev (Tunnel f K R r) := by
  refine thicken _ (fun r pr tiny => ?_)
  refine ev_forall.mpr fun s => ev_forall.mpr fun u => ev_forall.mpr fun x =>
    ev_forall.mpr fun p => ev_forall.mpr fun q => ?_
  refine ev_imp.mpr fun hx => ev_imp.mpr fun hp => ev_imp.mpr fun hw =>
    ev_imp.mpr fun he => ?_
  have nn : Ev (0 ≤ sightGap f p) := .of_forall (norm_nonneg _)
  obtain ⟨c, a⟩ := contact (s := s) (u := u) (x := x) (p := p) h
    (by ugrow [hx, tiny]) (by ugrow [hp, tiny, nn])
  have ratio : ‖p.2‖ ≐[yc] K := by ugrow [hw.left, hw.right, pk, hr.pos, hr.same]
  simp only [sky, dotProduct_smul, smul_eq_mul] at c a
  have nn : Ev (0 ≤ rad p.2) := .of_forall ((norm_nonneg p.2).trans (norm_le_rad _))
  have ap : Ev (0 < deriv (track f s x) u ⬝ᵥ p.2) := by ugrow [nn, c]
  have ai : deriv (track f s x) u ⬝ᵥ p.2 ≐[yc] K := by ugrow [ratio, a, rad_same p.2]
  refine ev_and.mpr ⟨?_, ?_⟩ <;> ugrow [ap, ai, he, tiny, pr, ratio, pk]

def toll := 2 * b0

structure Ready (f : Hy Face) (η : Hy ℝ) : Prop where
  inj {s : Hy ℝ} : s ≺[yc] 1 → Ev (Set.InjOn (f.pos s) (Metric.closedBall 0 η))
  chart {s : Hy ℝ} {z : Hy (V 3)} : s ≺[yc] 1 → Ev (‖z‖ ≤ η) →
    Typed toll 0 (f.pos s) z
  jac {s : Hy ℝ} {z : Hy (V 3)} : s ≺[yc] 1 → Ev (‖z‖ ≤ η) →
    Typed toll 0 (f.xjac s) z

def Capture (f : Hy Face) (η θ : Hy ℝ) : Prop :=
  ∀ {s : Hy ℝ}, s ≺[yc] 1 → ∀ x : Hy (V 3), Ev (‖x - sp f.center‖ ≤ θ + θ) →
    Ev (x ∈ (f.pos s) '' Metric.closedBall 0 (η / 4000))

theorem Capture.mono {f : Hy Face} {η θ θ' : Hy ℝ} (h : Capture f η θ) (le : Ev (θ' ≤ θ)) :
    Capture f η θ' :=
  fun hs x hx => h hs x (filter_all _ => (¡hx).trans (add_le_add ¡le ¡le))

theorem capture {f : Hy Face} (h : SharpFace f) {η : Hy ℝ} (he : Width η) :
    ∃ θ : Hy ℝ, Width θ ∧ Capture f η θ := by
  let p : Hy (ℝ → Prop) := fun θ => ∀ s, |s| ≤ θ → ∀ x, ‖x - sp f.center‖ ≤ θ + θ →
    x ∈ (f.pos s) '' Metric.closedBall 0 (η / 4000)
  have claim (θ : Hy ℝ) (_ : Ev (0 < θ)) (tiny : θ ≺[yc] 1) : Ev (p θ) := by
    refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ev_forall.mpr fun x =>
      ev_imp.mpr fun hx => ?_
    let z : Hy (V 4) := tx (f.center 0 + s) x
    have hz : ‖z - f.center‖ ≺[yc] 1 := by
      simpa only [show ∀ t y (c : V 4), tx (c 0 + t) y - c = tx t (y - sp c) by
        intro t y c
        convert tx_sub (t := c 0 + t) (s := c 0) (x := y) (y := sp c) |>.symm using 1 <;> simp,
        z] using FacePatch.small_tx (show s ≺[yc] 1 by ugrow [hs, tiny])
          (show ‖x - sp f.center‖ ≺[yc] 1 by ugrow [hx, tiny])
    have small := (he.div 4000 (by norm_num)).le (FacePatch.small_sp (h.chart_small hz))
    filter_upwards [h.left_sp.halo hz, small] with _ e b
    simp only [z, tx_zero, sp_tx, add_sub_cancel_left] at e
    exact ⟨_, by simpa [Face.sp_chart] using b, e⟩
  obtain ⟨θ, w, h⟩ := thicken p claim
  refine ⟨θ, w, ?_⟩
  intro s hs x hx
  have hs' : Ev (|s| ≤ θ) := w.le (by ugrow [hs])
  exact filter_all _ => (¡h) s ¡hs' x ¡hx

end

theorem ready {f : Hy Face} (h : SoftFace f) (ok : Scale.Ok) :
    ∃ r : Hy ℝ, Width r ∧ ∀ {η : Hy ℝ}, Ev (η ≤ r) → Ready f η := by
  let : Fact Scale.Ok := ⟨ok⟩
  obtain ⟨r, sr, pr, hr⟩ := h.pos.and h.xjac
  obtain ⟨t, st, pt, it⟩ := h.sharp.pos_inj
  have r' : Width r := ⟨sr, pr⟩
  have t' : Width t := ⟨st, pt⟩
  refine ⟨_, r'.min t', ?_⟩
  intro η he
  have both {s : Hy ℝ} {z : Hy (V 3)} (hs : s ≺[yc] 1) (hz : Ev (‖z‖ ≤ η)) :
      Typed toll 0 (f.pos s) z ∧ Typed toll 0 (f.xjac s) z := by
    have hs' : Ev (|s| ≤ r) := r'.le (by ugrow [hs])
    have le : Ev (‖tx s z - 0‖ ≤ r) := by
      filter_upwards [hs', hz, he] with _ hs hz he
      rw [sub_zero, norm_tx]
      exact max_le hs (hz.trans (le_min_iff.mp he).1)
    obtain ⟨⟨_, a⟩, _, b⟩ := hr _ le
    have p : Typed toll toll (fun y => tx s y - tx s z) z := by
      simp only [← tx_sub, sub_self]
      exact Typed.zero.make_tx Typed.id_sub
    constructor
    · simpa only [tx_zero, sp_tx] using (a.mono (q := toll) (.of_forall (by
        intro; norm_num [toll, b0])) (.of_forall le_rfl)).comp_centered (f := tx s) p
    · simpa only [tx_zero, sp_tx] using b.comp_centered (f := tx s) p
  refine ⟨?_, fun hs hz => (both hs hz).1, fun hs hz => (both hs hz).2⟩
  intro s hs
  have hs' : Ev (|s| ≤ t) := t'.le (by ugrow [hs])
  filter_upwards [hs', he, it] with _ hs he it
  exact (it s hs).mono (Metric.closedBall_subset_closedBall (le_min_iff.mp he).2)

section
omit [Scale]

/-! ### Acquisition parameters

The internal data here include three inexpensive tapers.

* label: on a fraction of the reading patch, tapering input label.
* pose: extant spool coordinates (other than frequency), supported on
  a fraction of that fraction. In particular, it forces a sufficiently
  small output label (so the corresponding input label is well in).
* ann: relative frequency cutoff, generous enough for the tunnel.

The last two form an outer multiplier of a spool (`dark`).
-/

structure Pad where
  m : Masks
  θ : ℝ
  label : ℝ → ℝ
  pose : Aim → ℝ
  ann : ℝ → ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure WashBall (r : Hy ℝ) (f : Hy (E → ℝ)) : Prop where
  std : Std YY f
  wash : Ev (Wash f)
  full : Ev (∀ x, ‖x‖ ≤ r / 2 → f x = 1)
  edge : Ev (∀ x, f x ≠ 0 → ‖x‖ ≤ r)

structure Annulus (η : Hy ℝ) (f : Hy (ℝ → ℝ)) : Prop where
  std : Std YY f
  wash : Ev (Wash f)
  full : Ev (∀ q ∈ Set.Icc η η⁻¹, f q = 1)
  edge : Ev (∀ q, f q ≠ 0 → q ∈ Set.Icc (η / 2) (η / 2)⁻¹)

private theorem wash_ball [FiniteDimensional ℝ E] {r : Hy ℝ} (h : Width r) :
    ∃ f : Hy (E → ℝ), WashBall r f := by
  obtain ⟨f, s, w⟩ := (h.std.map fun r f => Wash f ∧
    (∀ x : E, ‖x‖ ≤ r / 2 → f x = 1) ∧ ∀ x, f x ≠ 0 → ‖x‖ ≤ r).ev_exists.mp (by
      filter_upwards [h.pos] with _ hr
      obtain ⟨f, w, a, b⟩ := plateau (E := E)
        (isClosed_le continuous_norm (continuous_const (y := r / 2)))
        (isClosed_le (continuous_const (y := r)) continuous_norm) (Set.disjoint_left.mpr
          (fun _ hl hu => (half_lt_self hr).not_ge (le_trans hu hl)))
      exact ⟨f, w, a, fun x hx => le_of_not_gt (fun l => hx (b _ l.le))⟩)
  exact ⟨f, s, w.left, w.right.left, w.right.right⟩

private theorem annulus {η : Hy ℝ} (h : Width η) :
    ∃ f : Hy (ℝ → ℝ), Annulus η f := by
  obtain ⟨f, s, w⟩ := (h.std.map fun η f => Wash f ∧
    (∀ q ∈ Set.Icc η η⁻¹, f q = 1) ∧
    ∀ q, f q ≠ 0 → q ∈ Set.Icc (η / 2) (η / 2)⁻¹).ev_exists.mp (by
      filter_upwards [h.pos] with _ hp
      have sub : Set.Icc η η⁻¹ ⊆ Set.Ioo (η / 2) (η / 2)⁻¹ :=
        fun _ hx => ⟨(half_lt_self hp).trans_le hx.1, hx.2.trans_lt
          (one_div_lt_one_div_of_lt (half_pos hp) (half_lt_self hp) |>.trans_eq (one_div _)
            |> (one_div η).symm.trans_lt)⟩
      obtain ⟨f, w, a, b⟩ := plateau isClosed_Icc isOpen_Ioo.isClosed_compl
        (disjoint_compl_right.mono_left sub)
      exact ⟨f, w, a, fun x hx => Set.Ioo_subset_Icc_self (by_contra (fun l => hx (b _ l)))⟩)
  exact ⟨f, s, w.left, w.right.left, w.right.right⟩

def Pad.dark (P : Pad) (z : W) := P.pose (Pass.pose z) * P.ann (z .q)
def Pad.image (P : Pad) (B : Spool) : Image := ⟨P.m, B⟩

end

structure Platen (S : Hy Scan) (g : Hy Met) (e R η : Hy ℝ) (P : Hy Pad) : Prop
    extends Rig S g e, Shutters S P.θ R P.m where
  aperture : Ev (P.θ ≤ η)
  width : Width η
  small : Ev (η ≤ 1 / 2)
  src : Ready S.src η
  dst : Ready S.dst η
  left : Capture S.src η P.θ
  right : Capture S.dst η P.θ
  label : WashBall (η / 40) P.label
  pose : WashBall (η / 400) P.pose
  ann : Annulus η P.ann
  tunnel : Ev (Tunnel S.src S.K R η)

variable {S : Hy Scan} {g : Hy Met} {e R η : Hy ℝ}

theorem platen [EngineTheory] (h : Rig S g e)
    (src : SoftFace S.src) (dst : SoftFace S.dst) (hr : Width R) :
    ∃ ρ : Hy ℝ, Width ρ ∧
      ∀ {η : Hy ℝ}, Width η → Ev (η ≤ ρ) → ∃ P : Hy Pad, Platen S g e R η P := by
  obtain ⟨u, wu, hu⟩ := ready src h.ok
  obtain ⟨v, wv, hv⟩ := ready dst h.ok
  obtain ⟨w, ww, hw⟩ := tunnel src.sharp h.band.pos hr
  have w2 : Width (1 / 2) := ⟨.const _, .of_forall (by norm_num)⟩
  refine ⟨_, (wu.min wv).min (ww.min w2), ?_⟩
  intro η he le
  simp only [le_min_iff, ev_and] at le

  obtain ⟨θ, ha, a⟩ := capture src.sharp he
  obtain ⟨δ, hb, b⟩ := capture dst.sharp he
  obtain ⟨m, sh⟩ := h.shutters (he.min (ha.min hb)) hr
  obtain ⟨L, hL⟩ := wash_ball (E := ℝ) (he.div 40 (by norm_num))
  obtain ⟨B, hB⟩ := wash_ball (E := Aim) (he.div 400 (by norm_num))
  obtain ⟨Q, hQ⟩ := annulus he
  refine ⟨⟨m, min η (min θ δ), L, B, Q⟩, h, sh, .of_forall (min_le_left ..), he, le.2.2,
    hu le.1.1, hv le.1.2,
    a.mono (.of_forall (min_le_of_right_le (min_le_left ..))),
    b.mono (.of_forall (min_le_of_right_le (min_le_right ..))), hL, hB, hQ, ?_⟩
  filter_upwards [hw, he.pos, le.2.1] with _ hw hp le s u x p q hz hg hf ht
  exact Set.Icc_subset_Icc le ((inv_le_inv₀ (hp.trans_le le) hp).mpr le)
    (hw s u x p q (hz.trans le) (hg.trans le) hf (ht.trans le))

/-! ## Tailoring the curve test to the chart -/

structure Prompt where
  s : ℝ
  t : ℝ
  x : V 2
  v : ℝ
  y : V 2
  deriving Inhabited

namespace Prompt

variable (d : Prompt) (S : Scan) (P : Pad)

def query (q : ℝ) := Pass.pack q d.v (tx d.s d.x) (tx d.t d.y)

def aim : Aim := (tx d.s d.x, tx d.t (tx d.v d.y))

omit [Scale] in
theorem pose_query (q : ℝ) : pose (d.query q) = d.aim := by
  simp [query, aim]

abbrev G := S.grid d.s d.t
abbrev Z := S.dst.pos d.t (tx d.v d.y)
abbrev X := track S.src d.s d.x
abbrev J := jac S.src d.s d.x

def weight (u : ℝ) := (P.pose d.aim * P.label u) * d.J S u

def tape (u : ℝ) :=
  d.weight S P u • film S (S.M * P.m) d.s d.t (d.Z S) (d.X S u)

end Prompt

structure Pilot (S : Hy Scan) (g : Hy Met) (e R η : Hy ℝ)
    (P : Hy Pad) (d : Hy Prompt) : Prop
    extends Platen S g e R η P, View S g e P.m P.θ R d.s d.t

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  {f : Hy (E → F)} {x : Hy E}

private theorem moderate_one (hc : Ev (ContDiffAt ℝ 1 f x))
    (hv : ‖f x‖ ≲[powb] 1) (hd : ‖fderiv ℝ f x‖ ≲[powb] 1) :
    JetAt powb 1 1 f x := by
  refine JetAt.of_iter (by simpa using hc) (fun i hi => ?_)
  rcases ev_or.mp (hi.mono fun h => show i = 0 ∨ i = 1 by omega) with eq|eq
  · exact Budget.Bound.trans (.of_ev_eq (eq.mono fun e => by
      rw [e, norm_iteratedFDeriv_zero])) hv
  · exact Budget.Bound.trans (.of_ev_eq (eq.mono fun e => by
      rw [e, norm_iteratedFDeriv_one])) hd

private theorem moderate_typed (ok : Scale.Ok) (h : Typed toll 0 f x) :
    JetAt powb 1 1 f x :=
  moderate_one (by simpa using (h.jet (.const 1)).cd)
    (by simpa using h.val.mono sub_le_powb)
    ((h.fderiv.val.mono sub_le_powb).trans (ok.powb_rpow (.const _)).1)

end

omit [Scale] in
theorem aim_le {d : Prompt} {r : ℝ} : ‖d.aim‖ ≤ r ↔
    (|d.s| ≤ r ∧ ‖d.x‖ ≤ r) ∧ (|d.t| ≤ r ∧ (|d.v| ≤ r ∧ ‖d.y‖ ≤ r)) := by
  simp [Prompt.aim, Prod.norm_def, norm_tx]

variable {P : Hy Pad} {d : Hy Prompt}

namespace Pilot

variable (h : Pilot S g e R η P d)
include h

theorem edge : Ev (∀ u, d.weight S P u ≠ 0 →
    ‖d.aim‖ ≤ η / 400 ∧ |u| ≤ η / 40) := by
  filter_upwards [h.label.edge, h.pose.edge] with _ hl hp u hu
  unfold Prompt.weight at hu
  exact ⟨hp _ (left_ne_zero_of_mul (left_ne_zero_of_mul hu)),
    hl _ (right_ne_zero_of_mul (left_ne_zero_of_mul hu))⟩

theorem fine {u : Hy ℝ} (hu : Ev (u ∈ tsupport (d.weight S P))) :
    Typed toll 0 (d.X S) u ∧ Typed toll 0 (d.weight S P) u := by
  let : Fact Scale.Ok := ⟨h.ok⟩
  have edge : Ev (‖d.aim‖ ≤ η / 400 ∧ |u| ≤ η / 40) := by
    filter_upwards [hu, h.edge] with _ hu he
    have cl : IsClosed {u : ℝ | ‖d.aim‖ ≤ η / 400 ∧ |u| ≤ η / 40} := by
      rw [Set.ofPred_and]
      exact (isClosed_le continuous_const continuous_const).inter
        (isClosed_le continuous_abs continuous_const)
    exact closure_minimal (fun _ e => he _ e) cl hu
  have hz : Ev (‖tx u d.x‖ ≤ η) := by
    filter_upwards [edge, h.width.pos] with _ e p
    rw [norm_tx]
    exact max_le (e.2.trans (by linarith)) ((aim_le.mp e.1).1.2.trans (by linarith))
  have p : Typed toll toll (fun t => tx t d.x - tx u d.x) u := by
    simp only [← tx_sub, sub_self]
    exact Typed.id_sub.make_tx Typed.zero
  have lab := wash_typed h.label.std h.label.wash (x := u)
    (by ugrow [edge.right, h.width.same])

  have base : Typed toll 0 (fun _ => P.pose d.aim) u :=
    Typed.const_of_lim (.norm_of_le (h.pose.wash.mono fun w => w.bounded d.aim) .rfl)
  refine ⟨(h.src.chart h.hs hz).comp_centered (f := fun t => tx t d.x) p, ?_⟩
  simpa only [add_zero] using!
    (base.mul (lab.mono (.of_forall (by intro; norm_num [toll, b0])) (.of_forall le_rfl))).mul
      ((h.src.jac h.hs hz).comp_centered (f := fun t => tx t d.x) p)

theorem curve : OnCurve e (d.X S) (d.weight S P) := by
  let : Fact Scale.Ok := ⟨h.ok⟩
  have lo : Ev (toll ≤ 0.01 * e ∧ toll ≤ 0.41 * e) := by
    filter_upwards [h.band.lo] with _ he
    unfold toll b0
    unfold b at he
    constructor <;> linarith
  refine ⟨?_, fun _ hu => (h.fine hu).1.mono lo.left (.of_forall le_rfl),
    fun _ hu => (h.fine hu).2.mono lo.right (.of_forall le_rfl)⟩
  intro u hu
  have : Ev (|u| ≤ η / 40) := filter_all _ => ((¡h.edge) _ ¡hu).2
  ugrow [this, h.width.same, level_le_powb]

variable [EngineTheory]

theorem well {N : Hy Masks} (n : Refines S P.m N) : Ev (S.F.Well 1 S.C N S.G) :=
  h.engine.well n.mask (.const 1)

theorem nice {N : Hy Masks} (n : Refines S P.m N) :
    Ev ((film S N d.s d.t).Nice) :=
  filter_all _ => (((¡(h.well n)).ends _ _).nice S.imp ¡h.good.fits).chain

private theorem jet (x y : Hy (V 3)) :
    JetAt powb 1 1 (film S (S.M * P.m) d.s d.t x) y := by
  refine moderate_one ?_ (h.engine.crude h.good h.base.mask _ _ _)
    (h.engine.crude_dy h.good h.base.mask _ _ _)
  filter_upwards [h.well h.base, h.good.fits] with _ hw hg
  have a := hw.chain S.imp hg x y
  simp only [Nat.cast_one] at a
  exact a.comp (f := fun z => ((S.src.center 0 + d.s, S.dst.center 0 + d.t), x, z)) y
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

theorem tape_jet (u : Hy ℝ) : JetAt powb 1 1 (d.tape S P) u := by
  by_cases hu : Ev (u ∈ tsupport (d.weight S P))
  · obtain ⟨x, w⟩ := h.fine hu
    simpa only [mul_one] using! (moderate_typed h.ok w).smul
      ((moderate_typed h.ok x).comp_left (h.jet (d.Z S) _) (.const _)) (.const _)
  · refine JetAt.zero.congr ?_
    filter_upwards [ev_not.mpr hu] with _ hu
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hu] with u hu
    rw [Prompt.tape, hu, Pi.zero_apply, zero_smul]

omit [EngineTheory] in
theorem tape_support :
    Ev (HasCompactSupport (d.tape S P)) := by
  filter_upwards [h.edge] with _ he
  refine compact_zero (isCompact_closedBall 0 (η / 40)) (fun u hu => ?_)
  have z : d.weight S P u = 0 :=
    by_contra fun n => hu (by simpa using (he u n).2)
  rw [Prompt.tape, z, zero_smul]

omit [EngineTheory] in
theorem tiny : hh ^ (0.45 * e) ≺[CPU.sub] 1 :=
  h.ok.strict_rpow (h.band.std.map _) (h.band.lo.mono fun he =>
    mul_pos (by norm_num) ((show 0 < b / 10 by norm_num [b]).trans_le he))

/-- Outside either external cutoff the tape transform is negligible.
On the transition part of the frequency cutoff this matters too:
the tape need not be identically bandlimited. -/
theorem lit_frequency (q : Hy ℝ) (live : 1 ≲[powb] ‖fft (d.tape S P) (S.K * q)‖) :
    Ev (P.pose d.aim ≠ 0 ∧ P.ann q = 1) := by
  obtain ⟨u, w, hu, walk, error⟩ := h.engine.trace_mixed h.good h.base.mask
    (h.fixed h.base) h.curve live
  have hw := walk.mono (·.walk)
  have le := h.width.le
    (show |(S.K * q - deriv (d.X S) u ⬝ᵥ (w.first (d.G S)).2) /
      ‖(w.first (d.G S)).2‖| ≺[yc] 1 from by ugrow [error, h.tiny, level_le_sub])
  filter_upwards [hu, h.edge, h.tunnel, h.ann.full, h.leftGap h.base hw,
    h.aperture, h.first_rad h.base hw, le, h.width.pos] with _ hu ed t f l a r le p
  refine ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hu),
    f _ (t d.s u d.x _ _ ?_ (l.trans a) r le)⟩
  obtain ⟨ha, b⟩ := ed _ hu
  obtain ⟨c, d⟩ := (aim_le.mp ha).1
  rw [norm_tx, norm_tx]
  exact max_le (c.trans (by linarith only [p]))
    (max_le (b.trans (by linarith only [p])) (d.trans (by linarith only [p])))

end Pilot

/-! ## Playback

Assume now that we are given an appropriate spool. It only needs
to match on the nonzero locus of `dark`; there it must represent
the `ann`-multiplied tape transform (the pose multiplier was
already included in the tape).
-/

structure NegativeTape (S : Hy Scan) (P : Hy Pad) (B : Hy Spool) : Prop where
  spool : SpoolOK B
  supp : Ev (∀ z, P.dark z = 0 → B z = 0)
  read (d : Hy Prompt) : d.s ≺[yc] 1 → d.t ≺[yc] 1 →
    ∀ q : Hy ℝ, Ev (P.dark (d.query q) ≠ 0) →
      ‖S.D • cis (S.K * q * (d.v + S.δ)) • B (d.query q) -
        P.ann q • fft (d.tape S P) (S.K * q)‖ ≺[powb] 1

variable {B : Hy Spool}

namespace Pilot

variable (h : Pilot S g e R η P d)
include h
variable [EngineTheory]

private theorem match_frequency (b : NegativeTape S P B) (q : Hy ℝ) :
    ‖fft (d.tape S P) (S.K * q) -
      S.D • cis (S.K * q * (d.v + S.δ)) • B (d.query q)‖ ≺[powb] 1 := by
  by_cases hd : Ev (P.dark (d.query q) ≠ 0)
  · refine Budget.StrictBound.norm_gap_trans ?_
      (b.read d h.hs h.ht q hd).norm_gap_symm
    by_cases one : Ev (P.ann q = 1)
    · exact gap_eq (one.mono fun e => by rw [e, one_smul])
    have tiny : ‖fft (d.tape S P) (S.K * q)‖ ≺[powb] 1 := fun hz =>
      one ((h.lit_frequency q hz).mono (·.2))
    have le : Ev (|P.ann q| ≤ 1) := h.ann.wash.mono fun a => a.bounded q
    refine Budget.Bound.trans_strict (.norm_ev_eq
      (.of_forall (show _ = (1 - P.ann q) • fft (d.tape S P) (S.K * q) by
        rw [sub_smul, one_smul]))) ?_
    simp only [norm_smul]
    ugrow [tiny, le]
  have z := ev_not.mpr hd
  refine Budget.Bound.trans_strict
    (.norm_ev_eq (g := fft (d.tape S P) (S.K * q)) ?_) ?_
  · filter_upwards [z, b.supp] with _ z s
    rw [s _ (not_not.mp z), smul_zero, smul_zero, sub_zero]
  intro hz
  apply hd
  filter_upwards [h.lit_frequency q hz] with _ e
  unfold Pad.dark
  rw [Prompt.pose_query]
  change P.pose d.aim * P.ann q ≠ 0
  simpa [e.2] using e.1

theorem play (b : NegativeTape S P B) (u : Hy ℝ) :
    ‖d.tape S P u -
      S.D • beam S.K S.δ B d.v (tx d.t d.y) u (tx d.s d.x)‖ ≺[powb] 1 := by
  refine unspool ?_ h.tape_support ?_ h.band.pos
    (((h.band.scale h.ok).1.mono sub_le_powb).trans
      (h.ok.powb_rpow (h.band.std.map Neg.neg)).1) b.spool (h.match_frequency b) u
  · have ct : Ev (∀ x, ContinuousAt (d.tape S P) x) :=
      ev_forall.mpr fun x => (h.tape_jet x).cd.mono (·.continuousAt)
    exact ct.mono continuous_iff_continuousAt.mpr
  · intro u v
    refine (segment_lipschitz (x := u) (y := v) (fun z _ => h.tape_jet z)).trans ?_
    ugrow []

end Pilot

section
omit [Scale]

private theorem tighter {f : Hy Face} {η θ s : Hy ℝ} {z : Hy (V 3)}
    (cap : Capture f η θ)
    (pos : Ev (0 < η))
    (hs : s ≺[yc] 1)
    (inj : Ev (Set.InjOn (f.pos s) (Metric.closedBall 0 η)))
    (hz : Ev (‖z‖ ≤ η))
    (hit : Ev (‖f.pos s z - sp f.center‖ ≤ θ + θ)) :
    Ev (‖z‖ ≤ η / 4000) := by
  filter_upwards [inj, pos, hz, cap hs _ hit] with _ i p hz h
  obtain ⟨y, m, e⟩ := h
  rw [← i (Metric.closedBall_subset_closedBall (by linarith) m)
    (mem_closedBall_zero_iff.mpr hz) e]
  exact mem_closedBall_zero_iff.mp m

end

namespace Pilot
variable [EngineTheory] (h : Pilot S g e R η P d)
include h

/-- At each prompt the tapering retains all illuminated data. -/
private theorem retained (out : Ev (|d.v| ≤ η ∧ ‖d.y‖ ≤ η)) {u : Hy ℝ}
    (hz : Ev (‖tx u d.x‖ ≤ η))
    (live : 1 ≲[powb] ‖film S (S.M * P.m) d.s d.t (d.Z S) (d.X S u)‖) :
    Ev (P.pose d.aim * P.label u = 1) := by
  have hy : Ev (‖tx d.v d.y‖ ≤ η) := by simpa only [norm_tx, Real.norm_eq_abs, max_le_iff] using out
  obtain ⟨l, r⟩ := h.lit live
  have j := tighter h.left h.width.pos h.hs (h.src.inj h.hs) hz l
  have k := tighter h.right h.width.pos h.ht (h.dst.inj h.ht) hy
    (filter_all _ => (¡r).trans (le_add_of_nonneg_right (¡h.angle.pos).le))
  have w := h.width.div 4000 (by norm_num)
  have s : Ev (|d.s| ≤ η / 4000) := w.le (by ugrow [h.hs])
  have t : Ev (|d.t| ≤ η / 4000) := w.le (by ugrow [h.ht])
  filter_upwards [j, k, s, t, h.label.full, h.pose.full, h.width.pos] with _ j k s t f g p
  rw [norm_tx, max_le_iff] at j k
  have a := (aim_le (d := d)).mpr ⟨⟨s, j.2⟩, t, k⟩
  rw [f _ (j.1.trans (by linarith only [p])), g _ (a.trans (by linarith only [p])), mul_one]

omit h [EngineTheory] [Scale] in
private theorem radius (hp : Ev (0 < η)) {z : Hy (V 3)} (hz : Ev (z ∈ cell η)) :
    Ev (‖z‖ ≤ η) := by
  filter_upwards [hp, hz] with _ p hz
  exact (mem_closedBall_zero_iff.mp hz).trans (by linarith)

private theorem cropped (b : NegativeTape S P B) (out : Ev (|d.v| ≤ η ∧ ‖d.y‖ ≤ η))
    (u : Hy ℝ) :
    ‖(cell η).indicator (projector S (P.image B) d.s d.t d.v d.y) (tx u d.x) -
      S.D • beam S.K S.δ B d.v (tx d.t d.y) u (tx d.s d.x)‖ ≺[powb] 1 := by
  refine Budget.StrictBound.norm_gap_trans ?_ (h.play b u)
  by_cases hz : Ev (tx u d.x ∈ cell η)
  · have le := radius h.width.pos hz
    let K : Hy Proc := film S (S.M * P.m) d.s d.t (d.Z S) (d.X S u)
    refine Budget.Bound.trans_strict (.norm_ev_eq
      (g:= (1 - P.pose d.aim * P.label u) • d.J S u • K) ?_) ?_
    · filter_upwards [hz] with _ hz
      rw [Set.indicator_of_mem hz, sub_smul, one_smul, smul_smul]
      rfl
    by_cases live : 1 ≲[powb] ‖K‖
    · have e := h.retained out le live
      simp only [norm_smul]
      ugrow [e, show Ev (1 - P.pose d.aim * P.label u = 0) from e.mono (fun e =>
        sub_eq_zero.mpr e.symm)]
    · have m : ‖d.J S u‖ ≲[powb] 1 :=
        (moderate_typed h.ok (h.src.jac h.hs le)).val
      simp only [norm_smul]
      ugrow [m, show ‖K‖ ≺[powb] 1 from live,
        h.label.wash.mono (fun a => a.bounded u), h.pose.wash.mono (fun a => a.bounded d.aim)]
  · apply gap_eq
    filter_upwards [ev_not.mpr hz, h.edge, h.width.pos] with _ hz ed p
    have w : d.weight S P u = 0 := by
      by_contra n
      obtain ⟨a, b⟩ := ed _ n
      have x := (aim_le.mp a).1.2
      apply hz
      rw [cell, mem_closedBall_zero_iff, norm_tx]
      exact max_le (b.trans (by linarith only [p])) (x.trans (by linarith only [p]))
    rw [Prompt.tape, w, zero_smul, Set.indicator_of_notMem hz]

end Pilot

namespace Platen

variable (h : Platen S g e R η P)
include h

theorem pilot (d : Hy Prompt) (hs : d.s ≺[yc] 1) (ht : d.t ≺[yc] 1) :
    Pilot S g e R η P d := ⟨h, hs, ht⟩

variable [EngineTheory]

theorem matte (b : NegativeTape S P B) {s t v : Hy ℝ} {y : Hy (V 2)}
    (hs : s ≺[yc] 1) (ht : t ≺[yc] 1) (out : Ev (|v| ≤ η ∧ ‖y‖ ≤ η)) :
    Matte S (P.image B) η s t v y := by
  have j := h.pilot ⟨s, t, 0, v, y⟩ hs ht
  refine ⟨h.width.same.1.mono level_le_powb, j.nice j.base, b.spool, ?_, ?_, ?_, ?_, ?_⟩
  · exact ev_forall.mpr fun z => ev_imp.mpr fun hz => by
      simpa using ((h.src.chart hs (Pilot.radius h.width.pos hz)).jet (.const 1)).cd
  · filter_upwards [h.width.pos, h.src.inj hs] with _ p i
    exact i.mono (Metric.closedBall_subset_closedBall (by linarith))
  · intro x live
    have hit := h.left hs x (j.lit live).1
    filter_upwards [hit, h.width.pos] with _ hit p
    exact Set.image_mono (Metric.closedBall_subset_closedBall (by linarith)) hit
  · intro z hz
    simp only [projector, norm_smul]
    exact (moderate_typed h.ok (h.src.jac hs (Pilot.radius h.width.pos hz))).val.mul_left
      (h.engine.crude j.good j.base.mask _ _ _)
  · intro z
    have q := (h.pilot ⟨s, t, sp z, v, y⟩ hs ht).cropped b out (z 0)
    dsimp at q
    simp only [tx_sp] at q
    exact q

omit h [EngineTheory] in
theorem widen {θ R' ε : Hy ℝ} {m : Hy Masks} {b : Hy Spool}
    (pk : Ev (0 < S.K)) (w : Shutters S θ R m) (le : Ev (θ ≤ ε))
    (pr : Ev (0 < R')) (f : Ev (R' ≤ R))
    {s t : Hy ℝ} (hs : s ≺[yc] 1) (ht : t ≺[yc] 1) :
    Opens S ε R' ⟨m, b⟩ s t := by
  have a := w.opens hs ht
  refine ⟨fun x k g he => filter_all _ => (¡(a.in_only x k g he)).trans ¡le,
    ?_, a.in_scale, fun x k g he => filter_all _ => (¡(a.out_only x k g he)).trans ¡le,
    a.out_full⟩
  intro x k g tiny hk
  refine a.in_full x k g tiny ?_
  filter_upwards [hk, pk, pr, f] with _ hk pk pr f
  exact Set.Icc_subset_Icc (div_le_div_of_nonneg_left pk.le pr f)
    (mul_le_mul_of_nonneg_right f pk.le) hk

theorem playback (b : NegativeTape S P B) {ε R' : Hy ℝ} (le : Ev (P.θ ≤ ε))
    (pr : Ev (0 < R')) (f : Ev (R' ≤ R)) :
    ImageOK S ε R' η (P.image B) := by
  refine ⟨h.mask, h.middle, widen h.band.pos h.toShutters le pr f, b.spool, ?_,
    fun hs ht _ _ hf hg _ _ out => (h.matte b hs ht out).send hf hg, ?_⟩
  · filter_upwards [b.supp, h.width.pos, h.pose.edge] with _ supp p ed q v X Y n
    have d : P.dark (Pass.pack q v X Y) ≠ 0 := mt (supp _) n

    have m := (ed _ (left_ne_zero_of_mul d)).trans (show η / 400 ≤ η / 10 by linarith)
    simp only [pose_pack, Prod.norm_def, norm_tx, max_le_iff] at m
    refine ⟨m.2.2.1, m.1, ?_⟩
    rw [← tx_sp Y, norm_tx]
    exact max_le m.2.1 m.2.2.2
  intro s t hs ht F hf x hx
  have j := h.pilot ⟨s, t, 0, 0, 0⟩ hs ht
  obtain ⟨y, hy⟩ := hear_kernel (j.nice j.base) hf hx
  have hit := (j.lit hy).2
  have cap := h.right ht x (filter_all _ =>
    (¡hit).trans (le_add_of_nonneg_right (¡h.angle.pos).le))
  filter_upwards [cap, h.width.pos] with _ cap p
  obtain ⟨z, m, e⟩ := cap
  exact ⟨z, (mem_closedBall_zero_iff.mp m).trans (by linarith), e.symm⟩

end Platen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Masker
