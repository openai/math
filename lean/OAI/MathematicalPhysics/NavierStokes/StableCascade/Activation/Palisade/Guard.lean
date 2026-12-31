module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Realizes
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Playbill
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Display
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.WeightDepth
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Palisade
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Front
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Parabolic
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens.Purse


open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Activation.Palisade

open Filter Set Metric
open scoped FastVector ContDiff Topology

section
open Parabolic

variable {a b t : ℝ}

/-- Test the transport operator only in a fundamental domain. -/
theorem transport_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → R3 → E} {N : ℝ} {v x z : R3} {q : E} (ht : t ∈ Ico a b)
    (he : ∀ s ∈ Icc a b, g s =ᶠ[𝓝 x] fun y => f s (y + z))
    (h : TransportAt N v t (x + z) f q) :
    TransportAt N v t x g q := by
  have e := he t (Ico_subset_Icc_self ht)
  rw [TransportAt, eventuallyEq_coordLaplacian_eq e, e.fderiv_eq,
    coordLaplacian_comp_add_right, fderiv_comp_add_right]
  unfold TransportAt at h
  refine h.congr_of_eventuallyEq ?_ e.eq_of_nhds
  filter_upwards [Icc_mem_nhdsGE ht.2] with s hs
  exact (he s ⟨ht.1.trans hs.1, hs.2⟩).eq_of_nhds

local notation "D" => fderiv ℝ

variable {v w : ℝ → R3 → R3} {ν : ℝ → ℝ} {A : ℝ}

theorem stretch (hw : VorticityEquation ν v 0 w (Icc a b)) (ht : t ∈ Ico a b)
    {x} (hv : 4 * ‖D (v t) x‖ ≤ A) :
    ∃ q, TransportAt (ν t) (v t x) t x w q ∧ ‖q‖ ≤ A * ‖w t x‖ := by
  refine ⟨D (v t) x (w t x) - coordDivergence (v t) x • w t x, ?_, ?_⟩
  · have h := (hw x).right ht
    simp only [lieTwo, lieBracket, advect_eq_fderiv, Pi.zero_apply, add_zero] at h
    unfold TransportAt
    convert h using 1
    abel
  · have hd : ‖coordDivergence (v t) x‖ ≤ 3 * ‖D (v t) x‖ := by
      apply (norm_sum_le _ _).trans
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin 3) _ =>
        (PiLp.norm_apply_le (partialDeriv i (v t) x) i).trans (norm_partialDeriv_le i))
    apply (norm_sub_le ..).trans
    rw [norm_smul]
    refine (add_le_add_left ((D (v t) x).le_opNorm _) _).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hd, hv]) (norm_nonneg _)

/-- With a mask exponent varying slowly in diffusion units, a weighted
tail on the fundamental domain propagates to the closed period region. -/
theorem crossing {φ : ℝ → R3 → ℝ} {r L K M V : ℝ}
    (hL : 0 < L) (hr : r < L / 2)
    (hw : VorticityEquation ν v 0 w (Icc a b))
    (hc : CxPer 2 L w (Icc a b))
    (hφ : SpatialContDiffOn 2 φ (Icc a b ×ˢ univ))
    (hs : ∀ t ∈ Icc a b, Function.support (φ t) ⊆ closedBall 0 r)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (h0 : ∀ x ∈ perBox L, Real.exp (φ a x) * ‖w a x‖ ≤ M)
    (hν : ∀ t ∈ Ico a b, ν t ∈ Icc 0 V)
    (hp : ∀ t ∈ Ico a b, ∀ x ∈ perBox L,
      ‖v t x‖ ≤ K ∧ 4 * ‖D (v t) x‖ ≤ A ∧
      Real.sqrt (ν t) * ‖D (φ t) x‖ ≤ 1 ∧
      ∃ p ≤ A, HasDerivWithinAt (φ · x)
        (ν t • coordLaplacian (φ t) x - D (φ t) x (v t x) + p) (Ici t) t) :
    ∀ t ∈ Icc a b, ∀ x : R3, (∀ i, |x i| ≤ L / 2) →
      Real.exp (φ t x) * ‖w t x‖ ≤ Real.exp ((2 * A + 10) * (t - a)) * M := by
  intro s hs' x hx
  have rim i : |x i| < L - r := lt_of_le_of_lt (hx i) (by linarith only [hr])
  rw [← periodize_of_coord hL (hs s hs') rim]
  have hpw := SpatialContDiffOn.periodize hφ hL hr hs
  have we {t} (ht : t ∈ Icc a b) (y k) : w t y = w t (y + perShift L k) :=
    (isPer_iff.mp (hc.per t ht) y k).symm
  refine exp_max (K := K) hν hA hM hpw hc.toSpatialContDiffOn ?_ ?_ ?_ s hs' x
  · obtain ⟨B, hB⟩ := (isCompact_Icc.prod
      (isBounded_perBox (d := 3) L).isCompact_closure).bddAbove_image
      ((hpw.continuousOn.rexp.mul hc.toSpatialContDiffOn.continuousOn.norm).mono
        (prod_mono Subset.rfl (subset_univ _)))
    refine ⟨B, fun t ht y => ?_⟩
    obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL y
    rw [we ht y k, ← periodize_perShift L _ y k]
    exact hB ⟨(t, _), ⟨ht, subset_closure hk⟩, rfl⟩
  · intro y
    obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL y
    have ha := left_mem_Icc.mpr (hs'.1.trans hs'.2)
    rw [we ha y k, (periodize_eventuallyEq_shift hL hr hk (hs a ha)).eq_of_nhds]
    exact h0 _ hk
  · intro t ht y _
    obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL y
    have pe (u) hu := periodize_eventuallyEq_shift hL hr hk (hs u hu)
    obtain ⟨hy, hv, pd, p, hpa, p'⟩ := hp t ht _ hk
    obtain ⟨q, q', hqa⟩ := stretch hw ht hv
    have ht' := Ico_subset_Icc_self ht
    refine ⟨fun i => ?_, _, p, q, hy, transport_shift ht pe p',
      transport_shift ht (fun _ hu => .of_forall fun z => we hu z k) q', hpa, ?_⟩
    · rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (norm_partialDeriv_le i) (Real.sqrt_nonneg _)).trans ?_
      rwa [(pe t ht').fderiv_eq, fderiv_comp_add_right]
    · rwa [we ht' y k]

end

open Analysis.AsymptoticField Cage PhysicalCascade Main R

/-!
## Crossing two seal levels

With a mask from the smooth cage we can advance a strong tail
through a chamber leg, giving up just a little room on the seal.
The mask is passive within a very low error on the nominal drift.
We'll book two cheap charges on actual velocity: a global first
derivative bound, and local accuracy against that nominal drift.
-/

section

variable [Scale] [p : Params]

/-- Velocity charges at one time. -/
structure Breeze (i : ℕ) (v sky : R3 → R3) : Prop where
  jet (x) : JetBoundAt 1 1 1 v x (big 703 i)
  close (x) : ‖x‖ ≤ cash 219 i → ‖v x - sky x‖ ≤ (big 501 i)⁻¹

/-- Input for the tail step, on one time leg. -/
structure Leg (i : ℕ) (w v sky : Movie) (a b : ℝ) (ν : ℝ → ℝ) : Prop where
  cx : CxPer 2 (AmbientField.P i) w (Icc a b)
  pde : VorticityEquation ν v 0 w (Icc a b)
  visc : ∀ t ∈ Ico a b, ν t ∈ Icc 0 (vpow (-1) i)
  breeze : ∀ t ∈ Ico a b, Breeze i (v t) (sky t)
  size (x) : ‖w a x‖ ≤ big 701 i

variable [Almanac]

variable [Separated p] {i : ℕ} [Funded i] [Stamped i]
variable {sky : Movie} {m : ℝ → R3 → ℝ} {I : Set ℝ}

omit [Funded i] in
theorem off (hm : Shield i I sky m) {t} (ht : t ∈ I) (hw : t ∈ wakes i) {x : R3}
    (hx : cash 219 i < ‖x‖) : m t x = 0 :=
  hm.low ht (le_of_not_ge fun hd =>
    hx.not_ge ((Stamped.d.small hw (le_trans (by norm_num) hd)).trans
      (scalePower_mono (by apply Real.exp_le_exp.mp; trop []) _)))

theorem passive (hm : Shield i I sky m) {t} (ht : t ∈ I) (hw : t ∈ wakes i)
    {v : R3 → R3} (hv : Breeze i v (sky t)) {ν} (hn : ν ∈ Icc 0 (vpow (-1) i)) (x) :
    ∃ q, |q| ≤ (big 500 i)⁻¹ ∧ HasDerivAt (m · x)
      (ν * coordLaplacian (m t) x - fderiv ℝ (m t) x (v x) + q) t := by
  let L := fderiv ℝ (m t) x
  have dv : |L (v x - sky t x)| ≤ big 286 i * (big 501 i)⁻¹ := by
    rcases le_or_gt ‖x‖ (cash 219 i) with hx | hx
    · exact L.le_of_opNorm_le (hm.slope ht x) _ |>.trans
        (mul_le_mul_of_nonneg_left (hv.close x hx) (scalePower_pos ..).le)
    · have e : m t =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)]
          with _ hy using off hm ht hw hy
      unfold L
      rw [e.fderiv_eq, fderiv_fun_const, Pi.zero_apply, zero_apply, abs_zero]; bank []
  let d := deriv (m · x) t
  refine ⟨(d + L (sky t x)) + L (v x - sky t x) - ν * coordLaplacian (m t) x, ?_, ?_⟩
  · have h : |d + L (sky t x)| ≤ (big 995 i)⁻¹ := hm.passive ht x
    apply (abs_sub ..).trans
    rw [abs_mul, abs_of_nonneg hn.1]
    refine (add_le_add (abs_add_le ..) le_rfl).trans ?_
    bank [h, dv, hn.1, hn.2, hm.laplace ht x]
  · have h : DifferentiableAt ℝ (m · x) t := (hm.smooth.differentiable (by decide) _).comp _
      (differentiableAt_id.prodMk (differentiableAt_const x))
    rw [map_sub]
    unfold L d
    exact h.hasDerivAt.congr_deriv (by abel)

namespace Leg

variable {v w : Movie} {ν : ℝ → ℝ} {a b K θ : ℝ}

/-- Apply the chamber barrier with exponent `-K m`. Its transport
rate on the actual current is much smaller than `K`. -/
theorem weighted (h : Leg i w v sky a b ν)
    (hm : Shield i I sky m) (hI : Icc a b ⊆ I) (hw : Icc a b ⊆ wakes i)
    (hl : vpow 0.01 i ≤ K) (hu : K ≤ vpow 0.02 i)
    {M : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ x ∈ perBox (AmbientField.P i), Real.exp (-K * m a x) * ‖w a x‖ ≤ M)
    {s} (hs : s ∈ Icc a b) {y} (hy : y ∈ region i) :
    Real.exp (-K * m s y) * ‖w s y‖ ≤ Real.exp ((2 * (K / 10000) + 10) * (s - a)) * M := by
  have hk : 0 < K := (scalePower_pos ..).trans_le hl
  let φ (t) := (-K) • m t
  refine crossing (φ := φ) (r := cash 219 i) (K := big 703 i)
    (scalePower_pos ..) (by bank []) h.pde h.cx ?_ ?_ (by positivity) hM h0 h.visc ?_ s hs y hy
  · exact cxOn_of_contDiff (contDiff_const.smul (hm.smooth.of_le (by decide)))
  · intro t ht x hx
    refine mem_closedBall_zero_iff.mpr (le_of_not_gt fun hn => hx ?_)
    simp [φ, off hm (hI ht) (hw ht) hn]
  · intro t ht x _
    have hv := h.breeze t ht
    have ht' := Ico_subset_Icc_self ht
    have hd := (hv.jet x).fderiv_le zero_lt_one le_rfl
    obtain ⟨q, hq, e⟩ := passive hm (hI ht') (hw ht') hv (h.visc t ht) x
    have df : fderiv ℝ (φ t) x = (-K) • fderiv ℝ (m t) x :=
      congrFun (fderiv_const_smul_field _) x
    rw [df]
    refine ⟨(hv.jet x).norm_le, by bank [hl, hd], ?_, -K * q, ?_, ?_⟩
    · rw [norm_smul, norm_neg, Real.norm_of_nonneg hk.le]
      bank [hk, hu, (h.visc t ht).1, (h.visc t ht).2, hm.slope (hI ht') x]
    · apply (le_abs_self _).trans
      rw [abs_mul, abs_neg, abs_of_pos hk]
      bank [hk, hq]
    · have lp : coordLaplacian (φ t) x = (-K) • coordLaplacian
        (m t) x := coordLaplacian_const_smul (-K) (m t) x
      rw [lp, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      exact ((e.const_mul (-K)).congr_deriv (by ring)).hasDerivWithinAt

/-- Cross two levels. -/
theorem advance (h : Leg i w v sky a b ν)
    (hm : Shield i I sky m) (hI : Icc a b ⊆ I) (hw : Icc a b ⊆ wakes i)
    (hlen : b - a ≤ 2)
    (hl : vpow 0.01 i ≤ K) (hu : K ≤ vpow 0.02 i)
    (hθ : θ ∈ Icc (0.3 : ℝ) 0.5)
    (h0 : ∀ x ∈ perBox (AmbientField.P i), D i a x ≤ θ + 0.02 → ‖w a x‖ ≤ Real.exp (-K))
    {s} (hs : s ∈ Icc a b) {y} (hy : y ∈ region i) (hd : D i s y ≤ θ) :
    ‖w s y‖ ≤ Real.exp (-K / 200) := by
  have hk : 0 < K := (scalePower_pos ..).trans_le hl
  have ha := hI (left_mem_Icc.mpr (hs.1.trans hs.2))
  have mono {r t : ℝ} (hrt : r ≤ t) : K * r ≤ K * t :=
    mul_le_mul_of_nonneg_left hrt hk.le
  have start (x) (hx : x ∈ perBox (AmbientField.P i)) :
      Real.exp (-K * m a x) * ‖w a x‖ ≤ Real.exp (-K * (θ + 0.01)) := by
    rcases le_total (D i a x) (θ + 0.02) with he | he
    · apply (mul_le_mul_of_nonneg_left (h0 x hx he) (Real.exp_pos _).le).trans
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [mono (hm.range ha x).1, mono hθ.2, hk]
    · have h1 := hm.ge ha (by constructor <;> linarith only [hθ.1, hθ.2]) he
      have fee : ‖w a x‖ ≤ Real.exp (K / 200) :=
        (h.size x).trans (le_trans (by bank [])
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hl (by norm_num))))
      apply (mul_le_mul_of_nonneg_left fee (Real.exp_pos _).le).trans
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [mono h1, hk]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-K * m s y))
  apply (h.weighted hm hI hw hl hu (Real.exp_pos _).le start hs hy).trans
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h1 := hm.le (hI hs) (by constructor <;> linarith only [hθ.1, hθ.2]) hd
  have h2 : s - a ≤ 2 := (sub_le_sub_right hs.2 a).trans hlen
  have h3 : 10000 ≤ K := le_trans (by bank []) hl
  linarith only [mono h1, mono h2, h2, h3]

end Leg

end

/-!
## Nominal wind

Verifying the drift costs on the three legs. Even though high
derivatives can be costly, the global Breeze jet is only first order.
We get it paying essentially just a zeroth vorticity charge via a
logarithmic derivative estimate. On the rest leg a castle model for
that vorticity is used in the local velocity comparison.
-/

section

variable [Scale] [p : Params]

local notation "VF" => R3 → R3

/-- Estimates to charge on the vorticity for a given wind model. -/
structure Response (i : ℕ) (w M : VF) : Prop where
  size (x) : ‖w x‖ ≤ big 701 i
  jet : JetBoundOn 1 1 1 (biotSavart (AmbientField.P i) w) univ (big 702 i)
  wind {x} : ‖x‖ ≤ cash 219 i → ‖biotSavart (AmbientField.P i) w x‖ ≤ big 301 i
  model {x} : ‖x‖ ≤ cash 219 i → ‖biotSavart (AmbientField.P i) w x - M x‖ ≤ (big 502 i)⁻¹

theorem lot (i) : perBox (AmbientField.P i) ⊆ region i :=
  fun _ hx k => abs_le.mpr ⟨by simpa only [neg_div] using (hx k).1, (hx k).2.le⟩

variable [Separated p] {i : ℕ} [Funded i]

/-- Crude derivative allowance remains a fixed power of inverse viscosity. -/
abbrev Warm (i) (w : VF) := JetBoundOn 1 1 1 w univ (high 950 i)

section
variable [KernelTheory] [Lens.Purse i] {w : VF}

theorem gust {A} (hj : Warm i w) (ha : (high 950 i)⁻¹ ≤ A) (h : ∀ x, ‖w x‖ ≤ A) :
    JetBoundOn 1 1 1 (biotSavart (AmbientField.P i) w) univ (A * big 286.5 i) :=
  fun _ _ => Lens.small_bs_at (.inl ⟨scalePower_pos .., by bank []⟩) hj ha h

theorem before (hj : Warm i w) (h : ∀ x, ‖w x‖ ≤ (big 589 i)⁻¹) : Response i w 0 :=
  let q := gust hj (by bank []) h
  ⟨fun x => (h x).trans (by bank []), q.weaken (by bank []),
    fun _ => (q.everywhere _).norm_le.trans (by bank []),
    fun _ => by rw [Pi.zero_apply, sub_zero]; exact (q.everywhere _).norm_le.trans (by bank [])⟩

variable [Castle] {t A : ℝ}

def Match (i) (t) (w : VF) :=
  ∀ x ∈ region i, ‖w x - Castle.ω i t x‖ ≤ (big 920 i)⁻¹

omit [Separated p] [Funded i] [KernelTheory] [Lens.Purse i] in
theorem match_bound (hp : IsPer (AmbientField.P i) w) (hm : Match i t w)
    (h : ∀ x, ‖Castle.ω i t x‖ ≤ A) (x) : ‖w x‖ ≤ (big 920 i)⁻¹ + A := by
  obtain ⟨y, hy, he⟩ := (hp.range_eq_image (scalePower_pos ..) (lot i)).subset (mem_range_self x)
  rw [← he]
  exact (norm_le_norm_sub_add ..).trans (add_le_add (hm y hy) (h y))

variable [Almanac] [ChamberPackets.ReelClock]

/-- Chamber response versus model whole-space response. -/
theorem low (b : Castle.Bill i) (hj : Warm i w) (hm : Match i t w)
    {x} (hx : ‖x‖ ≤ cash 219 i) :
    ‖biotSavart (AmbientField.P i) w x - Castle.wind i t x‖ ≤ (big 502 i)⁻¹ := by
  let L := AmbientField.P i
  have hL : 0 < L := scalePower_pos ..
  have hs : Function.support (Castle.ω i t) ⊆ closedBall x (L / 4) := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm]
    bank [mem_closedBall_zero_iff.mp (b.support t hy), hx]
  rw [Castle.wind, ← biotSavart_near hs, ← Pi.sub_apply,
    ← biotSavart_sub hj.contDiff.continuous (b.smooth t).continuous (.inl hL)]
  refine (norm_biotSavart_seen (by bank []) (.inl ⟨hL, le_rfl⟩)
    (fun y hy => hm y ?_)).trans ?_
  · intro j
    refine (PiLp.norm_apply_le y j).trans ?_
    have gap : ‖x‖ ≤ L / 8 := hx.trans (by bank [])
    rw [mem_closedBall, dist_eq_norm] at hy
    linarith only [norm_le_norm_sub_add y x, gap, hy]
  · bank [newtonC_pos, shellC_pos (d := 3), Lens.Purse.newton (i := i), Lens.Purse.shell (i := i)]

theorem after (b : Castle.Bill i) (hj : Warm i w) (hp : IsPer (AmbientField.P i) w)
    (hm : Match i t w) : Response i w (Castle.wind i t) := by
  have small x : ‖w x‖ ≤ big 701 i := (match_bound hp hm (b.small t) x).trans (by bank [])
  refine ⟨small, (gust hj (by bank []) small).weaken (by bank []), ?_, low b hj hm⟩
  intro x hx
  exact (norm_le_norm_sub_add ..).trans ((add_le_add (low b hj hm hx)
    (b.bound _ (hx.trans (by bank [])))).trans (by bank []))

end

variable [Cloud]

/-- A light command on the imposed velocity. -/
def Hint (i) (t) (H : VF) :=
  JetBoundOn 1 1 1 (H - Cloud.sky i t) univ (big 800 i)⁻¹

/-- Sky estimates on one index. -/
def Roof (i : ℕ) : Prop :=
  ∀ t ∈ wakes i, JetBoundOn 1 1 1 (Cloud.sky i t) univ (big 510 i)

theorem roof [ReturnCalibration.Coupon] [AmbientField.TrajectoryColumnBounds]
    [AmbientField.TrajectoryColumnBounds.Prices] : Ev j, Roof j := by
  filter_upwards [eventually_funded, AmbientField.TrajectoryColumnBounds.Prices.basis.roll] with j _ h
  exact fun _ ht => ((((h.price 1 ht).lower 1).scale (by bank [] : 1 ≤ big 500 j)).shrink
    (by bank [])).weaken (by bank [])

omit [Cloud] in
theorem speed_fee {σ : ℝ} (h : |σ - 1| ≤ (big 800 i)⁻¹) : ‖σ‖ ≤ 2 := by
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2,
    show (big 800 i)⁻¹ ≤ 0.9 by bank []]

omit [Separated p] [Funded i] in
theorem imposed {t H} (h : Hint i t H) {A}
    (j : JetBoundOn 1 1 1 (Cloud.sky i t) univ A) :
    JetBoundOn 1 1 1 H univ ((big 800 i)⁻¹ + A) := by
  rw [← sub_add_cancel H (Cloud.sky i t)]
  exact JetBoundOn.add h j

theorem Response.on (r : Roof i) {t} (ht : t ∈ wakes i) {w M H σ} (h : Response i w M)
    (hc : Hint i t H) (hs : |σ - 1| ≤ (big 800 i)⁻¹) :
    Breeze i (H + σ • biotSavart (AmbientField.P i) w) (Cloud.sky i t + M) := by
  refine ⟨fun x => (((imposed hc (r t ht)).add (h.jet.const_smul σ)).everywhere x).weaken
    (by bank [speed_fee hs]), fun x hx => ?_⟩
  let u := biotSavart (AmbientField.P i) w x
  rw [Pi.add_apply, Pi.smul_apply, Pi.add_apply,
    show H x + σ • u - (Cloud.sky i t x + M x) =
      (H x - Cloud.sky i t x) + ((σ - 1) • u + (u - M x)) by
      rw [sub_smul, one_smul]; abel]
  apply (norm_add_le ..).trans
  refine (add_le_add (hc x trivial).norm_le (norm_add_le ..)).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  bank [hs, h.wind hx, h.model hx]

end

/-!
## Sailing from the nominal harbor

Assemble the wind and barrier costs for tail payments on the
legs from page to rest.
-/

section

variable [Scale] [p : Params]

open ChamberPackets LayerGeneration

variable [Cloud] {i : ℕ} {w : Movie} {l : Chamber.Load} {I : Set ℝ} {t : ℝ}

theorem warm [Separated p] [Funded i] (h : Sea i w l I) (ht : t ∈ I) : Warm i (w t) :=
  (((h.sol.cx.slice t ht).of_le (by decide)).jetOn h.sol.pos).weaken (by bank [h.high_cost t ht])

variable [Almanac]

/-- After writing: solve the tail problem on this leg, given response
bounds. We'll use it separately on page (`before`) and rest (`after`). -/
theorem voyage [Separated p] [Funded i] [Stamped i] (r : Roof i)
    {a b} (h : Sea i w l (Icc a b)) (hw : Icc a b ⊆ wakes i)
    {M m} (hc : Shield i I (Cloud.sky i + M) m) (hI : Icc a b ⊆ I)
    (hp : ∀ s ∈ Icc a b, Response i (w s) (M s))
    {θ τ z} (hθ : θ ∈ Icc (0.3 : ℝ) 0.5) (hτ : θ + 0.02 ≤ τ)
    (hz : vpow z i ∈ Icc (vpow 0.01 i) (vpow 0.02 i))
    (ha : R.Tail i a τ z (w a)) {y} (hy : vpow y i ≤ vpow z i / 200) :
    ∀ s ∈ Icc a b, R.Tail i s θ y (w s) := by
  intro s hs x hx hd
  have hl := left_mem_Icc.mpr (hs.1.trans hs.2)
  have p : Leg i w (Chamber.vel (AmbientField.P i) l w) (Cloud.sky i + M) a b l.ν := by
    obtain ⟨_, hν, hν'⟩ := h.sol.visc.pos
    exact ⟨h.sol.cx.of_le (by decide), h.sol.eqn, fun u hu =>
      let hu' := Ico_subset_Icc_self hu
      ⟨hν.le.trans (hν' u hu'), h.air.ν u hu'⟩,
      fun u hu =>
        let hu' := Ico_subset_Icc_self hu
        (hp u hu').on r (hw hu') (h.air.cool u hu') (h.air.σ u hu'),
      (hp a hl).size⟩
  have hi := hw (right_mem_Icc.mpr (hs.1.trans hs.2))
  refine (p.advance hc hI hw ?_ hz.1 hz.2 hθ
    (fun x hx he => ha x (lot i hx) (he.trans hτ)) hs hx hd).trans
      (Real.exp_le_exp.mpr (by linarith only [hy]))
  linarith only [(hw hl).1, hi.2.trans (Age.R.good i).last_lt_two.le]

variable [Castle] [ReelClock] [Downbeat] [Mantle]

/-- Record both masks with other nominal charges. -/
structure Harbor (i : ℕ) : Prop where
  roof : Roof i
  time : Downbeat.stop i ∈ Icc 0.18 0.30
  early : Shield i (Icc 0.13 (Downbeat.stop i)) (Cloud.sky i) (Mantle.early i)
  late : Shield i (rest i) (Cloud.sky i + Castle.wind i) (Mantle.post i)
  arc : rest i = play i

theorem harbor [Separated p] [Shielded] [LayerGeneration.Premiere]
    [LayerGeneration.Cache] [Venue] [ReelClock.Fixed]
    [Downbeat.Ready] [Downbeat.Prepares] [ReturnCalibration.Coupon]
      [AmbientField.TrajectoryColumnBounds] [AmbientField.TrajectoryColumnBounds.Prices] :
    Ev j, Harbor j := by
  have e : ReelClock.a = Downbeat.stop := by
    rw [ReelClock.Fixed.entrance, Downbeat.Prepares.stop_eq]
  filter_upwards [Shielded.good, Downbeat.Ready.times, roof] with j h ht r
  have e' : rest j = play j := by unfold rest play; rw [e, ReelClock.Fixed.finish]
  exact ⟨r, ht, by rw [← e]; exact h.early, by rw [e']; exact h.post, e'⟩

namespace Harbor

theorem morning (g : Harbor i) : page i ⊆ wakes i :=
  Icc_subset_Icc (by norm_num)
    (g.time.2.trans (le_trans (by norm_num) (Age.R.good i).one_lt_last.le))

variable [Separated p] [Funded i] [Lens.Purse i] [KernelTheory] [Stamped i]

theorem seawall (g : Harbor i) : Seawall i := by
  constructor
  intro w l h hb ha
  refine voyage g.roof h g.morning (M := 0) (by simpa only [add_zero] using g.early)
    (Icc_subset_Icc_left (by norm_num)) (fun s hs => before (warm h hs) (hb s hs))
    (by constructor <;> norm_num) (by norm_num) (by constructor <;> bank []) ha (by bank [])

theorem crosswind (g : Harbor i) (bill : Castle.Bill i) : Crosswind i := by
  constructor
  · intro w l h hf ha
    exact voyage g.roof h (Icc_subset_Icc_left (le_trans (by norm_num) g.time.1))
      g.late Subset.rfl
      (fun s hs => after bill (warm h hs) (h.sol.cx.slice s hs).per (hf s hs))
      (by constructor <;> norm_num) (by norm_num) (by constructor <;> bank []) ha (by bank [])
  · intro w l h hb hf s hs x hx
    rcases le_total s (Downbeat.stop i) with ht | ht
    · exact (before (warm h hs) (hb s ⟨hs.1, ht⟩)).wind hx
    · exact (after bill (warm h hs) (h.sol.cx.slice s hs).per (hf s ⟨ht, hs.2⟩)).wind hx

end Harbor

end

/-!
## Still just a bud

Through the leaf, the late castle field is still very small. Here
we just read the deep sharp estimate on compatible representatives.
-/

section

variable [Scale] [p : Params]

open ChamberPackets Tests
open scoped FastCol

variable [Cuts] [Cuts.OK]

variable [Separated p] [Almanac] [Castle] [Basin] [ReturnCalibration.Coupon] [Repinning.Base]
  [ReelClock] [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall]
    [HarmonicTransfer.Material.Farm] [ReferenceMotion.Plate] [Inventory]
  [Cadence.Act] [Cadence.Encore] [Cuts.Gates] [Fortified] [ReelClock.OK] [Display]

theorem bud : Ev i, ∀ t ∈ play i, t ≤ limit.seq i → ∀ x, ‖Castle.ω i t x‖ ≤ (big 309 i)⁻¹ := by
  refine holds_all.mpr fun t => holds_imp.mpr fun ht => holds_imp.mpr fun ht' =>
    holds_all.mpr fun x => ?_
  have rl : Represents limit.seq (onset + 2 * cpowN (-p.S 208)) := by
    rw [onset, ← Cuts.Gates.b]
    exact moderate_tb.represents.add ((Hyper.projectsTo_ofNat 2).mul rep_margin)
  obtain ⟨τ, hs, rt⟩ := ReelClock.OK.represents_a.capture_Icc ReelClock.OK.represents_b ht
  have hd : τ ≤ onset + 3 * cpowN (-p.S 208) := (rt.le rl ht').trans
    (by linarith only [cpowN_pos (-p.S 208)])
  by_cases hw : Ev i, Castle.ω i (t i) (x i) = 0
  · exact hw.mono fun _ e => by rw [e, norm_zero]; exact (inv_pos.mpr (scalePower_pos ..)).le
  obtain ⟨y, ry⟩ : ∃ y, VRep x y := by
    refine VRep.of_poly ((polyGrowth_scalePower (p.S 420)).mono ?_)
    filter_upwards [Fortified.bill, holds_not.mpr hw] with i h h'
    exact (mem_closedBall_zero_iff.mp (h.support (t i) h')).trans (le_abs_self _)
  have rw' : VRep (fun i => Castle.ω i (t i) (x i)) (Basin.ω τ y) :=
    (Fortified.vorticity rt ht).repOn trivial ry
  have hm : HarmonicTransfer.Guard.micro 310 < Real.exp (-p.B 309) := by trop []
  have sm := rw'.eventually_lt ((Display.deep hs hd y).trans_lt hm)
  rw [scalePower_neg] at sm
  exact sm.mono fun _ h => h.le

end

open ChamberPackets

variable [KernelTheory]

section

variable [Scale] [p : Params] [Separated p]
  [Cloud] [Castle] [Almanac] [Mantle] [Downbeat] [ReelClock]
  {i : ℕ} [Funded i] [Lens.Purse i]

/-- Better ordinary velocity and vorticity bounds through the leaf. -/
theorem leaf_guard [Tests.Cuts] (g : Harbor i)
    (early : limit.seq i ≤ AmbientField.untilTime i)
    (hlim : limit.seq i ≤ 1)
    (mild : ∀ t ≤ AmbientField.untilTime i, ∀ x k, JetBoundAt k 2 (cash 209.8 i)⁻¹
      (Function.uncurry (Cloud.sky i)) (t, x) (cash 209.8 i))
    (small : ∀ t ∈ play i, t ≤ limit.seq i → ∀ x, ‖Castle.ω i t x‖ ≤ (big 309 i)⁻¹) :
    LeafGuard i := by
  constructor
  intro w l h hb hf
  have hl : leaf i ⊆ life i := Icc_subset_Icc_right (hlim.trans (Age.R.good i).one_lt_last.le)
  have light t (ht : t ∈ leaf i) : JetBoundOn 1 1 1 (l.H t) univ (cash 209.3 i) := by
    have budget : JetBoundOn 1 1 1 (Cloud.sky i t) univ (cash 209.4 i) := by
      intro x _
      have z := ((mild t (ht.2.trans early) x 1).slice_right.lower 1).scale
        (show 1 ≤ cash 209.7 i by bank [])
      exact (z.shrink (by bank [])).weaken (by bank [])
    exact (imposed (h.air.cool t (hl ht)) budget).weaken (by bank [])
  have low t (ht : t ∈ leaf i) x : ‖w t x‖ ≤ (big 308 i)⁻¹ := by
    rcases le_total t (Downbeat.stop i) with he | he
    · exact (hb t ⟨ht.1, he⟩ x).trans (by bank [])
    have hr : t ∈ rest i := ⟨he, (hl ht).2⟩
    exact (match_bound (h.sol.cx.slice t (hl ht)).per (hf t hr)
      (small t (g.arc.subset hr) ht.2) x).trans (by bank [])
  exact ⟨fun t ht => ((light t ht).sup_le univ_nonempty).trans (by bank []),
    fun t ht x => (low t ht x).trans (by bank []),
    fun t ht =>
      let hj := gust (warm h (hl ht)) (by bank []) (low t ht)
      (((light t ht).add (hj.const_smul (l.σ t))).sup_le univ_nonempty).trans
        (by bank [speed_fee (h.air.σ t (hl ht))])⟩

/-! ## Writing (before the page) -/

open Lilt

variable [Overture]

omit [KernelTheory] [Castle] [Almanac] [Mantle] [Downbeat] [ReelClock] in
/-- Writing: check the imposed drift error off the right endpoint. -/
theorem echo [AmbientField.Front] : Ev j, ∀ a : Sky j, ‖a.1‖ ≤ (big 992 j)⁻¹ →
    ∀ t ∈ side, Hint j t (drift a t) := by
  obtain ⟨v, rv, -, hv⟩ := AmbientField.Front.eco
  have sm : Ev j, ‖v j‖ < scalePower (-p.B 992) j := rv.eventually_lt (by rw [norm_zero]; positivity)
  filter_upwards [eventually_funded, hv, sm] with j _ h hs
  intro a ha t ht
  have e : drift a t - Cloud.sky j t = ⇑(a.1 t) - ⇑(v j t) := by
    rw [← h t ht, drift, Pi.add_apply, breeze, ite_eq_left ht.2, add_sub_add_left_eq_sub]
  unfold Hint
  rw [e]
  exact (((a.1 t).jetOn.sub (v j t).jetOn).order (by decide)).weaken
    (by bank [a.1.norm_apply_le t, ha, (v j).norm_apply_le t, hs])

theorem write [Stamped i] [Width] [Screens] [Pilot] (g : Harbor i)
    {a : Sky i} {z} (h : Call a z) (hc : ∀ t ∈ side, Hint i t (drift a t))
    (h1 : |a.2.1 - 1| ≤ 0.5) (h2 : |a.2.2 - 1| ≤ 0.5) :
    ∀ t ∈ times, R.Tail i t 0.42 0.017 (whirl a z t) := by
  let w := whirl a z
  have span : start ≤ stop := by norm_num [start, stop]
  have hw : times ⊆ wakes i :=
    Icc_subset_Icc_right (le_trans (by norm_num [stop]) (Age.R.good i).one_lt_last.le)
  have hp t (ht : t ∈ times) : Response i (w t) 0 := by
    refine before ?_ (fun x => (h.bound t ht x).trans (by bank []))
    have j := (((h.reg.slice t ht).of_le (by decide)).jetOn (scalePower_pos ..)).weaken (h.pace t ht)
    exact (j.order (by decide)).weaken (by bank [])
  have p : Leg i w (induced (AmbientField.P i) (drift a) w) (Cloud.sky i) start stop (visc a) := by
    refine ⟨h.reg.of_le (by decide), h.pde, ?_, ?_, (hp start (left_mem_Icc.mpr span)).size⟩
    · intro t _
      have hmin : 0 ≤ if t < 0.145 then a.2.1 else a.2.2 := by
        split <;> linarith only [(abs_le.mp h1).1, (abs_le.mp h2).1]
      have hmax : (if t < 0.145 then a.2.1 else a.2.2) ≤ 2 := by
        split <;> linarith only [(abs_le.mp h1).2, (abs_le.mp h2).2]
      unfold visc
      constructor <;> bank [hmin, hmax]
    · intro t ht
      have ht' := Ico_subset_Icc_self ht
      have u := (hp t ht').on g.roof (hw ht') (hc t ht)
        (σ := 1) (by rw [sub_self, abs_zero]; bank [])
      rw [one_smul, add_zero] at u
      exact u
  intro t ht x hx hd
  refine (p.advance g.early (Icc_subset_Icc_right g.time.1) hw
    (by norm_num [start, stop]) (by bank []) le_rfl (by constructor <;> norm_num)
    ?_ ht hx hd).trans (by bank [])
  intro y hy he
  unfold w
  rw [h.runs, h.clean y hy, norm_zero]
  · exact (Real.exp_pos _).le
  · rw [Stamped.rounds (hw (left_mem_Icc.mpr span))
      (le_add_of_le_of_nonneg (by norm_num [start]) (by bank []))] at he
    by_contra! hz
    have hy' : ‖y‖ / dRad i ≤ 1 := by bank [hz]
    norm_num [halo, min_le_iff] at he
    linarith only [hy', he]

end

/-!
## Clearing mist

Tiny solenoidal errors with some clearance in curl may be split
on either side of a seam. Taking out just a local Biot-Savart
response to curl leaves a regular current. On the early side
we exploit a property particular to that seal (roomy clearance)
to localize less and get more regularity.
-/

section

variable [Scale] [p : Params] [Almanac]

theorem half [Separated p] {i} [Funded i]
    (hC : newtonC ≤ cash 300 i) (hs : shellC 3 ≤ cash 300 i)
    (hj : interpCost 1 ≤ cash 300 i)
    {δ r} (hlo : (big 490 i)⁻¹ ≤ δ) (hhi : δ ≤ 1)
    (hr : r ≤ δ / newtonC)
    {w} (h : Mist i w) {I} (hI : I ⊆ life i)
    (near : ∀ t ∈ I, ∀ x y, 0.86 ≤ D i t x → dist x y ≤ 2 * δ → 0.77 ≤ D i t y) :
    ∃ g, Split i w r I g := by
  have hδ : 0 < δ := lt_of_lt_of_le (by bank []) hlo
  have hL : 0 < AmbientField.P i := scalePower_pos ..
  -- Strictly local part
  let f t := biotSavart δ (curl (w t))
  have cw := h.toClosedTwo.mono hI
  have cc := cw.reg.lin hL .curl (l := ∞) (by decide)
  have cf : Air i f I :=
    ⟨cc.lin0 hL (.biotSavart hδ),
     fun t ht => coordDivergence_biotSavart ((cc.slice t ht).smooth.of_le (by decide)) (.inl hδ)⟩
  -- The rest is regular by solenoidality of the error
  have mist t (ht : t ∈ I) k : JetBoundOn k 2 (δ / newtonC) (w t - f t) univ (high 954 i)⁻¹ := by
    have hw := (cw.reg.slice t ht).smooth.of_le (by decide : 1 ≤ (∞ : ℕ∞ω))
    rw [show f t = _ from biotSavart_curl hw (.inl hδ),
      curl_biotSavart_pos hw (cw.div t ht) hδ, sub_sub_cancel]
    exact fun x _ => (newtonErrorOp_jetNorm hw.continuous hδ x k (fun y _ =>
      ((h.cost t (hI ht)) y trivial).norm_le)).weaken (by bank [newtonC_pos, hC])
  have cut t (ht : t ∈ I) : JetBoundOn m 1 1 (f t) univ (thin i) := by
    rw [← sub_sub_cancel (w t) (f t)]
    refine ((h.cost t (hI ht)).sub
      ((((mist t ht m).lower 1).scale (by bank [] : 1 ≤ big 520 i)).shrink
      (by bank [hC, newtonC_pos, hlo]))).weaken (by bank [])
  refine ⟨w - f, cw.sub cf hL,
    fun ht k => ((mist _ ht k).shrink hr).weaken (by bank []),
    by rwa [sub_sub_cancel], ?_, ?_⟩
  · intro t ht
    rw [Pi.sub_apply, sub_sub_cancel]
    exact cut t ht
  -- Local part is extremely small on the high seal
  · intro t ht x hx hdx
    rw [Pi.sub_apply, sub_sub_cancel]
    have sm y (hy : y ∈ closedBall x δ) : ‖f t y‖ ≤ chilly 0.0019 i := by
      refine (norm_biotSavart_local hδ (A := chilly 0.002 i) ?_).trans ?_
      · intro z hz
        have hxz : dist x z ≤ 2 * δ := by
          rw [dist_comm, two_mul]
          exact (dist_triangle ..).trans (add_le_add hz hy)
        apply h.core t (hI ht) z _ (near t ht x z hdx hxz)
        linarith only [norm_sub_norm_le z x, dist_eq_norm_sub z x, dist_comm z x,
          hx, hxz, hhi, show 100 ≤ AmbientField.P i by bank []]
      · bank [newtonC_pos, hC, shellC_pos (d := 3), hs, hδ, hhi]
    have sc := ((((cut t ht).subset (subset_univ _)).mono (by decide) le_rfl hhi).interp_half
      (k := 2) hδ sm).scale ((one_le_inv₀ hδ).mpr hhi)
    rw [inv_mul_cancel₀ hδ.ne'] at sc
    exact sc.weaken (by bank [interpCost_pos 1, hj, hlo])

theorem clearing [Separated p] [Classic] [Downbeat] [Downbeat.Ready] :
    Dispersal := by
  constructor
  have pay := holds_le_scalePower (p.S_pos 300)
  filter_upwards [eventually_funded, Classic.good, Downbeat.Ready.times,
    pay newtonC, pay (shellC 3), pay (interpCost 1)] with i _ _ ht hC hs hj
  have he : 0.30 ≤ lastTime i := le_trans (by norm_num) (Age.R.good i).one_lt_last.le
  have rise : life i ⊆ wakes i := Icc_subset_Icc_left (by norm_num)
  constructor
  · intro w h
    have hp : page i ⊆ life i := Icc_subset_Icc_right (ht.2.trans he)
    refine half hC hs hj (by bank []) (le_refl 1) (by bank [newtonC_pos, hC]) h hp ?_
    intro t ht' x y hx hxy
    rw [Stamped.rounds (rise (hp ht'))
      (le_trans (ht'.2.trans ht.2) (le_add_of_nonneg_right (by bank [])))] at hx ⊢
    norm_num [halo, le_max_iff, le_min_iff] at hx ⊢
    have hi : ‖y‖ / dRad i - ‖x‖ / dRad i ≤ 0.01 := by
      rw [← sub_div, div_le_iff₀ (scalePower_pos ..)]
      exact (norm_sub_norm_le y x).trans (by rw [← dist_eq_norm_sub, dist_comm]; bank [hxy])
    linarith only [hx, hi]
  · intro w h
    have hp : rest i ⊆ life i := Icc_subset_Icc_left ht.1
    refine half hC hs hj le_rfl (by bank []) (by bank [newtonC_pos, hC]) h hp ?_
    intro t ht' x y hx hxy
    have hw := rise (hp ht')
    have hi := (abs_le.mp (Stamped.d.near hw hw (by rw [sub_self, abs_zero]; bank [])
      (x := x) (x' := y) (by rw [← dist_eq_norm_sub]; bank [hxy]))).2
    linarith only [hi, hx, show pad ≤ 0.01 by apply Real.exp_le_exp.mp; trop []]

end

/-! ## Assembly -/

public theorem pageGuardStep :
    WStep (HarmonicTransfer.FarApart Classic Shielded ReelClock.Fixed
      Downbeat.Ready Downbeat.Prepares AmbientField.TrajectoryColumnBounds.Prices) (: PageGuard) := by
  refine Eventually.of_forall fun _ => ?_
  intros
  constructor
  filter_upwards [harbor, Classic.good, Lens.purse, eventually_funded] with i g _ _ _
  exact g.seawall

public theorem guardlineStep :
    WStep (HarmonicTransfer.FarApart Classic Shielded Fortified ReelClock.Fixed ReelClock.OK
      Downbeat.Ready Downbeat.Prepares AmbientField.TrajectoryColumnBounds.Prices Tests.Cuts.OK Tests.Cuts.Gates
      Display AmbientField.Sunroof PageGuard) (: Guardline) := by
  refine Eventually.of_forall fun _ => ?_
  intros
  constructor
  filter_upwards [harbor, Classic.good, Lens.purse, eventually_funded, PageGuard.good,
    Fortified.bill, limit_seq_half, limit_seq_le,
      AmbientField.Sunroof.mild, bud] with i g _ _ _ s b e h m v
  exact ⟨s, g.crosswind b, leaf_guard g e (h.trans (by norm_num)) m v⟩

public theorem guardedStep :
    WStep (HarmonicTransfer.FarApart Classic Shielded ReelClock.Fixed
      Downbeat.Ready Downbeat.Prepares AmbientField.TrajectoryColumnBounds.Prices AmbientField.Front Lilt.Pilot)
      (: Lilt.Guarded) := by
  refine Eventually.of_forall fun _ => ?_
  intros
  constructor
  filter_upwards [harbor, Classic.good, Lens.purse, eventually_funded, echo] with i g _ _ _ e
  exact fun a ha h1 h2 _ h => write g h (e a ha) h1 h2

public theorem dispersalStep :
    WStep (HarmonicTransfer.FarApart Classic Downbeat.Ready) (: Dispersal) :=
  Eventually.of_forall fun _ => by intros; exact clearing

end StableCascade.Activation.Palisade

end

end OAI.MathematicalPhysics.NavierStokes
