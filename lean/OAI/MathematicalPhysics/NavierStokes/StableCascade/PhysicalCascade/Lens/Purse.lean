module

public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.PotentialTheory.BiotSavart.Ball
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens
import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.Calculus.JetBounds.Taylor

/-!
# Payment for both sides of the lens

We bill bodies (Biot–Savart fields) with decay, and incident
harmonic messages above and below. We include charges for
displacement in viewing frame.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace StableCascade.PhysicalCascade.Lens

open Analysis.AsymptoticField Set Metric
open scoped FastVector ContDiff

/-! ## Numeric charges for Biot–Savart -/

section

variable [Scale] [p : Params]

/-- Standard constants to charge. -/
class Purse (i : ℕ) : Prop where
  shell : shellC 3 ≤ cash 67 i
  newton : newtonC ≤ cash 67 i
  cost : kernelCost newtonC ≤ cash 67 i
  singular : singularC 3 newtonC ≤ cash 67 i

theorem purse : Ev i, Purse i := by
  have late := holds_le_scalePower (p.S_pos 67)
  filter_upwards [late (shellC 3), late newtonC, late (kernelCost newtonC),
    late (singularC 3 newtonC)] with i a b c d using ⟨a, b, c, d⟩

variable [KernelTheory] [Separated p] {i : ℕ} [Funded i] [Purse i]
variable {f : R3 → R3} {x : R3} {M : ℝ}

theorem decay_bs {k : ℕ} (hk : k ≤ m + 10)
    (hsupp : Function.support f ⊆ closedBall 0 (acr 1067 i))
    (hj : JetBoundOn k 1 1 f univ M) :
    JetBoundAt k 1 (1 + ‖x‖) (biotSavart 0 f) x (high 948 i * M / (1 + ‖x‖) ^ 2) := by
  have hr : 1 ≤ acr 1067 i := by bank []
  have hc : 1 ≤ newtonC := (bsKernel_bound (𝕜 := ℝ)).one_le
  rw [biotSavart_eq_conv]
  apply (bsKernel_bound.ball_decay hsupp hr hj x).weaken
  have hm : 0 ≤ (k : ℝ) ∧ (k : ℝ) ≤ m + 10 :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast hk⟩
  have hv : 1 ≤ 4 * newtonC * (k + 1) * acr 1067 i := by pay [hm, hr, hc]
  bank [hm, hc, one_le_pow₀ hv (n := k), pow_le_pow_right₀ hv hk,
    hj.nonneg univ_nonempty, Purse.newton (i := i), Purse.cost (i := i),
    kernelCost_pos (C := newtonC)]

/-- Split at a radius so small that even the last curl derivative is
paid for by the radius in the near integral. The far price
(truncation error) uses only values, after charging derivatives
on a smooth kernel. -/
theorem local_price : LocalPrice i := by
  intro k hk u hs hd x A hA hv hj
  let r := (high 956.9 i)⁻¹
  have hr : 0 < r := by bank []
  have sub : closedBall x r ⊆ ball x (microRadius i) :=
    closedBall_subset_ball (by bank [])
  have near := jetNorm_biotSavart_seen (contDiff_curl hs (by exact nat_le_infty (k + 1))) hr (.self hr) (hj.subset sub)
  rw [biotSavart_curl_pos (hs.of_le (by decide)) hd hr] at near
  have far := (newtonErrorOp_jetNorm hs.continuous hr x k
    (fun y hy => hv y (closedBall_subset_ball (by bank []) hy))).lower 1
  have hm : 0 ≤ (k : ℝ) ∧ (k : ℝ) ≤ m + 2 :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast hk⟩
  have s : 1 ≤ high 956.95 i := by bank []
  have far := (far.scale s).shrink
    (show 1 ≤ _ by bank [hm, newtonC_pos, Purse.newton (i := i)])
  have total := near.add far
  simp only [Pi.sub_apply, sub_add_cancel] at total
  refine total.weaken ?_
  bank [hA, newtonC_pos, shellC_pos (d := 3),
    Purse.shell (i := i), Purse.newton (i := i),
    one_le_pow₀ s (n := k), pow_le_pow_right₀ s hk]

/-- Cheaper first derivatives, paying only the log of the
(worse) input jet price. -/
theorem small_bs_at {L A}
    (seen : SeesAtMost L (big 286 i) f x)
    (hj : JetBoundOn 1 1 1 f univ (high 950 i))
    (hA : (high 950 i)⁻¹ ≤ A)
    (ha : ∀ y, ‖f y‖ ≤ A) :
    JetBoundAt 1 1 1 (biotSavart L f) x (A * big 286.5 i) := by
  let D := big 286 i
  let r := (high 953 i)⁻¹
  have hr : 0 < r := by bank []
  have hD : r ≤ D := by bank []
  have b0 := norm_biotSavart_seen (hr.trans_le hD) seen (fun y _ => ha y)
  have b1 := biotSavart_log hj seen hr hD ha
  have hlow : 0 ≤ Real.log (D / r) := Real.log_nonneg (by bank [])
  have hupp : Real.log (D / r) ≤ cash 100000 i :=
    le_trans (Real.log_le_log (by bank []) (by bank [])) Funded.stretch.le
  have j := jetNorm_biotSavart_seen hj.contDiff (hr.trans_le hD) seen (fun y _ => hj y trivial)
  refine ⟨j.smooth, ?_⟩
  rw [jetNorm_one]
  bank [hA, b0, b1, newtonC_pos, singularC_nonneg newtonC, hlow, hupp, shellC_pos (d := 3),
    Purse.shell (i := i), Purse.newton (i := i), Purse.singular (i := i)]

/-- Global version for compact sources. -/
theorem small_bs_decay {A}
    (hc : Function.support f ⊆ closedBall 0 (rc i))
    (hj : JetBoundOn 1 1 1 f univ (high 950 i))
    (hA : (high 950 i)⁻¹ ≤ A)
    (ha : ∀ y, ‖f y‖ ≤ A) :
    JetBoundAt 1 1 (PhysicalRecovery.d x) (biotSavart 0 f) x (A * big 287 i / PhysicalRecovery.d x ^ 2) := by
  rcases le_total ‖x‖ (big 285 i) with hx | hx
  · have seen : SeesAtMost 0 (big 286 i) f x := by
      right
      intro y hy
      rw [mem_closedBall, dist_eq_norm]
      bank [hx, mem_closedBall_zero_iff.mp (hc hy)]
    have h := (small_bs_at seen hj hA ha).scale (PhysicalRecovery.one_le_d x)
    rw [mul_one] at h
    exact h.weaken (by unfold PhysicalRecovery.d; bank [hx, hA])
  · have gap : rc i + PhysicalRecovery.d x / 2 ≤ ‖x‖ := by
      have : 1 + 2 * rc i ≤ big 285 i := by bank []
      unfold PhysicalRecovery.d
      linarith only [this, hx]
    rw [biotSavart_eq_conv]
    have one := (bsKernel_bound (𝕜 := ℝ)).one_le
    have h := bsKernel_bound.ball_far hj.contDiff.continuous hc (by bank []) ha
      (half_pos (PhysicalRecovery.d_pos x)) gap 1
    refine ⟨h.smooth, ?_⟩
    rw [jetNorm_one]
    bank [one, Purse.newton (i := i), PhysicalRecovery.one_le_d x, hA,
      h.norm_le, h.fderiv_le (div_pos (half_pos (PhysicalRecovery.d_pos x)) newtonC_pos) le_rfl]

theorem small_bs {A}
    (hc : Function.support f ⊆ closedBall 0 (rc i))
    (hj : JetBoundOn 1 1 1 f univ (high 950 i))
    (hA : (high 950 i)⁻¹ ≤ A)
    (ha : ∀ y, ‖f y‖ ≤ A) :
    JetBoundOn 1 1 1 (biotSavart 0 f) univ (A * big 287 i) := by
  intro x _
  exact ((small_bs_decay hc hj hA ha).shrink (PhysicalRecovery.one_le_d x)).weaken
    (by bank [PhysicalRecovery.one_le_d x, hA])

end

/-!
## Body receipts

For storage bills, including a way to pay only amplitude through-slice
for gradients as well. These also serve as decay and higher-regularity
bills on preload.
-/

section

theorem gradient_receipt {f : Flow} {x : R3} {r A ε : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (h : JetBoundOn 2 1 1 f (closedBall x r) A)
    (he : ∀ y ∈ closedBall x r, ‖f y‖ ≤ ε) :
    JetBoundAt 1 1 1 f x (r⁻¹ * (512 ^ 2 * √(ε * A))) := by
  have hh := ((h.shrink hr').interp_half (k := 1) hr he).scale
    ((one_le_inv₀ hr).mpr hr')
  rw [inv_mul_cancel₀ hr.ne', pow_one] at hh
  refine hh.weaken ?_
  have hc := interpCost_one_le
  have hp := interpCost_pos 1
  change r⁻¹ * (interpCost 1 ^ 2 * √(ε * A)) ≤ _
  gcongr

variable [Scale] [p : Params] {i : ℕ} {q : Flow}

/-- All the single-body charges we'll use. -/
structure Body (i : ℕ) (q : Flow) : Prop where
  higher : HigherDecay (biotSavart 0 q)
  sol : coordDivergence (biotSavart 0 q) = 0
  curl : curl (biotSavart 0 q) = q
  cheap : JetBoundOn 1 1 1 (biotSavart 0 q) univ (vpow 0.00002 i)
  weighted (x) :
    JetBoundAt m 1 (1 + ‖x‖) (biotSavart 0 q) x (high 948.1 i / (1 + ‖x‖) ^ 2)
  preload : JetBoundOn (m + 10) 1 1 q univ (high 948 i) → ∀ x,
    JetBoundAt (m + 10) 1 (1 + ‖x‖) (biotSavart 0 q) x (high 948.1 i / (1 + ‖x‖) ^ 2)

theorem Body.jet (h : Body i q) :
    JetBoundOn m 1 1 (biotSavart 0 q) univ (high 948.1 i) := by
  intro x _
  have hx : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  exact ((h.weighted x).shrink hx).weaken
    (div_le_self (scalePower_pos ..).le (one_le_pow₀ hx))

variable [KernelTheory] [Separated p] [Funded i] [Purse i]

theorem receipt (h : Stored i q) : Body i q where
  higher := by
    intro k
    have qualitative : BoundedContDiff k q := contDiff_bc (contDiff_infty.mp h.smooth k) h.compact
    rw [biotSavart_eq_conv]
    exact ⟨_, bsKernel_bound.ball_decay h.support_ball (by bank []) qualitative.bound⟩
  sol := coordDivergence_biotSavart (h.smooth.of_le (by decide)) (.inr h.compact)
  curl := curl_biotSavart_solenoidal (h.smooth.of_le (by decide)) h.compact h.sol
  cheap := by
    have hc := h.support_ball.trans
      (closedBall_subset_closedBall (show acr 1067 i ≤ rc i by bank []))
    have h := small_bs (i := i) hc
      ((h.jet.order (by decide)).weaken (by bank [])) (by bank []) h.cheap
    exact h.weaken (by bank [])
  weighted _ := (decay_bs (by decide) h.support_ball h.jet).weaken (by bank [])
  preload pre _ := (decay_bs le_rfl h.support_ball pre).weaken (by bank [])

theorem receipt_change {q' : Flow} {x : R3}
    (h : Stored i q) (h' : Stored i q') (he : ∀ y, ‖q' y - q y‖ ≤ chilly 0.05 i) :
    JetBoundAt 1 1 1 (biotSavart 0 q' - biotSavart 0 q) x (chilly 0.01 i) := by
  have a (y) (_hy : y ∈ closedBall x 1) : ‖(biotSavart 0 q' - biotSavart 0 q) y‖ ≤ chilly 0.04 i := by
    rw [← biotSavart_sub h'.smooth.continuous h.smooth.continuous (.inr ⟨h'.compact, h.compact⟩),
      biotSavart_eq_conv]
    have hc := (Function.support_sub _ _).trans (union_subset h'.support_ball h.support_ball)
    refine (bsKernel_bound.ball_norm (h'.smooth.continuous.sub h.smooth.continuous)
      hc (by bank []) he y).trans ?_
    bank [Purse.cost (i := i), kernelCost_pos (C := newtonC)]
  have b := ((receipt h').jet.sub (receipt h).jet).order (show 2 ≤ m by decide)
  exact (gradient_receipt zero_lt_one le_rfl (b.subset (subset_univ _)) a).weaken (by bank [])

end

/-!
## Pricing the harmonic messages

Our charges for (a) inward data through a fixed aperture and
(b) outward data through the inner filling into a global field.
-/

section

open Filter
open scoped Topology

variable [Scale] [p : Params]

variable {i : ℕ} {x : R3}

theorem regular_pot [HarmTheory] (k : Aperture) :
    IsPotentialAt (regular i k) x := (k.pot_eval _).comp_smul

theorem regular_sub (i) (k l : Aperture) :
    regular i (k - l) = regular i k - regular i l := by
  funext x; simp only [Pi.sub_apply, regular, VJet.eval, map_sub]

theorem singular_sub (i) (k l : Aperture) :
    singular i (k - l) = singular i k - singular i l := by
  funext x; simp only [Pi.sub_apply, singular, VJet.fill, map_sub]

section
variable [HarmFrame]

/-- The fill is through radius 1170 in physical units. -/
theorem singular_outer (j : Aperture) (hx : acr 1170 i ≤ ‖x‖) :
    singular i j x = j.outer ((rc i)⁻¹ • x) := by
  unfold singular
  refine j.fill_outer (inv_pos.mpr (scalePower_pos ..)) ?_
  rw [norm_smul_of_nonneg (inv_nonneg.mpr (scalePower_pos ..).le)]
  rwa [le_inv_mul_iff₀ (scalePower_pos ..), ← div_eq_mul_inv, ← Pi.div_apply, ← scalePower_sub]

theorem singular_pot [HarmTheory] (j : Aperture) (hx : acr 1170 i < ‖x‖) :
    IsPotentialAt (singular i j) x := by
  have hn : x ≠ 0 := norm_pos_iff.mp ((scalePower_pos ..).trans hx)
  have : (rc i)⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero (scalePower_pos ..).ne') hn
  refine (j.pot_outer this).comp_smul.congr ?_
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)]
    with y hy using singular_outer j hy.le

theorem singular_smooth (i) (j : Aperture) : ContDiff ℝ ∞ (singular i j) := by
  have a : ContDiff ℝ ∞ (j.fill (cash 1170 i)⁻¹) := by
    unfold VJet.fill
    exact (VJet.contDiff_fillL _ _).clm_apply contDiff_const
  have b : ContDiff ℝ ∞ (fun x : R3 => (rc i)⁻¹ • x) := contDiff_const.fun_smul contDiff_id
  exact a.comp b

theorem singular_sol (i) (j : Aperture) : coordDivergence (singular i j) = 0 := by
  funext x
  unfold singular
  rw [coordDivergence_op.comp_smul, VJet.coordDivergence_fill, smul_zero]
  rfl

end

/-- Prices in slot coordinates. -/
class Valve (i : ℕ) : Prop where
  tend (k : Aperture) {x} : ‖x‖ ≤ rc i →
    JetBoundAt (m + 2) 1 1 (regular i k) x (big 260 i * ‖k‖)
  fill (j : Aperture) (x) :
    JetBoundAt (m + 2) 1 1 (singular i j) x (big 260 i * ‖j‖)

omit [Scale] p in
private theorem rescale {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : V) {L : R3 → V →L[ℝ] R3} {a C : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : JetBoundAt (m + 2) 1 1 L (a • x) C) :
    JetBoundAt (m + 2) 1 1 (fun y => L (a • y) k) x (C * ‖k‖) :=
  (h.clm_apply (.const k)).precomp_smul ha (by simpa using ha')

theorem valves [HarmTheory] [HarmFrame] [Separated p] : Ev i, Valve i := by
  obtain ⟨r, u, hr, -, hu, hv⟩ := VJet.extension_bound (p.K 1070) 1
  obtain ⟨A, hA⟩ := (hu (m + 2)).bcOn hr
  obtain ⟨B, hB⟩ := (hv (m + 2)).bcOn hr
  have late := holds_le_scalePower (p.S_pos 67)
  filter_upwards [eventually_funded, late A, late B] with i _ ea eb
  constructor
  · intro k x hx
    have hy : (rc i)⁻¹ • x ∈ closedBall 0 2 := by
      rw [mem_closedBall_zero_iff, norm_smul_of_nonneg (by bank []),
        inv_mul_le_iff₀ (scalePower_pos ..)]
      exact hx.trans (le_mul_of_one_le_right (scalePower_pos ..).le (by norm_num))
    refine (rescale k (by bank []) (by bank []) (hA _ hy)).weaken ?_
    exact mul_le_mul_of_nonneg_right (ea.trans (by bank [])) (norm_nonneg _)
  intro j x
  let k := j.scaleOut (cash 1170 i)⁻¹
  have e : singular i j =
      fun y => VJet.fillL 1 ((cash 1170 i * (rc i)⁻¹) • y) k := by
    funext y
    simp [singular, VJet.fill, VJet.fillL, smul_smul, k]
  rw [e]
  refine (rescale k (by bank []) (by bank []) (hB _ trivial)).weaken ?_
  refine (mul_le_mul_of_nonneg_right eb (norm_nonneg _)).trans ?_
  have h := (VJet.scaleOut _).le_of_opNorm_le (VJet.norm_scaleOut_le _ (cash 1170 i)⁻¹) j
  have hc : 1 ≤ cash 1170 i := by bank []
  rw [inv_inv, abs_of_nonneg (scalePower_pos ..).le, max_eq_right hc, cash, ← Pi.pow_apply,
    ← scalePower_mul_natCast, ← Pi.pow_apply, ← scalePower_mul_natCast] at h
  bank [h]

theorem regular_smooth [HarmTheory] (k : Aperture) :
    ContDiff ℝ ∞ (regular i k) :=
  contDiff_iff_contDiffAt.mpr fun _ => (regular_pot k).contDiffAt

/-! ### Arriving through an arm -/

variable {f : Frame}

theorem arriving_smooth [HarmFrame] (i a) (f : Frame) (j : Aperture) :
    ContDiff ℝ ∞ (arriving i a f j) := by
  unfold arriving
  split
  · exact contDiff_const
  · exact f.symm.smooth_pull (singular_smooth i j)

theorem arriving_sol [HarmFrame] (i a) (f : Frame) (j : Aperture) :
    coordDivergence (arriving i a f j) = 0 := by
  funext z
  unfold arriving
  split
  · rw [coordDivergence_op.zero]
  · rw [Frame.divg_pull _ ((singular_smooth i j).differentiable (by decide)),
      singular_sol, Pi.zero_apply, mul_zero]
    rfl

theorem arriving_curl [HarmTheory] [HarmFrame] {a : ℕ} (j : Aperture)
    (hx : 0 < a → acr 1170 i < ‖f.symm.space x‖) :
    curl (arriving i a f j) x = 0 := by
  unfold arriving
  split
  · rw [curl_op.zero]; rfl
  next ha =>
    rw [Frame.curl_pull _ ((singular_smooth i j).differentiable (by decide)), Frame.vort,
      (singular_pot j (hx (Nat.pos_of_ne_zero ha))).curl_zero, map_zero, smul_zero]

variable [Separated p] [Valve i]

theorem pull_jet [Funded i] (j : Aperture) (hf : f.l⁻¹ ≤ big 261 i) (x) :
    JetBoundAt (m + 2) 1 1 (f.symm.pull (singular i j)) x (big 262 i * ‖j‖) := by
  have hl : f.symm.l ≤ big 261 i := hf
  have b : 1 ≤ big 261 i := by bank []
  have h := (Valve.fill (i := i) j (f.symm.space x)).scale b
  exact (f.symm.jet_pull (h.shrink (mul_le_mul_of_nonneg_right hl zero_le_one))).weaken
    (by bank [hl, f.symm.pos])

end

/-!
## Moving the lens

Perturbations of the viewing frame: bill for values with no loss of
exponent in the displacement error; for a derivative the bill
incurs a square-root loss. We apply the latter only to fields with
a cheap through-two uniform price.
-/

variable [Scale] [p : Params] {i : ℕ} [Separated p] [Funded i]
variable {f g : Frame} {ε : ℝ} {x : R3}

omit [Scale] p [Separated p] [Funded i] in
private theorem axes_adjusted (h : Aligned f g ε) :
    ‖transp f.R - transp g.R‖ ≤ ε := by
  rw [← transpCLM_apply, ← transpCLM_apply g.R, ← map_sub, transpCLM_apply, norm_transp]
  exact h.axes

theorem inverse (h : Aligned f g ε)
    (hf : f.l⁻¹ ≤ big 286 i)
    (hg : g.l⁻¹ ≤ big 286 i) (hc : ‖g.c‖ ≤ big 286 i) :
    Aligned f.symm g.symm (big 287 i * ε) where
  scale := by
    have he : f.l⁻¹ - g.l⁻¹ = -(f.l⁻¹ * (f.l - g.l) * g.l⁻¹) := by
      field_simp [f.ne, g.ne]; ring
    rw [Frame.l_symm, Frame.l_symm, he, abs_neg, abs_mul, abs_mul]
    bank [hf, hg, f.pos, g.pos, h.scale]
  axes := (axes_adjusted h).trans (by bank [h.center])
  center := by
    have hh : dist 0 (f.space g.symm.c) =
        ‖f.space g.symm.c - g.space g.symm.c‖ := by
      rw [← g.symm.space_zero, g.space_space_symm, sub_zero, dist_zero_left]
    have hk : ‖g.symm.c‖ = g.l⁻¹ * ‖g.c‖ := by
      rw [Frame.c_symm, norm_neg, norm_smul_of_nonneg (inv_nonneg.mpr g.pos.le),
        g.rot.transpose.norm]
    rw [← dist_eq_norm, ← f.symm.space_zero, ← f.space_symm_space g.symm.c,
      Frame.dist_space, Frame.l_symm]
    bank [hh, hk, h.space g.symm.c, hc, f.pos, g.pos, hf, hg, h.center]

variable {S : Set R3} {u : Flow}

private theorem movement (h : Tracking f g ε)
    (hf : f.l ≤ big 286 i) (hg : g.l ≤ big 286 i)
    (hb : ‖g.u‖ ≤ vpow 0.0001 i) (hx : ‖x‖ ≤ big 286 i)
    (hu : JetBoundOn 1 1 1 u S (vpow 0.0001 i))
    (hs : Convex ℝ S) (h1 : f.space x ∈ S) (h2 : g.space x ∈ S) :
    ‖f.vel u x - g.vel u x‖ ≤ vpow 0.001 i * ε := by
  have hz := hs.norm_image_sub_le_of_norm_fderiv_le
    (fun _ hy => (hu.smooth hy).differentiableAt (by decide))
    (fun _ hy => (hu _ hy).fderiv_le zero_lt_one le_rfl) h2 h1
  let adj (f : Frame) : Frame := ⟨f.l, transp f.R, 0, 0, f.pos, f.rot.transpose⟩
  have aligned : Aligned (adj f) (adj g) ε :=
    ⟨h.scale, axes_adjusted h.toAligned, by simp [adj]; bank [h.boost]⟩
  let y := u (f.space x) - f.u
  let z := u (g.space x) - g.u
  have d : ‖y - z‖ ≤ vpow 0.0005 i * ε := by
    rw [show y - z = (u (f.space x) - u (g.space x)) - (f.u - g.u) from sub_sub_sub_comm ..]
    bank [hz, h.toAligned.space x, g.pos, hg, hx, h.boost]
  suffices ‖(adj f).space y - (adj g).space z‖ ≤ _ by
    simpa only [Frame.vel, y, z, Frame.space, adj, zero_add] using this
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((adj f).space z) _).trans ?_
  rw [← dist_eq_norm, Frame.dist_space, dist_eq_norm]
  have s := aligned.space z
  change _ ≤ ε + ε * ‖z‖ + g.l * _ at s
  change f.l * _ + _ ≤ _
  bank [(hu _ h2).norm_le, hb, d, s, hf, f.pos, g.pos, hg, h.boost]

theorem displacement (h : Tracking f g ε) (he : ε ≤ 1)
    (hf : f.l ≤ big 286 i) (hg : g.l ≤ big 286 i)
    (hb : ‖g.u‖ ≤ vpow 0.0001 i) (hx : ‖x‖ ≤ big 285 i)
    (hu : JetBoundOn 2 1 1 u S (vpow 0.0001 i))
    (hs : Convex ℝ S)
    (h1 : MapsTo f.space (closedBall x 1) S)
    (h2 : MapsTo g.space (closedBall x 1) S) :
    JetBoundAt 1 1 1 (f.vel u - g.vel u) x (vpow 0.002 i * √ε) := by
  have hq : JetBoundOn 2 1 1 (f.vel u - g.vel u) (closedBall x 1) (vpow 0.001 i) := by
    intro y hy
    have b := hu.scale (show 1 ≤ big 286 i by bank [])
    refine ((f.jet_vel ((b _ (h1 hy)).shrink (mul_le_mul_of_nonneg_right hf zero_le_one))).sub
      (g.jet_vel ((b _ (h2 hy)).shrink (mul_le_mul_of_nonneg_right hg zero_le_one)))).weaken ?_
    bank [hf, hg, f.pos, g.pos, h.boost, norm_le_norm_sub_add f.u g.u, he, hb]
  refine (gradient_receipt zero_lt_one le_rfl hq (fun y hy =>
    movement h hf hg hb ?_ (hu.order (by decide)) hs (h1 hy) (h2 hy))).weaken ?_
  · rw [mem_closedBall, dist_eq_norm] at hy
    bank [norm_le_norm_sub_add y x, hx, hy]
  · bank [h.boost]

end StableCascade.PhysicalCascade.Lens

end

end OAI.MathematicalPhysics.NavierStokes
