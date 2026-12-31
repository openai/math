module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.JOrder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsQuot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Calculus toolkit for wall corrections

Part of the ADS launch theorem (`aexit`), correction at and near the
wall. Also see SB ADg2.

* `Smooth` toolkit
* Geometry of the defining function `z`, radial section `tap`
* Smooth division by powers of z: `Thick k f p` means f is divisible
  by z^k (as germs), detected by order along the wall. Then
  `peel k f` is the smooth quotient.
* Weighted jets, vanishing to high order, and application to the
  vacuum operator (`Core`). E.g., because of the weights in the jet,
  a field vanishing to order k gives rise to a vacuum defect variation
  vanishing to order k (not just k-2) at the wall; similarly for
  higher-order cancellations in the smooth operator on weighted jets
  (`order_remainder`).
* Quantitative (`AllJetAt`) bounds: quotient estimates at the wall
  itself or approaching from the interior; bounds on differences;
  a way to track pairs with a given rate of approach to each other and
  a standard jet limit (`Couple`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions

open _root_.Filter _root_.Set Canvas
open scoped _root_.ContDiff Real Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

section Basic

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

section Smooth

variable {f f' : E → F} {g : E → G} {x : E}

theorem smooth_of (h : ContDiff ℝ ∞ f) : Smooth f x :=
  Eventually.of_forall fun _ => h.contDiffAt

theorem smooth_const {a : F} : Smooth (fun _ => a) x := smooth_of contDiff_const

theorem smooth_zero : Smooth (0 : E → F) x := smooth_const

theorem smooth_id : Smooth id x := smooth_of contDiff_id

namespace Smooth

theorem continuousAt (h : Smooth f x) : ContinuousAt f x := h.cd.continuousAt

theorem cd_nat (h : Smooth f x) (n : ℕ) : ContDiffAt ℝ n f x :=
  (JOrder.of_cd h.cd).cd_nat n

theorem diff (h : Smooth f x) : DifferentiableAt ℝ f x := h.cd.differentiableAt (by simp)

theorem congr (h : Smooth f x) (e : f' =ᶠ[𝓝 x] f) : Smooth f' x :=
  h.mp (e.eventually_nhds.mono fun _ he hf => hf.congr_of_eventuallyEq he)

theorem neg (h : Smooth f x) : Smooth (-f) x :=
  h.mono fun _ hf => hf.neg

theorem comp {g : F → G} (hg : Smooth g (f x)) (h : Smooth f x) : Smooth (g ∘ f) x :=
  h.mp ((h.continuousAt.eventually hg).mono fun _ hg hf => hg.comp _ hf)

theorem add (h : Smooth f x) (h' : Smooth f' x) : Smooth (f + f') x :=
  (h.and h').mono fun _ a => a.1.add a.2

theorem sub (h : Smooth f x) (h' : Smooth f' x) : Smooth (f - f') x :=
  (h.and h').mono fun _ a => a.1.sub a.2

theorem prodMk (h : Smooth f x) (hg : Smooth g x) : Smooth (fun y => (f y, g y)) x :=
  (h.and hg).mono fun _ a => a.1.prodMk a.2

theorem pow {a : E → ℝ} (ha : Smooth a x) (m : ℕ) : Smooth (fun y => a y ^ m) x :=
  ha.mono fun _ ha => ha.pow _

theorem smul {a : E → ℝ} (ha : Smooth a x) (h : Smooth f x) :
    Smooth (fun y => a y • f y) x :=
  (ha.and h).mono fun _ a => a.1.smul a.2

theorem const_smul (h : Smooth f x) (b : ℝ) : Smooth (b • f) x :=
  smooth_const.smul h

protected theorem pd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → F} {x : ι → ℝ} (hf : Smooth f x) (i : ι) : Smooth (pd i f) x :=
  hf.mono fun _ hf => hf.pd i (by simp)

protected theorem fderiv (h : Smooth f x) : Smooth (fderiv ℝ f) x :=
  h.mono fun _ hf => hf.fderiv_right (by simp)

theorem clm_apply {g : E → F →L[ℝ] G} (hg : Smooth g x) (h : Smooth f x) :
    Smooth (fun y => g y (f y)) x :=
  (hg.and h).mono fun _ a => a.1.clm_apply a.2

theorem pi {ι : Type*} [Fintype ι] {f : E → ι → F} (h : ∀ i, Smooth (fun y => f y i) x) :
    Smooth f x :=
  (eventually_all.mpr h).mono fun _ a => contDiffAt_pi.mpr a

end Smooth
end Smooth

end Basic

variable {p : V 4} {k n : ℕ}

section Division

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

section Tensor

variable {g h : Tensor}

theorem IsTensor.congr (hg : IsTensor g p) (e : h =ᶠ[𝓝 p] g) : IsTensor h p :=
  ⟨hg.smooth.congr e, hg.symm.mp (e.mono fun _ he => he.symm ▸ id)⟩

theorem IsTensor.add (hg : IsTensor g p) (hh : IsTensor h p) : IsTensor (g + h) p :=
  ⟨hg.smooth.add hh.smooth, (hg.symm.and hh.symm).mono fun _ a => a.1.add a.2⟩

theorem IsTensor.sub (hg : IsTensor g p) (hh : IsTensor h p) : IsTensor (g - h) p :=
  ⟨hg.smooth.sub hh.smooth, (hg.symm.and hh.symm).mono fun _ a => a.1.sub a.2⟩

theorem IsTensor.smul {a : V 4 → ℝ} (hg : IsTensor g p) (ha : Smooth a p) :
    IsTensor (fun y => a y • g y) p :=
  ⟨ha.smul hg.smooth, hg.symm.mono fun _ h => h.smul _⟩

theorem IsTensor.const_smul (hg : IsTensor g p) (a : ℝ) : IsTensor (a • g) p :=
  hg.smul smooth_const

theorem tensor_zero : IsTensor 0 p :=
  ⟨smooth_zero, Eventually.of_forall fun _ => Matrix.isSymm_zero⟩

end Tensor

/-! ### The wall and its normal -/

theorem cd_z [Canvas.API] : ContDiff ℝ ∞ z :=
  Canvas.API.smooth_factor.comp (contDiff_const.prodMk contDiff_id)

theorem smooth_z [Canvas.API] : Smooth z p := smooth_of cd_z

theorem continuous_radius : Continuous (fun q : V 4 => rad (sp q)) :=
  continuous_rad.comp continuous_sp

theorem z_eq (p : V 4) : z p = Real.cos (rad (sp p)) := by rw [z, factor, one_mul]

theorem z_pos (hp : rad (sp p) < π / 2) : 0 < z p :=
  factor_pos one_pos (by rwa [one_mul])

theorem z_wall (hp : rad (sp p) = π / 2) : z p = 0 :=
  factor_eq_zero (by rwa [one_mul])

theorem z_zero_iff (hp : rad (sp p) ≤ π) : z p = 0 ↔ rad (sp p) = π / 2 := by
  refine ⟨fun h => ?_, z_wall⟩
  rw [← Real.arccos_cos (rad_nonneg _) hp, ← z_eq, h, Real.arccos_zero]

theorem tx_dot (t : ℝ) (x : V 3) (p : V 4) :
    tx t x ⬝ᵥ p = t * p 0 + x ⬝ᵥ sp p := by
  rw [dotProduct, Fin.sum_univ_succ, tx_zero]
  simp_rw [tx_succ]
  rfl

theorem fderiv_z (hp : sp p ≠ 0) (v : V 4) :
    fderiv ℝ z p v = -Real.sin (rad (sp p)) * (dir (sp p) ⬝ᵥ sp v) := by
  have h : DifferentiableAt ℝ rad (spCLM 3 p) := differentiableAt_rad hp
  have h' := (spCLM 3).differentiableAt (x := p)
  have e : z = fun q => Real.cos ((rad ∘ spCLM 3) q) := funext z_eq
  rw [e, fderiv_cos (h.comp p h'), fderiv_comp _ h h', (spCLM 3).fderiv, smul_apply,
    ContinuousLinearMap.comp_apply]
  change -Real.sin (rad (sp p)) * fderiv ℝ rad (sp p) (sp v) = _
  rw [fderiv_rad hp]

theorem dz_eq (hp : sp p ≠ 0) :
    dz p = (-Real.sin (rad (sp p))) • tx 0 (dir (sp p)) := by
  funext i
  rw [dz, pd, fderiv_z hp]
  have := tx_dot 0 (dir (sp p)) (Pi.single i 1)
  rw [dotProduct_single, mul_one, zero_mul, zero_add] at this
  rw [← this]
  rfl

theorem dz_wall (hp : rad (sp p) = π / 2) : dz p = -tx 0 (dir (sp p)) := by
  have h : sp p ≠ 0 := rad_pos_iff.mp (hp.symm ▸ Real.pi_div_two_pos)
  rw [dz_eq h, hp, Real.sin_pi_div_two, neg_one_smul]

theorem fderiv_z_ne (hp : sp p ≠ 0) (hs : Real.sin (rad (sp p)) ≠ 0) :
    fderiv ℝ z p ≠ 0 := by
  intro h
  have e := fderiv_z hp (tx 0 (dir (sp p)))
  rw [h, zero_apply, sp_tx, rad_eq_one.mp (rad_dir hp),
    mul_one] at e
  exact neg_ne_zero.mpr hs e.symm

theorem z_regular (hp : z p = 0) : fderiv ℝ z p ≠ 0 := by
  rw [z_eq] at hp
  refine fderiv_z_ne ?_ ?_
  · intro he
    rw [he, rad_zero, Real.cos_zero] at hp
    exact one_ne_zero hp
  · intro he
    have := Real.sin_sq_add_cos_sq (rad (sp p))
    simp [hp, he] at this

theorem frequently_z_ne : ∃ᶠ q in 𝓝 p, z q ≠ 0 := by
  by_contra! h
  exact z_regular h.self_of_nhds (by rw [(show z =ᶠ[𝓝 p] 0 from h).fderiv_eq, fderiv_zero]; rfl)

omit [NormedSpace ℝ F] in
theorem eq_of_z_ne {f g : V 4 → F} (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (h : ∀ᶠ q in 𝓝 p, z q ≠ 0 → f q = g q) : f p = g p :=
  tendsto_nhds_unique_of_frequently_eq hf hg
    ((frequently_z_ne.and_eventually h).mono fun _ a => a.2 a.1)

theorem dz_dot_wall (hp : rad (sp p) = π / 2) : dz p ⬝ᵥ dz p = 1 := by
  have h : sp p ≠ 0 := rad_pos_iff.mp (hp.symm ▸ Real.pi_div_two_pos)
  rw [dz_wall hp, neg_dotProduct, dotProduct_neg, neg_neg, tx_dot, sp_tx,
    rad_eq_one.mp (rad_dir h), zero_mul, zero_add]

theorem empty_dz [Canvas.EmptyAPI] (hp : sp p ≠ 0) : emptyMetric p *ᵥ dz p = dz p := by
  have e := tx_smul 0 (sp p) (rad (sp p))⁻¹
  rw [mul_zero, ← dir] at e
  rw [dz_eq hp, e, Matrix.mulVec_smul, Matrix.mulVec_smul, Canvas.EmptyAPI.radial]

/-- Move radially to given value of z (in a collar of the wall). -/
def tap (x : V 4 × ℝ) : V 4 :=
  tx (x.1 0) (Real.arccos x.2 • dir (sp x.1))

variable {t : ℝ}

theorem cd_tap (hp : sp p ≠ 0) (ht : |t| < 1) : ContDiffAt ℝ ∞ tap (p, t) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp ht
  refine ((contDiff_apply ℝ ℝ 0).contDiffAt.comp (p, t) contDiffAt_fst).tx ?_
  exact ((Real.contDiffAt_arccos h₁.ne' h₂.ne).comp (p, t) contDiffAt_snd).smul
    (((contDiffAt_dir hp).comp p contDiff_sp.contDiffAt).comp (p, t) contDiffAt_fst)

theorem tap_time (p : V 4) (t : ℝ) : tap (p, t) 0 = p 0 := tx_zero ..

theorem tap_z (hp : rad (sp p) ≤ π) : tap (p, z p) = p := by
  rw [tap, z_eq, Real.arccos_cos (rad_nonneg _) hp, rad_smul_dir, tx_sp]

theorem tap_rad (hp : sp p ≠ 0) : rad (sp (tap (p, t))) = Real.arccos t := by
  rw [tap, sp_tx, rad_smul, rad_dir hp, mul_one, abs_of_nonneg (Real.arccos_nonneg t)]

theorem tap_wall (hp : sp p ≠ 0) : rad (sp (tap (p, 0))) = π / 2 := by
  rw [tap_rad hp, Real.arccos_zero]

theorem z_tap (hp : sp p ≠ 0) (ht : |t| ≤ 1) : z (tap (p, t)) = t := by
  rw [z_eq, tap_rad hp, Real.cos_arccos (abs_le.mp ht).1 (abs_le.mp ht).2]

theorem frequently_interior_time (hp : rad (sp p) ≤ π / 2) :
    ∃ᶠ q in 𝓝 p, rad (sp q) < π / 2 ∧ q 0 = p 0 := by
  rcases hp.lt_or_eq with hp | hp
  · exact frequently_nhds_iff.mpr fun _ h _ => ⟨p, h, hp, rfl⟩
  have h : sp p ≠ 0 := rad_pos_iff.mp (hp.symm ▸ Real.pi_div_two_pos)
  have e := tap_z (show rad (sp p) ≤ π by rw [hp]; exact (half_le_self Real.pi_pos.le))
  rw [z_wall hp] at e
  have hc : ContinuousAt (fun t => tap (p, t)) 0 :=
    (cd_tap h (by simp)).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  rw [ContinuousAt, e] at hc
  intro hn
  obtain ⟨t, hn, ht⟩ := (((hc.mono_left nhdsWithin_le_nhds).eventually hn).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact hn ⟨by rw [tap_rad h]; exact Real.arccos_lt_pi_div_two.mpr ht, tap_time ..⟩

theorem frequently_interior (hp : rad (sp p) ≤ π / 2) :
    ∃ᶠ q in 𝓝 p, rad (sp q) < π / 2 :=
  (frequently_interior_time hp).mono fun _ h => h.1

/-! ### Divisibility by powers of z -/

variable {f g : V 4 → F}

/-- Divisible in the smooth germ by `z^k`. Tested by jets on `z=0`. -/
structure Thick (k : ℕ) (f : V 4 → F) (p : V 4) : Prop where
  smooth : Smooth f p
  orders : ∀ᶠ q in 𝓝 p, z q = 0 → JOrder k f q

/-- Peel off a power of z, used in the presence of `Thick`. -/
def peel (k : ℕ) (f : V 4 → F) : V 4 → F := (Division.quot z)^[k] f

theorem peel_zero : peel 0 f = f := rfl

theorem peel_succ : peel (k + 1) f = peel k (Division.quot z f) := rfl

theorem peel_add : peel (n + k) f = peel n (peel k f) :=
  Function.iterate_add_apply _ _ _ _

theorem peel_ne (hz : z p ≠ 0) : z p ^ k • peel k f p = f p := by
  induction k generalizing f with
  | zero => rw [peel_zero, pow_zero, one_smul]
  | succ k ih =>
    rw [peel_succ, pow_succ', mul_smul, ih]
    exact Division.smul_quot (fun h => False.elim (hz h))

namespace Thick

theorem order (h : Thick k f p) (hz : z p = 0) : JOrder k f p :=
  h.orders.self_of_nhds hz

theorem eventually (h : Thick k f p) : ∀ᶠ q in 𝓝 p, Thick k f q :=
  (h.smooth.eventually.and (eventually_eventually_nhds.mpr h.orders)).mono
    fun _ hh => ⟨hh.1, hh.2⟩

theorem of_le (h : Thick k f p) (hle : n ≤ k) : Thick n f p :=
  ⟨h.smooth, h.orders.mono fun _ h hz => (h hz).of_le hle⟩

theorem of_smooth (hf : Smooth f p) : Thick 0 f p :=
  ⟨hf, hf.mono fun _ hf _ => JOrder.of_cd hf⟩

theorem val (h : Thick (k + 1) f p) (hz : z p = 0) : f p = 0 :=
  (h.order hz).val (Nat.succ_pos k)

theorem of_val (hf : Smooth f p) (hv : ∀ᶠ q in 𝓝 p, z q = 0 → f q = 0) : Thick 1 f p :=
  ⟨hf, (hf.and hv).mono fun _ hh hz => JOrder.of_val hh.1 (hh.2 hz)⟩

theorem vals (h : Thick (k + 1) f p) : ∀ᶠ q in 𝓝 p, z q = 0 → f q = 0 :=
  h.eventually.mono fun _ h => h.val

theorem congr (h : Thick k f p) (e : g =ᶠ[𝓝 p] f) : Thick k g p :=
  ⟨h.smooth.congr e, (h.orders.and e.eventually_nhds).mono
    fun _ hh hz => (hh.1 hz).congr hh.2⟩

theorem of_wall (hf : Smooth f p) (hp : rad (sp p) < π)
    (h : ∀ᶠ q in 𝓝 p, rad (sp q) = π / 2 → JOrder k f q) : Thick k f p := by
  refine ⟨hf, ?_⟩
  filter_upwards [h, continuous_radius.continuousAt.eventually (gt_mem_nhds hp)] with q h hq hz
  exact h ((z_zero_iff (le_of_lt hq)).mp hz)

theorem add (hf : Thick k f p) (hg : Thick k g p) : Thick k (f + g) p :=
  ⟨hf.smooth.add hg.smooth, (hf.orders.and hg.orders).mono
    fun _ hh hz => (hh.1 hz).add (hh.2 hz)⟩

theorem sub (hf : Thick k f p) (hg : Thick k g p) : Thick k (f - g) p :=
  ⟨hf.smooth.sub hg.smooth, (hf.orders.and hg.orders).mono
    fun _ hh hz => (hh.1 hz).sub (hh.2 hz)⟩

theorem smul {a : V 4 → ℝ} (ha : Thick n a p) (hf : Thick k f p) :
    Thick (n + k) (fun q => a q • f q) p :=
  ⟨ha.smooth.smul hf.smooth, (ha.orders.and hf.orders).mono
    fun _ hh hz => (hh.1 hz).smul (hh.2 hz)⟩

theorem smul_peel (h : Thick k f p) : z p ^ k • peel k f p = f p := by
  by_cases hz : z p = 0
  · cases k with
    | zero => rw [peel_zero, pow_zero, one_smul]
    | succ k => rw [hz, pow_succ, mul_zero, zero_smul, h.val hz]
  · exact peel_ne hz

theorem split (h : Thick k f p) : f =ᶠ[𝓝 p] (fun q => z q ^ k • peel k f q) :=
  h.eventually.mono fun _ h => h.smul_peel.symm

variable [Canvas.API]

theorem of_ne (hf : Smooth f p) (hz : z p ≠ 0) : Thick k f p :=
  ⟨hf, (smooth_z.continuousAt.eventually_ne hz).mono fun _ h hz => (h hz).elim⟩

theorem factor_pow : Thick k (fun q => z q ^ k) p :=
  ⟨smooth_z.pow k, Eventually.of_forall fun _ hz => by
    simpa only [Nat.mul_one] using (JOrder.of_val smooth_z.cd hz).pow k⟩

theorem smul_z (hf : Smooth f p) : Thick k (fun q => z q ^ k • f q) p :=
  (factor_pow (k := k)).smul (of_smooth hf)

theorem mk_split (hg : Smooth g p) (e : f =ᶠ[𝓝 p] (fun q => z q ^ k • g q)) :
    Thick k f p :=
  (smul_z hg).congr e

variable [CompleteSpace F]

theorem cd_quot (h : Thick (k + 1) f p) : ContDiffAt ℝ ∞ (Division.quot z f) p := by
  by_cases hz : z p = 0
  · exact Division.contDiffAt_quot le_rfl (smooth_z.cd.of_le (by simp))
      (h.smooth.cd.of_le (by simp)) (z_regular hz) h.vals
  · exact Division.contDiffAt_quot_of_ne smooth_z.cd h.smooth.cd hz

theorem order_quot (h : Thick (k + 1) f p) (ho : JOrder (n + 1) f p) :
    JOrder n (Division.quot z f) p := by
  refine JOrder.of_jnorm_le h.cd_quot fun j hj => le_of_eq ?_
  exact Division.jnorm_quot_zero (smooth_z.cd_nat _) (ho.cd_nat _)
    z_regular h.vals (ho.jnorm_eq (Nat.succ_lt_succ hj))

theorem quot (h : Thick (k + 1) f p) : Thick k (Division.quot z f) p :=
  ⟨h.eventually.mono fun _ h => h.cd_quot,
    h.eventually.mono fun _ h hz => h.order_quot (h.order hz)⟩

theorem peel_more (h : Thick (n + k) f p) : Thick n (peel k f) p := by
  induction k generalizing f with
  | zero => exact h
  | succ k ih => exact ih h.quot

theorem smooth_peel (h : Thick k f p) : Smooth (peel k f) p :=
  (peel_more (n := 0) (k := k) (by rwa [Nat.zero_add])).smooth

theorem order_peel (h : Thick k f p) (ho : JOrder (n + k) f p) :
    JOrder n (peel k f) p := by
  induction k generalizing f with
  | zero => exact ho
  | succ k ih => exact ih h.quot (h.order_quot ho)

omit [CompleteSpace F] in
theorem order_of_peel (h : Thick k f p) (hz : z p = 0) (ho : JOrder n (peel k f) p) :
    JOrder (k + n) f p :=
  (((factor_pow (k := k)).order hz).smul ho).congr h.split

theorem peel_zero_iff (h : Thick k f p) (hz : z p = 0) :
    peel k f p = 0 ↔ JOrder (k + 1) f p :=
  ⟨fun e => h.order_of_peel hz (JOrder.of_val h.smooth_peel.cd e), fun ho =>
    (h.order_peel (n := 1) (by rwa [Nat.add_comm])).val Nat.zero_lt_one⟩

theorem deepen (h : Thick k f p) (e : ∀ᶠ q in 𝓝 p, z q = 0 → peel k f q = 0) :
    Thick (k + 1) f p :=
  ⟨h.smooth, (h.eventually.and e).mono fun _ hh hz => (hh.1.peel_zero_iff hz).mp (hh.2 hz)⟩

theorem peel_eq (h : Thick k f p) (hg : ContinuousAt g p)
    (e : ∀ᶠ q in 𝓝 p, z q ≠ 0 → f q = z q ^ k • g q) : peel k f p = g p := by
  refine eq_of_z_ne h.smooth_peel.continuousAt hg ?_
  filter_upwards [e] with q e hz
  exact smul_right_injective F (pow_ne_zero k hz) ((peel_ne hz).trans (e hz))

theorem peel_split (hg : Smooth g p) (e : f =ᶠ[𝓝 p] (fun q => z q ^ k • g q)) :
    peel k f =ᶠ[𝓝 p] g := by
  filter_upwards [(mk_split hg e).eventually, hg.eventually, e.eventually_nhds] with q h hg e
  exact h.peel_eq hg.continuousAt (e.mono fun _ e _ => e)

theorem peel_sub (hf : Thick k f p) (hg : Thick k g p) :
    peel k (f - g) =ᶠ[𝓝 p] peel k f - peel k g := by
  refine peel_split (hf.smooth_peel.sub hg.smooth_peel) ?_
  filter_upwards [hf.split, hg.split] with q h₁ h₂
  rw [Pi.sub_apply, Pi.sub_apply, smul_sub, h₁, h₂]

theorem peel_eq_iff (hf : Thick k f p) (hg : Thick k g p) (hz : z p = 0) :
    peel k f p = peel k g p ↔ JOrder (k + 1) (f - g) p := by
  rw [← (hf.sub hg).peel_zero_iff hz, (hf.peel_sub hg).self_of_nhds, Pi.sub_apply, sub_eq_zero]

theorem tends_peel {ι : Type*} {l : Filter ι} {v : ι → V 4 → F} (hf : Thick k f p)
    (hv : ∀ᶠ a in l ×ˢ 𝓝 p, Thick k (v a.1) a.2) (ht : TendsCAt ∞ l v f p) :
    TendsCAt ∞ l (fun i => peel k (v i)) (peel k f) p := by
  induction k generalizing f v with
  | zero => exact ht
  | succ k ih =>
    refine ih hf.quot (v := fun i => Division.quot z (v i)) (hv.mono fun _ h => h.quot) ?_
    exact TendsCAt.quot (smooth_z.cd.of_le (by simp)).tendsCAt (by simpa using ht) le_rfl
      z_regular (hv.mono fun _ h => h.val) hf.vals

end Thick

variable [Canvas.API]

theorem Thick.symm_peel {g : Tensor} (h : Thick k g p) (hg : IsTensor g p) :
    (peel k g p).IsSymm := by
  unfold Matrix.IsSymm
  have hc := h.smooth_peel.continuousAt
  refine eq_of_z_ne (f := fun q => (peel k g q)ᵀ)
    (continuous_id.matrix_transpose.continuousAt.comp hc) hc ?_
  filter_upwards [hg.symm] with q hq hz
  unfold Matrix.IsSymm at hq
  rw [← peel_ne (f := g) (k := k) hz, Matrix.transpose_smul] at hq
  exact smul_right_injective _ (pow_ne_zero k hz) hq

theorem Thick.tensor_peel {g : Tensor} (h : Thick k g p) (hg : IsTensor g p) :
    IsTensor (peel k g) p :=
  ⟨h.smooth_peel, (h.eventually.and hg.eventually).mono fun _ a => a.1.symm_peel a.2⟩

end Division

/-! ### Weighted jets -/

variable {g h g' h' : Tensor}

section Graph

/-- Graph of the weighted jet, for composing with the uncurried operator. -/
def pack (g : Tensor) (p : V 4) : V 4 × J := (p, jet g p)

/-- Variation in the graph variables. -/
def increment (h : Tensor) (p : V 4) : V 4 × J := (0, jet h p)

theorem jet_congr (e : g =ᶠ[𝓝 p] h) : jet g p = jet h p := by
  refine Prod.ext e.self_of_nhds (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  · exact congrArg ((z p) • ·) (e.pd i).self_of_nhds
  · exact congrArg ((z p ^ 2) • ·) ((e.pd j).pd i).self_of_nhds

theorem Q_congr (e : g =ᶠ[𝓝 p] h) : Q g p = Q h p :=
  congrArg (op p) (jet_congr e)

theorem lin_congr (eg : g =ᶠ[𝓝 p] g') (eh : h =ᶠ[𝓝 p] h') : lin g h p = lin g' h' p := by
  rw [lin, jet_congr eg, jet_congr eh, lin]

theorem jet_add (hg : Smooth g p) (hh : Smooth h p) :
    jet (g + h) p = jet g p + jet h p := by
  have e (i) : pd i (g + h) =ᶠ[𝓝 p] pd i g + pd i h :=
    (hg.eventually.and hh.eventually).mono fun _ h => pd_add h.1.diff h.2.diff
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  · change z p • _ = _
    erw [pd_add hg.diff hh.diff, smul_add]
    rfl
  · change z p ^ 2 • _ = _
    erw [((e j).pd i).self_of_nhds, pd_add (hg.pd j).diff (hh.pd j).diff, smul_add]
    rfl

theorem jet_smul (a : ℝ) : jet (a • g) p = a • jet g p := by
  have e (i) : pd i (a • g) = a • pd i g := funext fun _ => pd_const_smul a
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  · change z p • _ = _
    erw [pd_const_smul, smul_comm]
    rfl
  · change z p ^ 2 • _ = _
    erw [e j, pd_const_smul, smul_comm]
    rfl

theorem jet_sub (hg : Smooth g p) (hh : Smooth h p) :
    jet (g - h) p = jet g p - jet h p := by
  rw [eq_sub_iff_add_eq, ← jet_add (hg.sub hh) hh, sub_add_cancel]

theorem jet_zero : jet 0 p = 0 := by
  simpa only [zero_smul] using jet_smul (g := 0) (p := p) 0

theorem pack_sub (hg : Smooth g p) (hh : Smooth h p) :
    pack g p - pack h p = increment (g - h) p :=
  Prod.ext (sub_self p) (jet_sub hg hh).symm

theorem lin_add (hh : Smooth h p) (hh' : Smooth h' p) :
    lin g (h + h') p = lin g h p + lin g h' p := by
  rw [lin, jet_add hh hh', map_add]
  rfl

theorem lin_smul (a : ℝ) : lin g (a • h) p = a • lin g h p := by
  rw [lin, jet_smul, map_smul]
  rfl

theorem lin_sub (hh : Smooth h p) (hh' : Smooth h' p) :
    lin g (h - h') p = lin g h p - lin g h' p := by
  rw [lin, jet_sub hh hh', map_sub]
  rfl

theorem lin_zero : lin g 0 p = 0 := by rw [lin, jet_zero, map_zero]

theorem lin_eq (hs : Smooth (Function.uncurry op) (pack g p)) :
    lin g h p = fderiv ℝ (Function.uncurry op) (pack g p) (increment h p) := by
  have hc := hs.diff.hasFDerivAt
  let k := jet g p
  have e := hc.comp k ((hasFDerivAt_const p k).prodMk (hasFDerivAt_id k))
  exact DFunLike.congr_fun e.fderiv (jet h p)

variable [Canvas.API]

protected theorem Smooth.jet (hg : Smooth g p) : Smooth (jet g) p :=
  hg.prodMk ((Smooth.pi fun i => smooth_z.smul (hg.pd i)).prodMk
    (Smooth.pi fun i => Smooth.pi fun j => (smooth_z.pow 2).smul ((hg.pd j).pd i)))

protected theorem Smooth.pack (hg : Smooth g p) : Smooth (pack g) p :=
  smooth_id.prodMk hg.jet

protected theorem Smooth.increment (hg : Smooth g p) : Smooth (increment g) p :=
  smooth_const.prodMk hg.jet

theorem Smooth.lin_of (hg : Smooth g p) (hh : Smooth h p)
    (hs : Smooth (Function.uncurry op) (pack g p)) : Smooth (lin g h) p := by
  refine ((hs.fderiv.comp hg.pack).clm_apply hh.increment).congr ?_
  exact (hg.pack.continuousAt.eventually hs.eventually).mono fun _ h => lin_eq h

omit [Canvas.API] in
private theorem order_pd (hg : JOrder k g p) (i : Fin 4) : JOrder (k - 1) (pd i g) p := by
  cases k with
  | zero => exact JOrder.of_cd (hg.cd.pd i (by simp))
  | succ k => exact hg.pd i

theorem order_jet (hg : JOrder k g p) (hz : z p = 0) : JOrder k (jet g) p := by
  have hz₁ := JOrder.of_val smooth_z.cd hz
  refine hg.prodMk ((JOrder.pi fun i => ?_).prodMk (JOrder.pi fun i => JOrder.pi fun j => ?_))
  · exact (hz₁.smul (order_pd hg i)).of_le (by omega)
  · exact ((hz₁.pow 2).smul (order_pd (order_pd hg j) i)).of_le (by omega)

theorem order_increment (hg : JOrder k g p) (hz : z p = 0) :
    JOrder k (increment g) p :=
  JOrder.zero.prodMk (order_jet hg hz)

theorem order_pack (hg : Smooth g p) (hh : Smooth h p) (ho : JOrder k (g - h) p)
    (hz : z p = 0) : JOrder k (pack g - pack h) p :=
  (order_increment ho hz).congr
    ((hg.eventually.and hh.eventually).mono fun _ a => pack_sub a.1 a.2)

protected theorem Thick.jet (hg : Thick k g p) : Thick k (jet g) p :=
  ⟨hg.smooth.jet, hg.orders.mono fun _ h hz => order_jet (h hz) hz⟩

variable [CoreAPI]

omit [Canvas.API] in
theorem MetricHere.pack_op (hg : MetricHere g p) : Smooth (Function.uncurry op) (pack g p) :=
  CoreAPI.smooth_op p _ hg.det

omit [Canvas.API] in
theorem MetricHere.Q_tensor (hg : MetricHere g p) : IsTensor (Q g) p :=
  CoreAPI.tensor_Q hg

theorem MetricHere.smooth_lin (hg : MetricHere g p) (hh : Smooth h p) : Smooth (lin g h) p :=
  hg.smooth.lin_of hh hg.pack_op

theorem order_lin (hg : MetricHere g p) (hh : JOrder k h p) (hz : z p = 0) :
    JOrder k (lin g h) p := by
  have h₁ := JOrder.of_cd (hg.pack_op.fderiv.comp hg.smooth.pack).cd
  refine ((h₁.clm_apply (order_increment hh hz)).of_le (Nat.zero_add k).symm.le).congr ?_
  exact hg.eventually.mono fun _ hg => lin_eq hg.pack_op

theorem Thick.vary (hg : MetricHere g p) (hh : Thick k h p) : Thick k (lin g h) p :=
  ⟨hg.smooth_lin hh.smooth, (hg.eventually.and hh.orders).mono
    fun _ a hz => order_lin a.1 (a.2 hz) hz⟩

theorem order_Q_sub (hg : MetricHere g p) (hh : MetricHere h p)
    (ho : JOrder k (g - h) p) (hz : z p = 0) : JOrder k (Q g - Q h) p := by
  cases k with
  | zero => exact JOrder.of_cd (hg.Q_tensor.cd.sub hh.Q_tensor.cd)
  | succ k =>
    exact (order_pack hg.smooth hh.smooth ho hz).map_sub_pos (Nat.succ_pos k)
      hh.smooth.pack.cd hh.pack_op.cd

theorem order_remainder (ha : Smooth g p) (hb : Smooth h p) (hc : MetricHere g' p)
    (hac : JOrder n (g - g') p) (hbc : JOrder n (h - g') p) (hn : 0 < n)
    (hab : JOrder k (g - h) p) (hz : z p = 0) :
    JOrder (n + k) (Q g - Q h - lin g' (g - h)) p := by
  refine ((order_pack ha hb hab hz).remainder (order_pack ha hc.smooth hac hz)
    (order_pack hb hc.smooth hbc hz) hn hc.smooth.pack.cd hc.pack_op.cd).congr ?_
  filter_upwards [ha.eventually, hb.eventually, hc.eventually] with q ha hb hc
  rw [Pi.sub_apply, lin_eq hc.pack_op, pack_sub ha hb]
  rfl

theorem Thick.Q_sub (hg : MetricHere g p) (hh : MetricHere h p)
    (ho : Thick k (g - h) p) : Thick k (Q g - Q h) p := by
  refine ⟨hg.Q_tensor.smooth.sub hh.Q_tensor.smooth, ?_⟩
  filter_upwards [hg.eventually, hh.eventually, ho.orders] with q hg hh h hz
  exact order_Q_sub hg hh (h hz) hz

theorem Thick.remainder (ha : MetricHere g p) (hb : MetricHere h p) (hc : MetricHere g' p)
    (hac : Thick n (g - g') p) (hbc : Thick n (h - g') p) (hn : 0 < n)
    (hab : Thick k (g - h) p) :
    Thick (n + k) (Q g - Q h - lin g' (g - h)) p := by
  refine ⟨(Q_sub ha hb hab).smooth.sub (hc.smooth_lin hab.smooth), ?_⟩
  filter_upwards [ha.smooth.eventually, hb.smooth.eventually, hc.eventually,
    hac.orders, hbc.orders, hab.orders] with q ha hb hc hac hbc hab hz
  exact order_remainder ha hb hc (hac hz) (hbc hz) hn (hab hz) hz

end Graph

/-! ### Vanishing through the wall -/

theorem order_of_interior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V 4 → F} (hp : rad (sp p) ≤ π / 2) (hf : ContDiffAt ℝ ∞ f p)
    (hz : ∀ᶠ q in 𝓝 p, rad (sp q) < π / 2 → f q = 0) : JOrder k f p := by
  refine JOrder.of_frequently hf (((frequently_interior hp).and_eventually
    (eventually_eventually_nhds.mpr hz)).mono fun q h => JOrder.zero.congr ?_)
  filter_upwards [h.2, continuous_radius.continuousAt.eventually (gt_mem_nhds h.1)]
    with q hz hq using hz hq

section Valid

variable [CoreAPI]

theorem order_valid (hp : rad (sp p) ≤ π / 2)
    (hg : ∀ᶠ q in 𝓝 p, rad (sp q) ≤ π / 2 → Valid 1 ∞ g q) : JOrder k (Q g) p := by
  have hm := CoreAPI.basic_metric (hg.self_of_nhds hp).toBasic
  exact order_of_interior hp hm.Q_tensor.cd
    (hg.mono fun _ h hp => CoreAPI.valid_Q (h hp.le) hp)

theorem thick_valid (hp : rad (sp p) ≤ π / 2)
    (hg : ∀ᶠ q in 𝓝 p, rad (sp q) ≤ π / 2 → Valid 1 ∞ g q) : Thick k (Q g) p := by
  have hm := CoreAPI.basic_metric (hg.self_of_nhds hp).toBasic
  refine Thick.of_wall hm.Q_tensor.smooth (hp.trans_lt (half_lt_self Real.pi_pos)) ?_
  exact (eventually_eventually_nhds.mpr hg).mono fun _ h hp => order_valid hp.le h

variable [Canvas.EmptyAPI]

theorem empty_metric (hp : rad (sp p) ≤ π / 2) : MetricHere emptyMetric p :=
  CoreAPI.basic_metric (Canvas.EmptyAPI.valid hp).toBasic

theorem order_empty (hp : rad (sp p) ≤ π / 2) : JOrder k (Q emptyMetric) p :=
  order_valid hp (Eventually.of_forall fun _ => Canvas.EmptyAPI.valid)

theorem thick_empty (hp : rad (sp p) ≤ π / 2) : Thick k (Q emptyMetric) p :=
  thick_valid hp (Eventually.of_forall fun _ => Canvas.EmptyAPI.valid)

theorem order_pencil (hp : rad (sp p) ≤ π / 2)
    (hh : ∀ᶠ q in 𝓝 p, rad (sp q) ≤ π / 2 → Pencil h q) : JOrder k (lin emptyMetric h) p := by
  have hs := CoreAPI.tensor_lin (empty_metric hp) (hh.self_of_nhds hp).toIsTensor
  exact order_of_interior hp hs.cd (hh.mono fun _ h hp => CoreAPI.lin_empty (h hp.le) hp)

end Valid

section Tends

variable {ι : Type*} {l : Filter ι}

theorem tends_pd {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → V m → F} {f₀ : V m → F} {x : V m} (ht : TendsCAt ∞ l f f₀ x) (j : Fin m) :
    TendsCAt ∞ l (fun i => pd j (f i)) (pd j f₀) x :=
  (ht.fderiv_right (by simp)).clm_apply contDiffAt_const.tendsCAt

variable [Canvas.API] {v : ι → Tensor}

theorem tends_jet (ht : TendsCAt ∞ l v g p) :
    TendsCAt ∞ l (fun i => jet (v i)) (jet g) p :=
  ht.prodMk ((TendsCAt.pi fun i => smooth_z.cd.tendsCAt.smul (tends_pd ht i)).prodMk
    (TendsCAt.pi fun i => TendsCAt.pi fun j =>
      (smooth_z.cd.pow 2).tendsCAt.smul (tends_pd (tends_pd ht j) i)))

theorem tends_pack (ht : TendsCAt ∞ l v g p) :
    TendsCAt ∞ l (fun i => pack (v i)) (pack g) p :=
  contDiffAt_id.tendsCAt.prodMk (tends_jet ht)

theorem tends_Q [CoreAPI] (ht : TendsCAt ∞ l v g p) (hd : (g p).det ≠ 0) :
    TendsCAt ∞ l (fun i => Q (v i)) (Q g) p := by
  have h := (tends_pack ht).andThen (CoreAPI.smooth_op p (jet g p) hd).cd.tendsCAt
  exact h

end Tends

end

open Filter Set Canvas
open scoped ContDiff Real Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open Ultra

variable {b : Budget} {A : Hy ℝ} {p : Hy (V 4)} {p₀ : V 4}

/-! ### Estimates for division -/

section Division

variable [Canvas.API] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {f : Hy (V 4 → F)}

omit [Canvas.API] in
private theorem sp_wall {p : V 4} (h : rad (sp p) = π / 2) : sp p ≠ 0 :=
  rad_pos_iff.mp (h.symm ▸ Real.pi_div_two_pos)

private theorem near_tap_arg (hp : Near (𝓝 p₀) p) (h₀ : rad (sp p₀) = π / 2)
    (t : Hy ℝ) (ht : Ev (t ∈ Icc (0 : ℝ) 1)) : Near (𝓝 (p₀, 0)) (p, t * z p) := by
  have hz := hp.map_nhds smooth_z.continuousAt
  rw [z_wall h₀] at hz
  refine hp.prodMk (Near.of_segment (Near.const 0) hz ?_)
  filter_upwards [ht] with i ht
  exact ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel .., by simp⟩

private theorem all_quot (hp : Near (𝓝 p₀) p) (h₀ : rad (sp p₀) = π / 2)
    (hf : ∀ t : Hy ℝ, Ev (t ∈ Icc (0 : ℝ) 1) → AllJetAt b A f (tap (p, t * z p)))
    (hw : Ev (Thick 1 f (tap (p, 0)))) : AllJetAt b A (Division.quot z f) p := by
  intro n
  obtain ⟨C, hC, -, hf'⟩ := jetAt_uniform b (· ∈ Icc (0 : ℝ) 1) (fun _ => n + 1)
    (fun _ => A) (fun _ => f) (fun t => tap (p, t * z p)) (fun t ht => hf t ht _)
  obtain ⟨D, hD, -, hq⟩ := jetAt_uniform b (· ∈ Icc (0 : ℝ) 1) (fun _ => n + 1)
    (fun _ => 1) (fun _ => tap) (fun t => (p, t * z p)) (fun t ht =>
      AllJetAt.of_near (cd_tap (sp_wall h₀) (by simp)) (near_tap_arg hp h₀ t ht) _)
  simp only [abs_one, mul_one] at hq
  have hz := (AllJetAt.of_near (b := b) smooth_z.cd hp n).bound
  have ha : |A| ≲[b] A := .abs .rfl
  have hc : (n.factorial : ℝ) * ((n+1).factorial * (C * |A|) * max 1 D ^ (n+1))
      * max 1 (jnorm n z p) ^ n ≲[b] A := by
    simpa only [one_pow, one_mul, mul_one] using ((Budget.Bound.const n.factorial).mul
      (((Budget.Bound.const (n+1).factorial).mul (hC.mul ha)).mul
        (((Budget.Bound.const 1).max hD).pow (n+1)))).mul (((Budget.Bound.const 1).max hz).pow n)
  have hr : Ev (rad (sp p) < π) :=
    hp.ev (continuous_radius.continuousAt.eventually
      (gt_mem_nhds (lt_of_eq_of_lt h₀ (half_lt_self Real.pi_pos))))
  have hn : Ev (fderiv ℝ z p ≠ 0) :=
    hp.ev (smooth_z.fderiv.continuousAt.eventually_ne (z_regular (z_wall h₀)))
  have hs := hp.ev (continuous_sp.continuousAt.eventually_ne (sp_wall h₀))
  apply JetAt.of_bound hc
  filter_upwards [hf', hq, hr, hn, hs, hw] with i hf hq hr hn hs hw
  exact Division.jnorm_quot_of_section (smooth_z.cd_nat _) hn
    ((continuous_radius.continuousAt.eventually (gt_mem_nhds hr)).mono
      fun _ h => tap_z (le_of_lt h))
    ((continuous_sp.continuousAt.eventually_ne hs).mono
      fun _ h => z_wall (tap_wall h))
    hw.vals hq hf

variable {k : ℕ}

/-- At the wall itself the input bound is only required at that point. -/
theorem all_peel_wall (hp : Near (𝓝 p₀) p) (hw : Ev (rad (sp p) = π / 2))
    (hs : Ev (Thick k f p)) (hf : AllJetAt b A f p) :
    AllJetAt b A (peel k f) p := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih =>
    have h₀ := (hp.map_nhds continuous_radius.continuousAt).eq_of_const hw
    have e : Ev (tap (p, 0) = p) := by
      filter_upwards [hw] with i h
      have := tap_z (le_trans h.le (half_le_self Real.pi_pos.le))
      rwa [z_wall h] at this
    refine ih (f := Division.quot z f) ?_ (all_quot hp h₀ ?_ ?_)
    · filter_upwards [hs] with i h using h.quot
    · intro t _
      apply hf.congr_point
      filter_upwards [hw, e] with i h e
      rw [z_wall h, mul_zero, e]
    · filter_upwards [hs, e] with i h e
      rw [e]
      exact h.of_le (by omega)

omit [CompleteSpace F] in
/-- In or near the interior the ordinary quotient suffices away from
the wall (even without any divisibility hypothesis). -/
theorem all_peel_away (hp : Near (𝓝 p₀) p) (hz : z p₀ ≠ 0) (hf : AllJetAt b A f p) :
    AllJetAt b A (peel k f) p := by
  have h := (AllJetAt.of_near ((smooth_z.cd.pow k).inv (pow_ne_zero _ hz)) hp).smul hf
  simp only [one_mul] at h
  apply h.congr
  filter_upwards [hp.ev (smooth_z.continuousAt.eventually_ne hz)] with i h
  filter_upwards [smooth_z.continuousAt.eventually_ne h] with q h
  rw [Pi.inv_apply, ← peel_ne (k := k) (f := f) h, inv_smul_smul₀ (pow_ne_zero _ h)]

/-- Approaching the wall from the interior, it suffices to assume
bounds at nearby points (same time). -/
theorem all_peel_collar (hp : Near (𝓝 p₀) p) (h₀ : rad (sp p₀) = π / 2)
    (hr : Ev (rad (sp p) ≤ π / 2))
    (hf : ∀ q : Hy (V 4), Near (𝓝 p₀) q → Ev (q 0 = p 0 ∧ rad (sp q) ≤ π / 2) →
      Ev (Thick k f q) ∧ AllJetAt b A f q) :
    AllJetAt b A (peel k f) p := by
  induction k generalizing f with
  | zero => exact (hf p hp (by filter_upwards [hr] with i h using ⟨rfl, h⟩)).2
  | succ k ih =>
    refine ih (f := Division.quot z f) ?_
    intro q hq hr
    constructor
    · filter_upwards [(hf q hq hr).1] with i h using h.quot
    have hall (t : Hy ℝ) (ht : Ev (t ∈ Icc (0 : ℝ) 1)) :
        Ev (Thick (k + 1) f (tap (q, t * z q))) ∧ AllJetAt b A f (tap (q, t * z q)) := by
      have hs := sp_wall h₀
      refine hf _ ?_ ?_
      · have := (near_tap_arg hq h₀ t ht).map_nhds (cd_tap hs (by simp)).continuousAt
        have e := tap_z (le_trans h₀.le (half_le_self Real.pi_pos.le))
        rw [z_wall h₀] at e
        rwa [e] at this
      · filter_upwards [hq.ev (continuous_sp.continuousAt.eventually_ne hs), ht, hr]
          with i hs ht hr
        rw [tap_time, tap_rad hs, Real.arccos_le_pi_div_two]
        refine ⟨hr.1, mul_nonneg ht.1 ?_⟩
        rcases lt_or_eq_of_le hr.2 with h | h
        · exact (z_pos h).le
        · exact (z_wall h).ge
    refine all_quot hq h₀ (fun t ht => (hall t ht).2) ?_
    have := (hall 0 (.of_forall ⟨le_rfl, zero_le_one⟩)).1
    filter_upwards [this] with i h
    rw [zero_mul] at h
    exact h.of_le (by omega)

end Division

section Pack

variable [Canvas.API] {g h : Hy Tensor}

theorem all_jet (hp : Near (𝓝 p₀) p) (hg : AllJetAt b A g p) :
    AllJetAt b A (jet g) p := by
  refine hg.prodMk ((AllJetAt.pi fun i => ?_).prodMk
    (AllJetAt.pi fun i => AllJetAt.pi fun j => ?_))
  · simpa only [one_mul] using! (AllJetAt.of_near smooth_z.cd hp).smul (hg.pd i)
  · simpa only [one_mul] using! (AllJetAt.of_near (smooth_z.cd.pow 2) hp).smul ((hg.pd j).pd i)

theorem all_pack (hp : Near (𝓝 p₀) p) (hg : AllJetAt b 1 g p) :
    AllJetAt b 1 (pack g) p :=
  (AllJetAt.of_near contDiffAt_id hp).prodMk (all_jet hp hg)

theorem all_pack_sub (hp : Near (𝓝 p₀) p) (hg : Ev (Smooth g p)) (hh : Ev (Smooth h p))
    (hgh : AllJetAt b A (g - h) p) :
    AllJetAt b A (pack g - pack h) p := by
  refine (AllJetAt.zero.prodMk (all_jet hp hgh)).congr ?_
  filter_upwards [hg, hh] with i hg hh
  filter_upwards [hg.eventually, hh.eventually] with q hg hh using pack_sub hg hh

variable {u : V 4 × J}

theorem near_pack_wall {g₀ : Tensor} (hg₀ : Smooth g₀ p₀)
    (hp : Near (𝓝 p₀) p) (hz : Ev (z p = 0)) (he : Ev (g p = g₀ p)) :
    Near (𝓝 (pack g₀ p₀)) (pack g p) := by
  refine (hp.map_nhds hg₀.pack.continuousAt).congr ?_
  filter_upwards [hz, he] with i hz he
  simp only [pack, jet, hz, he, pow_two, mul_zero, zero_smul]

variable [CoreAPI]

theorem all_Q (hp : Near (𝓝 p₀) p) (hg : AllJetAt b 1 g p)
    (hgp : Near (𝓝 u) (pack g p)) (hu : u.2.1.det ≠ 0) :
    AllJetAt b 1 (Q g) p := by
  have ho := CoreAPI.smooth_op u.1 u.2 hu
  have h := (all_pack hp hg).comp_left (AllJetAt.of_near ho.cd hgp)
  exact h

theorem all_Q_sub (hp : Near (𝓝 p₀) p)
    (hgs : Ev (Smooth g p)) (hhs : Ev (Smooth h p))
    (hg : AllJetAt b 1 g p) (hh : AllJetAt b 1 h p)
    (hgh : AllJetAt b A (g - h) p) (hgp : Near (𝓝 u) (pack g p))
    (hhp : Near (𝓝 u) (pack h p)) (hu : u.2.1.det ≠ 0) :
    AllJetAt b A (Q g - Q h) p := by
  have ho := CoreAPI.smooth_op u.1 u.2 hu
  have h := AllJetAt.comp_sub_of_near (f := pack g) (g := pack h)
    (all_pack_sub hp hgs hhs hgh) (all_pack hp hg) (all_pack hp hh) ho.cd hgp hhp
  exact h

end Pack

/-! ### Comparing with a standard jet -/

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : Hy (E → F)} {f₀ : E → F} {x : Hy E} {x₀ : E}

/-- All standard orders of the jet are near the given standard jet. -/
def MatchJet (f : Hy (E → F)) (f₀ : E → F) (x : Hy E) (x₀ : E) : Prop :=
  ∀ n, NearJet n f f₀ x x₀

namespace MatchJet

theorem point (h : MatchJet f f₀ x x₀) : Near (𝓝 x₀) x := (h 0).point

theorem near (h : MatchJet f f₀ x x₀) : Near (𝓝 (f₀ x₀)) (f x) := (h 0).near

theorem all (h : MatchJet f f₀ x x₀) : AllJetAt b 1 f x := by
  intro n
  obtain ⟨C, -, hC⟩ := (h n).jnorm.bounded
  refine ⟨(h n).cd, .trans (.of_abs_le ?_) (.const C)⟩
  filter_upwards [hC] with i hC using hC.le.trans (le_abs_self _)

theorem standard (hx : Near (𝓝 x₀) x) (hf : ContDiffAt ℝ ∞ f₀ x₀) :
    MatchJet f₀ f₀ x x₀ :=
  fun n => (NearJet.id hx).post (contDiffAt_infty.mp hf n)

theorem trans (h : MatchJet f f₀ x x₀) (ha : A ≺[b] 1) (hd : AllJetAt b A (g - f) x) :
    MatchJet g f₀ x x₀ := by
  intro n
  refine (h n).trans ?_ (near_zero_iff.mpr (Budget.StrictBound.strict (b := b)
    (fun hh => ha (hh.trans (hd n).bound))))
  filter_upwards [(h n).cd, (hd n).cd] with i hf hd
  simpa only [Pi.sub_apply, sub_add_cancel] using hd.add hf

theorem of_sub (hx : Near (𝓝 x₀) x) (hf : ContDiffAt ℝ ∞ f₀ x₀)
    (ha : A ≺[b] 1) (hd : AllJetAt b A (g - f₀) x) :
    MatchJet g f₀ x x₀ :=
  (standard hx hf).trans ha hd

end MatchJet

/-! ### Comparing two fields with common standard limit -/

/-- A pair of fields near a common standard jet, with
bounds on the difference. -/
structure Couple (b : Budget) (A : Hy ℝ) (f g : Hy (E → F)) (f₀ : E → F)
    (x : Hy E) (x₀ : E) : Prop where
  left : MatchJet f f₀ x x₀
  right : MatchJet g f₀ x x₀
  cost : AllJetAt b A (f - g) x

namespace Couple

theorem same (h : MatchJet f f₀ x x₀) : Couple b A f f f₀ x x₀ :=
  ⟨h, h, by simp only [sub_self]; exact AllJetAt.zero⟩

theorem standard (hx : Near (𝓝 x₀) x) (hf : ContDiffAt ℝ ∞ f₀ x₀) :
    Couple b A f₀ f₀ f₀ x x₀ :=
  same (.standard hx hf)

theorem mk' (hr : MatchJet g f₀ x x₀) (ha : A ≺[b] 1) (hd : AllJetAt b A (f - g) x) :
    Couple b A f g f₀ x x₀ :=
  ⟨hr.trans ha hd, hr, hd⟩

theorem of_sub (hx : Near (𝓝 x₀) x) (hf : ContDiffAt ℝ ∞ f₀ x₀) (ha : A ≺[b] 1)
    (hd : AllJetAt b A (f - f₀) x) :
    Couple b A f f₀ f₀ x x₀ :=
  mk' (.standard hx hf) ha hd

theorem symm (h : Couple b A f g f₀ x x₀) : Couple b A g f f₀ x x₀ :=
  ⟨h.right, h.left, by
    simpa only [Pi.sub_apply, neg_sub] using! h.cost.neg⟩

theorem mono {B : Hy ℝ} (h : Couple b A f g f₀ x x₀) (ha : A ≲[b] B) :
    Couple b B f g f₀ x x₀ :=
  ⟨h.left, h.right, h.cost.mono ha⟩

theorem congr {v w : Hy (E → F)} {v₀ : E → F} (h : Couple b A f g f₀ x x₀)
    (hl : Ev (f =ᶠ[𝓝 x] v)) (hr : Ev (g =ᶠ[𝓝 x] w)) (hs : f₀ =ᶠ[𝓝 x₀] v₀) :
    Couple b A v w v₀ x x₀ := by
  refine ⟨(fun n => (h.left n).congr hl hs), (fun n => (h.right n).congr hr hs),
    h.cost.congr ?_⟩
  filter_upwards [hl, hr] with i hl hr using (hl.sub hr).symm

theorem prodMk {v w : Hy (E → G)} {v₀ : E → G} (h : Couple b A f g f₀ x x₀)
    (h' : Couple b A v w v₀ x x₀) :
    Couple b A (fun y => (f y, v y)) (fun y => (g y, w y)) (fun y => (f₀ y, v₀ y)) x x₀ :=
  ⟨(fun n => (h.left n).prodMk (h'.left n)), (fun n => (h.right n).prodMk (h'.right n)),
    h.cost.prodMk h'.cost⟩

theorem post [CompleteSpace G] {v : F → G} (h : Couple b A f g f₀ x x₀)
    (hv : ContDiffAt ℝ ∞ v (f₀ x₀)) :
    Couple b A (fun y => v (f y)) (fun y => v (g y)) (fun y => v (f₀ y)) x x₀ :=
  ⟨(fun n => (h.left n).post (contDiffAt_infty.mp hv n)),
    (fun n => (h.right n).post (contDiffAt_infty.mp hv n)),
    AllJetAt.comp_sub_of_near (f := f) (g := g) h.cost h.left.all h.right.all hv
      h.left.near h.right.near⟩

theorem pre {v : Hy (G → E)} {v₀ : G → E} {y : Hy G} {y₀ : G}
    (h : Couple b A f g f₀ (v y) (v₀ y₀)) (hv : MatchJet v v₀ y y₀) :
    Couple b A (fun z => f (v z)) (fun z => g (v z)) (fun z => f₀ (v₀ z)) y y₀ :=
  ⟨(fun n => (hv n).andThen (h.left n)), (fun n => (hv n).andThen (h.right n)),
    hv.all.comp_left h.cost⟩

theorem fst {v w : Hy (E → F × G)} {v₀ : E → F × G} (h : Couple b A v w v₀ x x₀) :
    Couple b A (fun y => (v y).1) (fun y => (w y).1) (fun y => (v₀ y).1) x x₀ :=
  ⟨(fun n => (h.left n).fst), (fun n => (h.right n).fst), h.cost.fst⟩

theorem snd {v w : Hy (E → F × G)} {v₀ : E → F × G} (h : Couple b A v w v₀ x x₀) :
    Couple b A (fun y => (v y).2) (fun y => (w y).2) (fun y => (v₀ y).2) x x₀ :=
  ⟨(fun n => (h.left n).snd), (fun n => (h.right n).snd), h.cost.snd⟩

theorem pi {ι : Type} [Fintype ι] {v w : Hy (E → ι → F)} {v₀ : E → ι → F}
    (hx : Near (𝓝 x₀) x)
    (h : ∀ i, Couple b A (fun y => v y i) (fun y => w y i) (fun y => v₀ y i) x x₀) :
    Couple b A v w v₀ x x₀ :=
  ⟨(fun n => NearJet.pi hx (fun i => (h i).left n)),
    (fun n => NearJet.pi hx (fun i => (h i).right n)),
    AllJetAt.pi (fun i => (h i).cost)⟩

protected theorem fderiv (h : Couple b A f g f₀ x x₀) :
    Couple b A (fderiv ℝ f) (fderiv ℝ g) (fderiv ℝ f₀) x x₀ := by
  refine ⟨(fun n => (h.left (n+1)).fderiv_right le_rfl),
    (fun n => (h.right (n+1)).fderiv_right le_rfl), h.cost.fderiv.congr ?_⟩
  filter_upwards [(h.left 1).cd, (h.right 1).cd] with i hf hg
  filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hf hg
  exact (fderiv_sub (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))).symm

protected theorem pd {n : ℕ} {v w : Hy (V n → F)} {v₀ : V n → F} {p : Hy (V n)} {p₀ : V n}
    [CompleteSpace F] (h : Couple b A v w v₀ p p₀) (i : Fin n) :
    Couple b A (pd i v) (pd i w) (pd i v₀) p p₀ := by
  have := h.fderiv.post (contDiffAt_id.clm_apply (contDiffAt_const (c := Pi.single i 1)))
  exact this

theorem add [CompleteSpace F] {v w : Hy (E → F)} {v₀ : E → F} (h : Couple b A f g f₀ x x₀)
    (h' : Couple b A v w v₀ x x₀) :
    Couple b A (f + v) (g + w) (f₀ + v₀) x x₀ :=
  (h.prodMk h').post (contDiffAt_fst.add contDiffAt_snd)

theorem sub [CompleteSpace F] {v w : Hy (E → F)} {v₀ : E → F} (h : Couple b A f g f₀ x x₀)
    (h' : Couple b A v w v₀ x x₀) :
    Couple b A (f - v) (g - w) (f₀ - v₀) x x₀ :=
  (h.prodMk h').post (contDiffAt_fst.sub contDiffAt_snd)

theorem smul [CompleteSpace F] {v w : Hy (E → ℝ)} {v₀ : E → ℝ}
    (hv : Couple b A v w v₀ x x₀) (h : Couple b A f g f₀ x x₀) :
    Couple b A (fun y => v y • f y) (fun y => w y • g y) (fun y => v₀ y • f₀ y) x x₀ :=
  (hv.prodMk h).post (contDiffAt_fst.smul contDiffAt_snd)

variable [Canvas.API] {u v : Hy Tensor} {u₀ : Tensor}

protected theorem jet (h : Couple b A u v u₀ p p₀) :
    Couple b A (jet u) (jet v) (jet u₀) p p₀ := by
  have hp := h.left.point
  exact h.prodMk
    ((pi hp fun i => (standard hp smooth_z.cd).smul (h.pd i)).prodMk
      (pi hp fun i => pi hp fun j =>
        (standard hp (smooth_z.cd.pow 2)).smul ((h.pd j).pd i)))

protected theorem pack (h : Couple b A u v u₀ p p₀) :
    Couple b A (pack u) (pack v) (pack u₀) p p₀ :=
  (standard h.left.point contDiffAt_id).prodMk h.jet

protected theorem Q [CoreAPI] (h : Couple b A u v u₀ p p₀) (hd : (u₀ p₀).det ≠ 0) :
    Couple b A (Q u) (Q v) (Q u₀) p p₀ := by
  have := h.pack.post (CoreAPI.smooth_op p₀ (WC.jet u₀ p₀) hd).cd
  exact this

end Couple

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC
