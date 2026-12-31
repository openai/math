module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Passive.EntropySetupAndLabelEquation
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Viscous
public import OAI.Analysis.Calculus.JetBounds.Special
public import OAI.Analysis.Calculus.JetBounds.Taylor
public import OAI.Analysis.Calculus.JetBounds.Basic
public import OAI.Analysis.Fourier.RectangularTorus.Periodize
public import Mathlib.Analysis.Calculus.LocalExtr.Basic


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped ContDiff Real

namespace VorticityPreparation.LocalizedVorticity.Passive.Trial
open scoped FastVector

variable (p : Trial)
local notation "q" => p.q
local notation "M" => p.M
local notation "I" => Icc p.a p.b
local notation "VF" => R3 → C3
local notation "L" => p.L

/-! ## Short time vs smoothing -/
section

/-- Consequence of the smoothing estimates; for application after
returning to physical coordinates. -/
def ShortOrSmooth : Prop :=
  ∀ ⦃u v : ℝ → VF⦄, p.Journey u v →
    (∀ t ∈ I, ∀ x, ‖u t x‖ ≤ 1) →
    (∀ x, ‖u p.a x‖ ≤ 1 - q / 4) →
    (∀ t ∈ Ioo p.a p.b, ∀ x,
      ‖v t x - p.nu t • coordLaplacian (u t) x‖ ≤
        M ^ 54 * max (transient (t - p.a)) ‖fderiv ℝ (u t) x‖) →
    ∀ t ∈ I,
      (t - p.a < 1 / p.K ∧ ∀ x, ‖u t x‖ < 1) ∨
      ∀ x, ‖fderiv ℝ (u t) x‖ ≤ M ^ 400

private theorem near :
    Chamber.Near p.nu I (1 / p.V ^ 2) (2 * q ^ 4) := by
  refine ⟨p.brc_nu.cont, by pay, by pay, by pay, fun t _ => ?_⟩
  change ‖p.c t / p.V ^ 2 - Complex.ofReal (1 / p.V ^ 2)‖ ≤ _
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, ← sub_div]
  pay [p.setup.viscosity t]

private theorem bc_grad {u : VF} (hu : SpatiallyPeriodic 2 L u) (x) :
    ‖fderiv ℝ u x‖ ≤ bcNorm 1 u := by
  have h := (hu.of_le (by decide)).jetOn (k := 1) p.setup.L_pos x trivial
  simpa using h.fderiv_le zero_lt_one le_rfl

private theorem bc_small {u : VF} {B} (hu : SpatiallyPeriodic 2 L u) (hi : ∀ x, ‖u x‖ ≤ B) :
    0 ≤ bcNorm 0 u ∧ bcNorm 0 u ≤ B := by
  have h := (hu.of_le (by decide)).jetOn (k := 0) p.setup.L_pos
  refine ⟨(h 0 trivial).nonneg, JetBoundOn.sup_le (fun x hx => ?_) univ_nonempty⟩
  exact ⟨(h x hx).smooth, by simpa using hi x⟩

private theorem strict {A e r : ℝ}
    (hA : 0 ≤ A ∧ A ≤ 1 - q / 4) (he : 0 ≤ e) (he' : e < q / 8)
    (hr : r < q / 8) :
    (1 + e) * A + r < 1 := by
  rw [add_mul, one_mul, add_assoc]
  refine (add_lt_add_of_le_of_lt hA.2 (?_ : e * A + r < q / 4)).trans_eq (sub_add_cancel ..)
  have : A ≤ 1 := hA.2.trans (sub_le_self _ (by pay))
  pay

private theorem cost {A b d t} (ht : t ∈ Ioo p.a p.b)
    (hd : 0 ≤ d) (hb : d ≤ b)
    (h : A ≤ M ^ 54 * max (transient (t - p.a)) d) :
    A ≤ M ^ 64 * b + M ^ 4 * (M ^ 64) ^ 2 * 1 / √(min 1 (t - p.a)) := by
  unfold transient at h
  pay [h, hd, hb, sub_pos.mpr ht.1, p.dt_le ht.2.le]

private theorem heat_rewrite {u v : ℝ → VF} (hu : p.Journey u v) :
    let r := fun t x => v t x - p.nu t • coordLaplacian (u t) x
    CxRPer 0 L r I ∧
    HasDtR u (fun t x => p.nu t • coordLaplacian (u t) x + r t x) I := by
  have hL := p.setup.L_pos
  have h := hu.reg.cxRPer hL isCompact_Icc
  constructor
  · exact hu.vel.sub ((h.lin hL (.coordLaplacian ℝ) (by decide)).smul_time p.brc_nu hL) hL
  · simpa using hu.dt

theorem shortOrSmooth [Chamber.SmoothCore] :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ s : Trial, s.q ≤ q₀ → s.ShortOrSmooth := by
  obtain ⟨C, hC, h⟩ := Chamber.gradient_estimate (𝕜 := ℂ) (E := C3)
  refine ⟨C⁻¹, by pay [hC], fun s hq u v hu hb hi herr => ?_⟩
  obtain ⟨hr, he⟩ := s.heat_rewrite hu
  obtain ⟨hgrad, hnorm⟩ := (h (K := s.M ^ 4) (D := s.M ^ 64)
    (by pay []) (by pay []) zero_le_one s.setup.L_pos s.ab s.near (by pay [])
    hu.reg hr he hb).1 (fun t ht x => s.cost ht (norm_nonneg _)
      (s.bc_grad (hu.reg.slice _ (Ioo_subset_Icc_self ht)) x) (herr t ht x))
  intro t ht
  rcases lt_or_ge (t - s.a) ((s.M ^ 512)⁻¹) with ht' | ht'
  · have hbc := s.bc_small (hu.reg.slice _ (left_mem_Icc.mpr s.ab)) hi
    exact .inl ⟨by pay [ht'], fun x => (hnorm t ht x).trans_lt
      (s.strict hbc (by pay [hC]) (by pay [hq, hC])
        (by pay [hq, hC, ht', sub_nonneg.mpr ht.1]))⟩
  · right
    intro x
    have ha := hgrad t ⟨sub_pos.mp (by pay [ht']), ht.2⟩
    exact (s.bc_grad (hu.reg.slice _ ht) x).trans (ha.trans (by pay [hq, hC, ht']))

/-! ## Returning to physical coordinates -/

/-- Pure composition, so components unchanged. -/
def phys (t : ℝ) (w : VF) := w ∘ p.F.symm t

theorem d_phys (t i) {w : VF} (dw : Differentiable ℝ w) :
    p.phys t (p.D t i w) =
    fun y => p.V⁻¹ • partialDeriv i (p.phys t w) y := by
  funext y
  simp only [phys, Function.comp_apply, D, advect_eq_fderiv,
    Y, noise, p.F.apply_symm_apply, partialDeriv]
  rw [fderiv_comp y (dw _) ((p.F.symm.smooth_at t).differentiable (by simp) y),
    smul_apply, map_smul]
  rfl

theorem lap_phys (t) {w : VF} (hw : ContDiff ℝ 2 w) (y) :
    p.nu t • coordLaplacian (p.phys t w) y =
      p.c t • (∑ i, p.D t i (p.D t i w) (p.F.symm t y)) := by
  rw [← lap_scale]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ContDiff ℝ 1 (p.D t i w) :=
    contDiff_advect (p.per_Y 1 (nat_le_infty 1) t i).smooth hw le_rfl
  change _ = p.phys t (p.D t i (p.D t i w)) y
  rw [d_phys _ t i (h.differentiable one_ne_zero),
    d_phys _ t i (hw.differentiable (by decide))]
  simp only [partialDeriv_const_smul]

variable {t : ℝ}

theorem grad_phys (ht : t ∈ I) {w : VF} (hw : ContDiff ℝ 2 w) (y) :
    ‖fderiv ℝ w (p.F.symm t y)‖ ≤ ‖fderiv ℝ (p.phys t w) y‖ * p.K := by
  have h : Differentiable ℝ (p.phys t w) :=
    (hw.differentiable (by decide)).comp ((p.F.symm.smooth_at t).differentiable (by simp))
  conv_lhs => rw [show w = p.phys t w ∘ p.F t by funext; simp [phys]]
  rw [fderiv_comp _ (h _) ((p.F.smooth_at t).differentiable (by simp) _), p.F.apply_symm_apply]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul_of_nonneg_left (p.setup.frame.stretch t ht _) (norm_nonneg _))

def phys' (t) (w w' : VF) :=
  p.phys t w' - advect (p.F.velocity t) (p.phys t w)

theorem phys_journey {w w'} (h : p.Journey w w') :
    p.Journey (fun t => p.phys t (w t)) (fun t => p.phys' t (w t) (w' t)) := by
  have hF := p.setup.periodic
  have hL := p.setup.L_pos
  have hφ := CxPer.compMotion h.reg hF.symm (nat_le_infty 2)
  refine ⟨hφ, ?_, HasDtR.compMotion_symm h.dt (h.reg.toSpatialContDiffOn.of_le (by decide)) p.F⟩
  exact (CxRPer.compMotion h.vel hF.symm (nat_le_infty 0) hL isCompact_Icc).sub
    ((hF.cxPer_velocity.bil hφ hL .advect (nat_le_infty 0) (by decide)).cxRPer hL isCompact_Icc)
    hL

variable {p}

/-- Smoothing alternative back in label coordinates. -/
theorem ShortOrSmooth.label (h : p.ShortOrSmooth)
    {w w' : ℝ → VF} (hw : p.Journey w w')
    (hb : ∀ t ∈ I, ∀ x, ‖w t x‖ ≤ 1)
    (hi : ∀ x, ‖w p.a x‖ ≤ 1 - q / 4)
    (herr : ∀ t ∈ Ioo p.a p.b, ∀ x,
      ‖w' t x - p.c t • (∑ i, p.D t i (p.D t i (w t)) x)‖ ≤
        M ^ 48 * max (transient (t - p.a)) ‖fderiv ℝ (w t) x‖)
    (ht : t ∈ I) :
    (t - p.a < 1 / p.K ∧ ∀ x, ‖w t x‖ < 1) ∨
    ∀ x, ‖fderiv ℝ (w t) x‖ ≤ M ^ 512 := by
  have hr (s) (hs : s ∈ I) := (hw.reg.slice _ hs).smooth
  refine Or.imp ?_ ?_ (h (p.phys_journey hw) (fun s hs _ => hb s hs _) (fun _ => hi _) ?_ t ht)
  · rintro ⟨hshort, hn⟩
    refine ⟨hshort, fun x => ?_⟩
    simpa [phys] using hn (p.F t x)
  · intro hg x
    have hle := p.grad_phys ht (hr _ ht) (p.F t x)
    rw [p.F.symm_apply_apply] at hle
    pay [hle, hg (p.F t x)]
  · intro s hs y
    have hs' := Ioo_subset_Icc_self hs
    rw [phys', Pi.sub_apply, sub_right_comm, advect_eq_fderiv, p.lap_phys s (hr _ hs')]
    rw [show p.phys s (w' s) y = w' s _ by rfl]
    pay [herr s hs (p.F.symm s y), p.grad_phys hs' (hr _ hs') y, p.transient_one hs,
      p.setup.frame.speed _ hs' y]

/-! ## Weighted propagation -/

variable {μ : R3 → ℝ} {z : ℝ → ℝ} {f f' : ℝ → VF}

/-- Strict weighted maximum principle upon normalizing by the target. -/
private theorem strict_improvement (hs : p.ShortOrSmooth)
    (wt : p.Weight μ z) (hf : p.Journey f f')
    (hr : ∀ t ∈ Ioo p.a p.b, p.Residual μ 1 t (f t) (f' t))
    (hi : ∀ x, ‖μ x • f p.a x‖ ≤ 1 - q / 4)
    (hb : ∀ t ∈ I, ∀ x, ‖μ x • f t x‖ ≤ 1)
    (ht : t ∈ I) :
    (∀ x, ‖μ x • f t x‖ < 1) ∧
    (1 / p.K ≤ t - p.a → ∀ x, ‖fderiv ℝ (fun y => μ y • f t y) x‖ ≤ M ^ 512) := by
  rcases hs.label (hf.weight wt.reg) hb hi
    (fun s hu x => p.defect hu wt (hf.reg.slice _ (Ioo_subset_Icc_self hu)) (hr s hu)
      (hb _ (Ioo_subset_Icc_self hu) x) (le_max_left ..) (le_max_right ..)) ht with
    ⟨hlt, hn⟩ | hg
  · exact ⟨hn, fun hle => False.elim (hlt.not_ge hle)⟩

  refine ⟨fun x => p.no_spike (p.per_Y 1 (nat_le_infty 1)) p.sol_Y
    wt.budget wt.reg wt.pos wt.calm hf (.const 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
    ?_ (fun _ _ _ => .inl fun _ => advect_const ..) (fun x _ => hi x) ht
    (fun y _ => (hg y).trans (by pay [])) (fun _ _ => rfl), fun _ => hg⟩
  intro s hu
  have hu' := Ioo_subset_Icc_self hu
  refine Flux.weaken (p.flux hu (wt.transient_le s hu) wt.pos zero_le_one
    (fun x _ => ?_) ?_ ?_ (hf.reg.slice s hu') (hr s hu)) (wt.budget.one_le s hu) (by pay [])
  all_goals rw [mul_one]
  · exact p.setup.frame.flat _ hu' x
  · exact p.setup.viscosity _
  · exact p.setup.drift

theorem Weight.scale (wt : p.Weight μ z) {c : ℝ} (hc : 0 < c) :
    p.Weight (fun x => c * μ x) z where
  budget := wt.budget
  transient_le := wt.transient_le
  reg := wt.reg.smul c
  pos _ := mul_pos hc (wt.pos _)
  crude x := ((wt.crude x).const_smul c).weaken (by pay [hc, wt.pos x])
  calm s hs i x := by
    change |advect _ (fun x => c • μ x) x| ≤ _
    rw [advect_const_smul_right, smul_eq_mul, abs_mul]
    pay [hc, wt.pos x, wt.budget.one_le s hs, wt.calm s hs i x]

private theorem peak (hf : p.Journey f f') :
    ∃ s ∈ I, ∃ x, ∀ t ∈ I, ∀ y, ‖f t y‖ ≤ ‖f s x‖ := by
  have hL := p.setup.L_pos
  obtain ⟨⟨s, x⟩, hs, h⟩ :=
    (isCompact_Icc.prod (isCompact_closure_perBox L)).exists_isMaxOn
      ⟨(p.a, 0), left_mem_Icc.mpr p.ab, subset_closure (zero_mem_perBox hL)⟩
      (hf.reg.continuousOn.norm.mono (prod_mono (Subset.refl I) (subset_univ _)))
  refine ⟨s, hs.1, x, fun t ht y => ?_⟩
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL y
  rw [← (hf.reg.per _ ht).perShift y k]
  exact h (a := (t, y + perShift L k)) ⟨ht, subset_closure hk⟩

private theorem slack : 0 ≤ 1 - q / 4 ∧ 1 ≤ (1 + q) * (1 - q / 4) := by
  refine ⟨sub_nonneg.mpr (by pay), ?_⟩
  rw [mul_sub, mul_one]
  exact le_sub_iff_add_le.mpr (add_le_add le_rfl (by pay))

/-- **Weighted propagation**. Costs only 1+q on the input, allows also a
small source. Tested jointly with arbitrary weights, so in particular with
exponential walls. -/
theorem ShortOrSmooth.propagate (hs : p.ShortOrSmooth)
    (wt : p.Weight μ z) (hf : p.Journey f f') {A : ℝ}
    (hi : ∀ x, (1 + q) * (μ x * ‖f p.a x‖) ≤ A)
    (hr : ∀ t ∈ Ioo p.a p.b, ∀ x,
      μ x * ‖f' t x - p.op t (f t) x‖ ≤ q ^ 4 * A * transient (t - p.a)) :
    ∀ t ∈ I, ∀ x, μ x * ‖f t x‖ ≤ A := by
  -- Normalize the weight by an actual peak. If it is too high, all
  -- the hypotheses close strictly at that peak, impossible.
  obtain ⟨s, hst, y, hy⟩ := peak (hf.weight wt.reg)
  let B := ‖μ y • f s y‖
  suffices hb : B ≤ A by
    intro t ht x
    pay [hy t ht x, hb, wt.pos x]

  by_contra! hlt
  have hA : 0 ≤ A := by pay [hi y, wt.pos y]
  have hB : 0 < B := hA.trans_lt hlt
  have : ‖(B⁻¹ * μ y) • f s y‖ < 1 := by
    refine (strict_improvement hs (wt.scale (inv_pos.mpr hB)) hf ?_ ?_ ?_ hst).1 y
    · intro t ht x
      pay [hr t ht x, p.transient_one ht, hlt, hB, hA, wt.pos x]
    · intro x
      pay [hi x, wt.pos x, hlt, hB, slack (p := p)]
    · intro t ht x
      pay [hy t ht x, hB, wt.pos x]
  pay [this, hB, wt.pos y]

variable {w : ℝ → VF}

theorem residual_op {δ : ℝ} (hδ : 0 ≤ δ)
    (ht : t ∈ Ioo p.a p.b) (u) :
    p.Residual μ δ t u (p.op t u) := by
  intro
  rw [sub_self, norm_zero, mul_zero]
  pay [p.transient_one ht, hδ]

theorem ShortOrSmooth.control (hs : p.ShortOrSmooth)
    (wt : p.Weight μ z) (hw : p.TruePath w) {A : ℝ}
    (hi : ∀ x, (1 + q) * (μ x * ‖w p.a x‖) ≤ A) :
    ∀ t ∈ I, ∀ x, μ x * ‖w t x‖ ≤ A :=
  hs.propagate wt hw.journey hi fun _ ht x =>
    residual_op (by pay [hi x, wt.pos x]) ht _ x

theorem ShortOrSmooth.finish (hs : p.ShortOrSmooth)
    (wt : p.Weight μ z) (hw : p.TruePath w)
    (hi : ∀ x, (1 + q) * (μ x * ‖w p.a x‖) ≤ 1)
    (hdur : 1 / p.K ≤ p.b - p.a) :
    ∀ x, ‖fderiv ℝ (fun y => μ y • w p.b y) x‖ ≤ M ^ 512 := by
  refine (strict_improvement hs wt hw.journey
    (fun _ ht => residual_op zero_le_one ht _) ?_ ?_ (right_mem_Icc.mpr p.ab)).2 hdur
  · intro x
    pay [hi x, wt.pos x, slack (p := p)]
  · intro t ht x
    pay [hs.control wt hw hi t ht x, wt.pos x]

theorem ShortOrSmooth.compare (hs : p.ShortOrSmooth)
    (wt : p.Weight μ z) (hw : p.TruePath w) (hf : p.Journey f f') {A : ℝ}
    (hi : ∀ x, (1 + q) * (μ x * ‖w p.a x - f p.a x‖) ≤ A)
    (hr : ∀ t ∈ Ioo p.a p.b, ∀ x,
      μ x * ‖f' t x - p.op t (f t) x‖ ≤ q ^ 4 * A * transient (t - p.a)) :
    ∀ x, μ x * ‖w p.b x - f p.b x‖ ≤ A := by
  refine hs.propagate wt (hw.journey.sub hf) hi ?_ p.b (right_mem_Icc.mpr p.ab)
  intro t ht x
  have ht' := Ioo_subset_Icc_self ht
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
    p.op_sub _ (hw.journey.reg.slice _ ht') (hf.reg.slice _ ht'),
    Pi.sub_apply, sub_sub_sub_cancel_left, norm_sub_rev]
  exact hr t ht x

end

/-! ## Localization windows -/

section

/-- Buffer hypotheses obtained from quietude. Radius r, width ρ (scale of
transitions), penalty m, and a budget z which will cover the cost of diffusion
against our weights and cutoffs on the entire ball. -/
structure Window (x : R3) (r ρ m : ℝ) (z : ℝ → ℝ) : Prop where
  width : 1 / p.K ≤ ρ
  le : ρ ≤ r
  radius : r ≤ L / 4
  penalty : m ∈ Icc 1 p.K
  budget : Budget p.a p.b z
  transient_le : ∀ t ∈ Ioo p.a p.b, transient (t - p.a) ≤ z t
  quiet : ∀ t ∈ Ioo p.a p.b, ∀ y ∈ closedBall x r,
    ‖noise p.V p.F t y‖ ≤ 2 * (q ^ 6 * ρ / m) * z t

section
open intervalIntegral

/-- To the basic time-singular allowance we can adjoin an
arbitrary normalized noise profile (bounded in time L²). -/
theorem make_budget {f z : ℝ → ℝ}
    (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (hi : (∫ t in p.a..p.b, f t ^ 2) ≤ 16)
    (hz : ∀ t ∈ Ioo p.a p.b, z t ∈ Icc 1 (max (transient (t - p.a)) (f t))) :
    Budget p.a p.b z := by
  refine ⟨fun _ ht => (hz _ ht).1, ?_⟩
  have hc := hf.pow 2
  let F t := ∫ s in p.a..t, f s ^ 2
  have hd (t) : HasDerivAt F (f t ^ 2) t :=
    integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine ⟨fun t => 2 * √(t - p.a) + F t, fun t => 2 * (1 / (2 * √(t - p.a))) + f t ^ 2, ?_, ?_, ?_⟩
  · exact ((continuous_const.mul (continuous_id.sub continuous_const).sqrt).add
      (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt)).continuousOn
  · intro t ht
    have hlo : 0 ≤ F t := integral_nonneg ht.1 fun _ _ => sq_nonneg _
    have hhi : F t ≤ 16 := (integral_mono_interval le_rfl ht.1 ht.2
      (.of_forall fun _ => sq_nonneg _) (hc.intervalIntegrable ..)).trans hi
    constructor <;> pay [hlo, hhi, sub_nonneg.mpr ht.1, p.dt_le ht.2]
  · intro t ht
    have ht' := sub_pos.mpr ht.1
    refine ⟨((((hasDerivAt_id' t).sub_const _).sqrt ht'.ne').const_mul _).add (hd t), ?_⟩
    refine (pow_le_pow_left₀ (zero_le_one.trans (hz t ht).1) (hz t ht).2 2).trans ?_
    unfold transient
    pay [ht', p.dt_le ht.2.le, hn t]

theorem cheap_budget : Budget p.a p.b (fun t => transient (t - p.a)) :=
  p.make_budget (f := fun _ => 0) continuous_const (fun _ => le_rfl) (by norm_num)
    (fun _ ht => ⟨p.transient_one ht, le_max_left ..⟩)

/-- The covariance bound lets us charge the instantaneous noise length. -/
theorem noise_budget {x d} (hd : 0 < d) (hc : ‖covariance p.V p.F p.a p.b x‖ ≤ d ^ 2)
    {z : ℝ → ℝ} (hz : ∀ t ∈ Ioo p.a p.b,
      z t ∈ Icc 1 (max (transient (t - p.a)) (‖noise p.V p.F t x‖ / d))) :
    Budget p.a p.b z := by
  refine p.make_budget ((continuous_noise ..).norm.div_const _) (fun _ => by pay) ?_ hz
  simp only [div_pow, integral_div]
  pay [integral_norm_noise_sq_le p.V p.F p.ab x, hc, hd]

private theorem frozen_le {A B C : Mat 3 3} (h : A * C = 1)
    (hd : ‖C * B - 1‖ ≤ 1 / 4) :
    ‖A‖ ≤ 2 * ‖B‖ := by
  have e := norm_mul_le A (C * B - 1)
  rw [mul_sub, ← mul_assoc, h, one_mul, mul_one] at e
  pay [e, hd, norm_sub_rev A B, norm_le_norm_sub_add A B]

/-- Convert either kind of quiet patch into a window. -/
theorem window {r ρ m} {x}
    (hw : 1 / p.K ≤ ρ) (hle : ρ ≤ r) (hr : r ≤ L / 4)
    (hm : m ∈ Icc 1 p.K)
    (h : Quiet p.V p.F p.a p.b x r (q ^ 6 * ρ / m)) :
    ∃ z, p.Window x r ρ m z := by
  set d := q ^ 6 * ρ / m
  have d0 : 0 < d := by pay [hw, hm.1]
  rcases h with h | ⟨hc, hf⟩
  · exact ⟨_, hw, hle, hr, hm, p.cheap_budget, fun _ _ => le_rfl, fun t ht y hy =>
      (h _ (Ioo_subset_Icc_self ht) y hy).trans (by pay [d0, p.transient_one ht])⟩
  refine ⟨fun t => max (transient (t - p.a)) (‖noise p.V p.F t x‖ / d), hw, hle, hr, hm,
    p.noise_budget d0 hc (fun t ht => ⟨(p.transient_one ht).trans (le_max_left ..), le_rfl⟩),
    fun _ _ => le_max_left .., fun t ht y hy => ?_⟩
  pay [d0, p.transient_one ht, frozen_le (noise_mul_inverse (by pay) _ _ _)
    (hf _ (Ioo_subset_Icc_self ht) y hy)]

end

/-! ## Periodization -/

open Filter Topology Function

variable {x y : R3} {r ρ m : ℝ} {z : ℝ → ℝ}

theorem lift_periodic {E : Type*} [Norm E] {f : R3 → E} {C : ℝ}
    (per : IsPer L f) (h : ∀ y ∈ closedBall x r, ‖f y‖ ≤ C)
    (hy : perDist L x y ≤ r) : ‖f y‖ ≤ C := by
  obtain ⟨k, -, hk⟩ := exists_perDist_rep p.setup.L_pos x y
  rw [← per.perShift y k]
  exact h _ (hk.trans_le hy)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Replicate compactly supported data with small radius. -/
structure Replica (x : R3) (f g : R3 → E) : Prop where
  reg : SpatiallyPeriodic ∞ L g
  near : ∀ y, y - x ∈ perBox L → g =ᶠ[𝓝 y] f

theorem replica (hr : r ≤ L / 4) {f : R3 → E}
    (hf : ContDiff ℝ ∞ f) (hs : support f ⊆ closedBall x r) :
    ∃ g, p.Replica x f g := by
  let g y := f (y + x)
  have hb : support g ⊆ closedBall 0 r := fun y hy => by
    simpa using hs (show y + x ∈ support f from hy)
  have hL := p.setup.L_pos
  have hl : r < L / 2 := by pay
  refine ⟨fun y => periodize L g (y - x), ⟨?_, ?_⟩, fun y hy => ?_⟩
  · exact (contDiff_periodize hL hl hb (hf.comp (contDiff_id.add contDiff_const))).comp
      (contDiff_id.sub contDiff_const)
  · intro i y
    dsimp only
    rw [add_sub_right_comm, isPer_periodize]
  · exact ((continuousAt_id.sub_const x).eventually (periodize_eventuallyEq hL hl hb hy)).mono
      fun z hz => hz.trans (by simp [g])

/-! ## Cutoffs and weights -/

/-- A profile feasible for the budget. -/
structure Profile (m : ℝ) (z : ℝ → ℝ) (φ : R3 → ℝ) : Prop where
  reg : SpatiallyPeriodic ∞ L φ
  value : ∀ y, φ y ∈ Icc 0 1
  crude : ∀ y, JetBoundAt 2 1 1 φ y (M ^ 3)
  calm : ∀ t ∈ Ioo p.a p.b, ∀ i y, |p.D t i φ y| ≤ q ^ 5 * z t / m

/-- Exponential penalty with argument from 0 to 1. -/
def wall (m : ℝ) (φ : R3 → ℝ) (y) :=
  Real.exp ((-(4 * m)) * φ y)

variable {p}

theorem Replica.dist {f g : R3 → E} (h : p.Replica x f g) (y) :
    ∃ z, dist z x = perDist L x y ∧ g y = f z := by
  obtain ⟨k, hk, hd⟩ := exists_perDist_rep p.setup.L_pos x y
  exact ⟨_, hd, (h.reg.per.perShift y k).symm.trans (h.near _ hk).eq_of_nhds⟩

theorem Replica.jet {f g : R3 → E} (h : p.Replica x f g) {k σ s A}
    (hf : ∀ u, JetBoundAt k σ s f u A) (y) : JetBoundAt k σ s g y A := by
  obtain ⟨j, hj, _⟩ := exists_perDist_rep p.setup.L_pos x y
  refine ⟨(h.reg.smooth.of_le (nat_le_infty k)).contDiffAt, ?_⟩
  rw [← (IsPer.jetNorm h.reg.per k σ s).perShift y j]
  exact ((hf _).congr (h.near _ hj)).le

variable {φ : R3 → ℝ}

theorem edge (h : ∀ u, φ u ∈ Icc 0 1)
    (hy : φ y = 0 ∨ φ y = 1) :
    fderiv ℝ φ y = 0 := by
  rcases hy with hy | hy
  · exact IsLocalMin.fderiv_eq_zero (.of_forall fun u => hy.trans_le (h u).1)
  · exact IsLocalMax.fderiv_eq_zero (.of_forall fun u => (h u).2.trans_eq hy.symm)

namespace Window

variable (w : p.Window x r ρ m z)
include w

theorem width_pos : 0 < ρ := by pay [w.width]

theorem rpos : 0 < r := w.width_pos.trans_le w.le

theorem local_noise {t} (ht : t ∈ Ioo p.a p.b) (hy : perDist L x y ≤ r) :
    ‖noise p.V p.F t y‖ ≤ 2 * (q ^ 6 * ρ / m) * z t :=
  p.lift_periodic (isPer_noise _ _ p.setup.periodic t) (w.quiet t ht) hy

theorem profile (hr : SpatiallyPeriodic ∞ L φ) (hv : ∀ y, φ y ∈ Icc 0 1)
    (ho : ∀ y, r < perDist L x y → φ y = 0 ∨ φ y = 1)
    (hj : ∀ y, JetBoundAt 2 1 ρ φ y (2 ^ 128)) :
    p.Profile m z φ := by
  refine ⟨hr, hv, fun y => ?_, fun t ht i y => ?_⟩
  · exact (((hj y).scale (by pay : 1 ≤ M)).shrink (by pay [w.width])).weaken
      (by pay [])
  · rw [D, advect_eq_fderiv, ← Real.norm_eq_abs]
    have hz := w.budget.one_le t ht
    have hm := w.penalty.1
    rcases le_or_gt (perDist L x y) r with hy | hy
    · pay [w.local_noise ht hy, p.norm_Y t i y, hz, hm, w.width_pos,
        (hj y).fderiv_le w.width_pos (by decide)]
    · rw [edge hv (ho y hy), zero_apply, norm_zero]
      pay [hz, hm]

end Window

/-- Coarse two-jet bound for cutBall at comparable radius. -/
theorem cut_jet {s} (hs : 0 ≤ s) (hw : 0 < ρ) (hr : ρ / 64 ≤ r - s) :
    JetBoundAt 2 1 ρ (cutBall x s r) y (2 ^ 64) := by
  have hsr := sub_pos.mp (by pay : 0 < r - s)
  refine ((((jetAt_cutBall hs hsr).lower 1).scale
    (by pay [] : (1 : ℝ) ≤ 2 ^ 24)).shrink ?_).weaken (by pay [])
  push_cast
  pay [hr, hw]

theorem screen_raw (p : Trial) (x : R3) {ρ s t : ℝ}
    (hρ : 0 < ρ) (hs : 0 ≤ s) (hw : ρ / 64 ≤ t - s) (ht : t ≤ p.L / 4) :
    ∃ φ : R3 → ℝ, SpatiallyPeriodic ∞ p.L φ ∧ (∀ y, φ y ∈ Icc 0 1) ∧
      (∀ y, JetBoundAt 2 1 ρ φ y (2 ^ 64)) ∧
      (∀ y, perDist p.L x y ≤ s → φ y = 1) ∧
      (∀ y, t ≤ perDist p.L x y → φ y = 0) := by
  have hst := sub_pos.mp (by pay [hw, hρ] : 0 < t - s)
  obtain ⟨φ, hφ⟩ := p.replica ht (f := cutBall x s t) contDiff_cutBall
    ((subset_tsupport _).trans (tsupport_cutBall hs hst))
  have hv (y) : φ y ∈ Icc 0 1 := by
    obtain ⟨u, _, he⟩ := hφ.dist y
    exact he.symm ▸ (show cutBall x s t u ∈ Icc 0 1 from ⟨cutBall_nonneg, cutBall_le_one⟩)
  have ho (y) (hy : t ≤ perDist p.L x y) : φ y = 0 := by
    obtain ⟨u, hd, he⟩ := hφ.dist y
    exact he.trans (cutBall_zero hs hst (hy.trans_eq hd.symm))
  have hj := hφ.jet fun _ => cut_jet hs hρ hw
  refine ⟨φ, hφ.reg, hv, hj, ?_, ho⟩
  intro y hy
  obtain ⟨u, hd, he⟩ := hφ.dist y
  exact he.trans (cutBall_one hst (hd.trans_le hy))

/-- Build a periodic cutoff in a prescribed annulus with room.
Both it and its complement are admissible profiles. -/
theorem Window.screen (w : p.Window x r ρ m z) {s t}
    (hs : 0 ≤ s) (hw : ρ / 64 ≤ t - s) (ht : t ≤ r) :
    ∃ φ, p.Profile m z φ ∧ p.Profile m z (fun y => 1 - φ y) ∧
      (∀ y, perDist L x y ≤ s → φ y = 1) ∧
      (∀ y, t ≤ perDist L x y → φ y = 0) := by
  obtain ⟨φ, hreg, hv, hj, hi, ho⟩ := p.screen_raw x w.width_pos hs hw (ht.trans w.radius)
  refine ⟨φ, w.profile hreg hv (fun y hy => .inl (ho y (ht.trans hy.le)))
    (fun y => (hj y).weaken (by pay [])), ?_, hi, ho⟩
  exact w.profile ((SpatiallyPeriodic.const _).sub hreg)
    (fun y => ⟨sub_nonneg.mpr (hv y).2, sub_le_self _ (hv y).1⟩)
    (fun y hy => .inr (by rw [ho y (ht.trans hy.le), sub_zero]))
    (fun y => ((JetBoundAt.const _).sub (hj y)).weaken (by pay []))

private theorem jet_exp_rel {f : R3 → ℝ} {B} (hf : JetBoundAt 2 1 1 f y B) (hb : 1 ≤ B) :
    JetBoundAt 2 1 1 (fun u => Real.exp (f u)) y (Real.exp (f y) * (4 * B ^ 2)) := by
  have hh : jetSeminorm 2 1 B⁻¹ f y ≤ 1 := (hf.taper (by pay) (by pay)).trans (by pay)
  refine (((jetAt_exp (σ := 1) (r := B⁻¹) hf.smooth).scale hb).shrink (by pay)).weaken ?_
  rw [Real.exp_add]
  have he : Real.exp (1 / 2) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  pay [hb, Real.exp_le_exp.mpr hh, he]

theorem Window.wall_weight (w : p.Window x r ρ m z)
    (h : p.Profile m z φ) : p.Weight (wall m φ) z where
  budget := w.budget
  transient_le := w.transient_le
  pos _ := Real.exp_pos _
  reg :=
    ⟨(contDiff_const.mul (h.reg.smooth.of_le (nat_le_infty 2))).exp,
      h.reg.per.comp fun a => Real.exp ((-(4 * m)) * a)⟩
  crude y := by
    have hj : JetBoundAt 2 1 1 (fun y => (-(4 * m)) * φ y) y (M ^ 5) :=
      ((h.crude y).const_smul (-(4 * m))).weaken (by pay [w.penalty.1, w.penalty.2])
    unfold wall
    exact (jet_exp_rel hj (by pay [])).weaken (by pay [])
  calm t ht i y := by
    have hd := h.reg.smooth.differentiable (by simp) y
    unfold wall
    rw [advect_eq_fderiv, (hd.hasFDerivAt.const_mul _).exp.fderiv,
      smul_apply, smul_apply, ← advect_eq_fderiv, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul]
    pay [h.calm t ht i y, w.penalty.1, w.budget.one_le _ ht]

theorem wall_one (m) (hy : φ y = 0) : wall m φ y = 1 := by simp [wall, hy]

theorem wall_drop (m) (hy : φ y = 1) :
    wall m φ y = Real.exp (-(4 * m)) := by simp [wall, hy]

theorem Profile.wall_le (h : p.Profile m z φ) (hm : 1 ≤ m) (y) :
    wall m φ y ≤ 1 := by
  rw [wall, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by pay)) (h.value y).1

theorem trivial_weight (p : Trial) : ∃ z, p.Weight (fun _ => 1) z := by
  refine ⟨_, p.cheap_budget, fun _ _ => le_rfl, .const _, fun _ => zero_lt_one, fun _ => ?_,
    fun t h i y => ?_⟩
  · exact (JetBoundAt.const _).weaken (by pay [])
  · rw [advect_const, abs_zero]
    pay [p.transient_one h]

end

/-! ## Localized propagation -/

variable {p}

variable {x y : R3} {r s m A B : ℝ} {f : ℝ → VF}
  {z : ℝ → ℝ} {φ : R3 → ℝ}

/-- Slack for transition/penalized data. -/
theorem paid (h : p.Profile m z φ) (hm : 1 ≤ m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {c : ℝ} (hi : c ≤ A ∨ (φ y = 1 ∧ c ≤ 2 * B)) :
    (1 + q) * (wall m φ y * c) ≤ (1 + q) * A + Real.exp (-m) * B := by
  have hp : 0 < wall m φ y := Real.exp_pos _
  rcases hi with hi | ⟨he, hi⟩
  · pay [hp, hA, hB, hi, h.wall_le hm y]
  · rw [wall_drop m he]
    have two : (2 : ℝ) ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
    pay [hA, hB, hi, two, lin% hm]

namespace ShortOrSmooth

theorem sup_all (hs : p.ShortOrSmooth) (hf : p.TruePath f)
    (hi : ∀ x, ‖f p.a x‖ ≤ A) :
    ∀ t ∈ I, ∀ x, ‖f t x‖ ≤ (1 + q) * A := by
  obtain ⟨z, wt⟩ := p.trivial_weight
  simpa only [one_mul] using hs.control wt hf (A := (1 + q) * A) (fun x => by pay [hi x])

theorem approx (hs : p.ShortOrSmooth) (hf : p.TruePath f)
    {g ε} (he : 0 ≤ ε) (hg : Approx L p.V p.F p.v p.c p.a p.b g ε)
    (hi : ∀ x, ‖f p.a x - g p.a x‖ ≤ A) (x) :
    ‖f p.b x - g p.b x‖ ≤ (1 + q) * A + ε / q ^ 4 := by
  obtain ⟨z, wt⟩ := p.trivial_weight
  obtain ⟨hr, g', hv, hd, hg⟩ := hg
  rw [← one_mul ‖_‖]
  refine hs.compare wt hf ⟨hr, hv, hd⟩ (fun y => by pay [hi y, he]) ?_ x
  intro t ht y
  pay [hg t ht y, p.transient_one ht, he, hi y]

private theorem buffered (hs : p.ShortOrSmooth) (hf : p.TruePath f)
    (w : p.Window x r s m z) (h : p.Profile m z φ)
    (hA : 0 ≤ A) (hb : ∀ u, ‖f p.a u‖ ≤ B)
    (hi : ∀ u, ‖f p.a u‖ ≤ A ∨ φ u = 1)
    (hy : φ y = 0) :
    ‖f p.b y‖ ≤ (1 + q) * A + Real.exp (-m) * B := by
  conv_lhs => rw [← one_mul ‖_‖, ← wall_one m hy]
  refine hs.control (w.wall_weight h) hf (fun u => ?_) p.b (right_mem_Icc.mpr p.ab) y
  exact paid h w.penalty.1 hA (by pay [hb u])
    ((hi u).imp_right fun hu => ⟨hu, by pay [hb u]⟩)

theorem center (hs : p.ShortOrSmooth) (hf : p.TruePath f)
    (hr : r ∈ Icc (1 / p.K) (L / 4)) (hm : m ∈ Icc 1 p.K)
    (hn : Quiet p.V p.F p.a p.b x r (q ^ 6 * r / m))
    (hi : ∀ y ∈ closedBall x r, ‖f p.a y‖ ≤ A) (hb : ∀ y, ‖f p.a y‖ ≤ B) :
    ‖f p.b x‖ ≤ (1 + q) * A + Real.exp (-m) * B := by
  obtain ⟨z, w⟩ := p.window hr.1 le_rfl hr.2 hm hn
  obtain ⟨φ, _, h, h0, h1⟩ := w.screen (s := 0) le_rfl
    (by rw [sub_zero]; pay [w.rpos]) le_rfl
  refine hs.buffered hf w h (by pay [hi x (mem_closedBall_self w.rpos.le)]) hb ?_ ?_
  · intro y
    rcases le_total (perDist L x y) r with hy | hy
    · exact .inl (p.lift_periodic (hf.reg.per _ (left_mem_Icc.mpr p.ab)) hi hy)
    · right
      simp [h1 y hy]
  · simp [h0]

theorem outside (hs : p.ShortOrSmooth) (hf : p.TruePath f)
    (hs₀ : 0 ≤ s) (hw : r - s ∈ Icc (1 / p.K) (L / 4)) (hr : r ≤ L / 4)
    (hm : m ∈ Icc 1 p.K)
    (hn : Quiet p.V p.F p.a p.b x r (q ^ 6 * (r - s) / m))
    (hA : 0 ≤ A) (hi : ∀ y, s ≤ perDist L x y → ‖f p.a y‖ ≤ A)
    (hb : ∀ y, ‖f p.a y‖ ≤ B) (y) (hy : r ≤ perDist L x y) :
    ‖f p.b y‖ ≤ (1 + q) * A + Real.exp (-m) * B := by
  obtain ⟨z, w⟩ := p.window hw.1 (sub_le_self _ hs₀) hr hm hn
  obtain ⟨φ, h, _, h0, h1⟩ := w.screen hs₀ (by pay [w.width_pos]) le_rfl
  exact hs.buffered hf w h hA hb
    (fun y => (le_total _ _).imp (hi y) (h0 y)) (h1 y hy)

end ShortOrSmooth

/-! ## Stationary comparison -/

open Filter Topology

/-- Local hypotheses for stationary comparison. -/
structure Stationary (p : Trial) (x : R3) (r m C σ ε : ℝ) (g : VF) : Prop where
  radius : r ∈ Icc (1 / p.K) (p.L / 4)
  penalty : m ∈ Icc 1 p.K
  reg : ContDiff ℝ ∞ g
  template : ∀ y ∈ closedBall x r, JetBoundAt 2 1 r g y C
  small : σ ≤ p.q ^ 8 / m
  diffusion : ∀ t ∈ Icc p.a p.b, ∀ y ∈ closedBall x r,
    JetBoundAt 2 1 r (noise p.V p.F t) y (r * σ)
  transport : ∀ t ∈ Ioo p.a p.b, ∀ y ∈ closedBall x r,
    JetBoundAt 1 1 r (p.U t) y (r * ε * transient (t - p.a))
  drift_nn : 0 ≤ ε

variable {C σ ε : ℝ} {g : VF}

namespace Stationary

variable (h : p.Stationary x r m C σ ε g)
include h

theorem pos : 0 < r := by pay [h.radius.1]
theorem mem : x ∈ closedBall x r := mem_closedBall_self h.pos.le

theorem C_nn : 0 ≤ C := (h.template x h.mem).nonneg

theorem scale_nn : 0 ≤ σ :=
  nonneg_of_mul_nonneg_right
    (h.diffusion _ (left_mem_Icc.mpr p.ab) x h.mem).nonneg h.pos

theorem quiet : Quiet p.V p.F p.a p.b x r (q ^ 6 * r / m) :=
  .inl fun t ht y hy => (h.diffusion t ht y hy).norm_le.trans
    (by pay [h.small, h.scale_nn, h.penalty.1, h.pos])

/-- Compare to a compactly supported, replicated version of g. -/
theorem replica :
    ∃ u : VF, SpatiallyPeriodic ∞ L u ∧ (∀ y, ‖u y‖ ≤ C) ∧
      (∀ y ∈ closedBall x (r / 2), u y = g y) ∧
      ∀ t ∈ Ioo p.a p.b, ∀ y,
        ‖p.op t u y‖ ≤
          q ^ 4 * ((σ ^ 2 + ε) * C / q ^ 6) * transient (t - p.a) := by
  let χ := cutBall x (r / 2) r
  have hs : 0 ≤ r / 2 := by pay [h.pos]
  have ht : r / 2 < r := by pay [h.pos]
  let v := fun y => χ y • g y
  have hv (y) (hy : y ∉ closedBall x r) : v y = 0 := by
    rw [mem_closedBall, not_le] at hy
    simp [v, χ, cutBall_zero hs ht hy.le]
  obtain ⟨u, hu⟩ := p.replica h.radius.2 (f := v)
    (contDiff_cutBall.smul h.reg)
    (fun y hy => by_contra fun hy' => hy (hv y hy'))
  refine ⟨u, hu.reg, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨z, _, he⟩ := hu.dist y
    rw [he]
    by_cases hz : z ∈ closedBall x r
    · exact (norm_smul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (by rw [Real.norm_of_nonneg cutBall_nonneg]; exact cutBall_le_one)).trans
        (h.template z hz).norm_le)
    · rw [hv z hz, norm_zero]
      exact h.C_nn
  · intro y hy
    rw [(hu.near y (ball_subset_perBox L ?_)).eq_of_nhds]
    · simp [v, χ, cutBall_one ht hy]
    rw [mem_ball, dist_zero_right, ← dist_eq_norm_sub]
    exact (mem_closedBall.mp hy).trans_lt (by pay [h.pos, h.radius.2])
  · intro t htime y
    obtain ⟨k, hk, _⟩ := exists_perDist_rep p.setup.L_pos x y
    have htime' := Ioo_subset_Icc_self htime
    rw [← (p.op_per t (p.reg_U.slice _ htime').per hu.reg.per).perShift y k]
    rcases em (y + perShift L k ∈ closedBall x r) with hy | hy
    · have hχ := cut_jet (x := x) (y := y + perShift L k) hs h.pos
        (r := r) (by rw [sub_half]; pay [h.pos])
      have hj := (hχ.smul (h.template _ hy)).congr (hu.near _ hk)
      have hsm := p.op_small htime h.pos h.scale_nn h.drift_nn (h.diffusion t htime' _ hy)
        (h.transport t htime _ hy) hj
      pay [hsm, p.transient_one htime, h.scale_nn, h.C_nn, h.drift_nn]
    · rw [p.op_zero, norm_zero]
      · pay [p.transient_one htime, h.scale_nn, h.C_nn, h.drift_nn]
      exact (hu.near _ hk).trans ((isClosed_closedBall.isOpen_compl.eventually_mem hy).mono hv)

theorem compare (hs : p.ShortOrSmooth) (hf : p.TruePath f)
    (hi : ∀ y ∈ closedBall x r, ‖f p.a y - g y‖ ≤ A)
    (hb : ∀ y, ‖f p.a y‖ ≤ B) :
    ‖f p.b x - g x‖ ≤
      (1 + q) * A + Real.exp (-m) * (B + C) + (σ ^ 2 + ε) * C / q ^ 6 := by
  obtain ⟨u, hu, hsize, he, herr⟩ := h.replica
  obtain ⟨z, w⟩ := p.window h.radius.1 le_rfl h.radius.2 h.penalty h.quiet
  obtain ⟨φ, _, hp, h1, h0⟩ := w.screen (s := 0) (t := r / 2) le_rfl
    (by rw [sub_zero]; pay [h.pos]) (by pay [h.pos])
  have wt := w.wall_weight hp
  have hx : 1 - φ x = 0 := by simp [h1]
  rw [← he x (mem_closedBall_self (by pay [h.pos]))]
  conv_lhs => rw [← one_mul ‖_‖,
    ← wall_one m (φ := fun y => 1 - φ y) hx]
  have ha : 0 ≤ A := by pay [hi x h.mem]
  have hb0 : 0 ≤ B := by pay [hb x]
  refine hs.compare wt hf (Journey.const (hu.of_le (nat_le_infty 2))) ?_ ?_ x
  · intro y
    refine (paid hp h.penalty.1 ha (B := B + C) (by pay [hb0, h.C_nn]) ?_).trans
      (le_add_of_nonneg_right (by pay [h.scale_nn, h.C_nn, h.drift_nn]))
    rcases le_total (perDist L x y) (r / 2) with hy | hy
    · refine .inl (p.lift_periodic ((hf.reg.per _ (left_mem_Icc.mpr p.ab)).sub hu.per) ?_ hy)
      intro z hz
      rw [he z hz]
      exact hi z (closedBall_subset_closedBall (by pay [h.pos]) hz)
    · exact .inr ⟨by simp [h0 y hy], by pay [hb y, hsize y]⟩
  · intro t ht y
    simp only [Pi.zero_apply, zero_sub, norm_neg]
    pay [herr _ ht y, wt.pos y, hp.wall_le h.penalty.1 y, p.transient_one ht, ha, hb0,
      h.C_nn, h.scale_nn, h.drift_nn]

end Stationary

end VorticityPreparation.LocalizedVorticity.Passive.Trial

end

end OAI.MathematicalPhysics.NavierStokes
