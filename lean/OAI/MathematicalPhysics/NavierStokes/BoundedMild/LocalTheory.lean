module

public import OAI.MathematicalPhysics.NavierStokes.AnalyticTranslation.Shift.Dependence
public import OAI.Analysis.Volterra.Continuation

/-! # Well-posedness for bounded mild solutions

Local existence with a quantitative time; uniqueness among bounded
paths satisfying the mild integral identity in L∞; stability;
restart. For smoothing see `BoundedMild.Velocity`.
-/

open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.AnalyticTranslation

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set _root_.MeasureTheory Filter Topology

namespace BoundedMild
open scoped FastNormed FastVector FastLp Real
open Analysis.Volterra hiding life sol Solves

/-! ## Operators at different exponents

We also use the kernel between different Lebesgue spaces in Kato's method.
Here `p,q` are velocity exponents and `r` the tensor exponent.
-/

namespace Mixed

abbrev X (p : ENNReal) := Leb p R3
abbrev Y (r : ENNReal) := Leb r (Mat 3 3)

variable (ν : ℝ)
variable (p r q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (1 ≤ q)]

def free (f : X p) (t : ℝ) : X q := heatLp p q (ν * t) f

def kernel (t s : ℝ) : Y r →L[ℝ] X q := -(stokesLp r q (ν * (t - s)))

def flux (_ : ℝ) (x : X p) : Y r := outerLp p p r ℝ x x

def power (i j : ENNReal) : ℝ := heatGain 3 i j - 1 / 2

theorem power_self (i) : power i i = -1 / 2 := by simp [power, neg_div]

theorem free_sub (f g : X p) : free ν p q (f - g) = free ν p q f - free ν p q g :=
  funext fun t => map_sub (heatLp p q (ν * t)) f g

variable {ν p r q} {T s t : ℝ}

theorem free_zero (ν : ℝ) (f : X p) : free ν p p f 0 = f := by
  rw [free, mul_zero, heatLp_zero]; rfl

private theorem through {A E F : Type} [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : ℝ → E →L[ℝ] F) (g : A → ℝ) {a} (hg : ContinuousAt g a)
    (hd : DifferentiableAt ℝ P (g a)) (y : E) :
    ContinuousAt (fun t => P (g t) y) a :=
  (hd.continuousAt.comp hg).clm_apply continuousAt_const

variable (hν : 0 < ν)
include hν

theorem free_cont (hpq : p ≤ q) (f : X p) : ContinuousOn (free ν p q f) (Ioi 0) :=
  fun _ ht => (through (heatLp p q) (ν * ·) (by fun_prop)
    (differentiableAt_heatLp hpq (mul_pos hν ht)) f).continuousWithinAt

theorem free_self_cont (hp : p ≠ ⊤) (f : X p) :
    ContinuousOn (free ν p p f) (Ici 0) :=
  (continuousOn_heatLp_apply hp 1 f).comp
    (continuousOn_const.mul continuousOn_id)
    (fun _ ht => KernelOperators.sector_ofReal (mul_nonneg hν.le ht))

theorem free_bound (f : X p) : Bound 0 T ‖f‖ (free ν p p f) :=
  fun _ ht => Shift.linear_le (mul_nonneg hν.le ht.1) f

theorem free_traj (f : X p) (T : ℝ) : Traj 0 T (free ν p p f) :=
  ⟨(free_cont hν le_rfl f).mono Ioc_subset_Ioi_self, _, free_bound hν f⟩

private theorem rescale {a : ℝ} (g : ℝ → ℝ)
    (h : ∃ C > 0, ∀ {z}, 0 < z → z ∈ heatSector 1 → g z ≤ C * z ^ a) :
    ∃ C > 0, ∀ {t}, 0 < t → g (ν * t) ≤ C * t ^ a := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C * ν ^ a, by positivity, fun {t} ht => ?_⟩
  rw [mul_assoc, ← Real.mul_rpow hν.le ht.le]
  exact h (mul_pos hν ht) (KernelOperators.sector_ofReal (mul_pos hν ht).le)

theorem free_le (hpq : p ≤ q) :
    ∃ C > (0 : ℝ), ∀ (f : X p) (t : ℝ), 0 < t →
      t ^ (-heatGain 3 p q) * ‖free ν p q f t‖ ≤ C * ‖f‖ := by
  let H (z : ℝ) : X p →L[ℝ] X q := heatLp p q z
  obtain ⟨C, hC, h⟩ := rescale hν (fun z => ‖H z‖) (norm_heatLp_le hpq 1)
  refine ⟨_, hC, fun f t ht => ?_⟩
  have hf := (H (ν * t)).le_of_opNorm_le (h ht) f
  apply (mul_le_mul_of_nonneg_left hf (by positivity)).trans
  rw [← mul_assoc, mul_left_comm, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, mul_one]

theorem kernelOn (hr : r ≤ q) (hp : -1 < power r q) :
    ∃ M, ∀ T, KernelOn 0 T M (power r q) (kernel ν r q) := by
  obtain ⟨M, hM, h⟩ := rescale hν (fun z => ‖stokesLp r q z‖) (norm_stokesLp_le hr 1)
  refine ⟨_, fun T => ⟨hM.le, hp, ?_, ?_⟩⟩
  · intro t s hs hst ht
    rw [kernel, norm_neg]
    exact h (sub_pos.mpr hst)
  · intro y z hz
    have hc := through (a := z) (stokesLp r q) (fun x => ν * (x.1 - x.2)) (by fun_prop)
      (differentiableAt_stokesLp hr (mul_pos hν (sub_pos.mpr hz.2.1))) y
    unfold kernel
    exact hc.neg.continuousWithinAt

theorem free_free {i : ENNReal} [Fact (1 ≤ i)] (hip : i ≤ p) (hpq : p ≤ q)
    (hs : 0 < s) (ht : 0 < t) (f : X i) :
    free ν p q (free ν i p f s) t = free ν i q f (s + t) := by
  unfold free
  rw [add_comm s, mul_add]
  exact heatLp_heatLp hip hpq (mul_pos hν ht) (mul_pos hν hs) _

theorem restart (hp : p ≤ q) (hr : r ≤ q) (hs : 0 < s ∨ s = 0 ∧ p = q) (f : X p) :
    CanRestart s t (kernel ν r q) (free ν p q f) (flux q r) (flux q r)
      (fun b => heatLp q q (ν * b)) := by
  constructor
  · intro b hb
    change free ν q q _ b = _
    rcases hb.eq_or_lt with e | hb
    · rw [← e, free_zero, add_zero]
    rcases hs with hs | ⟨rfl, rfl⟩
    · exact free_free hν hp le_rfl hs hb f
    · rw [zero_add, free_zero]
  · intro b c hb hc y
    rcases hb.eq_or_lt with e | hb
    · rw [← e, add_zero]
      exact free_zero ..
    have he : ν * (s + b - c) = ν * b + ν * (s - c) := by ring
    unfold kernel
    rewrite [he]
    refine (map_neg (heatLp q q (ν * b)) (stokesLp r q (ν * (s - c)) y)).trans ?_
    exact congrArg Neg.neg (heatLp_stokesLp hr le_rfl
      (mul_pos hν hb) (mul_pos hν (sub_pos.mpr hc)) y)
  · intro b c _
    unfold kernel
    rw [add_sub_add_left_eq_sub]
  · intros; rfl

theorem free_ae {p' q' : ENNReal} [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    (hp : p ≤ q) (hp' : p' ≤ q') {f : X p} {g : X p'} (h : f =ᵐ[volume] g) (ht : 0 < t) :
    free ν p q f t =ᵐ[volume] free ν p' q' g t := by
  have hz : 0 < RCLike.re (ν * t) := mul_pos hν ht
  refine (heatLp_ae hp hz f).trans ?_
  rw [heat_congr hz h]
  exact (heatLp_ae hp' hz g).symm

end Mixed

/-! ## Lifespan and solution -/

theorem nonlinOn (T : ℝ) : NonlinOn 0 T flux :=
  quadraticOn _ _ (outerLp ⊤ ⊤ ⊤ ℝ)

variable {ν T s t : ℝ} {f : Leb ⊤ R3}

theorem free_zero (ν : ℝ) (f : Leb ⊤ R3) : free ν f 0 = f := Mixed.free_zero ν f

theorem free_bound (hν : 0 < ν) (f : Leb ⊤ R3) : Bound 0 T ‖f‖ (free ν f) :=
  Mixed.free_bound hν f

theorem free_traj (hν : 0 < ν) (f : Leb ⊤ R3) (T : ℝ) : Traj 0 T (free ν f) :=
  Mixed.free_traj hν f T

theorem kernelOn (hν : 0 < ν) :
    ∃ M, ∀ T, KernelOn 0 T M (-1 / 2) (kernel ν) := by
  rw [← Mixed.power_self ⊤]
  exact Mixed.kernelOn hν le_rfl (by rw [Mixed.power_self]; norm_num)

theorem localData (hν : 0 < ν) (f : Leb ⊤ R3) : Local 0 (kernel ν) flux (free ν f) :=
  let ⟨_, h⟩ := kernelOn hν
  ⟨fun T => ⟨_, _, h T⟩, nonlinOn, free_traj hν f⟩

theorem lifespan_pos (hν : 0 < ν) (f : Leb ⊤ R3) : 0 < lifespan ν f :=
  (localData hν f).start_lt_lifespan

theorem solution_zero (hν : 0 < ν) (f : Leb ⊤ R3) : solution ν f 0 = f :=
  (localData hν f).initial.trans (free_zero ..)

theorem solves (hν : 0 < ν) {f} {T : ℝ} (h : T < lifespan ν f) :
    Solves ν f T (solution ν f) :=
  (localData hν f).solves h

theorem maximal (hν : 0 < ν) {f T u} (hu : Solves ν f T u) :
    T < lifespan ν f ∧ EqOn u (solution ν f) (Icc 0 T) :=
  (localData hν f).maximal hu

theorem integrable (hν : 0 < ν) {T : ℝ} {u}
    (h : Traj 0 T u) {t} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => kernel ν t s (flux s (u s))) volume 0 t :=
  let ⟨_, hk⟩ := kernelOn hν
  (hk T).integrable_nonlin (nonlinOn T) h ht

/-- If the mild integral formula is required to be well-defined,
continuity at positive times is automatic, so including it in
`Solves` does not change the solution class. As throughout,
integrability here is Bochner integrability in L∞. The equation
at time zero just fixes the path value there. -/
theorem solves_iff (hν : 0 < ν) {u} :
    Solves ν f T u ↔ Formula T u (free ν f) (fun t s => kernel ν t s (flux s (u s))) := by
  obtain ⟨_, hk⟩ := kernelOn hν
  exact ⟨fun h => h.formula (hk T) (nonlinOn T),
    fun h => h.solves (hk T) (nonlinOn T) (free_traj hν f T)⟩

theorem tendsto_solution_sub_free (hν : 0 < ν) (f : Leb ⊤ R3) :
    Tendsto (fun t => solution ν f t - free ν f t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨T, hT, hl⟩ := EReal.exists_between_coe_real (lifespan_pos hν f)
  obtain ⟨_, hk⟩ := kernelOn hν
  have hs := solves hν hl
  have hc := hs.continuousOn_sub (hk T) (nonlinOn T)
  have hp := EReal.coe_lt_coe_iff.mp hT
  have h := (hc _ ⟨le_rfl, hp.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hp)
  rw [ContinuousWithinAt, Pi.sub_apply, solution_zero hν, free_zero, sub_self] at h
  exact h

/-! ## Restart -/

theorem canRestart (hν : 0 < ν) (hs : 0 ≤ s) :
    CanRestart s t (kernel ν) (free ν f) flux flux (fun r => heatLp ⊤ ⊤ (ν * r)) :=
  Mixed.restart hν le_rfl le_rfl (hs.lt_or_eq.imp_right (fun e => ⟨e.symm, rfl⟩)) f

theorem restart_pair (hν : 0 < ν) (hs : 0 ≤ s) (hs' : s < lifespan ν f) (t : ℝ) :
    (↑(s + t : ℝ) < lifespan ν f ↔ t < lifespan ν (solution ν f s)) ∧
    (0 ≤ t → ↑(s + t : ℝ) < lifespan ν f →
      solution ν f (s + t) = solution ν (solution ν f s) t) :=
  (localData hν f).restart (S := fun r => heatLp ⊤ ⊤ (ν * r))
    (localData hν _) hs hs' (canRestart hν hs)

theorem restart_lifespan (hν : 0 < ν) {f} {s t : ℝ}
    (hs : 0 ≤ s) (hs' : s < lifespan ν f) :
    ↑(s + t : ℝ) < lifespan ν f ↔ t < lifespan ν (solution ν f s) :=
  (restart_pair hν hs hs' t).1

theorem restart (hν : 0 < ν) {f} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : ↑(s + t : ℝ) < lifespan ν f) :
    solution ν f (s + t) = solution ν (solution ν f s) t :=
  have hs' := lt_of_le_of_lt (EReal.coe_le_coe (le_add_of_nonneg_right ht)) hst
  (restart_pair hν hs hs' t).2 ht hst

/-! ## Estimates -/

theorem sqrt_id (t : ℝ) : t ^ ((-1 / 2 : ℝ) + 1) = √t := by
  rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]

theorem short (hν : 0 < ν) :
    ∃ a > 0, ∀ (f : Leb ⊤ R3) {t : ℝ}, 0 ≤ t → √t * ‖f‖ ≤ a →
      t < lifespan ν f ∧ ‖solution ν f t‖ ≤ 2 * ‖f‖ := by
  obtain ⟨M, hK⟩ := kernelOn hν
  obtain ⟨a, ha, h⟩ := exists_small_cost 1 (M * ‖outerLp ⊤ ⊤ ⊤ ℝ‖) (-1 / 2)
  refine ⟨a, ha, ?_⟩
  intro f t ht hf
  rw [← sqrt_id] at hf
  have hs := h ht (norm_nonneg _) hf
  rw [one_mul] at hs
  obtain ⟨hu, hb, -⟩ := quad_short _ (hK t) ht (free_traj hν f t) (free_bound hν f) hs
  exact ⟨(localData hν f).lt_lifespan hu, hb ⟨ht, le_rfl⟩⟩

theorem lower (hν : 0 < ν) :
    ∃ b > 0, ∀ (f : Leb ⊤ R3) {T : ℝ}, lifespan ν f = T →
      ∀ t ∈ Ico 0 T, b ≤ √(T - t) * ‖solution ν f t‖ := by
  obtain ⟨b, hb, h⟩ := short hν
  refine ⟨b, hb, ?_⟩
  intro f T he t ht
  by_contra! hs
  have he' : t < lifespan ν f := he.symm ▸ (EReal.coe_lt_coe_iff.mpr ht.2)
  have hz := (restart_lifespan hν ht.1 he').mpr (h _ (sub_nonneg.mpr ht.2.le) hs.le).1
  rw [add_sub_cancel, he] at hz
  exact hz.false

theorem stable (hν : 0 < ν) (T B₀ : ℝ) :
    ∃ C > 0, ∃ δ > 0, ∀ t ∈ Icc 0 T, ∀ f g, t < lifespan ν f →
      Bound 0 t B₀ (solution ν f) → ‖f - g‖ ≤ δ →
      t < lifespan ν g ∧ ‖solution ν f t - solution ν g t‖ ≤ C * ‖f - g‖ := by
  let B := max 0 B₀
  obtain ⟨M, hK⟩ := kernelOn hν
  obtain ⟨L, hL⟩ := nonlinOn T (B + 1) (add_nonneg (le_max_left ..) zero_le_one)
  let C := gain (M * L) (-1 / 2) T
  have hc : 0 < C := gain_pos ..
  refine ⟨C, hc, C⁻¹, by positivity, ?_⟩
  intro t ht f g hf hb hd
  have hu := solves hν hf
  have hr : Bound 0 t ‖f - g‖ (solution ν f - pic 0 (kernel ν) flux (free ν g) (solution ν f)) :=
    (free_bound hν (f - g)).congr fun r hr => by
      rw [Pi.sub_apply, hu.eqn hr, pic, pic, add_sub_add_right_eq_sub]
      exact (map_sub (heatLp ⊤ ⊤ (ν * r)) f g).symm
  have h₁ : gain (M * L) (-1 / 2) (t - 0) ≤ C := by
    rw [sub_zero]
    exact gain_mono (mul_nonneg (hK t).nonneg hL.nonneg) (hK t).order ht.2
  have h₂ : C * ‖f - g‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hd hc.le).trans (mul_inv_cancel₀ hc.ne').le
  obtain ⟨hlt, hb'⟩ := (localData hν g).near (hK t) (hL.mono le_rfl ht.2) hu.toTraj
    (hb.weaken (le_max_right ..)) hr
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) h₂
  exact ⟨hlt, hb' ⟨ht.1, le_rfl⟩⟩

theorem eventually_positiveTimes (hν : 0 < ν) {A : Type} {l : Filter A} {τ : A → ℝ} {u : A → Leb ⊤ R3}
    (ht : t ∈ positiveTimes ν f) (hτ : Tendsto τ l (𝓝 t)) (hu : Tendsto u l (𝓝 f)) :
    ∀ᶠ a in l, τ a ∈ positiveTimes ν (u a) := by
  obtain ⟨T, htT, hT⟩ := EReal.exists_between_coe_real ht.2
  replace htT := EReal.coe_lt_coe_iff.mp htT
  obtain ⟨B, hB⟩ := (solves hν hT).bdd
  obtain ⟨C, _, δ, hδ, h⟩ := stable hν T B
  filter_upwards [hτ.eventually (Ioo_mem_nhds ht.1 htT), hu (Metric.closedBall_mem_nhds f hδ)]
    with a ha hb
  have hd : ‖f - u a‖ ≤ δ := by rw [← dist_eq_norm, dist_comm]; exact hb
  exact ⟨ha.1, (EReal.coe_le_coe ha.2.le).trans_lt
    (h T ⟨(ht.1.trans htT).le, le_rfl⟩ f (u a) hT hB hd).1⟩

end BoundedMild

end

end OAI.MathematicalPhysics.NavierStokes
