module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRecovery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathTCook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APICrossing

/-!
# Cutoff and packet analysis

ADS Xflat. Helpers for analysis on a session scale, including time cutoff
price and the packet estimates (applying path transfer with this cutoff).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

noncomputable section

open MeasureTheory Front Micro Ultra RM Action
open scoped Real

section ShortPath

variable {E : Type} [NormedAddCommGroup E]

/-- Paths supported on a short interval, with pointwise bounds on function
and first derivative. -/
public structure ShortPath [NormedSpace ℝ E] (tc R A : ℝ) (f : ℝ → E) : Prop where
  radius : R ∈ Set.Ioc 0 1
  smooth : ContDiff ℝ 1 f
  supp : PathSupp tc (R / 2) f
  bound (t) : ‖f t‖ ≤ A
  deriv_bound (t) : ‖deriv f t‖ ≤ A / R

namespace ShortPath

variable {tc R A : ℝ} {f : ℝ → E}

private lemma closed {B : ℝ} (h : PathSupp tc B f) :
    Function.support f ⊆ Metric.closedBall tc B :=
  fun t ht => Metric.mem_closedBall.mpr ((Real.dist_eq _ _).trans_le (h t ht))

private lemma l2 (hR : 0 ≤ R) (hf : PathSupp tc (R / 2) f) (h : ∀ t, ‖f t‖ ≤ A) :
    lpNorm f 2 volume ≤ A * √R := by
  have hA := (norm_nonneg _).trans (h tc)
  by_cases hmeas : AEStronglyMeasurable f volume
  · rw [← toReal_eLpNorm, ← ENNReal.toReal_ofReal (show 0 ≤ A * √R by positivity)]
    apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
    let B := Metric.closedBall tc (R / 2)
    calc
      _ ≤ eLpNorm (B.indicator fun _ => A) 2 volume := by
        apply eLpNorm_mono_real hmeas
        intro t
        by_cases ht : t ∈ B
        · rw [Set.indicator_of_mem ht]; exact h t
        · rw [Set.indicator_of_notMem ht, show f t = 0 from not_ne_iff.mp (fun h => ht (closed hf h)),
            norm_zero]
      _ = _ := by
        rw [eLpNorm_indicator_const₀ measurableSet_closedBall.nullMeasurableSet (by norm_num) (by simp),
          Real.volume_closedBall, show 2 * (R / 2) = R by ring, ENNReal.ofReal_mul hA,
          Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hR (by norm_num),
          Real.enorm_of_nonneg hA, ENNReal.toReal_ofNat]
  · rw [lpNorm_of_not_aestronglyMeasurable hmeas]
    positivity

variable [NormedSpace ℝ E] (h : ShortPath tc R A f)
include h

public lemma path : Tpath f :=
  ⟨h.smooth, .of_support_subset_isCompact (isCompact_closedBall _ _) (closed h.supp)⟩

public lemma lp : lpNorm f 2 volume ≤ A * √R :=
  l2 h.radius.1.le h.supp h.bound

public lemma lp_deriv : lpNorm (deriv f) 2 volume ≤ A / √R := by
  have hR := h.radius.1
  have hs : Function.support (deriv f) ⊆ Metric.closedBall tc (R / 2) :=
    subset_closure.trans <| tsupport_deriv_subset.trans <|
      closure_minimal (closed h.supp) Metric.isClosed_closedBall
  have hd : PathSupp tc (R / 2) (deriv f) := fun t ht => by
    rw [← Real.dist_eq]; exact hs ht
  apply (l2 hR.le hd h.deriv_bound).trans
  field_simp
  simp [Real.sq_sqrt hR.le]

public lemma atom : Tatom R f ≤ 2 * A := by
  have hR := h.radius.1
  have hA := (norm_nonneg _).trans (h.bound tc)
  unfold Tatom Tgraph pathMass
  rw [max_eq_right ((one_le_inv₀ hR).mpr h.radius.2),
    Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (A * √R) * (R⁻¹ * (A * √R) + A / √R) := by
      gcongr
      · exact add_nonneg (mul_nonneg (by positivity) lpNorm_nonneg) lpNorm_nonneg
      · exact h.lp
      · exact h.lp
      · exact h.lp_deriv
    _ = 2 * A ^ 2 := by
      field_simp
      rw [Real.sq_sqrt hR.le]; ring
    _ ≤ _ := by nlinarith

end ShortPath
end ShortPath

section Cutoff

namespace LocalScale

open scoped ContDiff

variable (s : LocalScale)

public lemma cutoff_nonneg (t) : 0 ≤ s.cutoff t :=
  Real.smoothTransition.nonneg _

public lemma cutoff_le_one (t) : s.cutoff t ≤ 1 :=
  Real.smoothTransition.le_one _

public lemma cutoff_one (h : 0 < s.R) {t : ℝ} (ht : |t - s.c.1| ≤ 0.0005 * s.R) :
    s.cutoff t = 1 := by
  have H : |2000 * (t - s.c.1) / s.R| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos h, div_le_iff₀ h]
    norm_num; linarith
  apply Real.smoothTransition.one_of_one_le
  obtain ⟨h₁, h₂⟩ := abs_le.mp H
  nlinarith only [h₁, h₂]

public lemma cutoff_supp (h : 0 < s.R) : PathSupp s.c.1 (0.001 * s.R) s.cutoff := by
  intro t ht
  by_contra! he
  have H : 2 ≤ |2000 * (t - s.c.1) / s.R| := by
    rw [abs_div, abs_mul, abs_of_pos h, le_div_iff₀ h]
    norm_num; linarith
  apply ht
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [sq_abs (2000 * (t - s.c.1) / s.R)]

public lemma cutoff_smooth : ContDiff ℝ ∞ s.cutoff :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private def standard : LocalScale := ⟨(0, 1), 1⟩

private lemma standard_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ t, ‖deriv standard.cutoff t‖ ≤ C := by
  have hs : HasCompactSupport standard.cutoff :=
    .of_support_subset_isCompact (isCompact_closedBall _ _)
      (ShortPath.closed (standard.cutoff_supp zero_lt_one))
  obtain ⟨C, hC⟩ := hs.deriv.exists_bound_of_continuous
    (standard.cutoff_smooth.continuous_deriv (by simp))
  exact ⟨max 1 C, le_max_left _ _, fun t => (hC t).trans (le_max_right ..)⟩

public def cutoffFee : ℝ := standard_bound.choose

public lemma one_le_cutoffFee : 1 ≤ cutoffFee := standard_bound.choose_spec.1

public lemma cutoff_deriv (h : 0 < s.R) (t) : ‖deriv s.cutoff t‖ ≤ cutoffFee / s.R := by
  let f : ℝ → ℝ := fun x => (x - s.c.1) / s.R
  have hf : HasDerivAt f (1 / s.R) t :=
    ((hasDerivAt_id' t).sub_const _).div_const _
  have he : s.cutoff = standard.cutoff ∘ f := by
    ext; simp only [cutoff, Function.comp_apply, standard, f, sub_zero, div_one, mul_div_assoc]
  have hd := (standard.cutoff_smooth.differentiable (by simp) (f t)).hasDerivAt
  rw [he, (hd.comp t hf).deriv]

  rw [← mul_div_assoc, mul_one, norm_div, Real.norm_of_nonneg h.le]
  exact div_le_div_of_nonneg_right (standard_bound.choose_spec.2 _) h.le

public lemma cutoff_shorter {R : ℝ} (hR : R ∈ Set.Ioc 0 1)
    (h : R ≤ s.R) (h' : s.R ≤ 10 * R) :
    ShortPath s.c.1 R cutoffFee s.cutoff where
  radius := hR
  smooth := s.cutoff_smooth.of_le (by simp)
  supp t ht := by
    apply (s.cutoff_supp (hR.1.trans_le h) t ht).trans
    linarith [hR.1]
  bound t := by
    rw [Real.norm_of_nonneg (s.cutoff_nonneg t)]
    exact (s.cutoff_le_one t).trans one_le_cutoffFee
  deriv_bound t := (s.cutoff_deriv (hR.1.trans_le h) t).trans
    (div_le_div_of_nonneg_left (zero_le_one.trans one_le_cutoffFee) hR.1 h)

public lemma cutoff_short (hR : s.R ∈ Set.Ioc 0 1) :
    ShortPath s.c.1 s.R cutoffFee s.cutoff :=
  s.cutoff_shorter hR le_rfl (by linarith [hR.1])

end LocalScale
end Cutoff

public lemma ShortPath.ofReal {tc R A : ℝ} {f : ℝ → ℝ}
    (h : ShortPath tc R A f) : ShortPath tc R A (fun t => (f t : ℂ)) where
  radius := h.radius
  smooth := Complex.ofRealCLM.contDiff.comp h.smooth
  supp t ht := h.supp t (fun e => ht (by simp [e]))
  bound t := by rw [Complex.norm_real]; exact h.bound t
  deriv_bound t := by
    have hd := (h.smooth.differentiable (by simp) t).hasDerivAt
    rw [hd.ofReal_comp.deriv, Complex.norm_real]
    exact h.deriv_bound t

section Keep

variable {I : Type} [Fintype I]

/-- Coordinate projection. -/
@[expose] public def keep (L : Set I) :
    EuclideanSpace ℂ I →L[ℝ] EuclideanSpace ℂ I :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (L.indicator x.ofLp)
      map_add' := fun x y => congrArg (WithLp.toLp 2) (Set.indicator_add L x.ofLp y.ofLp)
      map_smul' := fun r x =>
        congrArg (WithLp.toLp 2) (Set.indicator_smul L (fun _ => r) x.ofLp) }

public lemma keep_eq (L : Set I) (x) :
    keep L x = WithLp.toLp 2 (L.indicator x.ofLp) := rfl

attribute [irreducible] keep

public lemma keep_norm (L : Set I) (x) : ‖keep L x‖ ≤ ‖x‖ := by
  rw [keep_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  gcongr with i
  change ‖L.indicator x.ofLp i‖ ≤ _
  by_cases hi : i ∈ L <;> simp [hi]

end Keep

public lemma LocalScale.packet_eq [Period] (s : LocalScale) (r : Rake)
    (x : Wave) (L : Set r.Label) :
    s.packet r x L = fun t => keep L ((s.cutoff • r.coeff x) t) := by
  funext t
  rw [Pi.smul_apply', map_smul, keep_eq]; rfl

open Years

variable [Request] [Design] [Scene] [Kit] [RakeData] [RakeTransfer]

public lemma short_est_complex {p R tc : Hy ℝ} (h : RakeScale p R)
    {x : Hy Wave} (hx : Ev (Fits (full 2) x))
    {A : ℝ} {f : Hy (ℝ → ℂ)} (hf : Ev (ShortPath tc R A f)) :
    Ev (Tpath (f • (rake p R tc).coeff x)) ∧
    (T R (f • (rake p R tc).coeff x) ≲[faint] X opPath x) ∧
    lpNorm (deriv (f • (rake p R tc).coeff x)) 2 volume ≲[faint]
      X opPath x / √R + Xgraph opPath 1 x := by
  have hp := hf.mono ShortPath.path
  have hs : Ev (PathSupp tc 1 f) := hf.mono fun g t ht =>
    (g.supp t ht).trans ((half_le_self g.radius.1.le).trans g.radius.2)
  have ht : T R f ≲[faint] 1 :=
    .trans (.of_le (.of_forall (T_nonneg ..))
      (hf.mono fun g => (T_le_atom _ g.path).trans g.atom)) (.const _)
  refine ⟨?_, (RakeTransfer.analysis h hp hs hx).trans (ht.mul_left .rfl),
    (RakeTransfer.analysis_deriv h hp hs hx).trans ?_⟩
  · filter_upwards [RakeTransfer.rules h tc, hp, hx] with _ r a b
    exact ⟨a.diff.smul (r.coeff_diff b), a.supp.smul_right⟩
  · have hx0 : Ev (0 ≤ X opPath x / √R) :=
      .of_forall (div_nonneg (Xr_nonneg ..) (Real.sqrt_nonneg _))
    refine .add ?_ (ht.mul_left (.of_le (.of_forall (Xgraph_nonneg ..))
      (hx0.mono (fun v => le_add_of_nonneg_left v))))
    refine .trans (.of_le (.of_forall (mul_nonneg lpNorm_nonneg (Xr_nonneg ..))) ?_)
      (.mul_left (.const A) (.of_le hx0 (.of_forall
        (le_add_of_nonneg_right (Xgraph_nonneg ..)))))
    exact hf.mono fun g => by
      rw [← mul_div_assoc, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right g.lp_deriv (Xr_nonneg ..)

public lemma short_est {p R tc : Hy ℝ} (h : RakeScale p R)
    {x : Hy Wave} (hx : Ev (Fits (full 2) x))
    {A : ℝ} {f : Hy (ℝ → ℝ)} (hf : Ev (ShortPath tc R A f)) :
    Ev (Tpath (f • (rake p R tc).coeff x)) ∧
    (T R (f • (rake p R tc).coeff x) ≲[faint] X opPath x) ∧
    lpNorm (deriv (f • (rake p R tc).coeff x)) 2 volume ≲[faint]
      X opPath x / √R + Xgraph opPath 1 x := by
  have he : [UIdx] → (fun t => (f t : ℂ)) • (rake p R tc).coeff x =
      f • (rake p R tc).coeff x :=
    funext fun t => IsScalarTower.algebraMap_smul ℂ (f t) ((rake p R tc).coeff x t)
  simpa only [he] using short_est_complex h hx (hf.mono ShortPath.ofReal)

public lemma packet_est (s : Hy LocalScale) {p : Hy ℝ} (h : RakeScale p s.R)
    {x : Hy Wave} (hx : Ev (Fits (full 2) x)) (L : [UIdx] → Set (s.frame p).Label) :
    Ev (Tpath (s.packet (s.frame p) x L)) ∧
    (T s.R (s.packet (s.frame p) x L) ≲[faint] X opPath x) ∧
    lpNorm (deriv (s.packet (s.frame p) x L)) 2 volume ≲[faint]
      X opPath x / √s.R + Xgraph opPath 1 x := by
  obtain ⟨ha, ht, hd⟩ := short_est h hx
    ((h.R_pos.and h.R_le).mono (LocalScale.cutoff_short s))
  simp only [LocalScale.packet_eq]
  refine ⟨ha.mono (fun g => g.map (keep L)),
    .trans (.of_le (.of_forall (T_nonneg ..)) ?_) ht,
    .trans (.of_le (.of_forall lpNorm_nonneg) ?_) hd⟩
  · exact ha.mono fun g => T_map_one _ g _ (keep_norm _)
  · exact ha.mono fun g => by
      rw [g.deriv_map]; exact Tcook.lp_mono g.memLp_deriv (fun _ => keep_norm ..)

public lemma coeff_path {p R : Hy ℝ} (h : RakeScale p R)
    {x : Hy Wave} (hx : Ev (Fits (full 2) x)) (tc : Hy ℝ) :
    ∃ a : [UIdx] → ℝ → (rake p R tc).Fiber,
      Ev (Tpath a) ∧ (T R a ≲[faint] X opPath x) ∧
      Ev (∀ t, |t - tc| ≤ 0.003 * R → a t = (rake p R tc).coeff x t) := by
  let s : Hy LocalScale := ⟨(tc, 1), 10 * R⟩
  have hR := h.R_pos.and h.R_le
  have hs := hR.mono fun b => s.cutoff_shorter b (by change _ ≤ 10 * _; linarith [b.1]) le_rfl
  obtain ⟨ha, ht, -⟩ := short_est h hx hs
  refine ⟨_, ha, ht, h.R_pos.mono fun hR t b => ?_⟩
  have he : s.cutoff t = 1 := by
    apply s.cutoff_one (mul_pos (by norm_num) hR)
    change _ ≤ _ * (10 * R)
    exact b.trans (by linarith)
  rw [Pi.smul_apply', he, one_smul]

public lemma coeff_max {p R : Hy ℝ} (h : RakeScale p R)
    {x : Hy Wave} (hx : Ev (Fits (full 2) x)) (tc : Hy ℝ) :
    ∃ c : [UIdx] → (rake p R tc).Label → ℝ,
      (√(∑ j, c j ^ 2) ≲[faint] X opPath x) ∧
      Ev (∀ t, |t - tc| ≤ 0.003 * R → ∀ j, ‖(rake p R tc).coeff x t j‖ ≤ c j) := by
  obtain ⟨a, ha, ht, he⟩ := coeff_path h hx tc
  refine ⟨fun j => T R (fun t => a t j),
    .trans (.of_le (.of_forall (Real.sqrt_nonneg _)) (ha.mono (T_components _))) ht, ?_⟩
  filter_upwards [ha, he] with _ g e t b j
  rw [← e t b]
  exact eval_le_T _ (g.component j) t

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
