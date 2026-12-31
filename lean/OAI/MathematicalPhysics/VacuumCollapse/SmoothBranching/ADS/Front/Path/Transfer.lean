module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.PathEnergy

/-!
# Transfer between the packet and field sides

Only the approximate evolution and exact finite structure
of the moving frame are needed here. No geometry.
Cf ADS Xflat and Xray.

Transfer of path norms in either direction follows by atoms.
To transfer the analysis coefficients to T after multiplying by
a local T cutoff, we bound the derivative by L² × energy
and L∞ × graph. Use both L² bounds before taking
the geometric mean.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Path

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Micro RM Ultra Action WGeo
open MeasureTheory RM.Period Rake
open scoped Real ComplexConjugate

variable {p : ℝ} {r : Rake}

private theorem cd_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : ∀ t, HasDerivAt f (g t) t) (hc : Continuous g) : ContDiff ℝ 1 f :=
  contDiff_one_iff_deriv.mpr ⟨fun t => (h t).differentiableAt, by
    rw [funext fun t => (h t).deriv]; exact hc⟩

theorem spend_row : spend.RowFin := by rw [spend]; exact .diag _

theorem spend_skew : spend† = -spend := by
  rw [spend, MatOp.dag_diag, ← map_neg]
  congr 1; funext i; simp

theorem spend_mbd : MBd 1 1 spend 1 := by
  rw [spend]
  exact MBd.diag zero_le_one fun _ => by simp

theorem matrix_spend (r : Rake) (t) :
    MatOp.diag r.iSign ⊚ r.matrix t = r.matrix t ⊚ spend := by
  rw [spend]
  exact r.diag_readFiber t Prod.fst (fun i : WaveIx => Complex.I * i.1.val)

theorem deriv_spend (r : Rake) (t) :
    MatOp.diag r.iSign ⊚ r.matrixDeriv t = r.matrixDeriv t ⊚ spend := by
  rw [spend]
  exact r.diag_readDeriv t Prod.fst (fun i : WaveIx => Complex.I * i.1.val)

theorem sign_toLp (r : Rake) (x : Arr r.Label) :
    r.iSign • (WithLp.toLp 2 x : r.Fiber) = WithLp.toLp 2 (MatOp.diag r.iSign x) := by
  ext i; dsimp; rw [MatOp.diag_ap]

/-! ## Exact analysis identities -/

section

variable [Period] {x : Wave}

theorem floor2 (hx : Fits (full 2) x) : Fits (full 1) x :=
  hx.wmono (full.mono (by norm_num))

variable [TimeAPI]

theorem slice_cont (hx : Fits (full 1) x) : Continuous (atTime x) :=
  continuous_atTime_one (hx.wmono (temp_le_full zero_le_one))

theorem slice_d (hx : Fits (full 2) x) (t) :
    HasDerivAt (atTime x) (atTime (frameOp 0 x) t) t :=
  hasDerivAt_pi.mpr (deriv_atTime_one (hx.wmono (temp_le_full (by norm_num))) t)

variable [BaseAPI]

omit [TimeAPI] in
theorem deriv_fits (hx : Fits (full 2) x) : Fits (full 1) (frameOp 0 x) :=
  (mbd_frameOp 0 1).maps.ap (by norm_num; exact hx)

omit [TimeAPI] in
theorem deriv_fits_one (hx : Fits (full 1) x) : Fits 1 (frameOp 0 x) := by
  simpa using (mbd_frameOp 0 0).maps.ap (by simpa using hx)

variable (hr : r.Tight p)
include hr

theorem coeff_cont (hx : Fits (full 1) x) : Continuous (r.coeff x) := by
  rw [funext (r.coeff_apply x)]
  exact (PiLp.continuous_toLp ..).comp (hr.matrix_smooth.cont_ap (slice_cont hx))

theorem coeff_d (hx : Fits (full 2) x) (t) :
    HasDerivAt (r.coeff x) (WithLp.toLp 2
      (r.matrixDeriv t (atTime x t) + r.matrix t (atTime (frameOp 0 x) t))) t := by
  rw [funext (r.coeff_apply x)]
  exact (PiLp.continuousLinearEquiv 2 ℝ _).symm.hasFDerivAt.comp_hasDerivAt t
    (hr.matrix_smooth.deriv_ap (slice_d hx t))

theorem coeff_diff (hx : Fits (full 2) x) : ContDiff ℝ 1 (r.coeff x) :=
  cd_one (coeff_d hr hx) <| (PiLp.continuous_toLp ..).comp <|
    (hr.matrix_smooth.cont_deriv_ap (slice_cont (floor2 hx))).add
      (hr.matrix_smooth.cont_ap (slice_cont (deriv_fits hx)))

variable [JointAPI] [KitPt]

omit hr in
theorem opPath_slice (he : Harness.Exact opH sliceH) (hx : Fits (full 1) x) (t) :
    atTime (opPath x) t =
      spend (atTime (frameOp 0 x) t) - sliceH t (atTime x t) := by
  have h : pend.RowFin := by rw [pend]; exact .diag _
  rw [opPath, senseTau_pend, MatOp.sub_ap, h.mul_ap, map_sub, Pi.sub_apply,
    pend_local.exact_slice (sliceable_of_one (deriv_fits_one hx)),
    he.localTime.exact_slice (sliceable_of_one (floor1 hx))]

theorem transport (he : Harness.Exact opH sliceH) (hx : Fits (full 2) x) (t) :
    r.iSign • deriv (r.coeff x) t =
      r.coeff (opPath x) t + WithLp.toLp 2 (r.residual t (atTime x t)) := by
  have hd := MatOp.RowFin.diag r.iSign
  rw [(coeff_d hr hx t).deriv, sign_toLp, coeff_apply, opPath_slice he (floor2 hx),
    ← WithLp.toLp_add, Rake.residual, map_add, ← hd.mul_ap (r.matrix t), matrix_spend,
    (hr.matrix_rowFin t).mul_ap, MatOp.add_ap, hd.mul_ap,
    (hr.matrix_rowFin t).mul_ap, map_sub]
  congr 1; abel

end

/-! ## Exact synthesis identities -/

private theorem wrap_d [Period] {f g : ℝ → ℂ} {c} (hs : PathSupp c 2 f)
    (hd : ∀ t, HasDerivAt f (g t) t) (t) : HasDerivAt (wrap c f) (wrap c g t) t := by
  refine HasDerivAt.congr_of_eventuallyEq ?_ (wrap_loc hs t)
  refine HasDerivAt.comp_add_const _ _ ?_
  rw [add_sub_cancel]
  exact hd _

section

private def seed (r : Rake) (a : ℝ → r.Fiber) (t : ℝ) := r.synth t (a t)

/-- Derivative of a synthesis path. -/
def speed (r : Rake) (a : ℝ → r.Fiber) (t : ℝ) : SField WaveIx :=
  (r.matrixDeriv t)† (a t).ofLp + r.synth t (deriv a t)

variable {c : ℝ} {a : ℝ → r.Fiber}

private theorem seed_s (hs : PathSupp c 2 a) : PathSupp c 2 (seed r a) := by
  intro t ht
  exact hs t (fun he => ht (by rw [seed, he, map_zero]))

private theorem speed_s (hs : PathSupp c 2 a) : PathSupp c 2 (speed r a) := by
  intro t ht
  by_contra! h
  exact ht (by simp [speed, hs.eq_zero h, hs.deriv.eq_zero h])

theorem speed_d [BaseAPI] (hr : r.Tight p) {t} (ha : DifferentiableAt ℝ a t) :
    HasDerivAt (fun s => r.synth s (a s)) (speed r a t) t := by
  simp only [speed, synth_apply]
  exact hr.matrix_smooth.dag_fin.deriv_ap
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : r.Label => ℂ)).hasFDerivAt.comp_hasDerivAt
      t ha.hasDerivAt)

theorem speed_continuous [BaseAPI] (hr : r.Tight p) (ha : ContDiff ℝ 1 a) :
    Continuous (speed r a) := by
  unfold speed
  simp only [synth_apply]
  have e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : r.Label => ℂ)).continuous
  exact (hr.matrix_smooth.dag_fin.cont_deriv_ap (e.comp ha.continuous)).add
    (hr.matrix_smooth.dag_fin.cont_ap (e.comp (ha.continuous_deriv le_rfl)))

theorem speed_transport [Period] [TimeAPI] [KitPt] (he : Harness.Exact opH sliceH) (t) :
    spend (speed r a t) - sliceH t (r.synth t (a t)) =
      spend (r.synth t (deriv a t)) - (r.residual t)† (a t).ofLp := by
  rw [speed, map_add, Rake.residual, deriv_spend, MatOp.dag_add,
    MatOp.dag_mul, MatOp.dag_mul, spend_skew, he.sdag, MatOp.neg_mul, MatOp.add_ap,
    MatOp.neg_ap, spend_row.mul_ap, (he.localTime.slice_rowFin _).mul_ap, ← synth_apply]
  abel

variable [Period]

private theorem rebuild_eq (r : Rake) (c) (a : ℝ → r.Fiber) :
    r.rebuild c a = byTime (wrap c (seed r a)) := r.rebuild_apply ..

variable [BaseAPI] (hr : r.Tight p) (ha : Tpath a) (hs : PathSupp c 2 a)
include hr ha hs

private theorem speed_cont : Continuous (wrap c (speed r a)) := by
  apply wrap_cont (speed_s hs)
  exact speed_continuous hr ha.diff

private theorem seed_d (t i) :
    HasDerivAt (fun s => wrap c (seed r a) s i) (wrap c (speed r a) t i) t := by
  refine wrap_d (f := fun s => seed r a s i) (g := fun s => speed r a s i)
    (fun s h => seed_s hs s (fun he => h (congrFun he i))) (fun s => ?_) t
  exact hasDerivAt_pi.mp (speed_d hr (ha.diff.differentiable one_ne_zero s)) i

variable [TimeAPI]

theorem rebuild_fits : Fits (full 1) (r.rebuild c a) := by
  rw [rebuild_eq]
  exact fits_full_byTime_finite (wrap_per _ _)
    ((finite_spat_le _).subset fun _ ⟨_, hk⟩ => (hr.synth_support _ _ _ hk).2)
    (fun i => cd_one (seed_d hr ha hs · i)
      (continuous_pi_iff.mp (speed_cont hr ha hs) i))

theorem rebuild_slice (t) :
    atTime (r.rebuild c a) t = r.synth (near c t) (a (near c t)) := by
  rw [rebuild_eq, atTime_byTime (wrap_per _ _)]
  · rfl
  · exact continuous_pi fun i =>
      continuous_iff_continuousAt.mpr (fun s => (seed_d hr ha hs s i).continuousAt)

theorem rebuild_pair {f} (hf : Fits 1 f) :
    pair (r.rebuild c a) f = ∫ t, inner ℂ (a t) (r.coeff f t) := by
  have h := floor1 (rebuild_fits hr ha hs)
  let φ t := inner ℂ (a t) (r.coeff f t)
  have he : (fun t => pair (atTime (r.rebuild c a) t) (atTime f t)) = wrap c φ := by
    funext t
    rw [rebuild_slice hr ha hs, ← per_near (atTime_per f) c t, pair_synth]; rfl
  rw [pair_eq_atTime_one h hf, he]
  exact integral_wrap (fun t ht => hs t (fun e => ht (by simp [φ, e])))
    (he ▸ (tl2_atTime_one h).integrable_pair (by simpa using tl2_atTime_one hf))

private theorem deriv_rebuild (t) :
    atTime (frameOp 0 (r.rebuild c a)) t = speed r a (near c t) := by
  rw [rebuild_eq, deriv_byTime (wrap_per _ _) (.cont (speed_cont hr ha hs)) (seed_d hr ha hs),
    atTime_byTime (wrap_per _ _) (speed_cont hr ha hs)]
  rfl

end

section

variable [Period] [BaseAPI] [TimeAPI] [JointAPI] [KitPt]

theorem rules (hr : r.Tight p) (he : Harness.Exact opH sliceH) : r.Rules where
  coeff_cont := coeff_cont hr
  coeff_diff := coeff_diff hr
  transport := transport hr he
  rebuild_fits ha hs := rebuild_fits hr ha (hs.mono (by norm_num))
  rebuild_slice ha hs := rebuild_slice hr ha (hs.mono (by norm_num))
  rebuild_pair ha hs := rebuild_pair hr ha (hs.mono (by norm_num))

theorem opPath_rebuild (hr : r.Tight p) (he : Harness.Exact opH sliceH)
    {c} {a : ℝ → r.Fiber} (ha : Tpath a) (hs : PathSupp c 2 a) (t) :
    atTime (opPath (r.rebuild c a)) t =
      let u := near c t
      spend (r.synth u (deriv a u)) - (r.residual u)† (a u).ofLp := by
  dsimp only
  calc
    _ = atTime (opPath (r.rebuild c a)) (near c t) := (per_near (atTime_per _) c t).symm
    _ = _ := by
      rw [opPath_slice he (rebuild_fits hr ha hs), rebuild_slice hr ha hs, deriv_rebuild hr ha hs,
        per_near (near_per c), speed_transport he]

end

/-! ## Time cutoffs

A C¹ plateau of controlled width. -/

section

/-- A real cutoff supported within radius b, one up to radius a. -/
def lip (c a b t : ℝ) : ℝ :=
  ramp (-(a+b)/2) ((b-a)/4) (t-c) - ramp ((a+b)/2) ((b-a)/4) (t-c)

variable (c : ℝ) {a b : ℝ} (h : a < b)
include h

theorem lip_abs (t) : |lip c a b t| ≤ 1 :=
  abs_sub_le_iff.mpr ⟨sub_le_self _ (ramp_range _ (by linarith) _).1 |>.trans
    (ramp_range _ (by linarith) _).2,
    (sub_le_self _ (ramp_range _ (by linarith) _).1).trans (ramp_range _ (by linarith) _).2⟩

theorem lip_one {t} (ht : |t - c| ≤ a) : lip c a b t = 1 := by
  obtain ⟨_, _⟩ := abs_le.mp ht
  rw [lip, ramp_one _ (by linarith) (by linarith), ramp_zero _ (by linarith) (by linarith),
    sub_zero]

theorem lip_supp (ha : 0 ≤ a) : PathSupp c b (lip c a b) := by
  intro t ht
  contrapose! ht
  rw [lip]
  rcases lt_abs.mp ht with h' | h'
  · rw [ramp_one _ (by linarith) (by linarith), ramp_one _ (by linarith) (by linarith), sub_self]
  · rw [ramp_zero _ (by linarith) (by linarith), ramp_zero _ (by linarith) (by linarith), sub_self]

theorem lip_cd : ContDiff ℝ 1 (lip c a b) :=
  ((ramp_cd _ (by linarith)).sub (ramp_cd _ (by linarith))).comp
    (contDiff_id.sub contDiff_const)

theorem lip_d (t) : |deriv (lip c a b) t| ≤ 4 / (b-a) := by
  have he : 0 < (b-a)/4 := by linarith
  let l := -(a+b)/2
  let r := (a+b)/2
  let f := ramp l ((b-a)/4)
  let g := ramp r ((b-a)/4)
  have hfg := ((ramp_cd l he).differentiable one_ne_zero (t-c)).hasDerivAt.sub
    ((ramp_cd r he).differentiable one_ne_zero (t-c)).hasDerivAt
  change |deriv (fun u => (f-g) (u-c)) t| ≤ _
  rw [(hfg.comp_sub_const t c).deriv, ramp_deriv _ he, ramp_deriv _ he,
    show 4 / (b-a) = 1 / ((b-a)/4) from (one_div_div ..).symm]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (tip_nonneg _ he _)).trans (tip_le _ he _),
    (sub_le_self _ (tip_nonneg _ he _)).trans (tip_le _ he _)⟩

theorem lip_path (ha : 0 ≤ a) : Tpath (lip c a b) :=
  ⟨lip_cd c h, (lip_supp c h ha).compact⟩

end

def lipCost : ℝ := √2 * Tatom 1 (lip 0 1 2)

theorem lipCost_nonneg : 0 ≤ lipCost :=
  mul_nonneg (Real.sqrt_nonneg _) (Tatom_nonneg ..)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem local_elim (R : ℝ) {c : ℝ} {u : ℝ → E} (f : (ℝ → E) → ℝ)
    (add : ∀ a b, Tpath a → Tpath b → PathSupp c 2 a → PathSupp c 2 b →
      f (a+b) ≤ f a + f b)
    {A} (hA : 0 ≤ A) (hb : ∀ a, Tpath a → PathSupp c 2 a → f a ≤ A * Tatom R a)
    (hu : Tpath u) (hs : PathSupp c 1 u) :
    f u ≤ A * lipCost * T R u := by
  let v := lip c 1 2
  have h : (1 : ℝ) < 2 := by norm_num
  have hv := lip_path c h zero_le_one
  have hv' (a : ℝ → E) : PathSupp c 2 (v • a) :=
    fun t ht => lip_supp c h zero_le_one t (fun e => ht (by simp [v, e]))
  have he : v • u = u := by
    funext t
    by_cases ht : u t = 0
    · simp [ht]
    · simp [v, lip_one c h (hs t ht)]
  have he' : Tatom 1 v = Tatom 1 (lip 0 1 2) := by
    have : v = fun t => lip 0 1 2 (t + -c) := by funext t; simp [v, lip, sub_eq_add_neg]
    rw [this, Tatom_shift 1 (lip_path 0 h zero_le_one)]
  nth_rw 1 [← he]
  refine T_elim R (fun a => f (v • a)) ?_ (mul_nonneg hA lipCost_nonneg) ?_ hu
  · intro a b ha hb
    rw [smul_add]
    exact add _ _ (hv.smul ha) (hv.smul hb) (hv' a) (hv' b)
  · intro a ha
    refine (hb _ (hv.smul ha) (hv' a)).trans ?_
    rw [mul_assoc, lipCost, ← he', mul_right_comm]
    exact mul_le_mul_of_nonneg_left
      (Tatom_bilinear R ha hv 1 (ContinuousLinearMap.lsmul ℝ ℝ).flip
        (fun x y => le_of_eq ((norm_smul y x).trans (mul_comm ..)))) hA

end

/-! ## Internal bounds -/

section

variable [Period] [KitPt]

/-- All exact hypotheses for transfer. -/
structure Shuttle (r : Rake) (p C : ℝ) : Prop where
  tight : r.Tight p
  maps : MMaps (full 1) 1 opPath
  harness : Harness.Exact opH sliceH
  residual (t) : MBd 1 1 (r.residual t) C
  le : 2 ≤ C

namespace Shuttle

variable {C : ℝ} (h : Shuttle r p C)
include h

theorem one : 1 ≤ C := one_le_two.trans h.le

theorem nonneg : 0 ≤ C := zero_le_one.trans h.one

variable [TimeAPI] [BaseAPI] [JointAPI]

theorem clock : Clock opPath := clock_path h.maps h.harness

/-! ### Synthesis -/

variable {c : ℝ}

section
variable {a : ℝ → r.Fiber} (ha : Tpath a) (hs : PathSupp c 2 a)
include ha hs

omit [JointAPI] in
theorem rebuild_norm : wnorm 1 (r.rebuild c a) ≤ lpNorm a 2 volume := by
  rw [← edge_lp (floor1 (rebuild_fits h.tight ha hs)), ← lp_wrap hs ha.continuous]
  apply lp_mono_ae (memLp_timeVol (wrap_cont hs ha.continuous))
  exact .of_forall fun t => by
    rw [Real.norm_of_nonneg (edge_nonneg ..), edge_eq, rebuild_slice h.tight ha hs]
    exact (h.tight.synth_ball ..).wnorm_le

theorem rebuild_op : wnorm 1 (opPath (r.rebuild c a)) ≤
    lpNorm (deriv a) 2 volume + C * lpNorm a 2 volume := by
  rw [← edge_lp (h.maps.ap (rebuild_fits h.tight ha hs)), ← lp_wrap hs ha.continuous,
    ← lp_wrap hs.deriv ha.continuous_deriv, ← one_mul (lpNorm (wrap c (deriv a)) 2 _)]
  apply Tcook.lp_mono_mul₂ zero_le_one h.nonneg
    (memLp_timeVol (wrap_cont hs.deriv ha.continuous_deriv))
    (memLp_timeVol (wrap_cont hs ha.continuous))
  intro t
  rw [Real.norm_of_nonneg (edge_nonneg ..), edge_eq, opPath_rebuild h.tight h.harness ha hs]
  have hd : MBd 1 1 (r.residual (near c t))† C := by simpa using (h.residual (near c t)).dag
  exact ((spend_mbd.ap (h.tight.synth_ball ..)).sub (hd.ap (ball_ofLp _))).wnorm_le

theorem synthesis_atom (R) : Xr opPath R (r.rebuild c a) ≤ C * Tatom R a := by
  have hc : 1 + C ≤ C ^ 2 := by nlinarith only [h.le]
  refine (Xr_le_atom opPath R (rebuild_fits h.tight ha hs)).trans ?_
  rw [Tatom, Xatom, ← Real.sqrt_sq h.nonneg, ← Real.sqrt_mul (sq_nonneg _),
    mul_left_comm (C ^ 2)]
  refine Real.sqrt_le_sqrt (mul_le_mul (h.rebuild_norm ha hs) ?_ (Xgraph_nonneg ..) lpNorm_nonneg)
  calc
    _ ≤ Tgraph R a + C * lpNorm a 2 volume := by
        rw [Xgraph, Tgraph, add_assoc]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (h.rebuild_norm ha hs) (pathMass_nonneg R))
          (h.rebuild_op ha hs)
    _ ≤ (1 + C) * Tgraph R a := by
        rw [add_mul, one_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (lpNorm_le_Tgraph ..) h.nonneg)
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (Tgraph_nonneg ..)

end

theorem synthesis (R) {a : ℝ → r.Fiber} (ha : Tpath a) (hs : PathSupp c 1 a) :
    Xr opPath R (r.rebuild c a) ≤ C * lipCost * T R a := by
  refine local_elim R (fun a => Xr _ _ (r.rebuild c a)) ?_ h.nonneg
    (fun _ ha hs => h.synthesis_atom ha hs R) ha hs
  intro b d hb hd hs ht
  rw [map_add]
  exact Xr_add_le opPath R (rebuild_fits h.tight hb hs) (rebuild_fits h.tight hd ht)

end Shuttle

end

/-! ### Analysis -/

theorem lp_mono_mul₂_ae {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {f : ℝ → E} {g : ℝ → F} {k : ℝ → G} {μ : Measure ℝ}
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hg : MemLp g 2 μ) (hk : MemLp k 2 μ)
    (h : ∀ᵐ t ∂μ, ‖f t‖ ≤ A * ‖g t‖ + B * ‖k t‖) :
    lpNorm f 2 μ ≤ A * lpNorm g 2 μ + B * lpNorm k 2 μ := by
  refine (lp_mono_ae ((hg.norm.const_smul A).add (hk.norm.const_smul B))
    (h.mono (fun _ ht => ht.trans (le_abs_self _)))).trans ?_
  apply (lpNorm_add_le (hg.norm.const_smul A) one_le_two).trans
  rw [lpNorm_const_smul, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg ha,
    coe_nnnorm, Real.norm_of_nonneg hb, lpNorm_norm hg.aestronglyMeasurable, lpNorm_norm hk.aestronglyMeasurable]

theorem smul_supp {E : Type} [Zero E] [SMulWithZero ℂ E] {χ : ℝ → ℂ}
    {c d} (hs : PathSupp c d χ) (g : ℝ → E) : PathSupp c d (χ • g) :=
  fun t h => hs t (fun e => h (by simp [e]))

namespace Shuttle

variable [Period] [KitPt] [TimeAPI] [BaseAPI] {x : Wave} {C : ℝ} {χ : ℝ → ℂ}
  (h : Shuttle r p C)
include h

theorem path (hχ : Tpath χ) (hx : Fits (full 2) x) : Tpath (χ • r.coeff x) :=
  ⟨hχ.diff.smul (coeff_diff h.tight hx), hχ.supp.smul_right⟩

variable [JointAPI]

theorem coeff_x (hx : Fits (full 1) x) (t) : ‖r.coeff x t‖ ≤ C * X opPath x :=
  (h.tight.coeff_bound (h.clock.energy_ball hx t)).trans
    (mul_le_mul_of_nonneg_right h.le (Xr_nonneg ..))

theorem coeff_deriv (hx : Fits (full 2) x) {t}
    (ht : Fits 1 (atTime (opPath x) t)) :
    ‖deriv (r.coeff x) t‖ ≤ C * (edge x t + edge (opPath x) t) := by
  rw [← norm_labels r.norm_iSign, transport h.tight h.harness hx, add_comm (edge x t), mul_add,
    edge_eq, edge_eq]
  refine (norm_add_le ..).trans (add_le_add ((h.tight.coeff_bound ht.self).trans
    (le_mul_of_one_le_left (wnorm_nonneg ..) h.one)) ?_)
  rw [norm_toLp]
  exact ((h.residual t).ap (slice_fits (floor2 hx) t).self).wnorm_le

theorem analysis_lpr (hχ : Tpath χ) (hx : Fits (full 1) x) :
    lpNorm (χ • r.coeff x) 2 volume ≤ C * X opPath x * lpNorm χ 2 volume :=
  Tcook.lp_mono_mul (mul_nonneg h.nonneg (Xr_nonneg ..)) hχ.memLp (fun t => by
    rw [Pi.smul_apply', norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h.coeff_x hx t) (norm_nonneg _))

section

variable (R : ℝ) {c : ℝ} (hχ : Tpath χ) (hs : PathSupp c 2 χ)
include hχ hs

omit [JointAPI] in
theorem analysis_lpl (hx : Fits (full 1) x) :
    lpNorm (χ • r.coeff x) 2 volume ≤ T R χ * wnorm 1 x := by
  rw [← lp_wrap (smul_supp hs _) (hχ.continuous.smul (coeff_cont h.tight hx)),
    ← edge_lp (floor1 hx)]
  apply Tcook.lp_mono_mul (T_nonneg ..) (edge_mem (floor1 hx))
  intro t
  rw [wrap, Pi.smul_apply', norm_smul, Real.norm_of_nonneg (edge_nonneg ..),
    ← per_near (edge_per x) c t, edge_eq]
  exact mul_le_mul (eval_le_T R hχ _) (h.tight.coeff_bound (slice_fits hx _).self)
    (norm_nonneg _) (T_nonneg ..)

variable (hx : Fits (full 2) x)
include hx

theorem analysis_deriv :
    lpNorm (deriv (χ • r.coeff x)) 2 volume ≤
      C * X opPath x * lpNorm (deriv χ) 2 volume + C * T R χ * Xgraph opPath 1 x := by
  rw [← lp_wrap (smul_supp hs _).deriv (h.path hχ hx).continuous_deriv,
    ← lp_wrap hs.deriv hχ.continuous_deriv]
  have hy := floor2 hx
  have hm := edge_mem (floor1 hy)
  have hf := h.maps.ap hy
  have hn := mul_nonneg h.nonneg (T_nonneg R χ)
  have le : lpNorm (edge x + edge (opPath x)) 2 timeVol ≤ Xgraph opPath 1 x :=
    (lpNorm_add_le hm one_le_two).trans (by
      rw [edge_lp (floor1 hy), edge_lp hf, Xgraph]; simp)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left le hn))
  refine lp_mono_mul₂_ae (mul_nonneg h.nonneg (Xr_nonneg ..)) hn
    (memLp_timeVol (wrap_cont hs.deriv hχ.continuous_deriv)) (hm.add (edge_mem hf)) ?_
  filter_upwards [(tl2_atTime_one hf).ae] with t ht
  have hd := h.coeff_deriv hx (t := near c t) (by rwa [per_near (atTime_per _)])
  rw [per_near (edge_per _), per_near (edge_per _)] at hd
  rw [wrap, deriv_smul (hχ.differentiable _) ((coeff_diff h.tight hx).differentiable one_ne_zero _)]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul, add_comm]
  apply add_le_add
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h.coeff_x hy _) (norm_nonneg _)
  · rw [mul_comm C, mul_assoc, Pi.add_apply, Real.norm_of_nonneg
      (add_nonneg (edge_nonneg ..) (edge_nonneg ..))]
    exact mul_le_mul (eval_le_T R hχ _) hd (norm_nonneg _) (T_nonneg ..)

theorem analysis_atom :
    T R (χ • r.coeff x) ≤ 2 * C * Tatom R χ * Xatom opPath 1 x := by
  have hy := floor2 hx
  have ht := mul_le_mul_of_nonneg_left (T_le_atom R hχ) h.nonneg
  have hl := (le_mul_of_one_le_left (T_nonneg R χ) h.one).trans ht
  have hr := mul_le_mul_of_nonneg_left (Xr_le_atom opPath 1 hy) h.nonneg
  refine (T_le_atom R (h.path hχ hx)).trans ?_
  rw [Tatom, Tatom, Xatom]
  refine join_cost lpNorm_nonneg (wnorm_nonneg ..) (Tgraph_nonneg ..)
    (Xgraph_nonneg ..) h.nonneg lpNorm_nonneg
    ((h.analysis_lpl R hχ hs hy).trans (mul_le_mul_of_nonneg_right (by rwa [← Tatom])
      (wnorm_nonneg ..)))
    ((h.analysis_lpr hχ hy).trans (mul_le_mul_of_nonneg_right (by rwa [← Xatom])
      lpNorm_nonneg)) ?_
  rw [← Tatom, ← Xatom]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hr (Tgraph_nonneg R χ))
    (mul_le_mul_of_nonneg_right ht (Xgraph_nonneg ..)))
  rw [Tgraph, Tgraph, mul_add, add_assoc, mul_left_comm _ (pathMass R)]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.analysis_lpr hχ hy) (pathMass_nonneg R))
    (h.analysis_deriv R hχ hs hx)

theorem analysis_atom_left :
    T R (χ • r.coeff x) ≤ 2 * C * Tatom R χ * X opPath x := by
  refine Xr_elim_full opPath 1 h.maps one_le_two (fun u => T R (χ • r.coeff u)) ?_
    (mul_nonneg (mul_nonneg zero_le_two h.nonneg) (Tatom_nonneg ..))
    (fun _ hu => h.analysis_atom R hχ hs hu) hx
  intro a b ha hb
  rw [map_add, smul_add]
  exact T_add_le R (h.path hχ ha) (h.path hχ hb)

end

theorem analysis (R : ℝ) {c : ℝ} (hχ : Tpath χ) (hs : PathSupp c 1 χ)
    (hx : Fits (full 2) x) :
    T R (χ • r.coeff x) ≤ 2 * C * lipCost * (T R χ * X opPath x) := by
  rw [mul_comm (T R χ), ← mul_assoc, mul_right_comm _ lipCost]
  refine local_elim R (fun a => T R (a • r.coeff x)) ?_
    (mul_nonneg (mul_nonneg zero_le_two h.nonneg) (Xr_nonneg ..)) ?_ hχ hs
  · intro a b ha hb _ _
    rw [add_smul]
    exact T_add_le R (h.path ha hx) (h.path hb hx)
  · intro a ha hs
    rw [mul_right_comm]
    exact h.analysis_atom_left R ha hs hx

end Shuttle

/-! ## External estimates

We isolate a weak criterion, so the transfer results will
also work for frames with no ray information at all (very
low frequencies). -/

variable [Request] [Design] [Scene] [Kit]

def Warp (r : Hy Rake) (p : Hy ℝ) : Prop :=
  ∃ C : Hy ℝ, C ≲[faint] 1 ∧ Ev (Shuttle r p C)

namespace Warp
open scoped Ultra.Auction

variable {p : Hy ℝ} {r : Hy Rake}

theorem make [Stage] [GraphAPI] [Harness.Path]
    (ht : Ev (r.Tight p)) (he : ∀ t : Hy ℝ, OMB faint 1 1 (r.residual t) 1) :
    Warp r p := by
  obtain ⟨C, hC, hCp, hall⟩ := faint.uniform (fun _ => True)
    (fun t => bdNorm 1 1 (r.residual t).run) (fun _ => 1) (fun t _ => RBd.norm (he t))
  have hm : Ev (∀ t, MMaps 1 1 (r.residual t)) := ev_forall.mpr fun t => (he t).maps
  have hb : C ≲[faint] 1 :=
    ⟨C, hC, hCp, hCp.mono (fun h => by rw [abs_of_pos h, abs_one, mul_one])⟩
  refine ⟨C + 2, by aprice [hb], ?_⟩
  filter_upwards [ht, hCp, hall, hm, path_omb.maps, Harness.Path.tension.regular]
    with i ht hp h hm h₁ h₂
  refine ⟨ht, h₁, h₂, fun t => (hm t).self.mono ?_, le_add_of_nonneg_left hp.le⟩
  exact (le_abs_self _).trans ((h t trivial).trans (by rw [abs_one, mul_one]; simp))

theorem tight (h : Warp r p) : Ev (r.Tight p) :=
  let ⟨_, _, h⟩ := h
  h.mono Shuttle.tight

variable [JointAPI] [TimeAPI] [BaseAPI] {c : Hy ℝ} (h : Warp r p)
include h

theorem rules : Ev r.Rules :=
  let ⟨_, _, h⟩ := h
  h.mono fun h => Path.rules h.tight h.harness

theorem analysis (R : Hy ℝ)
    {χ : Hy (ℝ → ℂ)} (hχ : Ev (Tpath χ)) (hs : Ev (PathSupp c 1 χ))
    {x : Hy Wave} (hx : Ev (Fits (full 2) x)) :
    T R (χ • r.coeff x) ≲[faint] T R χ * X opPath x := by
  obtain ⟨C, hC, hw⟩ := h
  have he : Ev (T R (χ • r.coeff x) ≤ 2 * C * lipCost * (T R χ * X opPath x)) := by
    filter_upwards [hw, hχ, hs, hx] with i h ha hs hx using h.analysis R ha hs hx
  exact (Budget.Bound.of_le (.of_forall (T_nonneg ..)) he).trans (by aprice [hC])

theorem analysis_deriv (R : Hy ℝ)
    {χ : Hy (ℝ → ℂ)} (hχ : Ev (Tpath χ)) (hs : Ev (PathSupp c 1 χ))
    {x : Hy Wave} (hx : Ev (Fits (full 2) x)) :
    lpNorm (deriv (χ • r.coeff x)) 2 volume ≲[faint]
      lpNorm (deriv χ) 2 volume * X opPath x + T R χ * Xgraph opPath 1 x := by
  obtain ⟨C, hC, hw⟩ := h
  have he : Ev (lpNorm (deriv (χ • r.coeff x)) 2 volume ≤
      C * (lpNorm (deriv χ) 2 volume * X opPath x + T R χ * Xgraph opPath 1 x)) := by
    filter_upwards [hw, hχ, hs, hx] with i h ha hs hx
    exact (h.analysis_deriv R ha (hs.mono (by norm_num)) hx).trans (le_of_eq (by ring))
  exact (Budget.Bound.of_le (.of_forall lpNorm_nonneg) he).trans (by aprice [hC])

theorem synthesis (R : Hy ℝ)
    {a : [UIdx] → ℝ → r.Fiber} (ha : Ev (Tpath a)) (hs : Ev (PathSupp c 1 a)) :
    Xr opPath R (r.rebuild c a) ≲[faint] T R a := by
  obtain ⟨C, hC, hw⟩ := h
  have he : Ev (Xr opPath R (r.rebuild c a) ≤ C * lipCost * T R a) := by
    filter_upwards [hw, ha, hs] with i h ha hs using h.synthesis R ha hs
  exact (Budget.Bound.of_le (.of_forall (Xr_nonneg ..)) he).trans (by aprice [hC])

end Warp

variable [Stage] [GraphAPI] [Harness.Path] [RakeData] [RakeBasic] [Yard] [RakeDynamics]

theorem warp_rake {p R : Hy ℝ} (h : RakeScale p R) (c : Hy ℝ) :
    Warp (rake p R c) p :=
  Warp.make ((RakeBasic.structured h c).mono fun h => h.toTight) (RakeDynamics.residual h c)

theorem transferThm [JointAPI] [TimeAPI] [BaseAPI] : RakeTransfer where
  rules h c := (warp_rake h c).rules
  analysis h := (warp_rake h _).analysis _
  analysis_deriv h := (warp_rake h _).analysis_deriv _
  synthesis h := (warp_rake h _).synthesis _

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Path.transferThm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Path
