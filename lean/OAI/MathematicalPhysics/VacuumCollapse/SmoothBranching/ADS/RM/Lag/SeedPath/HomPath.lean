module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.SeedPath.Sphere

/-!
# Initial path homotopy

The spatial paths and temporal cutoff yield the initial seed for
ADS. Here we establish Cartan's equations by
pulling back to flat coordinates and using the rank-one lag probe
formula; the endpoint terms are exactly the temporal/spatial averages.

Then we give the exact lag representation. The family is designed so
that at short lag, the integration parameter maps invertibly and
affinely onto velocity set coordinates. At each positive lag the
spatial map is always a rotated scaled stereographic chart; in
particular all non-small lags can be represented as a smooth delayed
kernel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.SeedPath

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open scoped Extensions.Matrix

open CEFE

open Set Filter MeasureTheory
open scoped ContDiff Topology FastInstances FastInstances.Elementwise Matrix Matrix.Norms.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

variable {P O E F : Type}
  [NormedAddCommGroup O] [NormedSpace ℝ O]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Time

/-! ## The operators -/

variable {A : Bundle O} {B : Bundle E} {C : Bundle F}

namespace Step
open SmoothBranching.Extensions

/-- Pathwise contraction kernel. -/
def K (S : Step A B) (q) (l) (i) (v) := S.kernel (mat i q l v) (vec i q l v)

def integrand (S : Step A B) (f : ESU → E) (p : ESU) (l) (i) (v) :=
  S.K p.2 l i v (f (fly i l v p))

def run (S : Step A B) (f : ESU → E) (p) :=
  delay (fun l => batch.avg (S.integrand f p l))

variable (S : Step A B)

theorem K_cd (i) : KernelSmooth (fun q l v => S.K q l i v) :=
  fun hq hl hv => S.cd_kernel.contDiffAt.comp _
    ((mat_smooth i hq hl hv).prodMk (vec_smooth i hq hl hv))

variable {f : ESU → E}

theorem cd (hf : Cm ESU ∞ f) (i)
    {p : P → ESU} {l : P → ℝ} {v : P → V 3} {x}
    (hp : StagePlot p x) (hl : ContDiffAt ℝ ∞ l x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => S.integrand f (p y) (l y) i (v y)) x :=
  (S.K_cd i hp.snd hl hv).clm_apply ((plot_fly i hp hl hv).post (hf _))

theorem cd_slice (hf : Cm ESU ∞ f) (p i) :
    ContDiff ℝ ∞ (fun z : ℝ × V 3 => S.integrand f p z.1 i z.2) :=
  contDiff_iff_contDiffAt.mpr fun _ => S.cd hf i .const contDiffAt_fst contDiffAt_snd

attribute [irreducible] integrand

theorem cm_run (hf : Cm ESU ∞ f) : Cm ESU ∞ (S.run f) := by
  intro p
  rw [cmAt_iff_stage]
  let a y (_ : Unit) l := batch.avg (S.integrand f (unpack y) l)
  refine timeBatch.cdAt (a := a) (fun _ l => ?_)
  refine batch.cdAt (p := (amb p, l)) (a := fun z => S.integrand f (unpack z.1) z.2)
    (fun i _ => ?_)
  exact S.cd hf i ((StagePlot.decode p).comp (g := fun z : (Ambient × ℝ) × V 3 => z.1.1)
    contDiffAt_fst.fst) contDiffAt_fst.snd contDiffAt_snd

theorem map_run [CompleteSpace O] [CompleteSpace F]
    (hf : Cm ESU ∞ f) (p) (L : O →L[ℝ] F) :
    L (S.run f p) =
      delay (fun l => batch.avg (fun i v => L (S.integrand f p l i v))) := by
  trans delay (fun l => L (batch.avg (S.integrand f p l)))
  · exact (timeBatch.map L (f := fun _ l => batch.avg (S.integrand f p l))
      (fun _ => (batch.smooth (a := S.integrand f p) (S.cd_slice hf p)).continuous)).symm
  · apply congrArg delay
    ext l
    exact (batch.map L (f := S.integrand f p l)
      (fun i => by
        exact (S.cd_slice hf p i).continuous.comp
          ((continuous_const (y := l)).prodMk continuous_id))).symm

theorem intertwine [CompleteSpace O] (L : E →L[ℝ] E) (L' : O →L[ℝ] O)
    (comm : ∀ M v x, S.kernel M v (L x) = L' (S.kernel M v x))
    (hf : Cm ESU ∞ f) (p) :
    S.run (fun y => L (f y)) p = L' (S.run f p) := by
  rw [S.map_run hf]
  unfold run integrand K
  simp only [comm]

/-! ## Cartan over lag and over the mixture -/

def scan (B : Bundle E) (f : ESU → E) (p : ESU) (l) (i) (v) :=
  B.pull (mat i p.2 l v) (f (fly i l v p))

def J (p) := ESU.frameJac (chart p)

def film (S : Step A B) (f : ESU → E) (p) (x) (l) (i) (v) :=
  A.pull (J p x) (S.integrand f (chart p x) l i v)

theorem scan_cd (hB : ContDiff ℝ ∞ B.pull) (hf : Cm ESU ∞ f) (p i) :
    ContDiff ℝ ∞ (fun z : ℝ × V 3 => scan B f p z.1 i z.2) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (hB.contDiffAt.comp _ (mat_smooth i .const contDiffAt_fst contDiffAt_snd)).clm_apply
      ((plot_fly i .const contDiffAt_fst contDiffAt_snd).post (hf _))

attribute [irreducible] scan

variable [GeoExterior]

theorem J_cd (p x) : ContDiffAt ℝ ∞ (J p) x :=
  contDiffAt_frameJac le_rfl (cd_plot (chart_plot p) x)

theorem film_cd (hf : Cm ESU ∞ f) (p i) :
    ContDiff ℝ ∞ (fun z : (V 4 × ℝ) × V 3 => S.film f p z.1.1 z.1.2 i z.2) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (S.smooth.contDiffAt.comp _ ((J_cd p _).comp _ contDiffAt_fst.fst)).clm_apply
      (S.cd hf i (plot_chart .const contDiffAt_fst.fst) contDiffAt_fst.snd contDiffAt_snd)

attribute [irreducible] film

theorem photo (T : Step B C) (h : ExactPair S.D T.D)
    (hf : Cm ESU ∞ f) (p i v l) :
    HasDerivAt (fun r => scan B f p r i v)
      (-(S.D.d (fun x => S.film f p x l i v)
        + T.integrand (T.extD f) p l i v)) l := by
  let g (z : V 4 × ℝ) := fly i z.2 v (chart p z.1)
  let M (z : V 4 × ℝ) := mat i (chart p z.1).2 z.2 v * J p z.1
  let u (z : V 4 × ℝ) := vec i (chart p z.1).2 z.2 v
  have hc (z : V 4 × ℝ) : StagePlot (fun y => chart p y.1) z :=
    plot_chart .const contDiffAt_fst
  have hg : ContDiff ℝ ∞ (fun z => f (g z)) :=
    contDiff_iff_contDiffAt.mpr fun z =>
      ((plot_fly i (hc z) contDiffAt_snd contDiffAt_const).post (hf _))
  have hM : ContDiff ℝ ∞ M :=
    contDiff_iff_contDiffAt.mpr fun z =>
      (mat_smooth i (hc z).snd contDiffAt_snd contDiffAt_const).matrix_mul
        ((J_cd p _).comp _ contDiffAt_fst)
  have hu : ContDiff ℝ ∞ u :=
    contDiff_iff_contDiffAt.mpr fun z =>
      vec_smooth i (hc z).snd contDiffAt_snd contDiffAt_const
  have hp ξ : Cd (flat 4) ESU ∞ (fun x => g (x, probe l ξ x)) :=
    cd_plot fun x => plot_fly i (chart_plot p x) (cd_probe _ _).contDiffAt contDiffAt_const
  have key := S.point T h hf hg hM hu l hp (fun ξ x =>
    fly_rank i l v (chart_plot p) ξ x)
  have conj x : S.kernel (M (x, l)) (u (x, l)) (f (g (x, l))) = S.film f p x l i v := by
    change A.pull (_ * _) _ = _
    rw [A.mul, film, integrand]; rfl
  simp_rw [conj] at key
  simp only [M, u, g, J, chart_zero, chart_jac, Matrix.mul_one] at key
  rw [integrand]
  simp only [scan]
  exact key

omit [GeoExterior] in
theorem scan_zero [CompleteSpace E] (B : Bundle E) (f : ESU → E) (p) :
    batch.avg (scan B f p 0) = f p := by
  have h : scan B f p 0 = fun _ _ => f p := by
    funext i v
    rw [scan, mat_zero, fly_zero, B.one, id_eq]
  rw [h, batch_const]

omit [GeoExterior] in
theorem scan_late (hc : Continuous B.pull) (hf : Continuous f)
    {l} (hl : 1/16 ≤ l) (p : ESU) :
    batch.avg (scan B f p l) = ∫ r, project B p.2 r (f (p.1-l, r)) ∂prob3 := by
  refine Eq.trans (congrArg batch.avg ?_) (endpoint_project B hc _ (f := fun r => f (p.1-l, r))
    (hf.comp (continuous_const.prodMk continuous_id)))
  funext i v
  rw [scan, fly, land_late hl, mat_late hl]

theorem cartan [CompleteSpace O] [CompleteSpace E] (T : Step B C)
    (h : ExactPair S.D T.D) (hf : Cm ESU ∞ f) (p : ESU) :
    S.extD (S.run f) p + T.run (T.extD f) p =
      f p - ∫ l in Ioi (0:ℝ), φ l • ∫ r, project B p.2 r (f (p.1-l, r)) ∂prob3 := by
  have hD :
      S.D.d (fun x => delay fun l => batch.avg (S.film f p x l)) =
        S.extD (S.run f) p := by
    have hc := S.commute (S.cm_run hf) (cd_plot (chart_plot p))
    rw [chart_zero, chart_jac, B.one] at hc
    rw [← hc]
    apply congrArg S.D.d
    funext x
    unfold film
    exact (S.map_run hf _ (A.pull (J p x))).symm
  rw [← hD, run, batch.integrated S.D (f := scan B f p)
    (scan_cd T.smooth hf p) (T.cd_slice (T.cm hf) p) (S.film_cd hf p)
    (S.photo T h hf p), scan_zero]
  apply congrArg (f p - ·)
  refine integral_congr_ae (.of_forall (fun l => ?_))
  beta_reduce
  by_cases he : φ l = 0
  · rw [he, zero_smul, zero_smul]
  · rw [scan_late T.smooth.continuous hf.continuous (cutoff.supp he).1]

end Step

/-! ## Two regimes of lag -/

def χ (l : ℝ) := Real.smoothTransition (2-2048*l^2)

theorem cd_χ : ContDiff ℝ ∞ χ :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

theorem χ_range {l} (h : χ l ≠ 0) : |l| ≤ 1/32 := by
  have hh : ¬ (2-2048*l^2 ≤ 0) := fun hn => h (Real.smoothTransition.zero_of_nonpos hn)
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  linarith

theorem χ_one {l} (h : |l| ≤ 1/64) : χ l = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  linarith

/-! ### Near: velocity density -/

def labelVel (q) (u) := eps⁻¹ • (u - base q)

theorem wind_labelVel (q u) : wind q (labelVel q u) = u := by
  rw [wind, labelVel, smul_inv_smul₀ eps_pos.ne', add_sub_cancel]

theorem labelVel_wind (q v) : labelVel q (wind q v) = v := by
  rw [labelVel, wind, add_sub_cancel_left, inv_smul_smul₀ eps_pos.ne']

/-- Velocity-density push-forward. -/
def blow (q) (f : Label → V 3 → E) (u) :=
  ((eps^3)⁻¹ * wt (labelVel q u)) • ∑ i, f i (labelVel q u)

theorem blow_supp {q} {f : Label → V 3 → E} {u} (h : blow q f u ≠ 0) :
    labelVel q u ∈ box :=
  wt_supp (fun he => h (by rw [blow, he, mul_zero, zero_smul]))

theorem blow_slow {q} {f : Label → V 3 → E} {u} (h : blow q f u ≠ 0) : slow u := by
  simpa only [wind_labelVel] using wind_slow q (blow_supp h)

theorem blow_cd {q : P → S3} {u : P → V 3} {f : P → Label → V 3 → E} {x}
    (hq : Plot q x) (hu : ContDiffAt ℝ ∞ u x)
    (hf : ∀ i (v : P → V 3), ContDiffAt ℝ ∞ v x →
      ContDiffAt ℝ ∞ (fun y => f y i (v y)) x) :
    ContDiffAt ℝ ∞ (fun y => blow (q y) (f y) (u y)) x := by
  have hv : ContDiffAt ℝ ∞ (fun y => labelVel (q y) (u y)) x :=
    (contDiffAt_const (c := eps⁻¹)).smul (hu.sub (base_cd hq))
  unfold blow
  exact (contDiffAt_const.mul (cd_wt.contDiffAt.comp _ hv)).smul
    (ContDiffAt.sum fun i _ => hf i _ hv)

theorem blow_integral (q) (f : Label → V 3 → E) :
    (∫ u, blow q f u) = batch.avg f := by
  rw [integral_affine _ (base q) eps_pos.ne', abs_of_pos eps_pos, ← integral_smul]
  have hm v : batch.mix f v = wt v • ∑ i, f i v := by rw [Finset.smul_sum]; rfl
  trans ∫ v, batch.mix f v
  · refine integral_congr_ae (.of_forall (fun v => ?_))
    change eps^3 • blow q f (wind q v) = _
    rw [hm, blow, labelVel_wind, mul_smul, smul_inv_smul₀ (pow_ne_zero _ eps_pos.ne')]
  · refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := box) ?_).symm
    exact fun v hv => by rw [hm, not_ne_iff.mp (fun h => hv (wt_supp h)), zero_smul]

def μ (q) := blow q (fun _ _ => (1:ℝ))

theorem μ_density : Density μ where
  smooth q v :=
    blow_cd (f := fun _ _ _ => (1:ℝ)) (.decode q contDiffAt_fst rfl)
      contDiffAt_snd (fun _ _ _ => contDiffAt_const)
  nonneg q v :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg eps_pos.le _))
      (mul_nonneg (by norm_num) (density_nonneg _))) (Finset.sum_nonneg (fun _ _ => zero_le_one))
  supp := blow_slow
  mass q := (blow_integral q _).trans (batch_const (1:ℝ))

namespace Step
variable (S : Step A B)

/-! ### Far -/

def tailWeight (l) := (1-χ l) * b l

def tail (i) (q) (l) (v) := tailWeight l • wt v • S.K q l i v

def delayK (i) := delayed (lens i) (S.tail i)

theorem delay_valid (i) : (S.delayK i).Valid := by
  have cd : ContDiff ℝ ∞ tailWeight := (contDiff_const.sub cd_χ).mul cd_b
  refine (path i).valid
    (fun hq hl hv => (cd.contDiffAt.comp _ hl).smul
      ((cd_wt.contDiffAt.comp _ hv).smul (S.K_cd i hq hl hv)))
    compact_box (fun q l v hn => wt_supp (fun he => hn ?_))
    (by norm_num : (0:ℝ) < 1/64) ?_
  · rw [tail, he, zero_smul, smul_zero]
  · intro q l v hl hn
    have hw : tailWeight l ≠ 0 := fun he => hn (by rw [tail, he, zero_smul])
    refine ⟨le_of_not_gt (fun hh => hw ?_), cutoff.b_supp (right_ne_zero_of_mul hw)⟩
    rw [tailWeight, χ_one (by rw [abs_of_pos hl]; exact hh.le), sub_self, zero_mul]

def kernelLag : Lag E O where
  near q l u := (χ l * b l) • blow q (fun i => S.K q l i) u
  far q l r := ∑ i, (S.delayK i).far q l r

theorem blow_ne {q l u} (h : S.kernelLag.near q l u ≠ 0) :
    blow q (fun i => S.K q l i) u ≠ 0 :=
  fun he => h (by simp only [kernelLag, he, smul_zero])

theorem valid : S.kernelLag.Valid where
  near_smooth q l u := by
    let pt (z : V 4 × ℝ × V 3) := sph.toSph z.1
    have hp : Plot pt (q.1, l, u) := .decode q contDiffAt_fst rfl
    exact (((cd_χ.mul cd_b).contDiffAt.comp _ contDiffAt_snd.fst)).smul
      (blow_cd (f := fun z i => S.K (pt z) z.2.1 i) hp contDiffAt_snd.snd
        (fun i _ hv => S.K_cd i hp contDiffAt_snd.fst hv))
  near_supp {q l u} hn := by
    have h : χ l ≠ 0 := fun he => hn (by simp [kernelLag, he])
    exact ⟨(χ_range h).trans (by norm_num), blow_slow (S.blow_ne hn)⟩
  transverse := by
    refine ⟨1/128, by norm_num, fun q l u hq _ hu => not_ne_iff.mp (fun hn => ?_)⟩
    have h := wind_cross hq (blow_supp (S.blow_ne hn))
    rw [wind_labelVel] at h
    exact hu.not_ge h
  far_smooth q l r := by
    dsimp only [kernelLag]
    exact ContDiffAt.sum (fun i _ => (S.delay_valid i).far_smooth q l r)
  far_supp := by
    choose δ hd hs using fun i => (S.delay_valid i).far_supp
    obtain ⟨j, hj⟩ := Finite.exists_min δ
    refine ⟨δ j, hd j, ?_⟩
    intro q l r hn
    by_contra h
    apply hn
    dsimp only [kernelLag]
    refine Finset.sum_eq_zero fun i _ => not_ne_iff.mp fun he => ?_
    exact h ⟨(hj i).trans (hs i he).1, (hs i he).2⟩

theorem edge (q u x) :
    S.kernelLag.near q 0 u x = μ q u • S.ins (vecT 1 u) x := by
  have he i : S.K q 0 i (labelVel q u) x = S.ins (vecT 1 u) x := by
    rw [K, mat_zero, vec_zero, wind_labelVel]
    exact A.one _
  dsimp only [kernelLag, μ, blow]
  rw [χ_one (by norm_num), b_zero, mul_one, one_smul, smul_apply, sum_apply, smul_eq_mul]
  simp only [mul_smul, Finset.sum_smul, one_smul, he]

theorem near_eq (f : ESU → E) (p l) :
    (∫ u, S.kernelLag.nearFn f p l u) =
      (χ l * b l) • batch.avg (S.integrand f p l) := by
  rw [← blow_integral p.2, ← integral_smul]
  refine integral_congr_ae (.of_forall (fun u => ?_))
  dsimp only [nearFn, kernelLag, blow]
  rw [smul_apply, smul_apply, sum_apply]
  by_cases h : χ l = 0
  · rw [h, zero_mul, zero_smul, zero_smul]
  · have hl := (le_abs_self l).trans (χ_range h)
    simp only [integrand, fly, land_early hl, wind_labelVel]

theorem far_eq {f : ESU → E} (hf : Cm ESU ∞ f) (p) {l} (hl : 0 < l) :
    (∫ r, S.kernelLag.farFn f p l r ∂prob3) =
      tailWeight l • batch.avg (S.integrand f p l) := by
  have hc (i) : Continuous (S.integrand f p l i) :=
    contDiff_iff_contDiffAt.mpr (fun _ =>
      S.cd hf i .const contDiffAt_const contDiffAt_id) |>.continuous
  have he r : S.kernelLag.farFn f p l r = ∑ i, (S.delayK i).farFn f p l r := by
    dsimp only [farFn, kernelLag]
    rw [sum_apply]
  simp_rw [he]
  rw [integral_finsetSum, batch_sum hc, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    let g r := f (p.1-l, r)
    change (∫ r, (delayed (lens i) (S.tail i)).far p.2 l r (g r) ∂prob3) = _
    rw [(path i).far_integral p.2 hl, ← integral_smul]
    refine integral_congr_ae (.of_forall (fun v => ?_))
    beta_reduce
    rw [tail, smul_apply, smul_apply, integrand]
    rfl
  · exact fun i _ => (S.delay_valid i).integrable_far (.of_continuous hf.continuous) p l

theorem realize {f : ESU → E} (hf : Cm ESU ∞ f) :
    S.kernelLag.act f = S.run f := by
  funext p
  have ht : Tame f := .of_continuous hf.continuous
  rw [S.valid.act_layer ht, run, delay_eq,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Ioc (0:ℝ) (1/2) ⊆ _ from fun _ h => h.1)]
  · refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono ?_)
    intro l hl
    beta_reduce
    rw [S.valid.layer_eq ht, S.near_eq, S.far_eq hf p hl.1, ← add_smul,
      tailWeight, ← add_mul, add_sub_cancel, one_mul]
  · intro l hl
    have h : 1/2 ≤ l := le_of_not_gt fun hh => hl.2 ⟨hl.1, hh.le⟩
    rw [late_b (le_trans (by norm_num) h), zero_smul]

theorem maps [CompleteSpace O]
    (L : E →L[ℝ] E) (L' : O →L[ℝ] O)
    (comm : ∀ M v x, S.kernel M v (L x) = L' (S.kernel M v x))
    {f} (hf : Cm ESU ∞ f) (p) :
    S.kernelLag.act (fun y => L (f y)) p = L' (S.kernelLag.act f p) := by
  have hg : Cm ESU ∞ (fun y => L (f y)) := by
    intro y
    rw [cmAt_iff_stage]
    exact L.contDiff.contDiffAt.comp _ (cmAt_iff_stage.mp (hf y))
  rw [S.realize hg, S.realize hf, S.intertwine L L' comm hf]

end Step

/-! ## Seed identities -/

namespace Step

variable [GeoExterior] [CompleteSpace O] [CompleteSpace E]

theorem cartan_act (S : Step A B) (T : Step B C)
    (h : ExactPair S.D T.D) {f} (hf : Cm ESU ∞ f) (p : ESU) :
    S.extD (S.kernelLag.act f) p + T.kernelLag.act (T.extD f) p =
      f p - ∫ l in Ioi (0:ℝ), φ l • ∫ r, project B p.2 r (f (p.1-l, r)) ∂prob3 := by
  rw [S.realize hf, T.realize (T.cm hf)]
  exact S.cartan T h hf p

end Step

variable [FiniteDimensional ℝ E] [IconAPI] [GeoExterior]

theorem cartan₀ {f : ESU → E} (hf : Cm ESU ∞ f) (p) :
    (S₀ E).kernelLag.act (Ed f) p = f p - mean φ f p.1 := by
  have h := (Sbot E).cartan_act (S₀ E) (exact₀ E) hf p
  simp_rw [project₀] at h
  rw [mean]
  exact (zero_add _).symm.trans h

theorem cartan₂ {f : ESU → Two E} (hf : Cm ESU ∞ f) (p) :
    Ed₁ ((S₁ E).kernelLag.act f) p + (S₂ E).kernelLag.act (Ed₂ f) p = f p := by
  have h := (S₁ E).cartan_act (S₂ E) (exact₂ E) hf p
  simp only [project₂, integral_zero, smul_zero, sub_zero] at h
  exact h

def dtIso : E →ₗᵢ[ℝ] Frm E where
  toLinearMap := ((D₀ E).w (ESU.leg 0)).toLinearMap
  norm_map' x := by
    have he : dt x = Pi.single 0 x := by
      ext i
      simp [dt, Icon.w₀, ESU.leg, Pi.single_apply]
    change ‖dt x‖ = _
    rw [he, Pi.norm_single]

theorem cartan₁ {f : ESU → Frm E} (hf : Cm ESU ∞ f) (p) :
    Ed ((S₀ E).kernelLag.act f) p + (S₁ E).kernelLag.act (Ed₁ f) p =
      f p - dt (mean φ (fun q => f q 0) p.1) := by
  have h := (S₀ E).cartan_act (S₁ E) (exact₁ E) hf p
  simp_rw [project₁] at h
  refine Eq.trans h (congrArg (f p - ·) ?_)
  rw [mean]
  let g l (r : S3) := f (p.1-l, r) 0
  change (∫ l in Ioi (0:ℝ), φ l • ∫ r, dtIso (g l r) ∂prob3) =
    dtIso (∫ l in Ioi (0:ℝ), φ l • ∫ r, g l r ∂prob3)
  simp_rw [dtIso.integral_comp_comm, ← map_smul, dtIso.integral_comp_comm]

theorem temporal {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (p) :
    (S₀ E).kernelLag.act (fun q => dt (f q.1)) p =
      ∫ l in Ioi (0:ℝ), b l • f (p.1-l) := by
  have hg : Cm ESU ∞ (fun q => dt (f q.1)) := by
    intro q
    rw [cmAt_iff_stage]
    exact dtIso.toContinuousLinearMap.contDiff.contDiffAt.comp _
      (hf.contDiffAt.comp _ (StagePlot.decode q).fst)
  have he l :
      (S₀ E).integrand (fun q => dt (f q.1)) p l = fun _ _ => f (p.1-l) := by
    funext i v
    rw [Step.integrand]
    change Icon.i₁ (vec i p.2 l v) (Icon.w₀ (ESU.leg 0) (f (p.1-l))) = _
    rw [(Icon.real E).cartan₀]
    simp [ESU.leg, vec_time]
  rw [(S₀ E).realize hg, Step.run, delay_eq]
  simp_rw [he, batch_const]

variable (E) in
def seed : Seed E :=
  ⟨(S₀ E).kernelLag, (S₁ E).kernelLag, (S₂ E).kernelLag, φ, b, μ⟩

theorem ok : (seed E).OK where
  valid₁ := (S₀ E).valid
  valid₂ := (S₁ E).valid
  valid₃ := (S₂ E).valid
  cutoff := cutoff
  cartan₀ := cartan₀
  cartan₁ := cartan₁
  cartan₂ := cartan₂
  temporal := temporal
  maps₁ L {_} hf p :=
    (S₀ E).maps (mapRows L.toContinuousLinearMap) L.toContinuousLinearMap
      (map_kernel₀ _) hf p
  maps₂ L {_} hf p :=
    (S₁ E).maps (mapTwo L.toContinuousLinearMap) (mapRows L.toContinuousLinearMap)
      (map_kernel₁ _) hf p
  maps₃ L {_} hf p :=
    (S₂ E).maps (mapRows L.toContinuousLinearMap) (mapTwo L.toContinuousLinearMap)
      (map_kernel₂ _) hf p
  density := μ_density
  edge₁ := (S₀ E).edge
  edge₂ := (S₁ E).edge
  edge₃ := (S₂ E).edge

theorem provider : LagPathAPI where
  seed _ := ⟨_, ok⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.Lag.SeedPath.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.SeedPath
