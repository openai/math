module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Cylinder jets and twists

Basic API for the rescaled C^k spaces (`cdGauge`), recentering,
and twists as pairs of real fields. In particular an echo-periodic
`IsCd` field has finite C^k gauge; convergence there is also
characterized by `TendsCOn` (local C^k convergence).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped _root_.ContDiff Topology FastInstances

variable {n : ℕ} {E F : Type*} {x : V n}

/-! ## Recenter and puncture -/

section

variable [AddCommMonoid E] [Module ℝ E]

@[simp] theorem recenter_zero (f : V n → E) : recenter 0 f = f :=
  funext fun x => by rw [recenter_apply, dy_zero]

theorem recenter_add (i j : ℤ) (f : V n → E) :
    recenter (i + j) f = recenter i (recenter j f) :=
  funext fun x => by rw [recenter_apply, add_comm i, dy_add]; rfl

@[simp] theorem recenter_neg_recenter (j : ℤ) (f : V n → E) :
    recenter (-j) (recenter j f) = f := by
  rw [← recenter_add, neg_add_cancel, recenter_zero]

@[simp] theorem recenter_recenter_neg (j : ℤ) (f : V n → E) :
    recenter j (recenter (-j) f) = f := by
  rw [← recenter_add, add_neg_cancel, recenter_zero]

theorem echo_iff_recenter (p : ℕ) (f : V n → E) :
    Echo p f ↔ recenter p f = f :=
  funext_iff.symm

end

@[simp] theorem puncture_at_zero [Zero E] (f : V n → E) : puncture f 0 = 0 :=
  by simp [puncture]

theorem puncture_eq [Zero E] (f : V n → E) (hx : x ≠ 0) : puncture f x = f x :=
  indicator_of_mem (show x ∈ ({0} : Set (V n))ᶜ from hx) f

theorem puncture_ev [Zero E] (f : V n → E) (hx : x ≠ 0) : puncture f =ᶠ[𝓝 x] f :=
  (eventually_ne_nhds hx).mono fun _ hy => puncture_eq f hy

/-! ## Smooth fields -/

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k l : ℕ∞ω} {f g : V n → E}

namespace IsCd

theorem of_le (hf : IsCd k f) (h : l ≤ k) : IsCd l f :=
  ⟨hf.at_zero, fun hx => (hf.contDiffAt hx).of_le h⟩

theorem continuousAt (hf : IsCd k f) (hx : x ≠ 0) : ContinuousAt f x :=
  (hf.contDiffAt hx).continuousAt

theorem differentiableAt (hf : IsCd k f) (hx : x ≠ 0) (hk : k ≠ 0) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt hx).differentiableAt hk

protected theorem zero : IsCd k (0 : V n → E) := ⟨rfl, fun _ => contDiffAt_const⟩

protected theorem add (hf : IsCd k f) (hg : IsCd k g) : IsCd k (f + g) :=
  ⟨by rw [Pi.add_apply, hf.at_zero, hg.at_zero, add_zero],
    fun hx => (hf.contDiffAt hx).add (hg.contDiffAt hx)⟩

protected theorem neg (hf : IsCd k f) : IsCd k (-f) :=
  ⟨by rw [Pi.neg_apply, hf.at_zero, neg_zero], fun hx => (hf.contDiffAt hx).neg⟩

protected theorem sub (hf : IsCd k f) (hg : IsCd k g) : IsCd k (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem const_smul (a : ℝ) (hf : IsCd k f) : IsCd k (a • f) :=
  ⟨by rw [Pi.smul_apply, hf.at_zero, smul_zero],
    fun hx => contDiffAt_const.smul (hf.contDiffAt hx)⟩

theorem post {φ : E → F} (hf : IsCd k f) (h0 : φ 0 = 0)
    (h : ∀ x : V n, x ≠ 0 → ContDiffAt ℝ k φ (f x)) :
    IsCd k (φ ∘ f) :=
  ⟨by rw [Function.comp_apply, hf.at_zero, h0],
    fun hx => (h _ hx).comp _ (hf.contDiffAt hx)⟩

theorem clm_comp (hf : IsCd k f) (L : E →L[ℝ] F) : IsCd k (L ∘ f) :=
  hf.post (map_zero _) (fun _ _ => L.contDiff.contDiffAt)

theorem prodMk (hf : IsCd k f) {h : V n → F} (hh : IsCd k h) :
    IsCd k (fun x => (f x, h x)) :=
  ⟨Prod.ext hf.at_zero hh.at_zero, fun hx => (hf.contDiffAt hx).prodMk (hh.contDiffAt hx)⟩

theorem recenter (hf : IsCd k f) (j : ℤ) : IsCd k (recenter j f) :=
  ⟨by rw [recenter_apply, dy_of_zero, hf.at_zero],
    fun hx => (hf.contDiffAt ((dy_eq_zero j).not.mpr hx)).comp _ (contDiff_dy j).contDiffAt⟩

end IsCd

theorem isCd_zero_iff : IsCd 0 f ↔ f 0 = 0 ∧ ∀ x, x ≠ 0 → ContinuousAt f x := by
  -- ContDiffAt zero means continuous on a neighborhood, which follows here since off zero is open.
  constructor
  · exact fun h => ⟨h.at_zero, fun _ => h.continuousAt⟩
  · rintro ⟨h, hc⟩
    have hh : ContDiffOn ℝ 0 f ({0}ᶜ) :=
      contDiffOn_zero.mpr fun y hy => (hc y hy).continuousWithinAt
    exact ⟨h, fun hx => hh.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)⟩

theorem isCd_puncture (h : ∀ x, x ≠ 0 → ContDiffAt ℝ k f x) : IsCd k (puncture f) :=
  ⟨puncture_at_zero f, fun hx => (h _ hx).congr_of_eventuallyEq (puncture_ev f hx)⟩

end

/-! ## Pointwise norms -/

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k l : ℕ} {f g : V n → E} {r : ℝ}

theorem cnorm_nonneg (k : ℕ) (f : V n → E) (x : V n) : 0 ≤ cnorm k f x :=
  jnorm_nonneg ..

theorem cnorm_zero (f : V n → E) (x : V n) : cnorm 0 f x = ‖f x‖ := by
  simp only [cnorm, jnorm_zero, rad_smul_dir]

theorem cnorm_mono (h : l ≤ k) : cnorm l f x ≤ cnorm k f x := jnorm_mono h

theorem norm_le_cnorm (k : ℕ) (f : V n → E) (x : V n) : ‖f x‖ ≤ cnorm k f x :=
  (cnorm_zero f x).symm.le.trans (cnorm_mono k.zero_le)

theorem cnorm_recenter (k : ℕ) (j : ℤ) (f : V n → E) (x : V n) :
    cnorm k (recenter j f) x = cnorm k f (dy j x) := by
  rw [cnorm, cnorm, rad_dy, dir_dy]
  simp only [recenter_apply, dy, mul_smul]

protected theorem Echo.cnorm {p : ℕ} (hf : Echo p f) (k : ℕ) : Echo p (cnorm k f) := by
  intro y
  rw [← cnorm_recenter, (echo_iff_recenter ..).mp hf]

theorem IsCd.unit {m : ℕ∞ω} (hf : IsCd m f) (hx : x ≠ 0) :
    ContDiffAt ℝ m (fun y => f (rad x • y)) (dir x) := by
  have h : ContDiffAt ℝ m f (rad x • dir x) := by
    rw [rad_smul_dir]
    exact hf.contDiffAt hx
  have h₁ : ContDiffAt ℝ m (fun _ => rad x) (dir x) := contDiffAt_const
  exact h.comp _ (h₁.smul contDiffAt_id)

theorem cnorm_add (hf : IsCd k f) (hg : IsCd k g) (hx : x ≠ 0) :
    cnorm k (f + g) x ≤ cnorm k f x + cnorm k g x :=
  jnorm_add (hf.unit hx) (hg.unit hx)

theorem cnorm_const_smul (a : ℝ) (hf : IsCd k f) (hx : x ≠ 0) :
    cnorm k (a • f) x = |a| * cnorm k f x :=
  jnorm_const_smul a (hf.unit hx)

theorem cnorm_clm_comp (L : E →L[ℝ] F) (hf : IsCd k f) (hx : x ≠ 0) :
    cnorm k (L ∘ f) x ≤ ‖L‖ * cnorm k f x :=
  jnorm_clm_comp L (hf.unit hx)

private theorem jnorm_dilate {a : ℝ} (ha : 0 ≤ a) (hf : ContDiffAt ℝ k f (a • x)) :
    jnorm k (fun y => f (a • y)) x ≤ (max 1 a)^k * jnorm k f (a • x) := by
  let L : V n →L[ℝ] V n := a • ContinuousLinearMap.id ℝ _
  have hL : ‖L‖ ≤ a := L.opNorm_le_bound ha fun y => by
    change ‖a • y‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  exact (jnorm_comp_clm L hf).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl hL) _) (jnorm_nonneg ..))

theorem cnorm_le_jnorm (hf : ContDiffAt ℝ k f x) :
    cnorm k f x ≤ (max 1 (rad x))^k * jnorm k f x := by
  simpa only [cnorm, rad_smul_dir] using jnorm_dilate (x := dir x) (f := f) (k := k) (rad_nonneg x)
    (by rwa [rad_smul_dir])

theorem jnorm_le_cnorm (hf : IsCd k f) (hx : x ≠ 0) :
    jnorm k f x ≤ (max 1 (rad x)⁻¹)^k * cnorm k f x := by
  have h : 0 < rad x := rad_pos_iff.mpr hx
  have e : (fun y => f (rad x • (rad x)⁻¹ • y)) = f :=
    funext fun y => congrArg f (smul_inv_smul₀ h.ne' y)
  simpa only [cnorm, dir, e] using jnorm_dilate (x := x) (inv_nonneg.mpr h.le) (hf.unit hx)

end

/-! ## The uniform C^k gauge -/

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k l : ℕ} {f g : V n → E} {r s : ℝ}

namespace CdBall

theorem mono (hf : CdBall k f r) (h : r ≤ s) : CdBall k f s :=
  ⟨hf.isCd, hf.nonneg.trans h, fun hx => (hf.bound hx).trans h⟩

theorem lower (hf : CdBall k f r) (h : l ≤ k) : CdBall l f r :=
  ⟨hf.isCd.of_le (by exact_mod_cast h), hf.nonneg,
    fun hx => (cnorm_mono h).trans (hf.bound hx)⟩

theorem recenter (hf : CdBall k f r) (j : ℤ) : CdBall k (recenter j f) r :=
  ⟨hf.isCd.recenter j, hf.nonneg, fun hx =>
    (cnorm_recenter ..).le.trans (hf.bound ((dy_eq_zero j).not.mpr hx))⟩

theorem eval (hf : CdBall k f r) (x : V n) : ‖f x‖ ≤ r := by
  by_cases hx : x = 0
  · simpa [hx, hf.isCd.at_zero] using hf.nonneg
  exact (norm_le_cnorm ..).trans (hf.bound hx)

theorem clm_comp (hf : CdBall k f r) (L : E →L[ℝ] F) :
    CdBall k (L ∘ f) (‖L‖ * r) :=
  ⟨hf.isCd.clm_comp L, mul_nonneg (norm_nonneg _) hf.nonneg,
    fun hx => (cnorm_clm_comp L hf.isCd hx).trans
      (mul_le_mul_of_nonneg_left (hf.bound hx) (norm_nonneg _))⟩

end CdBall

theorem cdGauge_valid (k : ℕ) : (cdGauge (n := n) (E := E) k).Valid where
  nonneg _ _ := CdBall.nonneg
  mono _ _ _ := CdBall.mono
  closed _ r h :=
    ⟨(h _ (lt_add_one r)).isCd,
      le_of_forall_gt_imp_ge_of_dense fun _ hs => (h _ hs).nonneg,
      fun hx => le_of_forall_gt_imp_ge_of_dense fun _ hs => (h _ hs).bound hx⟩
  zero := ⟨.zero, le_rfl, fun _ => jnorm_zero_fun.le⟩
  add _ _ _ _ hf hg :=
    ⟨hf.isCd.add hg.isCd, add_nonneg hf.nonneg hg.nonneg, fun hx =>
      (cnorm_add hf.isCd hg.isCd hx).trans (add_le_add (hf.bound hx) (hg.bound hx))⟩
  smul a _ _ hf :=
    ⟨hf.isCd.const_smul a, mul_nonneg (abs_nonneg _) hf.nonneg, fun hx =>
      (cnorm_const_smul a hf.isCd hx).le.trans
        (mul_le_mul_of_nonneg_left (hf.bound hx) (abs_nonneg _))⟩

theorem cdGauge_separated (k : ℕ) : (cdGauge (n := n) (E := E) k).Separated :=
  fun _ hf => funext fun x => norm_le_zero_iff.mp (CdBall.eval hf x)

end

/-! ## Convergence -/

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} {l : Filter ι} {k : ℕ} {f : ι → V n → E} {g : V n → E} {r : ℝ}

theorem cnorm_zero_fun : cnorm k (0 : V n → E) x = 0 := jnorm_zero_fun

theorem tendsto_cnorm {y : ι → V n} (hx : x ≠ 0) (hy : Tendsto y l (𝓝 x))
    (h : TendsCAt k l f g x) :
    Tendsto (fun i => cnorm k (f i) (y i)) l (𝓝 (cnorm k g x)) := by
  have hs : TendsCAt k l (fun i z => rad (y i) • z) (fun z => rad x • z) (dir x) :=
    (tendsCAt_const (continuous_rad.continuousAt.tendsto.comp hy)).smul tendsCAt_id
  have h' : TendsCAt k l f g (rad x • dir x) := by rwa [rad_smul_dir]
  have hh := (hs.andThen h').tendsto_jnorm (k := k) le_rfl
  have hy' : Tendsto (fun i => (i, dir (y i))) l (l ×ˢ 𝓝 (dir x)) :=
    tendsto_id.prodMk ((contDiffAt_dir (k := 0) hx).continuousAt.tendsto.comp hy)
  have hc := hh.comp hy'
  exact hc

theorem continuousAt_cnorm (hx : x ≠ 0) (h : ContDiffAt ℝ k g x) :
    ContinuousAt (cnorm k g) x :=
  tendsto_cnorm hx tendsto_id h.tendsCAt

/-- Balls are closed for local C^k convergence. -/
theorem cdBall_of_tendsCOn [l.NeBot] (h : TendsCOn k l f g ({0}ᶜ)) (hg : g 0 = 0)
    (hf : ∀ᶠ i in l, CdBall k (f i) r) : CdBall k g r :=
  ⟨⟨hg, fun hx => (h _ hx).contDiffAt⟩, hf.exists.choose_spec.nonneg, fun hx =>
    le_of_tendsto (tendsto_cnorm hx tendsto_const_nhds (h _ hx))
      (hf.mono fun _ hi => hi.bound hx)⟩

private theorem local_jnorm_bound (k : ℕ) (hx : x ≠ 0) : ∃ C > 0, ∀ᶠ y in 𝓝 x,
    ∀ h : V n → E, ∀ r, CdBall k h r → ContDiffAt ℝ k h y ∧ jnorm k h y ≤ C * r := by
  let B : V n → ℝ := fun y => (max 1 (rad y)⁻¹)^k
  have hb : ContinuousAt B x :=
    (continuousAt_const.max
      (continuous_rad.continuousAt.inv₀ (rad_eq_zero.not.mpr hx))).pow _
  have hbx : 0 ≤ B x := by dsimp [B]; positivity
  refine ⟨_, lt_of_le_of_lt hbx (lt_add_one _), ?_⟩
  filter_upwards [eventually_ne_nhds hx, hb.tendsto.eventually_le_const (lt_add_one _)]
    with y hy hb' h r hh
  exact ⟨hh.isCd.contDiffAt hy,
    (jnorm_le_cnorm hh.isCd hy).trans
      (mul_le_mul hb' (hh.bound hy) (cnorm_nonneg ..) (hbx.trans (lt_add_one _).le))⟩

/-- One spare derivative suffices for local compactness. -/
theorem cd_ascoli [FiniteDimensional ℝ E] [l.NeBot]
    (h : Tendsto f l (𝓝 g)) (hf : ∀ᶠ i in l, CdBall (k + 1) (f i) r) :
    TendsCOn k l f g ({0}ᶜ) := by
  intro x hx
  obtain ⟨C, -, hb⟩ := local_jnorm_bound (E := E) (k + 1) hx
  refine TendsCAt.ascoli_of_pointwise (B := C * r) ?_
    (.of_forall (tendsto_pi_nhds.mp h))
  filter_upwards [tendsto_fst.eventually hf, tendsto_snd.eventually hb] with z hi h'
  exact ⟨by simpa only [Nat.cast_add, Nat.cast_one] using (h' _ _ hi).1, (h' _ _ hi).2⟩

theorem of_cd_small (h : ∀ ε > 0, ∀ᶠ i in l, CdBall k (f i) ε) :
    TendsCOn k l f 0 ({0}ᶜ) := by
  intro x hx
  obtain ⟨C, hC, hb⟩ := local_jnorm_bound (E := E) k hx
  apply TendsCAt.of_tendsto_jnorm
  · filter_upwards [tendsto_fst.eventually (h 1 one_pos), tendsto_snd.eventually hb]
      with z hi h'
    exact (h' _ _ hi).1
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [tendsto_fst.eventually (h _ (div_pos (half_pos hε) hC)),
      tendsto_snd.eventually hb] with z hi h'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (jnorm_nonneg ..)]
    exact (h' _ _ hi).2.trans_lt (by rw [mul_div_cancel₀ _ hC.ne']; exact half_lt_self hε)

theorem of_cdGauge_tendsto (hg : IsCd k g) (h : (cdGauge k).Tendsto f l g) :
    TendsCOn k l f g ({0}ᶜ) := by
  have hh : TendsCOn k l (fun i => f i - g) 0 ({0}ᶜ) := of_cd_small h
  intro x hx
  have h' : TendsCAt k l (fun i => f i - g + g) (0 + g) x :=
    (hh x hx).add (hg.contDiffAt hx).tendsCAt
  simpa only [sub_add_cancel, zero_add] using h'

private theorem eventually_good_on {K : Set (V n)} (hK : IsCompact K) (h₀ : 0 ∉ K)
    (h : TendsCOn k l f 0 ({0}ᶜ)) (hr : 0 < r) :
    ∀ᶠ i in l, ∀ y ∈ K, ContDiffAt ℝ k (f i) y ∧ cnorm k (f i) y ≤ r := by
  apply hK.eventually_all
  intro y hy
  have hy₀ : y ≠ 0 := by rintro rfl; exact h₀ hy
  exact ((h y hy₀).eventually_contDiffAt le_rfl (by simp)).and
    ((tendsto_cnorm hy₀ tendsto_snd ((h y hy₀).reindex tendsto_fst)).eventually_le_const
      (by rwa [cnorm_zero_fun]))

theorem cdBall_of_band {a : ℝ} {p : ℤ} (hp : 0 < p)
    (hg : g 0 = 0) (hr : 0 ≤ r)
    (h : ∀ j : ℤ, ∀ y ∈ band a (a + shift p),
      ContDiffAt ℝ k (recenter (j*p) g) y ∧ cnorm k (recenter (j*p) g) y ≤ r) :
    CdBall k g r := by
  have h' (y : V n) (hy : y ≠ 0) : ContDiffAt ℝ k g y ∧ cnorm k g y ≤ r := by
    obtain ⟨m, hm⟩ := exists_dy_mem_band hy a hp
    obtain ⟨hc, hb⟩ := h (-m) _ hm
    rw [neg_mul] at hc hb
    rw [cnorm_recenter, dy_neg_dy] at hb
    have hc' : ContDiffAt ℝ k (recenter (m*p) (recenter (-(m*p)) g)) y :=
      hc.comp _ (contDiff_dy _).contDiffAt
    rw [recenter_recenter_neg] at hc'
    exact ⟨hc', hb⟩
  exact ⟨⟨hg, fun hy => (h' _ hy).1⟩, hr, fun hy => (h' _ hy).2⟩

private theorem ev_all {P : ι → ℤ → Prop} (h : ∀ j : ι → ℤ, ∀ᶠ i in l, P i (j i)) :
    ∀ᶠ i in l, ∀ m, P i m := by
  classical
  filter_upwards [h (fun i => Classical.epsilon fun m => ¬ P i m)] with i hi m
  by_contra h'
  exact Classical.epsilon_spec (p := fun m => ¬ P i m) ⟨m, h'⟩ hi

theorem cd_small_iff_recenter (h₀ : ∀ᶠ i in l, f i 0 = 0) :
    (∀ ε > 0, ∀ᶠ i in l, CdBall k (f i) ε) ↔
      ∀ j : ι → ℤ, TendsCOn k l (fun i => recenter (j i) (f i)) 0 ({0}ᶜ) := by
  constructor
  · exact fun h j => of_cd_small fun ε hε => (h ε hε).mono fun _ hi => hi.recenter _
  · intro h ε hε
    have hall : ∀ᶠ i in l, ∀ j : ℤ, ∀ y ∈ band 0 (0 + shift 1),
        ContDiffAt ℝ k (recenter j (f i)) y ∧ cnorm k (recenter j (f i)) y ≤ ε :=
      ev_all fun j => eventually_good_on (isCompact_band ..) (fun h' => h'.1 rfl) (h j) hε
    exact (h₀.and hall).mono fun _ hi =>
      cdBall_of_band (a := 0) one_pos hi.1 hε.le fun _ => hi.2 _

theorem IsCd.bdd_cnorm {K : Set (V n)} (hg : IsCd k g) (hK : IsCompact K) (h₀ : 0 ∉ K) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, cnorm k g x ≤ C := by
  have hc : ContinuousOn (cnorm k g) K := by
    intro x hx
    have hx₀ : x ≠ 0 := by rintro rfl; exact h₀ hx
    exact (continuousAt_cnorm hx₀ (hg.contDiffAt hx₀)).continuousWithinAt
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hc).bddAbove
  exact ⟨_, le_max_left 0 C, fun _ hx => (hC (mem_image_of_mem _ hx)).trans (le_max_right ..)⟩

variable {p : ℕ}

theorem Echo.cdBall_of_band {a : ℝ} (he : Echo p g) (hp : 0 < p)
    (hg : g 0 = 0) (hr : 0 ≤ r)
    (h : ∀ y ∈ band a (a + shift p), ContDiffAt ℝ k g y ∧ Cyl.cnorm k g y ≤ r) :
    CdBall k g r := by
  refine Cyl.cdBall_of_band (a := a) (Int.natCast_pos.mpr hp) hg hr fun j => ?_
  rw [show recenter (j*p) g = g from funext (he.int_mul j)]
  exact h

theorem Echo.cd_mem (he : Echo p g) (hp : 0 < p) (hg : IsCd k g) :
    (cdGauge k).mem g := by
  obtain ⟨C, hC, hb⟩ := hg.bdd_cnorm (isCompact_band 0 (0 + shift p)) (fun h => h.1 rfl)
  exact ⟨C, he.cdBall_of_band (a := 0) hp hg.at_zero hC
    fun x hx => ⟨hg.contDiffAt hx.1, hb x hx⟩⟩

theorem cdGauge_tendsto_iff_echo (hp : 0 < p)
    (hf : ∀ᶠ i in l, f i 0 = 0 ∧ Echo p (f i)) (hg : IsCd k g) (he : Echo p g) :
    (cdGauge k).Tendsto f l g ↔ TendsCOn k l f g ({0}ᶜ) := by
  refine ⟨of_cdGauge_tendsto hg, fun h ε hε => ?_⟩
  have h' : TendsCOn k l (fun i => f i - g) 0 ({0}ᶜ) := by
    rw [← sub_self g]
    exact fun x hx => (h x hx).sub (hg.contDiffAt hx).tendsCAt
  filter_upwards [hf, eventually_good_on (isCompact_band 0 (0 + shift p))
    (fun h => h.1 rfl) h' hε] with i hi hb
  have hei : Echo p (f i - g) := fun x => congrArg₂ (· - ·) (hi.2 x) (he x)
  exact hei.cdBall_of_band hp (by rw [Pi.sub_apply, hi.1, hg.at_zero, sub_self]) hε.le hb

end

/-! ## Rescaled partial derivatives -/

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : V n → E} (i : Fin n)

@[simp] theorem rpd_at_zero (f : V n → E) : rpd i f 0 = 0 := by
  rw [rpd, rad_zero, zero_smul]

theorem rpd_zero : rpd i (0 : V n → E) = 0 :=
  funext fun _ => by rw [rpd, pd_zero, smul_zero]; rfl

theorem rpd_congr (h : f =ᶠ[𝓝 x] g) : rpd i f x = rpd i g x := by
  rw [rpd, rpd, h.pd_eq]

theorem rpd_puncture (f : V n → E) : rpd i (puncture f) = rpd i f := by
  funext x
  by_cases hx : x = 0
  · simp only [hx, rpd_at_zero]
  exact rpd_congr i (puncture_ev _ hx)

theorem rpd_const_smul (a : ℝ) (f : V n → E) : rpd i (a • f) = a • rpd i f :=
  funext fun _ => by rw [Pi.smul_apply, rpd, rpd, pd_const_smul, smul_comm]

theorem rpd_neg (f : V n → E) : rpd i (-f) = -rpd i f :=
  funext fun _ => by rw [Pi.neg_apply, rpd, rpd, pd_neg, smul_neg]

theorem rpd_add (hf : IsCd 1 f) (hg : IsCd 1 g) :
    rpd i (f + g) = rpd i f + rpd i g := by
  funext x
  rw [Pi.add_apply]
  by_cases hx : x = 0
  · simp only [hx, rpd_at_zero, add_zero]
  unfold rpd
  rw [pd_add (hf.differentiableAt hx one_ne_zero) (hg.differentiableAt hx one_ne_zero), smul_add]

theorem rpd_sub (hf : IsCd 1 f) (hg : IsCd 1 g) :
    rpd i (f - g) = rpd i f - rpd i g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, rpd_add _ hf hg.neg, rpd_neg]

theorem rpd_smul {u : V n → ℝ} (hu : IsCd 1 u) (hf : IsCd 1 f) :
    rpd i (u • f) = rpd i u • f + u • rpd i f := by
  funext x
  change _ = rpd i u x • f x + u x • rpd i f x
  by_cases hx : x = 0
  · simp only [hx, rpd_at_zero, zero_smul, smul_zero, add_zero]
  unfold rpd
  rw [pd_smul (hu.differentiableAt hx one_ne_zero) (hf.differentiableAt hx one_ne_zero),
    smul_add, smul_comm (rad x) (u x), smul_assoc]

theorem rpd_clm_comp (L : E →L[ℝ] F) (hf : IsCd 1 f) : rpd i (L ∘ f) = L ∘ rpd i f := by
  funext x
  rw [Function.comp_apply]
  by_cases hx : x = 0
  · simp only [hx, rpd_at_zero, map_zero]
  rw [rpd, rpd, Function.comp_def, pd_clm_comp _ (hf.differentiableAt hx one_ne_zero), map_smul]

theorem rpd_dilate (f : V n → E) {a : ℝ} (ha : 0 ≤ a) :
    rpd i (fun y => f (a • y)) = fun y => rpd i f (a • y) := by
  funext y
  simp only [rpd, pd, fderiv_comp_smul, smul_apply, rad_smul,
    abs_of_nonneg ha, smul_smul, mul_comm]

theorem rpd_recenter (j : ℤ) (f : V n → E) :
    rpd i (recenter j f) = recenter j (rpd i f) :=
  rpd_dilate i f (show 0 ≤ (2 : ℝ)^j by positivity)

protected theorem Echo.rpd {p : ℕ} (he : Echo p f) : Echo p (rpd i f) := by
  rw [echo_iff_recenter] at he ⊢
  rw [← rpd_recenter, he]

protected theorem IsCd.rpd {k l : ℕ∞ω} (hf : IsCd k f) (h : l + 1 ≤ k) :
    IsCd l (rpd i f) :=
  ⟨rpd_at_zero .., fun hx => (contDiffAt_rad hx).smul ((hf.contDiffAt hx).pd i h)⟩

theorem cnorm_rpd {k : ℕ} (hf : IsCd (k + 1) f) (hx : x ≠ 0) :
    cnorm k (rpd i f) x ≤ 2 ^ k * jnorm k rad (dir x) * cnorm (k + 1) f x := by
  rw [cnorm, ← rpd_dilate i f (rad_nonneg x)]
  have hu := hf.unit hx
  exact (jnorm_smul (contDiffAt_rad (dir_eq_zero.not.mpr hx)) (hu.pd i le_rfl)).trans
    (mul_le_mul_of_nonneg_left (jnorm_pd hu i) (mul_nonneg (by positivity) (jnorm_nonneg ..)))

/-- A uniform bound with loss of one derivative. -/
theorem exists_cd_rpd_bound (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i : Fin n, ∀ f : V n → E, ∀ r, CdBall (k + 1) f r →
      CdBall k (rpd i f) (C * r) := by
  have hc : ContinuousOn (fun x : V n => 2 ^ k * jnorm k rad x) (band 0 0) :=
    continuousOn_const.mul fun _ hx =>
      (contDiffAt_rad hx.1).continuousAt_jnorm.continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_band ..).image_of_continuousOn hc).bddAbove
  refine ⟨_, le_max_left 0 C, fun j g r hg => ?_⟩
  have hg' : IsCd (k + 1) g := by
    simpa only [Nat.cast_add, Nat.cast_one] using hg.isCd
  refine ⟨hg'.rpd j le_rfl, mul_nonneg (le_max_left ..) hg.nonneg, ?_⟩
  intro x hx
  have hd : dir x ∈ band 0 0 := by
    rw [mem_band_iff, rad_dir hx, Real.exp_zero]; exact ⟨le_rfl, le_rfl⟩
  exact (cnorm_rpd j hg' hx).trans (mul_le_mul
    ((hC (mem_image_of_mem _ hd)).trans (le_max_right ..)) (hg.bound hx)
    (cnorm_nonneg ..) (le_max_left ..))

end

/-! ## Combining fields -/

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : V n → E} {g : V n → F} {l : ℕ∞ω} {k : ℕ} {r s : ℝ}

protected theorem IsCd.sum {ι : Type*} {u : ι → V n → E} {t : Finset ι}
    (h : ∀ i ∈ t, IsCd l (u i)) : IsCd l (∑ i ∈ t, u i) :=
  Finset.sum_induction _ _ (fun _ _ => IsCd.add) .zero h

protected theorem IsCd.smul {a : V n → ℝ} (ha : IsCd l a) (hf : IsCd l f) :
    IsCd l (a • f) :=
  ⟨show a 0 • f 0 = 0 by rw [hf.at_zero, smul_zero],
    fun hx => (ha.contDiffAt hx).smul (hf.contDiffAt hx)⟩

protected theorem CdBall.smul {a : V n → ℝ} (ha : CdBall k a s) (hf : CdBall k f r) :
    CdBall k (a • f) (2 ^ k * s * r) := by
  have h2 : 0 ≤ (2 : ℝ)^k := by positivity
  exact ⟨ha.isCd.smul hf.isCd, mul_nonneg (mul_nonneg h2 ha.nonneg) hf.nonneg, fun hx =>
    (jnorm_smul (ha.isCd.unit hx) (hf.isCd.unit hx)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (ha.bound hx) h2) (hf.bound hx)
      (jnorm_nonneg ..) (mul_nonneg h2 ha.nonneg))⟩

theorem CdBall.prodMk (hf : CdBall k f r) (hg : CdBall k g r) :
    CdBall k (fun x => (f x, g x)) r :=
  ⟨hf.isCd.prodMk hg.isCd, hf.nonneg, fun hx =>
    (jnorm_prodMk (hf.isCd.unit hx) (hg.isCd.unit hx)).le.trans
      (max_le (hf.bound hx) (hg.bound hx))⟩

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem IsCd.bilinear (B : E →L[ℝ] F →L[ℝ] G) (hf : IsCd l f) (hg : IsCd l g) :
    IsCd l (fun x => B (f x) (g x)) :=
  ⟨by rw [hg.at_zero, map_zero], fun hx =>
    ((hf.clm_comp B).contDiffAt hx).clm_apply (hg.contDiffAt hx)⟩

theorem CdBall.bilinear (B : E →L[ℝ] F →L[ℝ] G) (hf : CdBall k f r) (hg : CdBall k g s) :
    CdBall k (fun x => B (f x) (g x)) (‖B‖ * (2 ^ k * r * s)) := by
  have h2 : 0 ≤ (2 : ℝ)^k := by positivity
  refine ⟨hf.isCd.bilinear B hg.isCd, mul_nonneg (norm_nonneg _)
    (mul_nonneg (mul_nonneg h2 hf.nonneg) hg.nonneg), fun hx =>
    (jnorm_bilinear B (hf.isCd.unit hx) (hg.isCd.unit hx)).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.bound hx) h2) (hg.bound hx)
    (jnorm_nonneg ..) (mul_nonneg h2 hf.nonneg)

variable {ι : Type*} [Fintype ι] {W : ι → Type*}
  [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
  {p : V n → ∀ i, W i}

theorem isCd_pi : IsCd l p ↔ ∀ i, IsCd l (fun x => p x i) :=
  ⟨fun h i => ⟨congrFun h.at_zero i, fun hx => contDiffAt_pi.mp (h.contDiffAt hx) i⟩,
    fun h => ⟨funext fun i => (h i).at_zero,
      fun hx => contDiffAt_pi.mpr fun i => (h i).contDiffAt hx⟩⟩

theorem CdBall.apply (hp : CdBall k p r) (i : ι) : CdBall k (fun x => p x i) r :=
  ⟨isCd_pi.mp hp.isCd i, hp.nonneg, fun hx =>
    (jnorm_apply (hp.isCd.unit hx) i).trans (hp.bound hx)⟩

theorem cdBall_pi (hr : 0 ≤ r) : CdBall k p r ↔ ∀ i, CdBall k (fun x => p x i) r := by
  refine ⟨fun hp => hp.apply, fun h => ?_⟩
  have hp : IsCd k p := isCd_pi.mpr fun i => (h i).isCd
  exact ⟨hp, hr, fun hx => (jnorm_pi_le_iff (hp.unit hx) hr).mpr fun i => (h i).bound hx⟩

end

/-! ## Two-sheet twist algebra -/

open scoped ComplexConjugate

private theorem cscaleMat_mul (a b : ℂ) (i j : Fin 2) :
    cscaleMat (a * b) i j = ∑ k, cscaleMat a i k * cscaleMat b k j := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, cscaleMat, sub_eq_add_neg, add_comm]

theorem cscaleMat_conj (a : ℂ) (i j : Fin 2) :
    cscaleMat (conj a) i j = cscaleMat a j i := by
  fin_cases i <;> fin_cases j <;> simp [cscaleMat]

theorem abs_cscaleMat_le (a : ℂ) (i j : Fin 2) : |cscaleMat a i j| ≤ ‖a‖ := by
  fin_cases i <;> fin_cases j <;>
    simp [cscaleMat, Complex.abs_re_le_norm, Complex.abs_im_le_norm]

theorem continuous_cscaleMat (i j : Fin 2) : Continuous (fun a => cscaleMat a i j) := by
  fin_cases i <;> fin_cases j
  · exact Complex.continuous_re
  · exact Complex.continuous_im.neg
  · exact Complex.continuous_im
  · exact Complex.continuous_re

section

variable {G : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

theorem cscale_fst (a : ℂ) (u : Fin 2 → E) :
    cscale a u 0 = a.re • u 0 - a.im • u 1 := by
  simp [cscale_apply, Fin.sum_univ_two, cscaleMat, sub_eq_add_neg]

theorem cscale_snd (a : ℂ) (u : Fin 2 → E) :
    cscale a u 1 = a.im • u 0 + a.re • u 1 := by
  simp [cscale_apply, Fin.sum_univ_two, cscaleMat]

theorem cscale_real (a : ℝ) (u : Fin 2 → E) :
    cscale a u = a • u := by
  funext i
  fin_cases i
  · simpa using cscale_fst (a : ℂ) u
  · simpa using cscale_snd (a : ℂ) u

@[simp] theorem cscale_one (u : Fin 2 → E) : cscale 1 u = u := by
  simpa using cscale_real 1 u

@[simp] theorem cscale_zero (u : Fin 2 → E) : cscale 0 u = 0 := by
  simpa using cscale_real 0 u

theorem cscale_add (a b : ℂ) (u : Fin 2 → E) :
    cscale (a + b) u = cscale a u + cscale b u := by
  have h (i j : Fin 2) : cscaleMat (a + b) i j = cscaleMat a i j + cscaleMat b i j := by
    fin_cases i <;> fin_cases j <;> simp [cscaleMat, add_comm]
  funext i
  simp only [Pi.add_apply, cscale_apply, h, add_smul, Finset.sum_add_distrib]

theorem cscale_mul (a b : ℂ) (u : Fin 2 → E) :
    cscale (a * b) u = cscale a (cscale b u) := by
  funext i
  simp only [cscale_apply, cscaleMat_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem cscale_map (L : E →ₗ[ℝ] F) (a : ℂ) (u : Fin 2 → E) :
    cscale a (L ∘ u) = L ∘ cscale a u := by
  funext i
  simp only [cscale_apply, Function.comp_apply, map_sum, map_smul]

theorem map_cscale (L : E →ₗ[ℝ] F) (a : ℂ) (u : Fin 2 → E) (i : Fin 2) :
    L (cscale a u i) = cscale a (fun j => L (u j)) i :=
  congrFun (cscale_map L a u).symm i

theorem cscale_eval {X : Type*} (a : ℂ) (u : Fin 2 → X → E) (i : Fin 2) (x : X) :
    cscale a u i x = cscale a (fun j => u j x) i := by
  simp only [cscale_apply, Finset.sum_apply, Pi.smul_apply]

theorem pair_cscale_left (B : E →ₗ[ℝ] F →ₗ[ℝ] G) (a : ℂ) (u : Fin 2 → E) (v : Fin 2 → F) :
    ∑ i, B (cscale a u i) (v i) = ∑ i, B (u i) (cscale (conj a) v i) := by
  simp only [cscale_apply, cscaleMat_conj, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply]
  exact Finset.sum_comm

theorem pair_cscale (B : E →ₗ[ℝ] F →ₗ[ℝ] G) (z : Circle) (u : Fin 2 → E) (v : Fin 2 → F) :
    ∑ i, B (cscale z u i) (cscale z v i) = ∑ i, B (u i) (v i) := by
  have h : conj (z : ℂ) * z = 1 := by simp [Complex.conj_mul']
  rw [pair_cscale_left, ← cscale_mul, h, cscale_one]

theorem cscale_ball {q : Gauge E} (hq : q.Valid) {r : ℝ} {u : Fin 2 → E}
    (hu : ∀ i, q (u i) r) (a : ℂ) (i : Fin 2) :
    q (cscale a u i) (2 * ‖a‖ * r) := by
  rw [cscale_apply, mul_assoc, show 2 * (‖a‖ * r) = ∑ _j : Fin 2, ‖a‖ * r by simp]
  exact hq.sum fun j _ => hq.mono (hq.smul _ (hu j))
    (mul_le_mul_of_nonneg_right (abs_cscaleMat_le ..) (hq.nonneg (hu j)))

theorem tendsto_cscale [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {ι : Type*} {l : Filter ι} {u : ι → Fin 2 → E} {v : Fin 2 → E}
    {a : ι → ℂ} {b : ℂ} (ha : Tendsto a l (𝓝 b)) (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => cscale (a i) (u i)) l (𝓝 (cscale b v)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [cscale_apply]
  exact tendsto_finsetSum _ fun k _ =>
    (((continuous_cscaleMat j k).tendsto _).comp ha).smul (tendsto_pi_nhds.mp hu k)

variable {z : Circle} {u v : Fin 2 → E}

theorem Twisted.map {A : E → E} {B : F → F} (hu : Twisted A z u) (L : E →ₗ[ℝ] F)
    (h : ∀ i, B (L (u i)) = L (A (u i))) :
    Twisted B z (fun i => L (u i)) := by
  intro i
  rw [h i, hu i, map_cscale]

variable {A : E →ₗ[ℝ] E}

protected theorem Twisted.zero : Twisted A z 0 := fun i => by
  rw [map_zero, Pi.zero_apply, map_zero]

protected theorem Twisted.add (hu : Twisted A z u) (hv : Twisted A z v) :
    Twisted A z (u + v) := fun i => by
  rw [map_add, Pi.add_apply, map_add, hu i, hv i]; rfl

protected theorem Twisted.smul (hu : Twisted A z u) (a : ℝ) :
    Twisted A z (a • u) := fun i => by
  rw [map_smul, Pi.smul_apply, map_smul, hu i]; rfl

protected theorem Twisted.neg (hu : Twisted A z u) : Twisted A z (-u) := by
  simpa using hu.smul (-1)

protected theorem Twisted.sub (hu : Twisted A z u) (hv : Twisted A z v) :
    Twisted A z (u - v) :=
  sub_eq_add_neg u v ▸ hu.add hv.neg

protected theorem Twisted.cscale (hu : Twisted A z u) (a : ℂ) :
    Twisted A z (cscale a u) := fun i => by
  rw [map_cscale, show (fun j => A (u j)) = Cyl.cscale z u from funext hu,
    ← cscale_mul, ← cscale_mul, mul_comm]

end

theorem Twisted.comp [AddCommGroup E] [Module ℝ E]
    {A B : E →ₗ[ℝ] E} {z w : Circle} {u : Fin 2 → E}
    (hA : Twisted A z u) (hB : Twisted B w u) :
    Twisted (A.comp B) (z * w) u := by
  intro i
  rw [LinearMap.comp_apply, hB i, map_cscale,
    show (fun j => A (u j)) = Cyl.cscale z u from funext hA,
    ← cscale_mul, Circle.coe_mul, mul_comm]

theorem Twisted.inverse [AddCommGroup E] [Module ℝ E]
    {A B : E →ₗ[ℝ] E} {z : Circle} {u : Fin 2 → E}
    (h : Twisted A z u) (hB : Function.LeftInverse B A) :
    Twisted B z⁻¹ u := by
  have h' : u = Cyl.cscale z (fun i => B (u i)) := funext fun i => by
    rw [← map_cscale, ← h i, hB]
  have he := congrArg (Cyl.cscale (E := E) (z⁻¹ : Circle)) h'
  rw [← cscale_mul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, cscale_one] at he
  exact congrFun he.symm

section

variable [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]
  {p : ℕ} {z : Circle} {u v : Fin 2 → V n → E}

theorem twists_iff : Twists p z u ↔
    ∀ i x, u i (dy p x) = cscale z (fun j => u j x) i :=
  ⟨fun h i x => (congrFun (h i) x).trans (cscale_eval ..),
    fun h i => funext fun x => (h i x).trans (cscale_eval ..).symm⟩

theorem twists_one_iff : Twists p 1 u ↔ ∀ i, Echo p (u i) := by
  simp only [Twists, Twisted, Circle.coe_one, cscale_one, echo_iff_recenter]

theorem Twists.int_mul (h : Twists p z u) (m : ℤ) :
    Twisted (recenter (m * p)) (z ^ m) u := by
  have e (i j : ℤ) : recenter (n := n) (E := E) (i + j) =
      (recenter i).comp (recenter j) :=
    LinearMap.ext (recenter_add i j)
  induction m using Int.induction_on with
  | zero =>
    intro i
    rw [zero_mul, recenter_zero, zpow_zero, Circle.coe_one, cscale_one]
  | succ i ih =>
    rw [add_mul, one_mul, zpow_add_one, e]
    exact ih.comp h
  | pred i ih =>
    rw [sub_mul, one_mul, zpow_sub, zpow_one, sub_eq_add_neg (_ * _) _, e]
    exact ih.comp (Twisted.inverse h (recenter_neg_recenter _))

theorem Twists.mul (h : Twists p z u) (m : ℕ) : Twists (m * p) (z ^ m) u := by
  rw [Twists, Nat.cast_mul]
  simpa only [zpow_natCast] using h.int_mul m

protected theorem Twists.zero : Twists p z (0 : Fin 2 → V n → E) := Twisted.zero

protected theorem Twists.add (hu : Twists p z u) (hv : Twists p z v) : Twists p z (u + v) :=
  Twisted.add hu hv

protected theorem Twists.sub (hu : Twists p z u) (hv : Twists p z v) : Twists p z (u - v) :=
  Twisted.sub hu hv

protected theorem Twists.neg (hu : Twists p z u) : Twists p z (-u) :=
  Twisted.neg hu

protected theorem Twists.smul (hu : Twists p z u) (a : ℝ) : Twists p z (a • u) :=
  Twisted.smul hu a

protected theorem Twists.cscale (hu : Twists p z u) (a : ℂ) : Twists p z (cscale a u) :=
  Twisted.cscale hu a

theorem Twists.map {m : ℕ} (hu : Twists p z u) (L : (V n → E) →ₗ[ℝ] (V m → F))
    (h : ∀ i, recenter p (L (u i)) = L (recenter p (u i))) :
    Twists p z (fun i => L (u i)) :=
  Twisted.map hu L h

protected theorem Twists.recenter (hu : Twists p z u) (j : ℤ) :
    Twists p z (fun i => recenter j (u i)) :=
  hu.map _ fun _ => by rw [← recenter_add, ← recenter_add, add_comm]

theorem Twists.post (hu : Twists p z u) (L : V n → E →ₗ[ℝ] F) (hL : Echo p L) :
    Twists p z (fun i x => L x (u i x)) := by
  rw [twists_iff]
  intro i x
  rw [hL x, twists_iff.mp hu i x, map_cscale]

theorem Twists.pair {G : Type*} [AddCommGroup G] [Module ℝ G] {w : Fin 2 → V n → F}
    (hu : Twists p z u) (hw : Twists p z w) (B : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    Echo p (fun x => ∑ i, B (u i x) (w i x)) := fun x => by
  simp only [twists_iff.mp hu _ x, twists_iff.mp hw _ x]
  exact pair_cscale ..

theorem twists_of_tendsto [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {ι : Type*} {l : Filter ι} [l.NeBot] {a : ι → Circle} {f : ι → Fin 2 → V n → E}
    (ha : Tendsto a l (𝓝 z)) (hf : Tendsto f l (𝓝 u))
    (h : ∀ᶠ i in l, Twists p (a i) (f i)) :
    Twists p z u := by
  have hcoe : Continuous (fun y : Circle => (y : ℂ)) := continuous_subtype_val
  have hc := tendsto_cscale ((hcoe.tendsto _).comp ha) hf
  intro j
  funext x
  exact tendsto_nhds_unique_of_eventuallyEq
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf j) (dy p x))
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hc j) x)
    (h.mono fun _ hi => congrFun (hi j) x)

end

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℕ} {z : Circle} {u : Fin 2 → V n → E}

theorem isCd_cscale {k : ℕ∞ω} (hu : ∀ i, IsCd k (u i)) (a : ℂ) (i : Fin 2) :
    IsCd k (cscale a u i) := by
  rw [cscale_apply]
  exact IsCd.sum fun j _ => (hu j).const_smul _

theorem rpd_cscale (j : Fin n) (hu : ∀ i, IsCd 1 (u i)) (a : ℂ) (i : Fin 2) :
    rpd j (cscale a u i) = cscale a (fun i => rpd j (u i)) i := by
  simp only [cscale_apply, Fin.sum_univ_two]
  rw [rpd_add _ ((hu 0).const_smul _) ((hu 1).const_smul _), rpd_const_smul, rpd_const_smul]

protected theorem Twists.rpd (h : Twists p z u) (hu : ∀ i, IsCd 1 (u i)) (j : Fin n) :
    Twists p z (fun i => rpd j (u i)) := fun i => by
  rw [← rpd_recenter, h i, rpd_cscale _ hu]

variable {k : ℕ}

theorem cnorm_sum {ι : Type*} {f : ι → V n → E} {t : Finset ι}
    (h : ∀ i ∈ t, IsCd k (f i)) (hx : x ≠ 0) :
    cnorm k (∑ i ∈ t, f i) x ≤ ∑ i ∈ t, cnorm k (f i) x := by
  simpa only [cnorm, ← Finset.sum_fn, Finset.sum_apply] using
    jnorm_sum (fun i hi => (h i hi).unit hx)

theorem cnorm_cscale_circle (hu : ∀ i, IsCd k (u i)) (hx : x ≠ 0) (a : Circle) (i : Fin 2) :
    cnorm k (cscale a u i) x ≤ ∑ j, cnorm k (u j) x := by
  rw [cscale_apply]
  refine (cnorm_sum (fun j _ => (hu j).const_smul _) hx).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [cnorm_const_smul _ (hu j) hx]
  exact mul_le_of_le_one_left (cnorm_nonneg ..)
    ((abs_cscaleMat_le ..).trans (Circle.norm_coe a).le)

theorem Twists.cd_mem (h : Twists p z u) (hp : 0 < p)
    (hu : ∀ i, IsCd k (u i)) (i : Fin 2) : (cdGauge k).mem (u i) := by
  choose C hC hb using fun j => (hu j).bdd_cnorm (isCompact_band 0 (0 + shift p))
    (fun h' => h'.1 rfl)
  refine ⟨∑ j, C j, cdBall_of_band (a := 0) (Int.natCast_pos.mpr hp) (hu i).at_zero
    (Finset.sum_nonneg fun j _ => hC j) fun m y hy =>
      ⟨((hu i).recenter _).contDiffAt hy.1, ?_⟩⟩
  rw [h.int_mul m i]
  exact (cnorm_cscale_circle hu hy.1 _ i).trans (Finset.sum_le_sum fun j _ => hb j y hy)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl
