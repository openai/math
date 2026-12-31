module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsNem
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# Banach parameters for echoes

`Cyl.Cyc p k E` is the space of `p`-echoing bounded Cᵏ fields in E on the Cartesian
dilation cylinder. For positive p, boundedness is automatic; for p = 0 no echo condition.
Used for example in the rank argument of Ma, for the retraction (Ma2.2), regularization
(Ma3), and differentiating finite-dimensional readouts.

Use `f.val` for the underlying field. Algebra operations including the value map are opaque;
use simp lemmas not defeq. Use `lift` to avoid subtyping when defining germ maps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false

public section

noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {p k n j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Handful of API landmarks

* Space `Cyc`; `.of`, `.val`, `.lift`, `.norm_le`, `.lower`, `.eval`.
* `.joint`: joint evaluation differentiable through full order; converse `.cd_of_joint`
  and `.cd_lift` (raw fields), at a cost in derivative count.
* `.secondCountable`, `.tendsto_iff`: convergence = local convergence if positive period.
* `.spaceEquiv`: relation to abstract Gauge.Space.

## Norm via scaled jets -/

namespace Cyc

@[expose] def sj (j : ℕ) (g : V n → E) (x : V n) : V n [×j]→L[ℝ] E :=
  rad x ^ j • iteratedFDeriv ℝ j g x

variable {g h : V n → E} {x : V n} {s r : ℝ}

theorem sj_eq (hx : x ≠ 0) (j : ℕ) (g : V n → E) :
    sj j g x = iteratedFDeriv ℝ j (fun y => g (rad x • y)) (dir x) := by
  let L := Units.mk0 (rad x) (rad_eq_zero.not.mpr hx) • ContinuousLinearEquiv.refl ℝ (V n)
  have H := L.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (mem_univ (L (dir x))) j
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ,
    show L (dir x) = x from rad_smul_dir x] at H
  refine Eq.trans ?_ H.symm
  ext v
  symm
  change (iteratedFDeriv ℝ j g x) (fun i => rad x • v i) =
    rad x ^ j • iteratedFDeriv ℝ j g x v
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => rad x) v, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem cnorm_le_iff (hx : x ≠ 0) : cnorm k g x ≤ r ↔ ∀ i ≤ k, ‖sj i g x‖ ≤ r := by
  simp only [sj_eq hx, cnorm, jnorm_le_iff]

theorem norm_sj_zero : ‖sj 0 g x‖ = ‖g x‖ := by simp [sj]

theorem echo_sj (hg : Echo p g) (j : ℕ) : Echo p (sj j g) := by
  intro y
  obtain rfl | hy := eq_or_ne y 0
  · rw [dy_of_zero]
  rw [sj_eq ((dy_eq_zero _).not.mpr hy), sj_eq hy, rad_dy, dir_dy]
  simp only [mul_smul, show ∀ z, g (((2 : ℝ) ^ (p : ℤ)) • z) = g z from hg]

private theorem cdAt (hg : IsCd k g) (hx : x ≠ 0) (hj : j ≤ k) :
    ContDiffAt ℝ j g x :=
  (hg.contDiffAt hx).of_le (by exact_mod_cast hj)

theorem continuousAt_sj (hg : IsCd k g) (hx : x ≠ 0) (hj : j ≤ k) :
    ContinuousAt (sj j g) x :=
  (continuous_rad.continuousAt.pow j).smul
    ((cdAt hg hx hj).continuousAt_iteratedFDeriv le_rfl)

theorem sj_add (hg : IsCd k g) (hh : IsCd k h) (hx : x ≠ 0) (hj : j ≤ k) :
    sj j (g + h) x = sj j g x + sj j h x := by
  simp only [sj, iteratedFDeriv_add_apply (cdAt hg hx hj) (cdAt hh hx hj), smul_add]

theorem sj_smul (hg : IsCd k g) (hx : x ≠ 0) (hj : j ≤ k) (a : ℝ) :
    sj j (a • g) x = a • sj j g x := by
  simp only [sj, iteratedFDeriv_const_smul_apply (cdAt hg hx hj), smul_comm a]

theorem norm_sj_le (hg : CdBall k g r) (hx : x ≠ 0) (hj : j ≤ k) :
    ‖sj j g x‖ ≤ r :=
  (cnorm_le_iff hx).mp (hg.bound hx) _ hj

@[expose] def gauge (p k : ℕ) : Gauge (V n → E) :=
  (cdGauge k).pullOn (Echo p) id

theorem valid (p k : ℕ) : (gauge (E := E) (n := n) p k).Valid :=
  (cdGauge_valid _).pullOn (fun _ => rfl)
    (fun _ _ hg hh x => congrArg₂ (· + ·) (hg x) (hh x))
    (fun a _ hg x => congrArg (a • ·) (hg x)) (by intros; rfl) (by intros; rfl)

theorem separated : (gauge (E := E) (n := n) p k).Separated :=
  fun _ h => funext fun x => norm_le_zero_iff.mp (CdBall.eval h.2 x)

theorem ball_of_band (hp : 0 < p) (he : Echo p g) (hc : IsCd k g) (hr : 0 ≤ r)
    (h : ∀ i ≤ k, ∀ x ∈ band 0 (shift p), ‖sj i g x‖ ≤ r) :
    CdBall k g r := by
  refine ⟨hc, hr, fun {x} hx => (cnorm_le_iff hx).mpr fun i hi => ?_⟩
  obtain ⟨m, hm⟩ := exists_dy_mem_band hx 0 (Int.natCast_pos.mpr hp)
  rw [zero_add] at hm
  rw [← (echo_sj he i).int_mul m x]
  exact h i hi _ hm

theorem mem_of_echo (hp : 0 < p) (he : Echo p g) (hc : IsCd k g) :
    (gauge p k).mem g := by
  obtain ⟨r, hr⟩ := he.cd_mem hp hc
  exact ⟨r, he, hr⟩

end Cyc

/-- Normed space of bounded Cᵏ fields with echo. -/
def Cyc (p k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ := 4) :=
  (Cyc.valid (E := E) (n := n) p k).Space

namespace Cyc

@[no_expose] instance : NormedAddCommGroup (Cyc p k E n) := (valid p k).normed separated

@[no_expose] instance : NormedSpace ℝ (Cyc p k E n) :=
  Gauge.Valid.Space.instNormedSpaceReal

def val (f : Cyc p k E n) : V n → E := f.1

variable (f f' : Cyc p k E n) {g : V n → E} {r : ℝ}

theorem val_injective : Function.Injective (val : Cyc p k E n → _) :=
  fun _ _ => Subtype.ext

@[ext] theorem ext {f f' : Cyc p k E n} (h : f.val = f'.val) : f = f' := val_injective h

theorem ball : CdBall k f.val ‖f‖ := (Gauge.Valid.Space.ball f).2

theorem isCd : IsCd k f.val := f.ball.isCd
theorem echo : Echo p f.val := (Gauge.Valid.Space.ball f).1

theorem norm_le : ‖f‖ ≤ r ↔ CdBall k f.val r := by
  exact (Gauge.Valid.Space.ball_iff (x := f)).symm.trans
    ⟨fun h => h.2, fun h => ⟨f.echo, h⟩⟩

@[simp] theorem at_zero : f.val 0 = 0 := f.isCd.at_zero
@[simp] theorem val_zero : (0 : Cyc p k E n).val = 0 := by rfl
@[simp] theorem val_add : (f + f').val = f.val + f'.val := by rfl
@[simp] theorem val_neg : (-f).val = -f.val := by rfl
@[simp] theorem val_sub : (f - f').val = f.val - f'.val := by rfl
@[simp] theorem val_smul (a : ℝ) : (a • f).val = a • f.val := by rfl

def valₗ : Cyc p k E n →ₗ[ℝ] V n → E where
  toFun := val
  map_add' := val_add
  map_smul' a f := f.val_smul a

@[simp] theorem valₗ_apply : valₗ f = f.val := by rfl

@[simp] theorem val_sum {ι : Type*} (s : Finset ι) (u : ι → Cyc p k E n) :
    (∑ i ∈ s, u i).val = ∑ i ∈ s, (u i).val :=
  map_sum valₗ u s

def mk (g : V n → E) (h : (gauge p k).mem g) : Cyc p k E n := ⟨g, h⟩

@[simp] theorem val_mk (h : (gauge p k).mem g) : (mk g h).val = g := by rfl

theorem mem : (gauge p k).mem f.val := f.2

def of (hp : 0 < p) (he : Echo p g) (hc : IsCd k g) : Cyc p k E n :=
  mk g (mem_of_echo hp he hc)

@[simp] theorem val_of (hp : 0 < p) (he : Echo p g) (hc : IsCd k g) :
    (of hp he hc).val = g := by rfl

open Classical in
/-- Lift a raw field (or zero if out-of-domain). -/
def lift (p k : ℕ) (g : V n → E) : Cyc p k E n :=
  if h : (gauge p k).mem g then mk g h else 0

theorem val_lift_of_mem (h : (gauge p k).mem g) : (lift p k g).val = g := by
  rw [lift, dite_eq_left h, val_mk]

theorem val_lift (hp : 0 < p) (he : Echo p g) (hc : IsCd k g) : (lift p k g).val = g :=
  val_lift_of_mem (mem_of_echo hp he hc)

@[simp] theorem lift_val : lift p k f.val = f := ext (val_lift_of_mem f.mem)

theorem norm_eval_le (x : V n) : ‖f.val x‖ ≤ ‖f‖ := CdBall.eval f.ball x

/-- Evaluation at a fixed point. -/
def eval (x : V n) : Cyc p k E n →L[ℝ] E :=
  ((LinearMap.proj x).comp valₗ).mkContinuous 1
    fun f => (f.norm_eval_le x).trans (one_mul _).symm.le

@[simp] theorem eval_apply (x : V n) : eval x f = f.val x := by rfl

theorem lower_ball (h : j ≤ k) : CdBall j f.val ‖f‖ :=
  ⟨⟨f.at_zero, fun hx => cdAt f.isCd hx h⟩, norm_nonneg _,
    fun hx => (cnorm_le_iff hx).mpr fun _ hi => norm_sj_le f.ball hx (hi.trans h)⟩

/-- Lower the regularity index. -/
def lower (h : j ≤ k) : Cyc p k E n →L[ℝ] Cyc p j E n :=
  let L : Cyc p k E n →ₗ[ℝ] Cyc p j E n :=
    { toFun := fun f => mk f.val ⟨_, f.echo, f.lower_ball h⟩
      map_add' := fun _ _ => ext rfl
      map_smul' := fun _ _ => ext rfl }
  L.mkContinuous 1 fun f => by rw [one_mul]; exact ((L f).norm_le).mpr (f.lower_ball h)

@[simp] theorem val_lower (h : j ≤ k) : (lower h f).val = f.val := by rfl

theorem norm_lower_le (h : j ≤ k) : ‖lower h f‖ ≤ ‖f‖ :=
  ((lower h f).norm_le).mpr (f.lower_ball h)

theorem lower_injective (h : j ≤ k) :
    Function.Injective (lower h : Cyc p k E n → _) :=
  fun _ _ he => ext (congrArg (val (k := j)) he)

@[simp] theorem lower_self : lower (le_refl k) f = f := ext rfl

@[simp] theorem lower_lower {i : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    lower h (lower h' f) = lower (h.trans h') f := ext rfl

variable {q : ℕ}

def stretch (h : p ∣ q) : Cyc p k E n →ₗᵢ[ℝ] Cyc q k E n where
  toFun f := mk f.val ⟨_, f.echo.of_dvd h, f.ball⟩
  map_add' _ _ := ext rfl
  map_smul' _ _ := ext rfl
  norm_map' f := by
    apply eq_of_forall_ge_iff
    intro r
    rw [norm_le, norm_le]
    rfl

@[simp] theorem val_stretch (h : p ∣ q) : (stretch h f).val = f.val := by rfl

variable {x : V n}

def sjEval (hj : j ≤ k) (hx : x ≠ 0) :
    Cyc p k E n →L[ℝ] V n [×j]→L[ℝ] E :=
  let L : Cyc p k E n →ₗ[ℝ] V n [×j]→L[ℝ] E :=
    { toFun := fun f => sj j f.val x
      map_add' := fun f g => sj_add f.isCd g.isCd hx hj
      map_smul' := fun a f => sj_smul f.isCd hx hj a }
  L.mkContinuous 1 fun f => by rw [one_mul]; exact norm_sj_le f.ball hx hj

@[simp] theorem sjEval_apply (hj : j ≤ k) (hx : x ≠ 0) :
    sjEval hj hx f = sj j f.val x := by rfl

theorem dist_sj_le (hj : j ≤ k) (hx : x ≠ 0) :
    dist (sj j f.val x) (sj j f'.val x) ≤ dist f f' := by
  rw [dist_eq_norm, dist_eq_norm, ← sjEval_apply f hj hx,
    ← sjEval_apply f' hj hx, ← map_sub]
  exact norm_sj_le (f - f').ball hx hj

theorem dist_le (hr : 0 ≤ r) : dist f f' ≤ r ↔
    ∀ i ≤ k, ∀ x : V n, x ≠ 0 → dist (sj i f.val x) (sj i f'.val x) ≤ r := by
  refine ⟨fun h _ hi _ hx => (dist_sj_le _ _ hi hx).trans h, fun h => ?_⟩
  rw [dist_eq_norm, norm_le]
  refine ⟨(f - f').isCd, hr, fun hx => (cnorm_le_iff hx).mpr fun i hi => ?_⟩
  rw [← sjEval_apply (f - f') hi hx, map_sub, ← dist_eq_norm]
  exact h _ hi _ hx

open Classical in
/-- Unscaled jet evaluation. -/
def jet (hj : j ≤ k) (x : V n) : Cyc p k E n →L[ℝ] V n [×j]→L[ℝ] E :=
  if hx : x ≠ 0 then (rad x ^ j)⁻¹ • sjEval hj hx else 0

theorem jet_apply (hj : j ≤ k) (hx : x ≠ 0) :
    jet hj x f = iteratedFDeriv ℝ j f.val x := by
  rw [jet, dite_eq_left hx, smul_apply, sjEval_apply, sj,
    inv_smul_smul₀ (pow_ne_zero j (rad_eq_zero.not.mpr hx))]

theorem norm_jet_le (hj : j ≤ k) (hx : x ≠ 0) :
    ‖jet (p := p) (E := E) hj x‖ ≤ (rad x ^ j)⁻¹ := by
  have hr := inv_nonneg.mpr (pow_nonneg (rad_nonneg x) j)
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun f => ?_
  rw [jet, dite_eq_left hx, smul_apply, sjEval_apply,
    norm_smul_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (norm_sj_le f.ball hx hj) hr

theorem locBound_jet (hj : j ≤ k) (hx : x ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 x, ‖jet (p := p) (E := E) hj y‖ ≤ M := by
  have hr := pow_pos (rad_pos_iff.mpr hx) j
  refine ⟨_, add_pos (inv_pos.mpr hr) zero_lt_one, ?_⟩
  filter_upwards [eventually_ne_nhds hx,
    ((continuous_rad.pow j).continuousAt.inv₀ hr.ne').eventually_lt_const
      (lt_add_one _)] with y hy hyr using (norm_jet_le hj hy).trans hyr.le

theorem hasFJet (hj : j < k) (hx : x ≠ 0) :
    HasFDerivAt (iteratedFDeriv ℝ j f.val)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => V n) E
        (iteratedFDeriv ℝ (j + 1) f.val x)) x := by
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
    LinearIsometryEquiv.apply_symm_apply]
  exact ((f.isCd.contDiffAt hx).differentiableAt_iteratedFDeriv
    (by exact_mod_cast hj)).hasFDerivAt

/-! ## Completeness

A Cauchy sequence has locally uniformly converging jets. Thus the limits form a Taylor
family, giving completeness since the norm tests directly on jets. Includes nonperiodic
(p = 0), hence also `cdGauge` completeness when the target is complete. -/

section

variable [CompleteSpace E] {u : ℕ → Cyc p k E n}

private def J (u : ℕ → Cyc p k E n) (x : V n) : FormalMultilinearSeries ℝ (V n) E :=
  fun i => limUnder atTop fun m => iteratedFDeriv ℝ i (u m).val x

private def G (u : ℕ → Cyc p k E n) (x : V n) : E :=
  limUnder atTop fun m => (u m).val x

private theorem tendsto_G (hu : CauchySeq u) (x : V n) :
    Tendsto (fun m => (u m).val x) atTop (𝓝 (G u x)) :=
  ((eval x).uniformContinuous.comp_cauchySeq hu).tendsto_limUnder

private theorem tendsto_J (hu : CauchySeq u) (hj : j ≤ k) (hx : x ≠ 0) :
    Tendsto (fun m => iteratedFDeriv ℝ j (u m).val x) atTop (𝓝 (J u x j)) := by
  apply CauchySeq.tendsto_limUnder
  simpa only [Function.comp_def, jet_apply _ _ hx] using
    (jet hj x).uniformContinuous.comp_cauchySeq hu

private theorem tendsto_loc (hu : CauchySeq u) (hj : j ≤ k) :
    TendstoLocallyUniformlyOn (fun m => iteratedFDeriv ℝ j (u m).val) (fun x => J u x j)
      atTop {0}ᶜ := by
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx => ?_
  obtain ⟨M, hM, hb⟩ := locBound_jet (E := E) (p := p) hj (show x ≠ 0 from hx)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu _ (div_pos (half_pos hε) hM)
  refine ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds hb) self_mem_nhdsWithin,
    (eventually_ge_atTop N).mono fun m hm y hy => ?_⟩
  refine lt_of_le_of_lt (le_of_tendsto ((tendsto_J hu hj hy.2).dist tendsto_const_nhds)
    ?_) (half_lt_self hε)
  filter_upwards [eventually_ge_atTop N] with i hi
  rw [← jet_apply (u i) hj hy.2, ← jet_apply (u m) hj hy.2]
  exact ((jet hj y).dist_le_opNorm ..).trans
    ((mul_le_mul_of_nonneg_right hy.1 dist_nonneg).trans
      ((lt_div_iff₀' hM).mp (hN i hi m hm)).le)

private theorem taylor (hu : CauchySeq u) :
    HasFTaylorSeriesUpToOn k (G u) (J u) {0}ᶜ where
  zero_eq x hx := by
    let L := continuousMultilinearCurryFin0 ℝ (V n) E
    refine tendsto_nhds_unique
      (L.continuous.continuousAt.tendsto.comp (tendsto_J hu k.zero_le hx)) ?_
    simp only [Function.comp_def, iteratedFDeriv_zero_eq_comp, L,
      LinearIsometryEquiv.apply_symm_apply]
    exact tendsto_G hu x
  fderivWithin j hj x hx := by
    have hj : j < k := by exact_mod_cast hj
    exact (hasFDerivAt_of_tendstoLocallyUniformlyOn isClosed_singleton.isOpen_compl
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => V n) E).isometry
        |>.uniformContinuous.comp_tendstoLocallyUniformlyOn (tendsto_loc hu hj))
      (fun m _ hy => (u m).hasFJet hj hy)
      (fun _ hy => tendsto_J hu hj.le hy) hx).hasFDerivWithinAt
  cont j hj :=
    (tendsto_loc hu (by exact_mod_cast hj)).continuousOn
      (.of_forall fun m _ hx => (((u m).isCd.contDiffAt hx).continuousAt_iteratedFDeriv
        hj).continuousWithinAt)

private theorem tendsto_sj (hu : CauchySeq u) (hj : j ≤ k) (hx : x ≠ 0) :
    Tendsto (fun m => sj j (u m).val x) atTop (𝓝 (sj j (G u) x)) := by
  have ho : IsOpen ({0}ᶜ : Set (V n)) := isClosed_singleton.isOpen_compl
  have he := (taylor hu).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := j) (by exact_mod_cast hj) ho.uniqueDiffOn hx
  rw [iteratedFDerivWithin_congr_set (eventuallyEqSet_univ.mpr (ho.mem_nhds hx)),
    iteratedFDerivWithin_univ] at he
  simp only [sj, ← he]
  exact tendsto_const_nhds.smul (tendsto_J hu hj hx)

private theorem g_mem (hu : CauchySeq u) : (gauge p k).mem (G u) := by
  obtain ⟨M, hM⟩ := hu.isBounded_range.exists_norm_le
  refine ⟨M, ?_, ⟨?_, fun hx => ?_⟩, (norm_nonneg _).trans (hM _ (mem_range_self 0)),
    fun hx => (cnorm_le_iff hx).mpr fun i hi => ?_⟩
  · exact fun x => tendsto_nhds_unique (tendsto_G hu _)
      ((tendsto_G hu _).congr fun m => ((u m).echo x).symm)
  · exact tendsto_nhds_unique (tendsto_G hu _)
      (tendsto_const_nhds.congr fun m => (u m).at_zero.symm)
  · exact (taylor hu).contDiffOn.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)
  · exact le_of_tendsto (tendsto_sj hu hi hx).norm
      (.of_forall fun m => (norm_sj_le (u m).ball hx hi).trans (hM _ (mem_range_self _)))

instance : CompleteSpace (Cyc p k E n) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ⟨mk _ (g_mem hu), ?_⟩
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu _ (half_pos hε)
  refine ⟨N, fun m hm => lt_of_le_of_lt
    ((dist_le _ _ (half_pos hε).le).mpr fun _ hi _ hx => ?_) (half_lt_self hε)⟩
  exact le_of_tendsto (tendsto_const_nhds.dist (tendsto_sj hu hi hx))
    ((eventually_ge_atTop N).mono fun i hi' => (dist_sj_le _ _ hi hx).trans (hN m hm i hi').le)

theorem complete : (gauge (E := E) (n := n) p k).Complete :=
  (valid p k).complete_iff.mpr (inferInstance : CompleteSpace (Cyc p k E n))

theorem cdGauge_complete : (cdGauge (E := E) (n := n) k).Complete := by
  have he : gauge (E := E) (n := n) 0 k = cdGauge k :=
    Gauge.ext fun _ _ => ⟨fun h => h.2, fun h => ⟨fun x => by simp, h⟩⟩
  rw [← he]
  exact complete

end

def spaceEquiv : Cyc p k E n ≃ₗᵢ[ℝ] (valid (n := n) (E := E) p k).Space :=
  LinearIsometryEquiv.refl ℝ _

@[simp] theorem val_spaceEquiv : (spaceEquiv f).val = f.val := by rfl

@[simp] theorem val_spaceEquiv_symm (v : (valid (n := n) (E := E) p k).Space) :
    (spaceEquiv.symm v).val = v.val := by rfl

/-! ## Evaluation

First, principles for building a Cʲ family T of linear operators whose derivatives are
known on individual vectors. L will be currying.

* Continuity: in operator norm from locally bounded first derivative; jointly with the
  vector argument from local bound and continuity on each fixed vector.
* C^(j+1): in operator norm from Cʲ of D (norming criterion); jointly from Cʲ of T in
  operator norm and Cʲ of D jointly (partial derivatives).

Hence evaluation of the i-th derivative varies Cʲ in operator norm if i+j<k, but is
jointly Cʲ even for i+j=k.
-/

section
open ContinuousLinearMap

variable {A B C : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  {T : B → A →L[ℝ] C} {D : B → A →L[ℝ] E} (L : E →ₗᵢ[ℝ] B →L[ℝ] C)
  {a : A} {b : B} {M : ℝ}

private theorem op_cont
    (hd : ∀ᶠ y in 𝓝 b, ∀ v, HasFDerivAt (fun z => T z v) (L (D y v)) y)
    (hM : 0 < M) (hb : ∀ᶠ y in 𝓝 b, ‖D y‖ ≤ M) : ContinuousAt T b := by
  obtain ⟨s, hs, h⟩ := Metric.mem_nhds_iff.mp (hd.and hb)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.ball_mem_nhds b hs, Metric.ball_mem_nhds b (div_pos hε hM)] with y hy hy'
  rw [dist_eq_norm]
  rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀' hM] at hy'
  refine lt_of_le_of_lt (opNorm_le_of_unit_norm (mul_nonneg hM.le (norm_nonneg _))
    (fun v hv => ?_)) hy'
  refine (convex_ball b s).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => ((h hz).1 v).hasFDerivWithinAt) ?_ (Metric.mem_ball_self hs) hy
  intro z hz
  rw [L.norm_map]
  refine ((D z).le_opNorm v).trans ?_
  rw [hv, mul_one]
  exact (h hz).2

private theorem op_cd
    (hd : ∀ᶠ y in 𝓝 b, ∀ v, HasFDerivAt (fun z => T z v) (L (D y v)) y)
    (hc : ContDiffAt ℝ j D b) : ContDiffAt ℝ (j + 1) T b := by
  have hf := LinearIsometryEquiv.contDiff (n := j) (𝕜 := ℝ) (E := A →L[ℝ] B →L[ℝ] C)
      (F := B →L[ℝ] A →L[ℝ] C) (flipₗᵢ ℝ A B C)
  have hL : ContDiffAt ℝ j (fun y => L.toContinuousLinearMap ∘L D y) b :=
    contDiffAt_const.clm_comp hc
  have hflip : ContDiffAt ℝ j (fun y => (L.toContinuousLinearMap ∘L D y).flip) b :=
    hf.contDiffAt.comp _ hL
  refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_, eventually_iff_exists_mem.mp ?_, hflip⟩
  filter_upwards [eventually_eventually_nhds.mpr hd, hflip.eventually (by simp)] with y hy hyc
  refine hasFDerivAt_of_norming (fun v : {v : A // ‖v‖ = 1} => apply ℝ C v.val)
    (fun v => opNorm_le_bound _ zero_le_one fun L => (L.le_opNorm v.val).trans
      (by rw [v.property, one_mul, mul_one]))
    (fun _ _ h h' => opNorm_le_of_unit_norm h fun v hv => h' ⟨v, hv⟩)
    hyc.continuousAt (hy.mono fun z hz v => ?_)
  exact hz v

omit [NormedSpace ℝ B] in
private theorem joint_cont (hc : ContinuousAt (fun y => T y a) b)
    (hM : 0 < M) (hb : ∀ᶠ y in 𝓝 b, ‖T y‖ ≤ M) :
    ContinuousAt (fun z : A × B => T z.2 z.1) (a, b) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [continuousAt_snd.eventually hb,
    continuousAt_snd.eventually (Metric.tendsto_nhds.mp hc _ (half_pos hε)),
    Metric.tendsto_nhds.mp continuousAt_fst _ (div_pos (half_pos hε) hM)]
    with z hz h₁ h₂
  refine (dist_triangle _ (T z.2 a) _).trans_lt ((add_lt_add ?_ h₁).trans_le (add_halves ε).le)
  exact ((T z.2).dist_le_opNorm ..).trans_lt
    ((mul_le_mul_of_nonneg_right hz dist_nonneg).trans_lt ((lt_div_iff₀' hM).mp h₂))

private theorem joint_cd
    (hd : ∀ᶠ y in 𝓝 b, ∀ v, HasFDerivAt (fun z => T z v) (L (D y v)) y)
    (ht : ContDiffAt ℝ j T b)
    (hc : ContDiffAt ℝ j (fun z : A × B => D z.2 z.1) (a, b)) :
    ContDiffAt ℝ (j + 1) (fun z : A × B => T z.2 z.1) (a, b) := by
  replace hc : ContDiffAt ℝ j (fun z : A × B => L (D z.2 z.1)) (a, b) :=
    L.contDiff.contDiffAt.comp _ hc
  have h₁ : ContDiffAt ℝ j (fun z : A × B => T z.2) (a, b) :=
    ht.comp _ contDiffAt_snd
  refine contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨fun z => (T z.2).coprod (L (D z.2 z.1)), eventually_iff_exists_mem.mp ?_,
      (h₁.clm_comp (contDiffAt_const (c := fst ℝ A B))).add
        (hc.clm_comp (contDiffAt_const (c := snd ℝ A B)))⟩
  filter_upwards [eventually_eventually_nhds.mpr (continuousAt_snd.eventually hd),
    h₁.eventually (by simp), hc.eventually (by simp)] with z hd ht hc
  exact (hasStrictFDerivAt_uncurry_coprod (f := fun v y => T y v)
    (f₁ := fun _ y => T y) (f₂ := fun v y => L (D y v))
    (.of_forall fun y => (T y.2).hasFDerivAt) (hd.mono fun _ h => h _)
    ht.continuousAt hc.continuousAt).hasFDerivAt

end

variable {i : ℕ}

private abbrev cur (i n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (V n [×i + 1]→L[ℝ] E) →ₗᵢ[ℝ] V n →L[ℝ] V n [×i]→L[ℝ] E :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => V n) E).toLinearIsometry

private theorem d_jet (hi : i < k) (hx : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ g : Cyc p k E n,
      HasFDerivAt (fun z => jet hi.le z g) (cur i n E (jet hi y g)) y := by
  filter_upwards [eventually_ne_nhds hx] with y hy g
  rw [jet_apply _ _ hy]
  exact (g.hasFJet hi hy).congr_of_eventuallyEq
    ((eventually_ne_nhds hy).mono fun _ hz => jet_apply g _ hz)

theorem cd_jet (h : i + j < k) (hx : x ≠ 0) :
    ContDiffAt ℝ j (jet (p := p) (E := E) (show i ≤ k by omega)) x := by
  induction j generalizing i with
  | zero =>
    have hi : i < k := h
    rw [Nat.cast_zero, contDiffAt_zero]
    refine ⟨_, eventually_ne_nhds hx, fun y hy => ?_⟩
    obtain ⟨M, hM, hb⟩ := locBound_jet (p := p) (E := E) hi hy
    exact (op_cont (T := jet (p := p) (E := E) (n := n) hi.le) (D := jet hi)
      (cur i n E) (d_jet hi hy) hM hb).continuousWithinAt
  | succ j ih =>
    rw [Nat.cast_succ]
    have hi : i < k := by omega
    exact op_cd (T := jet (p := p) (E := E) (n := n) hi.le) (D := jet hi)
      (cur i n E) (d_jet hi hx) (ih (i := i + 1) (by omega))

theorem joint_jet (h : i + j ≤ k) (hx : x ≠ 0) :
    ContDiffAt ℝ j (fun z : Cyc p k E n × V n => jet (show i ≤ k by omega) z.2 z.1) (f, x) := by
  induction j generalizing i with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    have hi : i ≤ k := h
    refine ⟨_, continuousAt_snd.eventually (eventually_ne_nhds hx),
      fun ⟨g, y⟩ hy => ?_⟩
    obtain ⟨M, hM, hb⟩ := locBound_jet (p := p) (E := E) hi (show y ≠ 0 from hy)
    refine (joint_cont (T := jet (p := p) (E := E) (n := n) hi)
      ?_ hM hb).continuousWithinAt
    exact ((g.isCd.contDiffAt hy).continuousAt_iteratedFDeriv
      (by exact_mod_cast hi)).congr ((eventually_ne_nhds hy).mono
        fun z hz => (jet_apply _ hi hz).symm)
  | succ j ih =>
    rw [Nat.cast_succ]
    have hi : i < k := by omega
    exact joint_cd (T := jet (p := p) (E := E) (n := n) hi.le) (D := jet hi)
      (cur i n E) (d_jet hi hx) (cd_jet (by omega) hx) (ih (i := i + 1) (by omega))

theorem joint_iteratedFDeriv (h : i + j ≤ k) (hx : x ≠ 0) :
    ContDiffAt ℝ j (fun z : Cyc p k E n × V n =>
      iteratedFDeriv ℝ i z.1.val z.2) (f, x) :=
  (joint_jet f h hx).congr_of_eventuallyEq
    ((continuousAt_snd.eventually (eventually_ne_nhds hx)).mono fun _ hz =>
      (jet_apply _ _ hz).symm)

/-- Joint evaluation, up to full field regularity. -/
theorem joint (hx : x ≠ 0) :
    ContDiffAt ℝ k (fun z : Cyc p k E n × V n => z.1.val z.2) (f, x) := by
  have h := (continuousMultilinearCurryFin0 ℝ (V n) E).contDiff.contDiffAt.comp _
    (joint_iteratedFDeriv f (show 0 + k ≤ k by omega) hx)
  simpa only [Function.comp_def, iteratedFDeriv_zero_eq_comp,
    LinearIsometryEquiv.apply_symm_apply] using h

/-! ## Family smoothness into the Banach space

Embed isometrically into continuous maps on a compact band (positive period).
Isometric embeddings of Banach spaces reflect differentiability; on continuous maps
we have the Nemytskii lemma. -/

section
open SmoothBranching.Extensions

universe u v w

variable {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]

private theorem reflect_deriv {B C : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L : B →ₗᵢ[ℝ] C) {v : A → B} {v' : A →L[ℝ] C} {a : A} (h : HasFDerivAt (L ∘ v) v' a) :
    HasFDerivAt v (fderiv ℝ v a) a ∧ L.toContinuousLinearMap ∘L fderiv ℝ v a = v' := by
  have hr (d : A) : v' d ∈ L.range := by
    let g (t : ℝ) := a + t • d
    have hg : HasDerivAt g d 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add a)
    rw [show a = g 0 by simp [g]] at h
    exact L.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto
      ((h.comp_hasDerivAt 0 hg).tendsto_slope_zero)
      (.of_forall fun t => ⟨t⁻¹ • (v (g (0 + t)) - v (g 0)), by rw [map_smul, map_sub]; rfl⟩)
  let D := L.equivRange.symm.toLinearIsometry.toContinuousLinearMap ∘L v'.codRestrict L.range hr
  have he (d : A) : L (D d) = v' d :=
    congrArg Subtype.val (L.equivRange.apply_symm_apply ⟨_, hr d⟩)
  have hd : HasFDerivAt v D a := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at h ⊢
    intro ε hε
    filter_upwards [h hε] with x hx
    rw [← L.norm_map (_ - D _), map_sub, map_sub, he]
    exact hx
  rw [hd.fderiv]
  exact ⟨hd, ContinuousLinearMap.ext he⟩

variable {a : A}

private theorem reflect_step {B C : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L : B →ₗᵢ[ℝ] C) {v : A → B} (h : ContDiffAt ℝ j (L ∘ v) a)
    (ih : ∀ i, j = i + 1 → ∀ (M : (A →L[ℝ] B) →ₗᵢ[ℝ] A →L[ℝ] C) (g),
      ContDiffAt ℝ i (M ∘ g) a → ContDiffAt ℝ i g a) :
    ContDiffAt ℝ j v a := by
  cases j with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero] at h ⊢
    obtain ⟨s, hs, h⟩ := h
    exact ⟨s, hs, L.isometry.isEmbedding.continuousOn_iff.mpr h⟩
  | succ i =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt] at h ⊢
    obtain ⟨D, ⟨s, hs, h⟩, hc⟩ := h
    exact ⟨fderiv ℝ v, ⟨s, hs, fun x hx => (reflect_deriv L (h x hx)).1⟩,
      ih i rfl L.postcomp _ (hc.congr_of_eventuallyEq
        (mem_of_superset hs fun x hx => (reflect_deriv L (h x hx)).2))⟩

private theorem reflect_aux {B : Type (max u v)} {C : Type (max u w)}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L : B →ₗᵢ[ℝ] C) {v : A → B} (h : ContDiffAt ℝ j (L ∘ v) a) :
    ContDiffAt ℝ j v a := by
  induction j generalizing B C with
  | zero => exact reflect_step L h (by simp)
  | succ j ih =>
    refine reflect_step L h ?_
    rintro i hi
    obtain rfl := Nat.succ.inj hi
    exact fun M _ => ih M

theorem reflect_contDiffAt {B C : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L : B →ₗᵢ[ℝ] C) {v : A → B} (h : ContDiffAt ℝ j (L ∘ v) a) :
    ContDiffAt ℝ j v a :=
  reflect_step L h fun _ _ M _ => reflect_aux M

theorem partial_iter {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {b : B}
    {v : A → B → E} (h : ContDiffAt ℝ k (Function.uncurry v) (a, b)) (hi : j + i ≤ k) :
    ContDiffAt ℝ j (fun z : A × B => iteratedFDeriv ℝ i (v z.1) z.2) (a, b) := by
  induction i generalizing j with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ B E).symm.contDiff.contDiffAt.comp _
      (h.of_le (by exact_mod_cast (show j ≤ k from hi)))
  | succ i ih =>
    let g (z : A × B) := iteratedFDeriv ℝ i (v z.1)
    have hg : ContDiffAt ℝ (j + 1) (Function.uncurry g) ((a, b), b) := by
      rw [← Nat.cast_succ]
      exact (ih (by omega : j + 1 + i ≤ k)).comp (f := fun z => (z.1.1, z.2)) ((a, b), b)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    simp only [iteratedFDeriv_succ_eq_comp_left]
    have hd := ContDiffAt.fderiv (f := g) (g := Prod.snd) (x₀ := (a, b)) hg
      (contDiffAt_snd (n := j)) le_rfl
    have hc := LinearIsometryEquiv.contDiff (𝕜 := ℝ) (E := B →L[ℝ] B [×i]→L[ℝ] E)
      (F := B [×i + 1]→L[ℝ] E) (n := j)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ => B) E).symm
    exact hc.contDiffAt.comp _ hd

private abbrev K (p n : ℕ) : Set (V n) := band 0 (shift p)

private local instance : CompactSpace (K p n) :=
  isCompact_iff_compactSpace.mp (isCompact_band ..)

private def snapshot (i : Fin (k + 1)) : C(K p n, V n [×i]→L[ℝ] E) :=
  ⟨fun x => sj i f.val x, continuousOn_iff_continuous_domRestrict.mp fun x hx =>
    (continuousAt_sj f.isCd hx.1 (by omega)).continuousWithinAt⟩

private theorem norm_snapshot (hp : 0 < p) : ‖snapshot f‖ = ‖f‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x =>
        norm_sj_le f.ball x.property.1 (by omega)
  · refine (norm_le _).mpr (ball_of_band hp f.echo f.isCd (norm_nonneg _)
      fun i hi x hx => ?_)
    let j : Fin (k + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    exact ((snapshot f j).norm_coe_le_norm ⟨x, hx⟩).trans (norm_le_pi_norm (snapshot f) j)

private def embed (hp : 0 < p) :
    Cyc p k E n →ₗᵢ[ℝ] (i : Fin (k + 1)) → C(K p n, V n [×i]→L[ℝ] E) where
  toFun := snapshot
  map_add' f g := funext fun i => ContinuousMap.ext fun x =>
    sj_add f.isCd g.isCd x.property.1 (by omega)
  map_smul' a f := funext fun i => ContinuousMap.ext fun x =>
    sj_smul f.isCd x.property.1 (by omega) a
  norm_map' f := norm_snapshot f hp

theorem finiteDimensional_multilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]
    (j : ℕ) : FiniteDimensional ℝ (A [×j]→L[ℝ] E) := by
  induction j with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ A E).symm.toLinearEquiv.finiteDimensional
  | succ j ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ => A) E).symm.toLinearEquiv
      |>.finiteDimensional

variable [CompleteSpace E] {u : A → Cyc p k E n}

/-- A jointly C^{k+j} family gives a Cʲ map into `Cyc p k`. -/
theorem cd_of_joint (hp : 0 < p)
    (h : ∀ x ≠ 0, ContDiffAt ℝ (k + j : ℕ) (fun z : A × V n => (u z.1).val z.2) (a, x)) :
    ContDiffAt ℝ j u a := by
  refine reflect_contDiffAt (B := Cyc p k E n)
    (C := (i : Fin (k + 1)) → C(K p n, V n [×i]→L[ℝ] E)) (embed hp) ?_
  refine contDiffAt_pi.mpr fun i => ?_
  let g (z : A × V n) := sj i (u z.1).val z.2
  have hg (x) (hx : x ≠ 0) : ContDiffAt ℝ j g (a, x) :=
    (((contDiffAt_rad hx).comp (f := Prod.snd) (a, x) contDiffAt_snd).pow i.val).smul
      (partial_iter (v := fun b => (u b).val) (h x hx) (by omega))
  let γ : C(K p n, V n) := ⟨_, continuous_subtype_val⟩
  refine (contDiffAt_mkD (γ := γ) (r₀ := g) (fun t => hg _ t.property.1)
    (by simp)).congr_of_eventuallyEq (.of_forall fun b => ?_)
  exact (ContinuousMap.mkD_of_continuous (snapshot (u b) i).continuous).symm

variable {v : A → V n → E}

omit [CompleteSpace E] in
theorem val_lift_eventually (hp : 0 < p)
    (he : ∀ᶠ b in 𝓝 a, Echo p (v b) ∧ v b 0 = 0)
    (h : ∀ x ≠ 0, ContDiffAt ℝ k (Function.uncurry v) (a, x)) :
    ∀ᶠ b in 𝓝 a, (lift p k (v b)).val = v b := by
  have hn : ∀ᶠ b in 𝓝 a, ∀ x ∈ band 0 (0 + shift p),
      ContDiffAt ℝ k (Function.uncurry v) (b, x) := by
    refine (isCompact_band ..).eventually_all fun x hx => ?_
    rw [← nhds_prod_eq]
    exact (h x hx.1).eventually (by simp)
  filter_upwards [he, hn] with b hb hn
  refine val_lift hp hb.1 ⟨hb.2, fun {x} hx => ?_⟩
  obtain ⟨i, hi⟩ := exists_dy_mem_band hx 0 (Int.natCast_pos.mpr hp)
  exact ((hn _ hi).comp (f := fun y => (b, dy (i * p) y)) x
    (contDiffAt_const.prodMk (contDiff_dy _).contDiffAt)).congr_of_eventuallyEq
      (.of_forall fun y => (hb.1.int_mul i y).symm)

theorem cd_lift (hp : 0 < p)
    (he : ∀ᶠ b in 𝓝 a, Echo p (v b) ∧ v b 0 = 0)
    (h : ∀ x ≠ 0, ContDiffAt ℝ (k + j : ℕ) (Function.uncurry v) (a, x)) :
    ContDiffAt ℝ j (fun b => lift p k (v b)) a := by
  have hn := val_lift_eventually (k := k) hp he
    (fun x hx => (h x hx).of_le (by exact_mod_cast Nat.le_add_right k j))
  exact cd_of_joint hp fun x hx => (h x hx).congr_of_eventuallyEq
    ((continuousAt_fst.eventually hn).mono fun y hy => congrFun hy y.2)

end

open TopologicalSpace

theorem secondCountable [FiniteDimensional ℝ E] (hp : 0 < p) :
    SecondCountableTopology (Cyc p k E n) := by
  -- Each compact snapshot coordinate is separable.
  have (j : ℕ) : FiniteDimensional ℝ (V n [×j]→L[ℝ] E) :=
    finiteDimensional_multilinear j
  let : CompactSpace (K p n) := isCompact_iff_compactSpace.mp (isCompact_band ..)
  have (i : Fin (k + 1)) : SecondCountableTopology C(K p n, V n [×i]→L[ℝ] E) := by
    infer_instance
  exact (embed hp).isometry.isEmbedding.secondCountableTopology

/-! ## Local convergence -/

variable {ι : Type*} {l : Filter ι} {f} {u : ι → Cyc p k E n}

theorem tendsto_gauge_iff :
    Tendsto u l (𝓝 f) ↔ (cdGauge k).Tendsto (fun i => (u i).val) l f.val := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with i hi
    rw [dist_eq_norm] at hi
    exact (norm_le _).mp hi.le
  · intro h ε hε
    filter_upwards [h _ (half_pos hε)] with i hi
    rw [dist_eq_norm]
    exact ((norm_le (u i - f)).mpr hi).trans_lt (half_lt_self hε)

theorem tends (h : Tendsto u l (𝓝 f)) :
    TendsCOn k l (fun i => (u i).val) f.val {0}ᶜ :=
  of_cdGauge_tendsto f.isCd (tendsto_gauge_iff.mp h)

theorem tendsto_iff (hp : 0 < p) :
    Tendsto u l (𝓝 f) ↔ TendsCOn k l (fun i => (u i).val) f.val {0}ᶜ :=
  tendsto_gauge_iff.trans (cdGauge_tendsto_iff_echo hp
    (.of_forall fun i => ⟨(u i).at_zero, (u i).echo⟩) f.isCd f.echo)

end Cyc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl
