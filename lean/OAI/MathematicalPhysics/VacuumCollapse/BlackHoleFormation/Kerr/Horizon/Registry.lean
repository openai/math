module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KBoundProof
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KerrHorizonAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.HorizonInterior
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Horizon.Profile
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Horizon.Trap
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Horizon.Cylinder
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Construction and geometry of the auxiliary horizon

First the uniform metric estimates, then robustness of strict
geometric conditions, and finally the construction itself. Includes
also the interior results and registration of providers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Kerr.Horizon
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open HJ Filter Set Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

/-!
## Metric estimates on the horizon ring

We use a slightly faster growing exponential on the future half-line
than that controlling the settling envelope. In particular motion of
the parameters is bounded in this weight with cost given by the envelope
at the initial time.
-/

section

def Near (g : Field4) (η : ℝ) :=
  ∀ t, -0.01 < t → RingBound 40 t (g - Model.g 0) η

lemma Near.mono {g η η'} (h : Near g η) (hη : η ≤ η') : Near g η' :=
  fun t ht => (h t ht).mono hη

lemma tube_cyl {z} (hz : z ∈ Height.tube) : z ∈ Cylinder :=
  ⟨hz.1, ring_subset_cyl hz.2⟩

structure Controls (d : Backdrop) (α η L : ℝ) : Prop where
  small (t) : ‖d.m.path t‖ ≤ α
  nonneg (t) : 0 ≤ d.m.env t
  sliced (z) (hz : z ∈ Cylinder) : Sliced (d.g z)
  near : Near d.g η
  model (t) : Near (Model.g (d.m.path t)) η
  freeze {t s} (ht : -0.01 < t) (hs : t ≤ s) :
    RingBound 40 s (d.g - Model.g (d.m.path t)) (L * d.m.env t * weight t s)

namespace Exterior

variable {d : Backdrop} {δ t s : ℝ}

private lemma drift (h : d.Valid 40 δ) (hs : t ≤ s) :
    d.m.env s ≤ d.m.env t * weight t s ∧
    ‖d.m.path s - d.m.path t‖ ≤ 200 * d.m.env t * weight t s := by
  have hn := h.settles.env_nonneg t
  let C := Real.exp (0.001 * (s - t))
  have hb (u) (hu : u ∈ Icc t s) : d.m.env u ≤ C * d.m.env t := by
    apply (h.settles.env_slow u t).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith only [hu.2])) hn
  constructor
  · apply (hb s ⟨hs,le_rfl⟩).trans
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hn
  apply (norm_image_sub_le_of_norm_deriv_right_le_segment h.settles.smooth.continuous.continuousOn
    (fun u _ => (h.settles.smooth.differentiable (by decide) u).hasDerivAt.hasDerivWithinAt)
    (fun u hu => (h.settles.rate u).trans (hb u ⟨hu.1, hu.2.le⟩)) s ⟨hs,le_rfl⟩).trans
  have ht : s-t ≤ 200 * Real.exp (0.009 * (s-t)) := by
    linarith [Real.add_one_le_exp (0.009 * (s-t))]
  apply (mul_le_mul_of_nonneg_left ht (mul_nonneg (Real.exp_pos _).le hn)).trans
  have e : weight t s = C * Real.exp (0.009 * (s-t)) := by
    unfold weight C; rw [← Real.exp_add]; congr 1; ring
  rw [e]
  exact le_of_eq (by ring)

private lemma convert_ring :
    ∃ A > 0, ∀ ⦃z⦄, x z ∈ ringX →
      ∀ ⦃f : Field4⦄ ⦃b⦄, ContDiffAt ℝ (40 : ℕ) f z → bnorm 40 f z ≤ b →
        JBound 40 f z (A*b) := by
  obtain ⟨A, ha, h⟩ := exists_jnorm_le_bnorm (E := Mat 4 4) 40
    (by norm_num : (0:ℝ) < 0.499999) (by norm_num : (0.5000005:ℝ) < 2)
  exact ⟨A, ha, fun _ hz _ _ hf hb =>
    ⟨hf, (h hz hf).trans (mul_le_mul_of_nonneg_left hb ha.le)⟩⟩

lemma pair :
    ∃ A > 0, ∀ ⦃δ d d'⦄, Backdrop.Valid d 40 δ → Backdrop.Valid d' 40 δ →
      ∀ ⦃η⦄, OutClose 40 d.g d'.g η → 0 ≤ η ∧
      ∀ t, -0.01 < t → RingBound 40 t (d.g - d'.g) (A*η) := by
  obtain ⟨A, ha, h⟩ := convert_ring
  refine ⟨A, ha, fun δ d d' hd hd' η hc => ⟨?_, fun t ht z e hx => ?_⟩⟩
  · let n : V 3 := Pi.single 0 1
    have hn : rad n = 1 := rad_eq_one.mpr (by simp [n])
    have hz : polar 0 mid n ∈ Cylinder := by
      constructor
      · rw [polar_zero]; norm_num
      rw [x_polar _ (by norm_num [mid]) hn]; constructor <;> norm_num [mid]
    exact (bnorm2_nonneg ..).trans (hc _ hz)
  · have hz := tube_cyl (z := z) ⟨e.symm ▸ ht, hx⟩
    exact h hx ((smooth hd hz le_rfl).sub (smooth hd' hz le_rfl))
      (bnorm_le_bnorm2.trans (hc _ hz))

private lemma triangle {z : V 4} {f g g' : Field4} {a b}
    (h : JBound 40 (f-g) z a) (h' : JBound 40 (g-g') z b) :
    JBound 40 (f-g') z (a+b) :=
  (h.add h').congr (.of_forall fun _ => (sub_add_sub_cancel ..).symm)

theorem controls {α η : ℝ} (hα : 0 < α) (hη : 0 < η) :
    ∃ δ > 0, ∃ L > 0, ∀ ⦃d : Backdrop⦄, d.Valid 40 δ → Controls d α η L := by
  obtain ⟨A, ha, hA⟩ := convert_ring
  obtain ⟨B, hb, hB⟩ := model_lip 40
  obtain ⟨δs, hs, _, hS⟩ := sliced
  let r := min (1/200) (min α (η / (A+B)))
  have hr : 0 < r := by unfold r; positivity
  have hsmall : A*r + B*r ≤ η := by
    rw [← add_mul, mul_comm, ← le_div_iff₀ (by positivity : 0 < A+B)]
    exact le_trans (min_le_right ..) (min_le_right ..)
  have mem {p} (hp : ‖p‖ ≤ r) : p ∈ params :=
    params_mem.mpr (hp.trans (min_le_left ..))
  refine ⟨min δs (r/2), by positivity, A + 200 * B, by positivity, ?_⟩
  intro d hd
  have h := hd.mono le_rfl (min_le_right ..)
  have hh := h.mono le_rfl (half_le_self hr.le)
  have path (t) : ‖d.m.path t‖ ≤ r := by
    rw [← sub_add_cancel (d.m.path t) d.p]
    exact (norm_add_le ..).trans ((add_le_add
      ((h.settles.near t).trans h.le) h.small).trans (add_halves r).le)
  have model ⦃p⦄ (hp : ‖p‖ ≤ r) : Near (Model.g p) (B*r) := by
    intro t ht z e hx
    have hz := tube_cyl (z := z) ⟨e.symm ▸ ht, hx⟩
    apply (hB (mem hp) (mem (by simpa using hr.le)) (cyl_slab hz)).mono
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left hp hb.le
  have cd {z p} (hz : z ∈ Cylinder) (hp : ‖p‖ ≤ r) :
      ContDiffAt ℝ (40:ℕ) (d.g - Model.g p) z :=
    (smooth hd hz le_rfl).sub (model_cd (mem hp) (cyl_slab hz) 40)
  refine ⟨fun t => (path t).trans ((min_le_right ..).trans (min_le_left ..)),
    hd.settles.env_nonneg, fun _ hz => (hS (hd.mono (by decide) (min_le_left ..)) hz).1,
    ?_, fun t => (model (path t)).mono
      ((le_add_of_nonneg_left (by positivity : 0 ≤ A*r)).trans hsmall), ?_⟩
  · intro t ht z e hx
    have hz := tube_cyl (z := z) ⟨e.symm ▸ ht, hx⟩
    exact (triangle (hA hx (cd hz hh.small) (close hh hz le_rfl))
      (model hh.small t ht z e hx)).mono hsmall
  · rintro t s ht hs z rfl hx
    have hz := tube_cyl (z := z) ⟨ht.trans_le hs, hx⟩
    obtain ⟨hu, hv⟩ := drift hd hs
    apply (triangle
      (hA hx (cd hz (path (z 0)))
        ((bnorm_mono hd.order).trans (hd.settles.conormal z hz)))
      (hB (mem (path (z 0))) (mem (path t)) (cyl_slab hz))).mono
    exact (add_le_add (mul_le_mul_of_nonneg_left hu ha.le)
      (mul_le_mul_of_nonneg_left hv hb.le)).trans (le_of_eq (by ring))

end Exterior

end

/-!
## Strict geometric inequalities are robust

Allowing errors in one-jets at the evaluation point. In particular
we don't need fixed time-thickenings (we work all the way to the
initial end of the cylinder). Compactness after normalization and
stationary anchoring.
-/

section

lemma ring_slab : ringX ⊆ slab :=
  Icc_subset_Icc (by norm_num) (by norm_num)

namespace Robust
open SmoothBranching.Extensions

abbrev u : Ultrafilter ℕ := Ultrafilter.of atTop

abbrev l : Filter ℕ := ↑u

def ε (i : ℕ) : ℝ := 1 / (i + 1)

lemma ε_pos (i) : 0 < ε i := by unfold ε; positivity

lemma ε_lim : Tendsto ε l (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)

lemma compact_limit {E : Type} [TopologicalSpace E] {s : Set E} (hc : IsCompact s)
    {f : ℕ → E} (hf : ∀ i, f i ∈ s) : ∃ x ∈ s, Tendsto f l (𝓝 x) :=
  isCompact_iff_ultrafilter_le_nhds.mp hc (u.map f)
    (le_principal_iff.mpr (show f ⁻¹' s ∈ l from mem_of_superset univ_mem (fun i _ => hf i)))

lemma near_limit {E : Type} [NormedAddCommGroup E] {f g : ℕ → E} {w : E}
    (hf : Tendsto f l (𝓝 w)) (hg : ∀ i, ‖g i - f i‖ ≤ ε i) :
    Tendsto g l (𝓝 w) :=
  hf.congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun i => by rw [dist_comm, dist_eq_norm]; exact hg i) ε_lim)

structure Family (g : ℕ → Field4) (z : ℕ → V 4) (w : V 4) : Prop where
  hz i : x (z i) ∈ ringX
  jet i : JBound 1 (g i - Model.g 0) (z i) (ε i)
  point : Tendsto (fun i => anchor (z i)) l (𝓝 w)

variable {g : ℕ → Field4} {z : ℕ → V 4} {w : V 4}

lemma exists_family (hz : ∀ i, x (z i) ∈ ringX)
    (hg : ∀ i, JBound 1 (g i - Model.g 0) (z i) (ε i)) :
    ∃ w, Family g z w :=
  let ⟨w, _, h⟩ := compact_limit compact_base fun i => anchor_base (ring_slab (hz i))
  ⟨w, hz, hg, h⟩

lemma small : ‖(0 : V 4)‖ < 1/100 := by norm_num

lemma cd {y} (hy : x y ∈ ringX) : ContDiffAt ℝ ∞ (Model.g 0) y :=
  Model.contDiffAt_g small (ring_band hy)

abbrev factor (y) := ((x y)^2)⁻¹

lemma cd_factor {y} (hy : x y ∈ ringX) : ContDiffAt ℝ ∞ factor y :=
  ((contDiffAt_x (ring_lt hy)).pow 2).inv (pow_ne_zero _ (ring_subset_cyl hy).1.ne')

lemma stationary_factor : Stationary factor := by
  intro z w e
  unfold factor
  rw [stationary_x e]

lemma post {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {a : ℕ → E} {b : E} {f : E → F} (ha : Tendsto a l (𝓝 b)) (hf : ContinuousAt f b) :
    Tendsto (fun i => f (a i)) l (𝓝 (f b)) :=
  hf.tendsto.comp ha

lemma eval_pd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℕ → V 4 → E} {f : V 4 → E}
    (h : Tendsto (fun i => fderiv ℝ (F i) (z i)) l (𝓝 (fderiv ℝ f w))) (j) :
    Tendsto (fun i => pd j (F i) (z i)) l (𝓝 (pd j f w)) :=
  post h (ContinuousLinearMap.apply ℝ E (Pi.single j 1)).continuous.continuousAt

lemma christ_eq (f : Field4) (z : V 4) :
    Coord.christ f z = Coord.christAlg (f z, fun j => pd j f z) := rfl

lemma apply_eq (f : Field4) (z v : V 4) :
    Coord.christApply f z v v = Coord.applyAlg (Coord.christ f z, v, v) := rfl

namespace Family

variable (h : Family g z w)
include h

lemma xpos : Tendsto (fun i => x (z i)) l (𝓝 (x w)) :=
  stationary_x.tendsto continuous_x.continuousAt h.point

lemma hw : x w ∈ ringX :=
  isClosed_Icc.mem_of_tendsto h.xpos (Eventually.of_forall h.hz)

lemma sliced : Sliced (Model.g 0 w) :=
  Model.sliced_g small (ring_band h.hw)

lemma phys_sliced : Sliced (physical (Model.g 0) w) :=
  h.sliced.smul (inv_pos.mpr (sq_pos_of_pos (ring_subset_cyl h.hw).1))

lemma diff (i) : DifferentiableAt ℝ (g i) (z i) := by
  rw [← sub_add_cancel (g i) (Model.g 0)]
  exact ((h.jet i).cd.differentiableAt (by decide)).add
    ((cd (h.hz i)).differentiableAt (by decide))

lemma val : Tendsto (fun i => g i (z i)) l (𝓝 (Model.g 0 w)) :=
  near_limit ((stationary_g 0).tendsto (cd h.hw).continuousAt h.point)
    (fun i => (h.jet i).val)

lemma der : Tendsto (fun i => fderiv ℝ (g i) (z i)) l (𝓝 (fderiv ℝ (Model.g 0) w)) := by
  apply near_limit ((stationary_g 0).der.tendsto
    ((cd h.hw).continuousAt_fderiv (by decide)) h.point)
  intro i
  rw [← fderiv_sub (h.diff i) ((cd (h.hz i)).differentiableAt (by decide))]
  exact (h.jet i).der.val

lemma fact : Tendsto (fun i => factor (z i)) l (𝓝 (factor w)) :=
  stationary_factor.tendsto (cd_factor h.hw).continuousAt h.point

lemma phys : Tendsto (fun i => physical (g i) (z i)) l (𝓝 (physical (Model.g 0) w)) :=
  h.fact.smul h.val

lemma phys_pd (j) :
    Tendsto (fun i => pd j (physical (g i)) (z i)) l (𝓝 (pd j (physical (Model.g 0)) w)) := by
  have e {y} {G : Field4} (hy : x y ∈ ringX) (hd : DifferentiableAt ℝ G y) :
      pd j (physical G) y = pd j factor y • G y + factor y • pd j G y :=
    pd_smul ((cd_factor hy).differentiableAt (by decide)) hd
  have df := stationary_factor.der.tendsto
    ((cd_factor h.hw).continuousAt_fderiv (by decide)) h.point
  rw [e h.hw ((cd h.hw).differentiableAt (by decide))]
  apply Tendsto.congr (fun i => (e (h.hz i) (h.diff i)).symm)
  exact ((eval_pd df _).smul h.val).add
    (h.fact.smul (eval_pd h.der _))

lemma christ : Tendsto (fun i => Coord.christ (physical (g i)) (z i)) l
    (𝓝 (Coord.christ (physical (Model.g 0)) w)) := by
  simp only [christ_eq]
  exact post (h.phys.prodMk_nhds (tendsto_pi_nhds.mpr h.phys_pd))
    (Coord.contDiffAt_christAlg (k := 0) h.phys_sliced.det_ne).continuousAt

lemma apply {v : ℕ → V 4} {v₀} (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i => Coord.christApply (physical (g i)) (z i) (v i) (v i)) l
      (𝓝 (Coord.christApply (physical (Model.g 0)) w v₀ v₀)) := by
  simp only [apply_eq]
  exact post (h.christ.prodMk_nhds (hv.prodMk_nhds hv))
    (Coord.contDiff_applyAlg (k := 0)).continuous.continuousAt

lemma normal : Tendsto (fun i => ang (z i)) l (𝓝 (ang w)) :=
  stationary_ang.tendsto (differentiableAt_ang (ring_lt h.hw)).continuousAt h.point

lemma covector {p : ℕ → Mom} (hp : Tendsto p l (𝓝 0)) :
    Tendsto (fun i => cov (z i) (p i)) l (𝓝 (cov w 0)) := by
  have hc : ContDiffAt ℝ 0 (fun q : V 4 × Mom => cov q.1 q.2) (w, 0) :=
    cd_cov (u := (w, (0 : Mom))) contDiffAt_fst (ring_lt h.hw) contDiffAt_snd
  apply (post (f := fun q : V 4 × Mom => cov q.1 q.2)
    (h.point.prodMk_nhds hp) hc.continuousAt).congr
  intro i
  unfold cov raw
  rw [stationary_x.der (anchor_sp (z i)), stationary_ang.der (anchor_sp (z i))]

end Family

theorem redshift [CurvatureAPI] :
    ∃ η > 0, ∀ (g : Field4) (z : V 4) (p : Mom),
      x z ∈ ringX → JBound 1 (g - Model.g 0) z η →
      |x z - mid| ≤ η → ‖p‖ ≤ η →
      let v := minVel (g z) (Pi.single 0 1) (cov z p)
      0.1 ≤ Coord.christApply (physical g) z v v 0 := by
  dsimp only
  by_contra! bad
  choose g z p hz hg hx hp hfail using fun i => bad (ε i) (ε_pos i)
  obtain ⟨w, h⟩ := exists_family hz hg
  have hw : x w = mid := tendsto_nhds_unique h.xpos
    (near_limit (f := fun _ => mid) tendsto_const_nhds hx)
  have he : minVel (Model.g 0 w) (Pi.single 0 1) (cov w 0) = tx 1 0 := by
    have e : x w = Model.xPlus 0 := by rw [Model.xPlus_zero, hw]; rfl
    rw [cov_zero, Model.minVel_plus small e, Model.omega_zero]
    simp [dpolar]
  have hv := h.val.minVel tendsto_const_nhds (h.covector (squeeze_zero_norm hp ε_lim))
    (speed_cov (ring_lt h.hw) h.sliced 0)
  rw [he] at hv
  have le := le_of_tendsto' (tendsto_pi_nhds.mp (h.apply hv) 0)
    (fun i => (hfail i).le)
  rw [Schwarz.redshift hw, Pi.smul_apply, tx_zero, smul_eq_mul] at le
  norm_num at le

structure Bad (g : Field4) (z v k : V 4) : Prop where
  vt : v 0 = 0
  vd : ang z ⬝ᵥ sp v = 0
  kt : 0 ≤ k 0
  kc : bil (g z) k k ≤ 0
  nonpos : bil (g z) k (centripetal z v + Coord.christApply g z v v) ≤ 0

lemma center_smul (z v : V 4) (a : ℝ) :
    centripetal z (a • v) = a • a • centripetal z v := by
  rw [centripetal, centripetal, sp_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← tx_smul, mul_zero, ← tx_smul, mul_zero, smul_smul, smul_smul]
  congr 2
  ring

lemma Bad.scale {g z v k} (h : Bad g z v k) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Bad g z (a • v) (b • k) where
  vt := by rw [Pi.smul_apply, h.vt, smul_zero]
  vd := by rw [sp_smul, dotProduct_smul, h.vd, smul_zero]
  kt := mul_nonneg hb h.kt
  kc := by
    rw [bil_smul_left, bil_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hb (mul_nonpos_of_nonneg_of_nonpos hb h.kc)
  nonpos := by
    rw [center_smul, Coord.christApply_smul_left, Coord.christApply_smul_right,
      ← smul_add, ← smul_add, bil_smul_left, bil_smul_right, bil_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hb (mul_nonpos_of_nonneg_of_nonpos ha
      (mul_nonpos_of_nonneg_of_nonpos ha h.nonpos))

lemma exists_bad {g z} (h : ¬ TrapTest g z) :
    ∃ v k, ‖v‖ = 1 ∧ ‖k‖ = 1 ∧ Bad g z v k := by
  unfold TrapTest at h
  push Not at h
  obtain ⟨v, k, vt, vd, hv, kt, kc, hk, nonpos⟩ := h
  have b : Bad g z v k := ⟨vt, vd, kt, kc, nonpos⟩
  have n (v : V 4) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (by positivity)]
  exact ⟨_, _, n v hv, n k hk, b.scale (by positivity) (by positivity)⟩

lemma unit_limit {v : ℕ → V 4} (h : ∀ i, ‖v i‖ = 1) :
    ∃ v₀ ≠ 0, Tendsto v l (𝓝 v₀) := by
  obtain ⟨v₀, hv, hv'⟩ := compact_limit (f := v) (isCompact_sphere 0 1)
    (fun i => by rw [Metric.mem_sphere, dist_zero_right, h])
  exact ⟨v₀, by rintro rfl; simp at hv, hv'⟩

lemma Family.bad (h : Family g z w)
    {v k : ℕ → V 4} {v₀ k₀} (hv : Tendsto v l (𝓝 v₀)) (hk : Tendsto k l (𝓝 k₀))
    (b : ∀ i, Bad (physical (g i)) (z i) (v i) (k i)) :
    Bad (physical (Model.g 0)) w v₀ k₀ := by
  have hs : Tendsto (fun i => sp (v i)) l (𝓝 (sp v₀)) :=
    post hv (spCLM 3).continuous.continuousAt
  have hc : Tendsto (fun i => centripetal (z i) (v i)) l (𝓝 (centripetal w v₀)) :=
    post (f := txCLE 3) ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds
      (((hs.dotProduct hs).neg.div (tendsto_const_nhds.sub h.xpos)
        (sub_pos.mpr (ring_lt h.hw)).ne').smul h.normal))
      (txCLE 3).continuous.continuousAt
  constructor
  · exact isClosed_singleton.mem_of_tendsto (tendsto_pi_nhds.mp hv 0)
      (Eventually.of_forall fun i => (b i).vt)
  · exact isClosed_singleton.mem_of_tendsto (h.normal.dotProduct hs)
      (Eventually.of_forall fun i => (b i).vd)
  · exact ge_of_tendsto' (tendsto_pi_nhds.mp hk 0) (fun i => (b i).kt)
  · exact le_of_tendsto' (h.phys.bil hk hk) (fun i => (b i).kc)
  · exact le_of_tendsto' (h.phys.bil hk (hc.add (h.apply hv))) (fun i => (b i).nonpos)

lemma trap_ring : trapX ∈ ringX := by constructor <;> norm_num [trapX]

theorem trap [CurvatureAPI] :
    ∃ η > 0, ∀ (g : Field4) (z : V 4),
      x z = trapX → JBound 1 (g - Model.g 0) z η → TrapTest (physical g) z := by
  by_contra! bad
  choose g z hx hg hfail using fun i => bad (ε i) (ε_pos i)
  obtain ⟨w, h⟩ := exists_family (fun i => by rw [hx]; exact trap_ring) hg
  have hw : x w = trapX := isClosed_singleton.mem_of_tendsto h.xpos (Eventually.of_forall hx)
  choose v k uv uk b using fun i => exists_bad (hfail i)
  obtain ⟨v₀, nv, hv⟩ := unit_limit uv
  obtain ⟨k₀, nk, hk⟩ := unit_limit uk
  have b₀ := h.bad hv hk b
  exact (Schwarz.trap hw v₀ k₀ b₀.vt b₀.vd nv b₀.kt b₀.kc nk).not_ge b₀.nonpos

end Robust

end

/-!
## Construction of the auxiliary null graph

Uniform solver and comparison for metrics close to Schwarzschild.
For a settling metric, comparison to instantaneous Kerr gives the
integrable error estimate, even though the Kerr parameters vary.
-/

section

structure Solver where
  /-- Allowable metric distance in ring. -/
  η : ℝ
  /-- Solution ball. -/
  a : ℝ
  /-- Profile bound. -/
  A : ℝ
  /-- Metric to profile comparison constant. -/
  L : ℝ
  /-- Flux to solution comparison constant. -/
  K : ℝ
  u : Field4 → X → ℝ
  η_pos : 0 < η
  a_pos : 0 < a
  A_pos : 0 < A
  L_pos : 0 < L
  K_pos : 0 < K
  le : a ≤ σ
  bound {g} (hg : Near g η) {t} (ht : -0.01 < t) :
    ProfileBound 40 t (profile g) A
  compare {g g'} (hg : Near g η) (hg' : Near g' η) {t D} (ht : -0.01 < t)
    (hd : RingBound 40 t (g-g') D) :
    ProfileBound 40 t (profile g - profile g') (L*D)
  solve {g} (hg : Near g η) : Tiny 31 a (flux g) (u g) ∧ Stable 30 a K (flux g) (u g)
  redshift {g} (hg : Near g η) {z} (hz : z ∈ Height.tube)
    (hx : |x z - mid| ≤ a) {p} (hp : ‖p‖ ≤ a) :
    let v := minVel (g z) (Pi.single 0 1) (cov z p)
    0.1 ≤ Coord.christApply (physical g) z v v 0

namespace Solver

lemma exists_solver [CurvatureAPI] : Nonempty Solver := by
  obtain ⟨δ, hδ, A, hA, L, hL, h⟩ := profile_estimate 40
  obtain ⟨r, hr, red⟩ := Robust.redshift
  have near : Near (Model.g 0) δ := by
    intro t _ z _ _
    rw [sub_self]
    exact JBound.zero.mono hδ.le
  have bundle : OnBundle (30+5) (min σ r) (flux (Model.g 0)) A :=
    fun y hy q hq =>
      ((h (near _ hy)).1 y.2 q (box_small (hq.trans (min_le_left ..)))).fst.of_le (by decide)
  obtain ⟨a, ⟨ha, has⟩, ε, he, K, hK, solve⟩ :=
    near_double 30 (by decide) (lt_min σ_pos hr) bundle (fun y _ => schwarz_double y)
  let η := min δ (min r (ε/L))
  have i : η ≤ δ := min_le_left ..
  have j : η ≤ r := (min_le_right ..).trans (min_le_left ..)
  have k : L*η ≤ ε := by
    rw [mul_comm, ← le_div_iff₀ hL]
    exact (min_le_right ..).trans (min_le_right ..)
  obtain ⟨has, har⟩ := le_min_iff.mp has
  have sol (g) (hg : Near g η) : ∃ u, Tiny 31 a (flux g) u ∧ Stable 30 a K (flux g) u := by
    apply solve
    intro y hy q hq
    have jet := (h ((hg _ hy).mono i)).2 (near _ hy) (hg _ hy) y.2 q
      (box_small (hq.trans has))
    exact (jet.fst.mono k).of_le (by decide)
  choose! u hu using sol
  refine ⟨⟨η, a, A, L, K, u, by unfold η; positivity, ha, hA, hL, hK, has,
    fun hg _ ht => (h ((hg _ ht).mono i)).1,
    fun hg hg' _ _ ht => (h ((hg _ ht).mono i)).2 ((hg' _ ht).mono i),
    fun hg => hu _ hg, ?_⟩⟩
  intro g hg z hz hx p hp
  exact red g z p hz.2 (((hg _ hz.1).mono j z rfl hz.2).of_le (by decide))
    (hx.trans har) (hp.trans har)

variable (s : Solver) {g g' : Field4} {y : X} {D : ℝ}

lemma weighted (hg : Near g s.η) (hg' : Near g' s.η)
    {v} (hv : Tiny 31 s.a (flux g') v) (hy : y ∈ half) (hd : 0 ≤ D)
    (hw : ∀ t, y.1 ≤ t → RingBound 40 t (g-g') (D * weight y.1 t)) :
    JBound 30 (s.u g - v) y (s.K * (s.L * D)) := by
  apply (s.solve hg).2 hv hy (mul_nonneg s.L_pos.le hd)
  intro z hz q hq
  rw [mul_assoc]
  exact ((s.compare hg hg' (lt_of_lt_of_le hy hz) (hw _ hz)
    z.2 q (box_small (hq.trans s.le))).fst.of_le (by decide))

def H (g) := liftHeight (s.u g)

lemma pairwise (hg : Near g s.η) (hg' : Near g' s.η) (hd : 0 ≤ D)
    (hw : ∀ t, -0.01 < t → RingBound 40 t (g-g') D) (hy : y ∈ half) :
    JBound 30 (s.H g - s.H g') y (s.K * (s.L * D)) := by
  have e : s.H g - s.H g' = s.u g - s.u g' :=
    funext fun _ => add_sub_add_left_eq_sub ..
  rw [e]
  apply s.weighted hg hg' (s.solve hg').1 hy hd
  intro t ht
  apply (hw _ (lt_of_lt_of_le hy ht)).mono
  exact le_mul_of_one_le_right hd (Real.one_le_exp (by
    have := sub_nonneg.mpr ht
    positivity))

def RootCondition (α : ℝ) :=
  ∀ ⦃p⦄, ‖p‖ ≤ α → ‖p‖ < 1/100 ∧ |root p| ≤ s.a

lemma exists_root : ∃ α > 0, s.RootCondition α := by
  have h : ContinuousAt root 0 :=
    (Model.contDiffAt_xPlus schwarz_small).continuousAt.sub continuousAt_const
  have he : ∀ᶠ p in 𝓝 0, ‖p‖ < 1/100 ∧ |root p| ≤ s.a :=
    (continuousAt_id.norm.eventually (gt_mem_nhds schwarz_small)).and
      (h.abs.eventually (ge_mem_nhds (by beta_reduce; rw [root_zero, abs_zero]; exact s.a_pos)))
  obtain ⟨α, ha, hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  exact ⟨α, ha, fun _ hp => hb (by rwa [Metric.mem_closedBall, dist_zero_right])⟩

variable {d : Backdrop} {α η M C δ : ℝ}

lemma estimates (hr : s.RootCondition α) (hd : d.Valid 40 δ)
    (hM : 0 ≤ M) (hc : Controls d α s.η M) :
    Estimates d (s.u d.g) s.A (s.L*M) (s.K * (s.L*M)) := by
  have hu := (s.solve hc.near).1
  have rootCond (t) := hr (hc.small t)
  exact {
    tiny := ⟨fun y hy => (hu.jet y hy).mono s.le, hu.eqn⟩
    env_nonneg := hc.nonneg
    small := fun t => (rootCond t).1
    near := fun t => (rootCond t).2.trans s.le
    jet := fun y hy => by
      obtain ⟨hs, hn⟩ := rootCond y.1
      rw [mul_assoc, mul_assoc]
      exact s.weighted hc.near (hc.model _) (tiny_root hs hn) hy
        (mul_nonneg hM (hc.nonneg _)) (fun _ ht => hc.freeze hy ht)
    bound := fun _ ht _ _ hq => (s.bound hc.near ht _ _ hq).of_le (by decide)
    difference := fun t ht n q hq => by
      have fw := hc.freeze ht le_rfl
      rw [weight, sub_self, mul_zero, Real.exp_zero, mul_one] at fw
      rw [mul_assoc]
      exact (s.compare hc.near (hc.model t) ht fw n q hq).of_le (by decide)
    sliced := fun z hz => hc.sliced z (tube_cyl hz)
    smooth := fun _ hz => by simpa using Exterior.smooth hd (tube_cyl hz) (by decide : 1 ≤ 40)
  }

def cost (M : ℝ) := Estimates.cost s.A (s.L*M) (s.K * (s.L*M))

lemma good (hr : s.RootCondition α) (hd : d.Valid 40 δ)
    (hM : 0 ≤ M) (hc : Controls d α s.η M) (hC : s.cost M ≤ C) :
    (s.H d.g).Good d.g d.m C := by
  have e := s.estimates hr hd hM hc
  apply e.good s.A_pos.le hC
  intro z hz he
  have ht := e.tube hz he
  have j := (s.solve hc.near).1.jet (z 0, ang z) hz
  have hx : |x z - mid| ≤ s.a := by
    rw [← sub_eq_zero.mp he, liftHeight, add_sub_cancel_left]
    exact j.val
  rw [Height.light, e.cov_lift ht]
  exact s.redshift hc.near ht hx j.der.val

lemma bounds : ∃ δ > 0, ∃ C > 0, Bounds s.H δ C := by
  obtain ⟨α, ha, hr⟩ := s.exists_root
  obtain ⟨δ, hd, M, hM, hc⟩ := Exterior.controls ha s.η_pos
  obtain ⟨A, hA, hp⟩ := Exterior.pair
  refine ⟨δ, hd, max (s.cost M) (s.K * (s.L*A)),
    lt_max_of_lt_right (mul_pos s.K_pos (mul_pos s.L_pos hA)),
    ⟨fun h => s.good hr h hM.le (hc h) (le_max_left ..), ?_⟩⟩
  intro d d' η h h' he y hy
  obtain ⟨hn, hw⟩ := hp h h' he
  apply (s.pairwise (hc h).near (hc h').near (mul_nonneg hA.le hn) hw hy).bound.trans
  rw [← mul_assoc s.L, ← mul_assoc s.K]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) hn

end Solver

public theorem api [CurvatureAPI] : HorizonAPI :=
  let ⟨s⟩ := Solver.exists_solver
  ⟨s.H, s.bounds⟩

end

/-!
## Providers for the auxiliary horizon graph and interior geometry
-/

section

public theorem interior [KBoundAPI] [CurvatureAPI] [SecondAPI] : InteriorAPI where
  kretsch := Exterior.kretsch
  trap := by
    obtain ⟨η, hη, test⟩ := Robust.trap
    obtain ⟨δ, hδ, _, _, hc⟩ := Exterior.controls one_pos hη
    filter_upwards [Backdrop.eventually_valid 40 hδ] with d hd
    intro t a g U ht ha hm he hk
    have c := hc hd
    have hz (n) : trapSphere t n ∈ Height.tube :=
      ⟨ht, by rw [x_trapSphere]; exact Robust.trap_ring⟩
    refine Trap.trapped hm (fun n => ?_) hk (fun n => ?_)
    · have e : g.mat (trapSphere t n) = a • physical d.g (trapSphere t n) :=
        (he n).self_of_nhds
      rw [e, physical, x_trapSphere]
      exact ((c.sliced _ (tube_cyl (hz n))).smul (by norm_num [trapX])).smul ha
    · exact (test _ _ (x_trapSphere ..)
        ((c.near t ht _ rfl (hz n).2).of_le (by decide))).rescale ha (he n)

end

end Kerr.Horizon
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Kerr.Horizon.api BlackHoleFormation.Kerr.Horizon.interior
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
