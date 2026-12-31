module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Binding.Binding
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.RollFuel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Joining the metrics at the splice

Here we do the local work and coordinate transfers, independent of
the slow path and diagonal sequence. The picture:

* `patch` does the initial interpolation in Cartesian coordinates,
  repaired in a band across time zero. This changes from the tangent
  inside to the connector outside. It gives us vacuum through a collar of
  the chamber interface (rim), and also of course before and after the
  interpolation.
* `Patched.comparison`: convert this into a comparison for further
  repair (`Turns`) on each side of the rim. This includes a rebase by
  many periods; the chamber solves are to be presented with an
  interpolation far back at negative times.
* Paste back from chamber solves. This includes cutoff and quantitative
  estimates on the amendments, and how to move them back to Cartesian
  components.
* Coordinate dictionary for tracking convergence.

See Id, Ak3, L.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter Cyl
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise

/-- Closed annulus. -/
def ring : Set (V 4) := {x | rad x ∈ Icc 0.03 0.3}

def High (k : ℕ) (g : Fabric) : Prop :=
  ∀ x ∈ X, ContDiffAt ℝ k (met g) x

def Clean (g : Fabric) : Prop :=
  ∀ x ∈ X, lat x < cut 0.192 → Coord.ricci (met g) x = 0

structure Patched (k : ℕ) (g f : Fabric) (σ δ : ℝ) (p : Fabric) : Prop where
  high : High k p
  inner : ∀ x, rad x < 0.04 → met p x = met g x
  outer : ∀ x, 0.25 < rad x → met p x = met f x
  clean : ∀ x ∈ X, |lat x| < σ → Coord.ricci (met p) x = 0
  close : PDE.CBall k ring (met p - met g) δ

variable {x : V 4}

theorem compact_ring : IsCompact ring :=
  (isCompact_rad_le 0.3).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad) (fun _ h => h.2)

theorem ring_subset : ring ⊆ X :=
  fun _ h => rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) h.1)

private theorem cut_big : 0.5 < cut 0.192 := by
  apply lt_trans (b := cut 0.125) _
    (cut_strictMonoOn (by norm_num) (by norm_num) (by norm_num))
  rw [cut, show (8:ℝ) * 0.125 = 1 by norm_num]
  rw [Real.log_one, mul_zero, neg_zero, Real.exp_zero, mul_one, lt_div_iff₀ (by positivity)]
  have : Real.sqrt (1 + 0.125 ^ 2) < 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

private theorem radius_split (x : V 4) : rad x ^ 2 = |x 0| ^ 2 + rad (sp x) ^ 2 := by
  have h := rad_tx (x 0) (sp x)
  rw [tx_sp] at h
  rw [h, Real.sq_sqrt (by positivity), sq_abs]

private theorem spatial_le (x : V 4) : rad (sp x) ≤ rad x := by
  rw [← sq_le_sq₀ (rad_nonneg _) (rad_nonneg _), radius_split]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem band_lower (hx : x ∈ Binding.band) : 0.04 ≤ rad x :=
  le_trans hx.2.1 (spatial_le x)

private theorem band_upper (hx : x ∈ Binding.band) : rad x ≤ 0.25 := by
  rw [← sq_le_sq₀ (rad_nonneg _) (by norm_num), radius_split]
  exact le_trans (add_le_add (pow_le_pow_left₀ (abs_nonneg _) hx.1 2)
    (pow_le_pow_left₀ (rad_nonneg _) hx.2.2 2)) (by norm_num)

private theorem band_ring : Binding.band ⊆ ring :=
  fun _ hx => ⟨le_trans (by norm_num) (band_lower hx), (band_upper hx).trans (by norm_num)⟩

private theorem closed_band : IsClosed Binding.band :=
  (isClosed_le (continuous_apply 0).abs continuous_const).inter
    (isClosed_Icc.preimage (continuous_rad.comp continuous_sp))

private theorem band_cut (hx : x ∈ Binding.band) : lat x < cut 0.192 := by
  apply lt_of_le_of_lt _ cut_big
  rw [lat, div_le_iff₀ (rad_pos_iff.mpr (ring_subset (band_ring hx)))]
  linarith only [band_lower hx, (le_abs_self _).trans hx.1]

private def sw (x : V 4) : ℝ := Real.smoothTransition ((rad x - 0.123) * 250)

private theorem sw_cd (k : ℕ) (hx : x ∈ X) : ContDiffAt ℝ k sw x :=
  ((Real.smoothTransition.contDiff (n := k)).contDiffAt).comp x
    (((contDiffAt_rad hx).sub contDiffAt_const).mul contDiffAt_const)

private def guide (g f : Fabric) : Glass :=
  met g + sw • (met f - met g)

variable {g f : Fabric}

private theorem guide_left (hx : rad x < 0.123) :
    guide g f =ᶠ[𝓝 x] met g := by
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  have : sw y = 0 := Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) (by norm_num))
  rw [guide, Pi.add_apply, Pi.smul_apply', this, zero_smul, add_zero]

private theorem guide_right (hx : 0.127 < rad x) :
    guide g f =ᶠ[𝓝 x] met f := by
  filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  have : sw y = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [guide, Pi.add_apply, Pi.smul_apply', this, one_smul, Pi.sub_apply, add_sub_cancel]

private theorem guide_clean (hg : Clean g) (hf : Clean f) (hx : x ∈ X)
    (hcut : lat x < cut 0.192) (hr : rad x < 0.123 ∨ 0.127 < rad x) :
    Coord.ricci (guide g f) x = 0 := by
  rcases hr with hr | hr
  · rw [Coord.ricci_congr (guide_left hr)]
    exact hg x hx hcut
  · rw [Coord.ricci_congr (guide_right hr)]
    exact hf x hx hcut

private theorem short (ht : |x 0| ≤ 0.02) (hr : rad (sp x) < 0.12) :
    rad x < 0.123 := by
  rw [← sq_lt_sq₀ (rad_nonneg _) (by norm_num), radius_split]
  exact lt_of_le_of_lt (add_le_add (pow_le_pow_left₀ (abs_nonneg _) ht 2)
    (pow_le_pow_left₀ (rad_nonneg _) hr.le 2)) (by norm_num)

private theorem guide_band (hg : Clean g) (hf : Clean f)
    (x : V 4) (hx : x ∈ Binding.band) (hr : rad (sp x) ∉ Icc 0.12 0.13) :
    Coord.ricci (guide g f) x = 0 := by
  apply guide_clean hg hf (ring_subset (band_ring hx)) (band_cut hx)
  rcases lt_or_ge (rad (sp x)) 0.12 with h | h
  · exact .inl (short hx.1 h)
  · have : 0.13 < rad (sp x) := lt_of_not_ge (fun le => hr ⟨h, le⟩)
    exact .inr (lt_trans (by norm_num) (this.trans_le (spatial_le x)))

private theorem collar_clean {h : ℝ} {d : Glass} (hg : Clean g) (hf : Clean f)
    (hd : ∀ x ∉ Binding.band, d x = 0)
    (hfix : ∀ x ∈ Binding.band, |x 0| ≤ h → Coord.ricci (guide g f + d) x = 0)
    (x : V 4) (hx : x ∈ X) (hσ : |lat x| < min h 0.01) :
    Coord.ricci (guide g f + d) x = 0 := by
  have ht (hr : rad x ≤ 0.25) : |x 0| ≤ min h 0.01 := by
    have hpos := (abs_nonneg _).trans hσ.le
    rw [lat, abs_div, abs_of_nonneg (rad_nonneg _), div_lt_iff₀ (rad_pos_iff.mpr hx)] at hσ
    exact hσ.le.trans (mul_le_of_le_one_right hpos (hr.trans (by norm_num)))
  by_cases hb : x ∈ Binding.band
  · exact hfix x hb ((ht (band_upper hb)).trans (min_le_left ..))
  have he : guide g f + d =ᶠ[𝓝 x] guide g f := by
    filter_upwards [closed_band.isOpen_compl.mem_nhds hb] with y hy
    rw [Pi.add_apply, hd y hy, add_zero]
  have hcut : lat x < cut 0.192 :=
    lt_of_le_of_lt ((le_abs_self _).trans (hσ.le.trans (min_le_right ..)))
      (lt_trans (by norm_num) cut_big)
  rw [Coord.ricci_congr he]
  apply guide_clean hg hf hx hcut
  refine or_iff_not_imp_right.mpr fun hright => ?_
  have hr := le_of_not_gt hright
  have ht' := (ht (hr.trans (by norm_num))).trans (min_le_right ..)
  have ht'' : |x 0| ≤ 0.02 := ht'.trans (by norm_num)
  apply short ht''
  by_contra! hsp
  exact hb ⟨ht'', le_trans (by norm_num) hsp,
    (spatial_le x).trans (hr.trans (by norm_num))⟩

private theorem guide_symm (x : V 4) : (guide g f x).IsSymm :=
  (EAlg.isSymm_mat _).add (((EAlg.isSymm_mat _).sub (EAlg.isSymm_mat _)).smul (sw x))

private theorem guide_bound (k : ℕ) :
    ∃ A > 0, ∀ (g f : Fabric) δ, PDE.CBall k ring (met f - met g) δ →
      PDE.CBall k ring (guide g f - met g) (A * δ) := by
  obtain ⟨c, hc⟩ := PDE.exists_cBall compact_ring (fun _ hx => sw_cd k (ring_subset hx))
  have hc' := hc.nonneg
  refine ⟨2 ^ k * (c + 1), by positivity, fun g f δ he => ?_⟩
  rw [guide, add_sub_cancel_left]
  have hδ := he.nonneg
  refine ⟨by positivity,
    fun x hx => (hc.contDiffAt x hx).smul (he.contDiffAt x hx), fun x hx => ?_⟩
  exact (jnorm_smul (hc.contDiffAt x hx) (he.contDiffAt x hx)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left ((hc.bound x hx).trans (le_add_of_nonneg_right zero_le_one))
      (by positivity)) (he.bound x hx) (jnorm_nonneg ..) (by positivity))

variable {k : ℕ}

theorem High.lower {j : ℕ} (hg : High k g) (hj : j ≤ k) : High j g :=
  fun x hx => (hg x hx).of_le (by exact_mod_cast hj)

theorem patch [Binding.API] (hk : 100 ≤ k)
    (hg : High (k+1000) g) (hs : Good g) (hv : Clean g)
    (hw : ∃ y, rad y = 0.125 ∧ Coord.WBall (met g) (tx 0 y) 0.001) :
    ∃ σ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ δ ∈ Ioc (0 : ℝ) ε, ∀ f : unitInterval → Fabric,
      (∀ i, TendsCOn (k+1000 : ℕ) (𝓝 i) (met ∘ f) (met (f i)) X) →
      (∀ i, Clean (f i)) →
      (∀ i, PDE.CBall (k+1000) ring (met (f i) - met g) δ) →
      ∃ p, (∀ i, Patched k g (f i) σ (C * δ) (p i)) ∧
        ∀ i, TendsCOn k (𝓝 i) (met ∘ p) (met (p i)) X := by
  have hc : ContinuousOn (met g) ring :=
    fun x hx => (hg x (ring_subset hx)).continuousAt.continuousWithinAt
  obtain ⟨η, hη, hthick⟩ :=
    (compact_ring.image_of_continuousOn hc).exists_cthickening_subset_open isOpen_sliced
      (image_subset_iff.mpr (fun x hx _ => hs x (ring_subset hx)))
  have sub := band_ring.trans ring_subset
  obtain ⟨h, hh, e, he, c, hc, fill⟩ :=
    Binding.repair k hk (met g) (fun _ hx => hg _ (sub hx)) (fun _ hx => hs _ (sub hx))
      (fun _ hx => hv _ (sub hx) (band_cut hx)) hw
  obtain ⟨A, hA, bound⟩ := guide_bound (k+1000)
  refine ⟨min h 0.01, by positivity, min e η / A, by positivity,
    A + c*A, by positivity, fun δ hδ f hf hf' hfδ => ?_⟩
  have hu (i) := bound g (f i) δ (hfδ i)
  have hmin := le_min_iff.mp ((le_div_iff₀' hA).mp hδ.2)
  have hslice (i) (x) (hx : x ∈ Binding.band) : Sliced (guide g (f i) x) := by
    have hm := mem_image_of_mem (met g) (band_ring hx)
    refine hthick (Metric.mem_cthickening_of_dist_le _ _ _ _ hm ?_) (guide_symm x)
    rw [dist_eq_norm]
    exact ((hu i).norm_le (band_ring hx)).trans hmin.2
  have ht (i) : TendsCOn (k+1000 : ℕ) (𝓝 i) (guide g ∘ f) (guide g (f i)) X :=
    fun x hx =>
      let t := (hg x hx).tendsCAt (l := 𝓝 i)
      t.add ((sw_cd _ hx).tendsCAt.smul ((hf i x hx).sub t))
  obtain ⟨d, hd⟩ :=
    fill (A * δ) ⟨mul_pos hA hδ.1, hmin.1⟩
      _ (fun i _ hx => ht i _ (sub hx)) hslice (fun i => (hu i).restrict band_ring)
        (fun i => guide_band hv (hf' i))
  let p i : Fabric := EAlg.ten ∘ (guide g (f i) + d i)
  have hm (i) : met (p i) = guide g (f i) + d i :=
    funext fun x => EAlg.mat_ten_of_isSymm ((guide_symm x).add ((hd i).2.symm x))
  have hk' : k ≤ k + 1000 := Nat.le_add_right ..
  have tc (i) : TendsCOn k (𝓝 i) (met ∘ p) (met (p i)) X := by
    simp only [Function.comp_def, hm]
    exact fun x hx => ((ht i x hx).of_le (by exact_mod_cast hk')).add ((hd i).1 x trivial)
  refine ⟨p, fun i => ?_, tc⟩
  obtain ⟨_, _, hdδ, hout, hfix⟩ := hd i
  constructor
  case high => exact fun x hx => (tc i x hx).contDiffAt
  case clean => rw [hm]; exact collar_clean hv (hf' i) hout hfix
  all_goals rw [hm]
  · intro x hx
    rw [Pi.add_apply, hout _ (fun hb => hx.not_ge (band_lower hb)), add_zero]
    exact (guide_left (hx.trans (by norm_num))).eq_of_nhds
  · intro x hx
    rw [Pi.add_apply, hout _ (fun hb => hx.not_ge (band_upper hb)), add_zero]
    exact (guide_right (lt_trans (by norm_num) hx)).eq_of_nhds
  · rw [add_sub_right_comm, add_mul, mul_assoc]
    exact ((hu i).lower hk').add (hdδ.restrict (subset_univ _))

/-! ## Coordinates of the two sides

The chamber charts on the west use reversed time. Work out the
dictionary to Cartesian coordinates on either side. -/

open scoped _root_.Matrix

@[simp] theorem rev_zero (x : V 4) : rev x 0 = -x 0 := tx_zero ..

@[simp] theorem rev_sp (x : V 4) : sp (rev x) = sp x := sp_tx ..

@[simp] theorem rev_rev (x : V 4) : rev (rev x) = x := by
  rw [rev, rev_zero, rev_sp, neg_neg, tx_sp]

private def revL : V 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := rev
    map_add' := by
      intro x y
      simp only [rev, Pi.add_apply, neg_add, sp_add, tx_add]
    map_smul' := by
      intro c x
      simp only [rev, sp_smul, Pi.smul_apply, ← smul_neg, RingHom.id_apply]
      exact tx_smul .. }

theorem cd_rev : ContDiff ℝ ∞ rev := revL.contDiff

theorem diff_rev (x : V 4) : DifferentiableAt ℝ rev x := revL.differentiableAt

private theorem rev_fderiv (x v : V 4) : fderiv ℝ rev x v = rev v := by
  change fderiv ℝ revL x v = revL v
  rw [revL.fderiv]

theorem jac_rev (x v : V 4) : jacmat rev x *ᵥ v = rev v := by
  rw [jacmat_mulVec, rev_fderiv]

theorem det_rev (x : V 4) : (jacmat rev x).det ≠ 0 := by
  have h := congrArg Matrix.det (jacmat_comp (diff_rev _) (diff_rev x))
  rw [show rev ∘ rev = id from funext rev_rev, jacmat_id, Matrix.det_one, Matrix.det_mul] at h
  intro hz
  rw [hz, mul_zero] at h
  exact one_ne_zero h

private theorem rev_shift (x : V 4) (a : ℝ) :
    rev (x + tx a 0) = rev x + tx (-a) 0 := by
  rw [rev, sp_add, sp_tx, Pi.add_apply, tx_zero, neg_add, tx_add]
  rfl

theorem finite_le (j : ℕ) : (j : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (j : ℕ∞) ≤ ⊤ from le_top)

namespace Side

def point : Side → V 4 → V 4
  | .west => ofI ∘ rev
  | .east => ofE

def inv : Side → V 4 → V 4
  | .west => rev ∘ toI
  | .east => toE

variable (s : Side)

@[simp] theorem inv_point (x : V 4) : s.inv (s.point x) = x := by
  cases s <;> simp [point, inv]

theorem point_inv (hx : x ∈ domI) : s.point (s.inv x) = x := by
  cases s with
  | west => simpa [point, inv] using ofI_toI hx
  | east => exact ofE_toE hx

theorem point_mem (x : V 4) : s.point x ∈ domI := by
  cases s
  · exact ofI_mem _
  · exact ofE_mem _

theorem point_X (x : V 4) : s.point x ∈ X := domI_subset_X (s.point_mem x)

theorem R_inv_point (s' : Side) (x : V 4) : R (s.inv (s'.point x)) = R x := by
  cases s <;> cases s' <;> simp [point, inv, ofE, toE, R]

theorem point_shift (x : V 4) (a : ℝ) :
    s.point (x + tx a 0) = Real.exp a • s.point x := by
  cases s
  · simp only [point, Function.comp_apply, rev_shift]
    simpa using place_shift .i (rev x) (-a)
  · simpa [point] using place_shift .e x a

theorem cd_point : ContDiff ℝ ∞ s.point := by
  cases s
  · exact contDiff_ofI.comp cd_rev
  · exact contDiff_ofE

theorem cd_inv (hx : x ∈ domI) : ContDiffAt ℝ ∞ s.inv x := by
  cases s
  · exact cd_rev.contDiffAt.comp x (contDiffAt_toI hx)
  · exact contDiffAt_toE hx

theorem det_point (x : V 4) : (jacmat s.point x).det ≠ 0 := by
  have h := congrArg Matrix.det
    (jacmat_comp ((s.cd_inv (s.point_mem x)).differentiableAt (by simp))
      (s.cd_point.contDiffAt.differentiableAt (by simp)))
  rw [show s.inv ∘ s.point = id from funext s.inv_point, jacmat_id, Matrix.det_one,
    Matrix.det_mul] at h
  intro hz
  rw [hz, mul_zero] at h
  exact one_ne_zero h

def basis (x : V 4) : Mat 4 4 := Real.exp (-x 0) • jacmat s.point x

theorem cd_basis : ContDiff ℝ ∞ s.basis :=
  (contDiff_apply ℝ ℝ _).neg.exp.smul
    (contDiff_iff_contDiffAt.mpr fun _ => s.cd_point.contDiffAt.jacmat (by simp))

theorem det_basis (x : V 4) : (s.basis x).det ≠ 0 := by
  rw [basis, Matrix.det_smul]
  exact mul_ne_zero (by positivity) (s.det_point x)

theorem basis_shift (x : V 4) (a : ℝ) : s.basis (x + tx a 0) = s.basis x := by
  have hj : jacmat s.point (x + tx a 0) = Real.exp a • jacmat s.point x := by
    ext i j
    have h : pd j s.point (x + tx a 0) = Real.exp a • pd j s.point x := by
      rw [← pd_const_smul, show Real.exp a • s.point = (fun y => s.point (y + tx a 0))
        from funext fun y => (s.point_shift y a).symm, pd, pd, fderiv_comp_add_right]
    exact congrFun h i
  rw [basis, Pi.add_apply, tx_zero, hj, smul_smul, ← Real.exp_add, neg_add, add_assoc,
    neg_add_cancel, add_zero]
  rfl

theorem pull_eq (g : Fabric) (x : V 4) :
    s.pull g x = SmoothBranching.pull (met g (s.point x)) (s.basis x) := by
  cases s
  · rw [pull, Coord.pullback, gi, back, ← pull_mul, frame, scaleLog, Ch.sgn, rev_zero,
      neg_mul, one_mul, neg_neg, smul_mul_assoc, point, basis]
    rw [show west.point = ofI ∘ rev by rfl,
      jacmat_comp (contDiff_ofI.contDiffAt.differentiableAt (by simp)) (diff_rev x)]
    rfl
  · simp [pull, ge, back, point, basis, frame, scaleLog]

theorem symm_pull (x : V 4) : (s.pull g x).IsSymm := by
  rw [pull_eq]
  exact (met_symm ..).pull _

theorem cd_pull (hg : High k g) : ContDiff ℝ k (s.pull g) := by
  rw [funext (s.pull_eq g)]
  exact contDiff_iff_contDiffAt.mpr fun y =>
    ((hg _ (s.point_X y)).comp y (s.cd_point.contDiffAt.of_le (finite_le k))).pull
      (s.cd_basis.contDiffAt.of_le (finite_le k))

theorem phys_pull (g : Fabric) : phys (s.pull g) = Coord.pullback s.point (met g) := by
  funext y
  rw [phys, pull_eq, basis, pull_smul, smul_smul, sq, ← Real.exp_add, ← Real.exp_add,
    show 2 * y 0 + (-y 0 + -y 0) = 0 by ring, Real.exp_zero, one_smul]
  rfl

end Side

def VacuumAt (g : Fabric) (x : V 4) : Prop :=
  ∀ᶠ y in 𝓝 x, Coord.ricci (met g) y = 0

theorem Vac.congr {h h' : Glass} (hh : Vac h x) (he : h' =ᶠ[𝓝 x] h) : Vac h' x := by
  filter_upwards [hh, eventually_eventually_nhds.mpr he] with y hy he'
  have : phys h' =ᶠ[𝓝 y] phys h := by
    filter_upwards [he'] with z hz
    rw [phys, phys, hz]
  rw [Coord.ricci_congr this]
  exact hy

theorem High.metricAt (hg : High 2 g) (hs : Base g) (hx : x ∈ X) :
    Coord.IsMetricAt 2 (met g) x :=
  ⟨by simpa using hg x hx, Eventually.of_forall (met_symm g), (hs.good x hx).toLorentz.det_ne⟩

theorem Side.vac_pull [CurvatureAPI] (s : Side) (hg : High 2 g) (hs : Base g) :
    Vac (s.pull g) x ↔ VacuumAt g (s.point x) := by
  have hiff (y : V 4) :
      Coord.ricci (phys (s.pull g)) y = 0 ↔ Coord.ricci (met g) (s.point y) = 0 := by
    rw [s.phys_pull, (hg.metricAt hs (s.point_X y)).ricci_pullback
      (s.cd_point.contDiffAt.of_le (finite_le 3)) (s.det_point y), Coord.pullback]
    nth_rw 1 [← zero_pull (jacmat s.point y)]
    exact pull_eq_iff (s.det_point y)
  constructor
  · intro h
    have ht := (s.cd_inv (s.point_mem x)).continuousAt.tendsto
    rw [s.inv_point] at ht
    filter_upwards [ht.eventually h, isOpen_domI.mem_nhds (s.point_mem x)] with y hy hy'
    simpa only [s.point_inv hy'] using (hiff _).mp hy
  · exact fun h => (s.cd_point.continuous.continuousAt.eventually h).mono
      (fun y hy => (hiff y).mpr hy)

/-! ### Geometry -/

theorem continuous_R : Continuous R := continuous_rad.comp continuous_sp

theorem diff_R (hx : 0 < R x) : DifferentiableAt ℝ R x :=
  (differentiableAt_rad (rad_pos_iff.mp hx)).comp x
    ((contDiff_sp (m := ∞)).contDiffAt.differentiableAt (by simp))

@[simp] theorem R_rev (x : V 4) : R (rev x) = R x := by simp [R]

namespace Side

theorem continuous_dist (s : Side) : Continuous s.dist := by
  cases s
  · exact continuous_const.sub continuous_R
  · exact continuous_R.sub continuous_const

private theorem widen : Icc (0.122:ℝ) 0.134 ⊆ Icc 0.112 0.14 :=
  Icc_subset_Icc (by norm_num) (by norm_num)

private theorem west_slice (hs : Base g) (hx : x ∈ west.buffer) : Sliced (gi g (rev x)) :=
  hs.sliced_i (show R (rev x) ≤ 0.14 from R_rev x ▸ le_trans hx (by norm_num))

theorem slice_pull (s : Side) (hs : Base g) (hx : x ∈ s.buffer) : Sliced (s.pull g x) := by
  cases s
  · refine (west_slice hs hx).pull_of_zero (det_rev x) (fun v hv => ?_)
    rw [jac_rev, rev_zero, hv, neg_zero]
  · exact hs.sliced_e (le_trans (by norm_num) hx.1)

theorem geometry_pull (s : Side) (hg : High k g) (hs : Base g) : Geometry s k (s.pull g) := by
  refine ⟨s.cd_pull hg, s.symm_pull, fun _ hx => s.slice_pull hs hx, ?_⟩
  intro y hy hr v hv hvv hne
  cases s with
  | east =>
    have h : Rising (Cone.ofSlice (east.pull g y)) y R :=
      hr.elim (fun h => hs.rad_e (widen h)) (fun h => hs.rad_e_rear ⟨h, hy.2⟩)
    rw [Side.dist, fderiv_sub_const]
    exact h v ((east.slice_pull hs hy).causal_iff.mpr ⟨hvv, hv⟩) hne
  | west =>
    have hr' := widen (hr.resolve_right (not_le_of_gt (lt_of_le_of_lt hy (by norm_num))))
    have hrr : R (rev y) ∈ Icc 0.112 0.14 := by rwa [R_rev]
    have h : Rising (Cone.ofSlice (gi g (rev y))) (rev y) R := hs.rad_i hrr
    rw [Side.dist, fderiv_const_sub, show R = R ∘ rev from (funext R_rev).symm,
      fderiv_comp y (diff_R (lt_of_lt_of_le (by norm_num) hrr.1)) (diff_rev y),
      neg_apply, ContinuousLinearMap.comp_apply, rev_fderiv, ← map_neg]
    apply h
    · refine (west_slice hs hy).causal_iff.mpr ⟨?_, by simpa using hv⟩
      rw [bil_neg_left, bil_neg_right, neg_neg]
      rwa [pull, Coord.pullback, bil_pull, jac_rev] at hvv
    · exact neg_ne_zero.mpr (fun hz =>
        hne ((rev_rev v).symm.trans ((congrArg rev hz).trans (map_zero revL))))

theorem buffer_bound {s : Side} (hx : x ∈ s.buffer) : R x ≤ 1 := by
  cases s
  · exact le_trans hx (by norm_num)
  · exact hx.2.trans (by norm_num)

theorem work_buffer {s : Side} {B : ℝ} : s.work B ⊆ s.buffer := by
  rintro y ⟨-, hd, hr⟩
  cases s
  · exact (sub_nonneg.mp hd).trans (by norm_num [rim])
  · exact ⟨le_trans (by norm_num [rim]) (sub_nonneg.mp hd), hr.trans (by norm_num)⟩

theorem lat_bound (s : Side) (hx : R x < 0.192) : lat (s.point x) < cut 0.192 := by
  have h := radiusAt_half.le.trans (show (0.126:ℝ) ≤ 0.192 by norm_num)
  cases s
  · exact lt_of_not_ge fun hge => hx.not_ge (by simpa [R] using (le_lat_ofI h).mp hge)
  · exact lt_of_not_ge fun hge => hx.not_ge ((le_lat_ofE h).mp hge)

end Side

theorem lat_collar {h : ℝ} (hh : 0 < h) :
    ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ (s : Side) x, |s.dist x| ≤ σ → |lat (s.point x)| < h := by
  let q (r : ℝ) := qI (100 * Real.log (8 * r))
  let F (r : ℝ) := q r / Real.sqrt (q r ^ 2 + r ^ 2)
  have hpos : 0 < rim := by norm_num [rim]
  have hc : ContinuousAt q rim :=
    contDiff_qI.continuous.continuousAt.comp
      (continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).log
        (show 8 * rim ≠ 0 by positivity)))
  have hf : ContinuousAt F rim :=
    hc.div ((hc.pow 2).add (continuousAt_id.pow 2)).sqrt (by positivity)
  have h0 : q rim = 0 := by
    dsimp [q]
    rw [show 8 * rim = 1 by norm_num [rim], Real.log_one, mul_zero, qI, blend_zero]
    norm_num
  have ev : ∀ᶠ r in 𝓝 rim, 0 < r ∧ |F r| < h :=
    (lt_mem_nhds hpos).and (hf.abs.eventually (gt_mem_nhds (by simpa [F, h0] using hh)))
  obtain ⟨σ, hσ, he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ev
  have prop (y : V 4) (hy : |R y - rim| ≤ σ) : |lat (ofI y)| < h := by
    obtain ⟨hp, hf'⟩ := he (show R y ∈ Metric.closedBall rim σ by
      rw [Metric.mem_closedBall, Real.dist_eq]; exact hy)
    rw [← tx_sp y, ofI_tx _ (rad_pos_iff.mp hp), lat_smul (by positivity), lat,
      tx_zero, rad_tx]
    exact hf'
  refine ⟨min σ 0.001, ⟨by positivity, min_le_right ..⟩, fun s x hx => ?_⟩
  have h' := hx.trans (min_le_left ..)
  cases s
  · apply prop (rev x)
    rw [R_rev, abs_sub_comm]
    exact h'
  · apply prop (World.switch x)
    simpa [Side.dist, R] using h'

private theorem ell_bound (s : Side) :
    ∃ C, ∀ x, R x ≤ 1 → |ell (s.point x) - x 0| ≤ C := by
  let F (z : V 3) := |ell (s.point (tx 0 z))|
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have ht : ContinuousAt (tx 0) z :=
      (txCLE 3).continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    exact ((contDiffAt_ell (m := ∞) (s.point_X (tx 0 z))).continuousAt.comp (f := s.point ∘ tx 0)
      (s.cd_point.continuous.continuousAt.comp ht)).abs
  obtain ⟨C, hC⟩ := (isCompact_rad_le 1).bddAbove_image hc.continuousOn
  refine ⟨C, fun x hx => ?_⟩
  have hp := rad_pos_iff.mpr (s.point_X (tx 0 (sp x)))
  have he := s.point_shift (tx 0 (sp x)) (x 0)
  rw [← tx_add, zero_add, add_zero, tx_sp] at he
  rw [he, ell, rad_smul, abs_of_pos (Real.exp_pos _), Real.log_mul (by positivity) hp.ne',
    Real.log_exp, add_sub_cancel_left]
  exact hC (mem_image_of_mem F (show rad (sp x) ≤ 1 from hx))

theorem ell_bounds : ∃ C, ∀ (s : Side) x, R x ≤ 1 → |ell (s.point x) - x 0| ≤ C := by
  obtain ⟨C, hC⟩ := ell_bound .west
  obtain ⟨D, hD⟩ := ell_bound .east
  refine ⟨max C D, fun s x hx => ?_⟩
  cases s
  · exact (hC x hx).trans (le_max_left ..)
  · exact (hD x hx).trans (le_max_right ..)

/-! ### Epoch changes -/

section
variable [Setup]

def len (n : ℤ) : ℝ := n * Setup.P

def zoom (n : ℤ) : V 4 → V 4 := dy (n * Setup.p)

def roll (g : Fabric) (n : ℤ) : Fabric := g ∘ zoom n

theorem len_add (m n : ℤ) : len (m+n) = len m + len n := by simp [len, add_mul]

@[simp] theorem len_neg (n : ℤ) : len (-n) = -len n := by simp [len]
@[simp] theorem len_zero : len 0 = 0 := by simp [len]

theorem zoom_eq (n : ℤ) (x : V 4) : zoom n x = Real.exp (len n) • x := by
  rw [len, Setup.P, ← shift_mul, exp_shift]
  rfl

theorem zoom_zoom (m n : ℤ) (x : V 4) : zoom m (zoom n x) = zoom (m+n) x := by
  rw [zoom, zoom, zoom, add_mul, dy_add]

@[simp] theorem zoom_zero (x : V 4) : zoom 0 x = x := by simp [zoom]

@[simp] theorem zoom_X (n : ℤ) : zoom n x ∈ X ↔ x ∈ X := by simp [zoom]

theorem cd_zoom {j : ℕ∞ω} (n : ℤ) : ContDiff ℝ j (zoom n) := contDiff_dy _

theorem ell_zoom (hx : x ∈ X) (n : ℤ) : ell (zoom n x) = ell x + len n := by
  rw [zoom, ell_dy hx, shift_mul]
  rfl

@[simp] theorem lat_zoom (n : ℤ) (x : V 4) : lat (zoom n x) = lat x := lat_dy ..

theorem met_roll (g : Fabric) (n : ℤ) (x : V 4) : met (roll g n) x = met g (zoom n x) := rfl

theorem roll_roll (g : Fabric) (m n : ℤ) : roll (roll g m) n = roll g (m+n) :=
  funext fun _ => congrArg g (zoom_zoom ..)

@[simp] theorem roll_zero (g : Fabric) : roll g 0 = g := by ext; simp [roll]

theorem High.roll (hg : High k g) (n : ℤ) : High k (roll g n) :=
  fun x hx => (hg _ ((zoom_X n).mpr hx)).comp x (cd_zoom n).contDiffAt

theorem base_roll (hg : Base g) (n : ℤ) : Base (roll g n) := hg.recenter _

theorem echo_roll (hg : Echo Setup.p g) (n : ℤ) : roll g n = g := funext (hg.int_mul n)

theorem Side.zoom_point (s : Side) (n : ℤ) (x : V 4) :
    zoom n (s.point x) = s.point (x + tx (len n) 0) := by rw [zoom_eq, point_shift]

theorem Side.pull_roll (s : Side) (g : Fabric) (n : ℤ) (x : V 4) :
    s.pull (roll g n) x = s.pull g (x + tx (len n) 0) := by
  rw [s.pull_eq, met_roll, s.zoom_point, s.pull_eq, s.basis_shift]

private theorem jac_zoom (n : ℤ) (x : V 4) :
    jacmat (zoom n) x = Real.exp (len n) • (1 : Mat 4 4) := by
  rw [show zoom n = Real.exp (len n) • id from funext (zoom_eq n),
      ← jacmat_id (z := x)]
  ext i j
  exact congrFun (pd_const_smul ..) i

private theorem ricci_roll [CurvatureAPI] (hg : High 2 g) (hs : Base g) (n : ℤ)
    (hx : x ∈ X) (hv : Coord.ricci (met g) (zoom n x) = 0) :
    Coord.ricci (met (roll g n)) x = 0 := by
  have e : Coord.pullback (zoom n) (met g) =
      (Real.exp (len n)) ^ 2 • met (roll g n) := by
    funext y
    rw [Coord.pullback, jac_zoom, pull_smul, pull_one]
    rfl
  have hd : (jacmat (zoom n) x).det ≠ 0 := by
    rw [jac_zoom, Matrix.det_smul, Matrix.det_one]
    positivity
  rw [← Coord.ricci_smul (show (Real.exp (len n)) ^ 2 ≠ 0 by positivity), ← e,
    (hg.metricAt hs ((zoom_X n).mpr hx)).ricci_pullback (cd_zoom n).contDiffAt hd,
    Coord.pullback, hv, zero_pull]

theorem VacuumAt.roll [CurvatureAPI] (hg : High 2 g) (hs : Base g)
    {n : ℤ} (hx : x ∈ X) (hv : VacuumAt g (zoom n x)) :
    VacuumAt (roll g n) x := by
  filter_upwards [isOpen_X.mem_nhds hx,
    (cd_zoom (j := 0) n).continuous.continuousAt.eventually hv] with y hy hy'
  exact ricci_roll hg hs n hy hy'

theorem Clean.roll [CurvatureAPI] (hg : High 2 g) (hs : Base g)
    (hv : Clean g) (n : ℤ) : Clean (roll g n) :=
  fun _ hx hl => ricci_roll hg hs n hx (hv _ ((zoom_X n).mpr hx) (by rwa [lat_zoom]))

/-! ### The comparison for chamber solves

The comparison is just the patched fabric, rolled by the length N of
the transition plateau. Here verify all but the C-bound and Base;
those are done at sequence level (as are choices of parameters).
-/

structure Grid (η σ T : ℝ) : Prop where
  time : 0 < T
  collar : σ ∈ Ioc 0 0.001
  lat (s : Side) (x) : |s.dist x| ≤ σ → |Cyl.lat (s.point x)| < η
  left (s : Side) (x) : R x ≤ 1 → ell (s.point x) - x 0 - T < Real.log 0.04
  right (s : Side) (x) : R x ≤ 1 → Real.log 0.25 < ell (s.point x) - x 0 + T

omit [Setup] in
theorem grid {η : ℝ} (hη : 0 < η) : ∃ σ T, Grid η σ T := by
  obtain ⟨σ, hσ, hl⟩ := lat_collar hη
  obtain ⟨C, hC⟩ := ell_bounds
  obtain ⟨T, hT⟩ := exists_gt (max 0 (max (C - Real.log 0.04) (Real.log 0.25 + C)))
  rw [max_lt_iff, max_lt_iff] at hT
  refine ⟨σ, T, hT.1, hσ, hl, fun s y hy => ?_, fun s y hy => ?_⟩
  · linarith only [hT.2.1, (abs_le.mp (hC s y hy)).2]
  · linarith only [hT.2.2, (abs_le.mp (hC s y hy)).1]

def start (T : ℝ) (N : ℤ) := -len N - T

def PlateauClose (s : Side) (k : ℕ) (g : Fabric) (δ : ℝ) : Prop :=
  PDE.CBall k {x | x ∈ s.buffer ∧ x 0 ≤ 3} (s.pull g - s.pull Setup.g) δ

namespace Patched

variable {η σ T d δ : ℝ} {N : ℤ} {p : Fabric}

theorem left (hp : Patched k Setup.g (roll f (-N)) η d p)
    (he : Echo Setup.p Setup.g) (hx : x ∈ X)
    (hl : ell x + len N < Real.log 0.04) :
    met (roll p N) x = met Setup.g x := by
  have hr : rad (zoom N x) < 0.04 := by
    rw [← exp_ell ((zoom_X N).mpr hx), ell_zoom hx, ← Real.lt_log_iff_exp_lt (by norm_num)]
    exact hl
  rw [met_roll, hp.inner _ hr, ← met_roll, echo_roll he]

theorem right (hp : Patched k Setup.g (roll f (-N)) η d p)
    (hx : x ∈ X) (hr : Real.log 0.25 < ell x + len N) :
    met (roll p N) x = met f x := by
  have hr' : 0.25 < rad (zoom N x) := by
    rw [← exp_ell ((zoom_X N).mpr hx), ell_zoom hx, ← Real.log_lt_iff_lt_exp (by norm_num)]
    exact hr
  rw [met_roll, hp.outer _ hr', ← met_roll, roll_roll, neg_add_cancel, roll_zero]

omit [Setup] in
private theorem intact (hp : Patched k g f η d p) (hg : Clean g) (hf : Clean f)
    (hx : x ∈ X) (hl : lat x < cut 0.192) (hr : rad x < 0.04 ∨ 0.25 < rad x) :
    VacuumAt p x := by
  have hc := (contDiffAt_lat (k := 0) hx).continuousAt.eventually (gt_mem_nhds hl)
  rcases hr with hr | hr
  · have he : met p =ᶠ[𝓝 x] met g := by
      filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hr)] using hp.inner
    filter_upwards [eventually_eventually_nhds.mpr he, isOpen_X.mem_nhds hx, hc]
      with y he' hy hl'
    rw [Coord.ricci_congr he', hg y hy hl']
  · have he : met p =ᶠ[𝓝 x] met f := by
      filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hr)] using hp.outer
    filter_upwards [eventually_eventually_nhds.mpr he, isOpen_X.mem_nhds hx, hc]
      with y he' hy hl'
    rw [Coord.ricci_congr he', hf y hy hl']

theorem comparison [CurvatureAPI] (hk : 2 ≤ k) (hgrid : Grid η σ T)
    (hp : Patched k Setup.g (roll f (-N)) η d p)
    (hg : Clean Setup.g) (hf : Clean (roll f (-N)))
    (hN : T + 1 ≤ len N) (hb : Base (roll p N))
    {s : Side} (hc : PlateauClose s k (roll p N) δ) :
    Comparison s k (2*T) σ (s.pull Setup.g) δ (s.pull f) (start T N) (s.pull (roll p N)) := by
  have hbp : Base p := by
    have := base_roll hb (-N)
    rwa [roll_roll, add_neg_cancel, roll_zero] at this
  have hv (y) (hv : VacuumAt p (zoom N (s.point y))) : Vac (s.pull (roll p N)) y :=
    (s.vac_pull ((hp.high.roll N).lower hk) hb).mpr
      (VacuumAt.roll (hp.high.lower hk) hbp (s.point_X y) hv)
  have hx (y) := (zoom_X N).mpr (s.point_X y)
  refine ⟨s.geometry_pull (hp.high.roll N) hb, hc, ?_, ?_, ?_⟩
  · intro y hy
    apply hv
    have ht : |lat (zoom N (s.point y))| < η := by
      rw [lat_zoom]; exact hgrid.lat s y hy
    filter_upwards [isOpen_X.mem_nhds (hx y),
      (contDiffAt_lat (k := 0) (hx y)).continuousAt.abs.eventually (gt_mem_nhds ht)] using hp.clean
  · intro y _ hy ht
    refine hv y (hp.intact hg hf (hx y) (by rw [lat_zoom]; exact s.lat_bound hy) ?_)
    rw [← exp_ell (hx y), ell_zoom (s.point_X y)]
    have h1 : R y ≤ 1 := hy.le.trans (by norm_num)
    rw [mem_Icc, start] at ht
    rcases lt_or_ge (y 0) (-len N - T) with hl | hl
    · left
      rw [← Real.lt_log_iff_exp_lt (by norm_num)]
      linarith only [hgrid.left s y h1, hl]
    · right
      rw [← Real.log_lt_iff_lt_exp (by norm_num)]
      linarith only [hgrid.right s y h1, mt (And.intro hl) ht]
  · intro y hy hy'
    rw [s.pull_eq, s.pull_eq, hp.right (s.point_X y)]
    linarith only [hy, hN, hgrid.right s y (Side.buffer_bound hy')]

end Patched

end

/-! ## Pasting the chamber solves -/

def shade (t : ℝ) := Real.smoothTransition (-(t*2+1))
def tint (r : ℝ) := Real.smoothTransition ((0.1895^2 - r) / (0.1895^2 - 0.189^2))
def taper (B : ℝ) (x : V 4) := shade (x 0 - B) * tint (R x ^ 2)

private theorem taper_cd (k : ℕ) (B : ℝ) : ContDiff ℝ k (taper B) := by
  have h : ContDiff ℝ k Real.smoothTransition :=
    Real.smoothTransition.contDiff (n := k)
  exact (h.comp (((((contDiff_apply ℝ ℝ _).sub contDiff_const).mul
      contDiff_const).add contDiff_const).neg)).mul
    (h.comp ((contDiff_const.sub (contDiff_sq_rad.comp contDiff_sp)).div_const _))

private theorem shade_one {t : ℝ} (ht : t ≤ -1) : shade t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [ht])

private theorem taper_on {B : ℝ} (ht : x 0 < B-1) (hr : R x < 0.189) :
    taper B x = 1 := by
  rw [taper, shade_one (by linarith only [ht]), one_mul]
  exact Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr
    (sub_le_sub_left (pow_le_pow_left₀ (rad_nonneg _) hr.le 2) _))

private theorem taper_off {B : ℝ} (hx : B - 0.5 < x 0 ∨ 0.1895 < R x) :
    taper B x = 0 := by
  rcases hx with h|h
  · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos
      (by linarith only [h])) _
  · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        (pow_le_pow_left₀ (by norm_num) h.le 2)) (by norm_num)))

@[simp] theorem R_shift (x : V 4) (a : ℝ) : R (x + tx a 0) = R x := by simp [R, sp_add]

theorem compact_box (a b r : ℝ) : IsCompact {x : V 4 | x 0 ∈ Icc a b ∧ R x ≤ r} :=
  ((isCompact_Icc (a := a) (b := b) |>.prod (isCompact_rad_le r)).image
    (txCLE 3).continuous).of_isClosed_subset
      ((isClosed_Icc.preimage (continuous_apply 0)).inter
        (isClosed_le continuous_R continuous_const))
      (fun y hy => ⟨(y 0, sp y), hy, tx_sp y⟩)

private theorem taper_bound (k : ℕ) :
    ∃ c ≥ 0, ∀ (s : Side) B (x), x ∈ s.work B → jnorm k (taper B) x ≤ c := by
  obtain ⟨c, hc⟩ := PDE.exists_cBall (compact_box (-2) 0 0.19)
    (fun _ _ => (taper_cd k 0).contDiffAt)
  refine ⟨c, hc.nonneg, fun s B y hy => ?_⟩
  suffices ∃ a, y 0 + a ∈ Icc (-2) 0 ∧
      taper B =ᶠ[𝓝 y] (fun z => taper 0 (z + tx a 0)) by
    obtain ⟨a, ha, he⟩ := this
    rw [jnorm_congr he, jnorm_comp_add_right]
    exact hc.bound _ ⟨by simpa using ha, by simpa using hy.2.2⟩
  rcases le_or_gt (-2) (y 0 + -B) with ht|ht
  · refine ⟨-B, ⟨ht, by rw [← sub_eq_add_neg]; exact sub_nonpos.mpr hy.1⟩, Eventually.of_forall fun z => ?_⟩
    simp [taper, sub_eq_add_neg]
  · refine ⟨-y 0 + -2, by rw [← add_assoc, add_neg_cancel, zero_add]; norm_num, ?_⟩
    have h : y 0 < y 0 + 1 := lt_add_one _
    filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds h)] with z hz
    rw [taper, taper, Pi.add_apply, tx_zero, R_shift, shade_one, shade_one] <;>
      linarith only [hz, ht]

theorem closed_work (s : Side) (B : ℝ) : IsClosed (s.work B) :=
  (isClosed_le (continuous_apply _) continuous_const).inter
    ((isClosed_le continuous_const s.continuous_dist).inter
      (isClosed_le continuous_R continuous_const))

/-- Correction for pasting from one chamber. -/
structure Film (s : Side) (k : ℕ) (B σ c : ℝ) (g h d : Glass) : Prop where
  cd : ContDiff ℝ k d
  symm (x : V 4) : (d x).IsSymm
  support (x : V 4) : d x ≠ 0 → x ∈ s.work B ∧ σ / 8 < s.dist x ∧ h x ≠ g x
  bound (x : V 4) : x ∈ s.work B → jnorm k d x ≤ c * jnorm k (h - g) x
  matches' (x : V 4) : x 0 ≤ B-2 → R x ≤ wide → 0 ≤ s.dist x →
    d =ᶠ[𝓝 x] h - g
  formula (x : V 4) : 0 ≤ s.dist x → d x = taper B x • (h - g) x

theorem wide_lt : wide < 0.189 := by norm_num [wide]

theorem mem_work {s : Side} {B : ℝ} (ht : x 0 ≤ B - 2) (hr : R x ≤ wide)
    (hd : 0 ≤ s.dist x) : x ∈ s.work B :=
  ⟨by linarith only [ht], hd, hr.trans (by norm_num [wide])⟩

theorem films (k : ℕ) :
    ∃ c ≥ 0, ∀ {s K C lag ρ σ δ B a g h},
      0 < σ → Corrected s k K C lag ρ σ δ B a g h →
      (∀ x, (g x).IsSymm) → ∃ d, Film s k B σ c g h d := by
  obtain ⟨c, hc, hb⟩ := taper_bound k
  refine ⟨2 ^ k * c, by positivity, ?_⟩
  intro s K C lag ρ σ δ B a g h hσ hh hg
  let p := taper B • (h - g)
  let d : Glass := fun y => if 0 ≤ s.dist y then p y else 0
  have support (y) (hy : d y ≠ 0) : y ∈ s.work B ∧ σ / 8 < s.dist y ∧ h y ≠ g y := by
    dsimp only [d, p] at hy
    split at hy
    case isFalse => contradiction
    rename_i hd
    rw [Pi.smul_apply', Pi.sub_apply, smul_ne_zero_iff, sub_ne_zero] at hy
    have hw : y ∈ s.work B :=
      ⟨le_of_not_gt fun ht => hy.1 (taper_off (.inl (by linarith only [ht]))), hd,
       le_of_not_gt fun hr => hy.1 (taper_off (.inr (by linarith only [hr])))⟩
    exact ⟨hw, lt_of_not_ge fun hl => hy.2 (hh.collar y hw hl).eq_of_nhds, hy.2⟩
  have local_eq (y) (hy : y ∈ s.work B) : d =ᶠ[𝓝 y] p := by
    rcases hy.2.1.eq_or_lt with he|hl
    · filter_upwards [hh.collar y hy (by rw [← he]; positivity)] with z hz
      simp [d, p, hz]
    · filter_upwards [s.continuous_dist.continuousAt.eventually (lt_mem_nhds hl)]
        with z hz
      exact ite_eq_left hz.le
  refine ⟨d, ?_, ?_, support, ?_, ?_, fun _ hy => ite_eq_left hy⟩
  · refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ s.work B
    · exact ((taper_cd k B).contDiffAt.smul (hh.close.contDiffAt y hy)).congr_of_eventuallyEq
        (local_eq y hy)
    · apply contDiffAt_const (c := 0) |>.congr_of_eventuallyEq
      filter_upwards [(closed_work s B).isOpen_compl.mem_nhds hy] with z hz
      exact not_not.mp (fun h => hz (support z h).1)
  · intro y
    by_cases hy : d y = 0
    · rw [hy]; exact Matrix.isSymm_zero
    have hw := (support y hy).1
    rw [(local_eq y hw).eq_of_nhds]
    exact (((hh.sliced y hw).self_of_nhds).isSymm.sub (hg y)).smul (taper B y)
  · intro y hy
    rw [jnorm_congr (local_eq y hy)]
    exact (jnorm_smul (taper_cd k B).contDiffAt (hh.close.contDiffAt y hy)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hb _ _ y hy) (by positivity)) (jnorm_nonneg ..))
  · intro y ht hr hd
    refine (local_eq y (mem_work ht hr hd)).trans ?_
    have ht' : y 0 < B-1 := by linarith only [ht]
    filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds ht'),
      continuous_R.continuousAt.eventually (gt_mem_nhds (hr.trans_lt wide_lt))] with z h1 h2
    rw [show p z = taper B z • (h - g) z by rfl, taper_on h1 h2, one_smul]

/-! Return from both chamber corrections in Cartesian components. -/

namespace Side

def push (s : Side) (d : Glass) : Glass :=
  domI.indicator (fun y => SmoothBranching.pull (d (s.inv y)) (s.basis (s.inv y))⁻¹)

theorem push_eq (s : Side) (d : Glass) (hx : x ∈ domI) :
    s.push d x = SmoothBranching.pull (d (s.inv x)) (s.basis (s.inv x))⁻¹ := indicator_of_mem hx _

theorem push_point (s : Side) (d : Glass) (x : V 4) :
    s.push d (s.point x) = SmoothBranching.pull (d x) (s.basis x)⁻¹ := by
  rw [push_eq _ _ (s.point_mem x), s.inv_point]

theorem push_zoom [Setup] (s : Side) (d : Glass) (hx : x ∈ domI) (n : ℤ) :
    s.push d (zoom n x) =
      SmoothBranching.pull (d (s.inv x + tx (len n) 0)) (s.basis (s.inv x))⁻¹ := by
  conv_lhs => rw [← s.point_inv hx]
  rw [s.zoom_point, push_point, basis_shift]

theorem push_support {s : Side} {d : Glass} (h : s.push d x ≠ 0) :
    ∃ y, x = s.point y ∧ d y ≠ 0 := by
  have hx : x ∈ domI := not_not.mp (fun hn => h (indicator_of_notMem hn _))
  refine ⟨_, (s.point_inv hx).symm, fun h0 => h ?_⟩
  rw [push_eq _ _ hx, h0, zero_pull]

theorem dist_opp {s t : Side} (hne : s ≠ t) (x : V 4) :
    t.dist (t.inv (s.point x)) = -s.dist x := by
  cases s <;> cases t <;> first | contradiction | simp [Side.dist, R_inv_point]

end Side

theorem chart_or_cap (hx : x ∈ X) : x ∈ domI ∨ cut 0.192 < lat x :=
  (le_or_gt (lat x) (cut 0.192)).imp_left fun h =>
    mem_domI_of_lat hx (h.trans_lt (cut_lt_one (by norm_num)))

namespace Film

variable {s : Side} {B σ c : ℝ} {u h d : Glass}

theorem symm_push (hd : Film s k B σ c u h d) (x : V 4) : (s.push d x).IsSymm := by
  by_cases he : s.push d x = 0
  · rw [he]; exact Matrix.isSymm_zero
  obtain ⟨y, rfl, -⟩ := Side.push_support he
  rw [s.push_point]
  exact (hd.symm y).pull _

theorem cap (hd : Film s k B σ c u h d) (hx : cut 0.192 < lat x) : s.push d x = 0 := by
  by_contra hne
  obtain ⟨y, rfl, hy⟩ := Side.push_support hne
  exact hx.not_gt (s.lat_bound ((hd.support y hy).1.2.2.trans_lt (by norm_num)))

theorem cd_push (hd : Film s k B σ c u h d) (hx : x ∈ X) :
    ContDiffAt ℝ k (s.push d) x := by
  rcases chart_or_cap hx with hm|hc
  · have ha := hd.cd.contDiffAt (x := s.inv x)
    have hb := (s.cd_basis.contDiffAt.of_le (finite_le k)).matrix_inv (s.det_basis (s.inv x))
    refine ((ha.pull hb).comp x ((s.cd_inv hm).of_le (finite_le k))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_domI.mem_nhds hm] with y hy
    exact s.push_eq d hy
  · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [(contDiffAt_lat (k := 0) hx).continuousAt.eventually (lt_mem_nhds hc)]
      with y hy
    exact hd.cap hy

private theorem vanishes {t : Side} (hd : Film t k B σ c u h d)
    (hne : s ≠ t) (hx : -(σ / 8) ≤ s.dist x) : t.push d (s.point x) = 0 := by
  have hl : t.dist (t.inv (s.point x)) ≤ σ / 8 := by rwa [Side.dist_opp hne, neg_le]
  have he : d (t.inv (s.point x)) = 0 :=
    not_not.mp (fun hn => hl.not_gt (hd.support _ hn).2.1)
  rw [t.push_eq _ (s.point_mem x), he, zero_pull]

theorem jzero (hd : Film s k B σ c u h d) (hx : x ∉ s.work B) : jnorm k d x = 0 := by
  have he : d =ᶠ[𝓝 x] 0 := by
    filter_upwards [(closed_work s B).isOpen_compl.mem_nhds hx] with y hy
    exact not_not.mp (fun hn => hy (hd.support _ hn).1)
  rw [jnorm_congr he, jnorm_zero_fun]

end Film

structure Pasted (k : ℕ) (B σ c : ℝ) (g : Fabric) (h d : Side → Glass) (f : Fabric) : Prop where
  width : 0 < σ
  film (s : Side) : Film s k B σ c (s.pull g) (h s) (d s)
  met_eq : met f = met g + (Side.west.push (d .west) + Side.east.push (d .east))

theorem pastes (k : ℕ) :
    ∃ c ≥ 0, ∀ {B σ g} {h : Side → Glass}, 0 < σ →
      (∀ s : Side, ∃ K C lag ρ δ a, Corrected s k K C lag ρ σ δ B a (s.pull g) (h s)) →
      ∃ d f, Pasted k B σ c g h d f := by
  obtain ⟨c, hc, hf⟩ := films k
  refine ⟨c, hc, fun {B σ g h} hσ hh => ?_⟩
  have he (s : Side) : ∃ d, Film s k B σ c (s.pull g) (h s) d := by
    obtain ⟨_, _, _, _, _, _, hs⟩ := hh s
    exact hf hσ hs s.symm_pull
  choose d hd using he
  exact ⟨d, EAlg.ten ∘ _, hσ, hd, funext fun y => EAlg.mat_ten_of_isSymm
    ((met_symm ..).add (((hd _).symm_push y).add ((hd _).symm_push y)))⟩

namespace Pasted

variable {B σ c : ℝ} {h d : Side → Glass}

theorem high (hf : Pasted k B σ c g h d f) (hg : High k g) : High k f := by
  intro y hy
  rw [hf.met_eq]
  exact (hg y hy).add (((hf.film _).cd_push hy).add ((hf.film _).cd_push hy))

theorem pull_eq (hf : Pasted k B σ c g h d f) {s : Side}
    (ht : x 0 ≤ B - 2) (hr : R x ≤ wide) (hd : 0 ≤ s.dist x) :
    s.pull f =ᶠ[𝓝 x] h s := by
  have hm := (hf.film s).matches' x ht hr hd
  have hl : -(σ/8) < s.dist x := lt_of_lt_of_le (neg_lt_zero.mpr
    (div_pos hf.width (by norm_num))) hd
  filter_upwards [hm, s.continuous_dist.continuousAt.eventually (lt_mem_nhds hl)]
    with y he hy
  have hp : met f (s.point y) = met g (s.point y) + s.push (d s) (s.point y) := by
    rw [hf.met_eq, Pi.add_apply, Pi.add_apply]
    cases s
    · rw [(hf.film .east).vanishes (by intro h; cases h) hy.le, add_zero]
    · rw [(hf.film .west).vanishes (by intro h; cases h) hy.le, zero_add]
  rw [s.pull_eq, hp, add_pull, s.push_point, pull_inv_pull _ (s.det_basis y),
    he, Pi.sub_apply, s.pull_eq, add_sub_cancel]

theorem unchanged (hf : Pasted k B σ c g h d f)
    (he : ∀ (s : Side) y, x = s.point y → y ∈ s.work B → h s y = s.pull g y) :
    met f x = met g x := by
  have hz (s : Side) : s.push (d s) x = 0 := by
    by_contra hn
    obtain ⟨y, hy, hy'⟩ := Side.push_support hn
    obtain ⟨hw, -, ne⟩ := (hf.film s).support y hy'
    exact ne (he s y hy hw)
  rw [hf.met_eq, Pi.add_apply, Pi.add_apply, hz, hz, add_zero, add_zero]

end Pasted

/-! ## Convergence transfer through charts -/

variable {ι : Type} {l : Filter ι}

private theorem tends_matrix {p : ι → Glass} {q p₀ : Glass}
    (hp : TendsCAt k l p p₀ x) (hq : ContDiffAt ℝ k q x) :
    TendsCAt k l (fun i y => pull (p i y) (q y)) (fun y => pull (p₀ y) (q y)) x := by
  have h : ContDiff ℝ k (fun z : Mat 4 4 × Mat 4 4 => pull z.1 z.2) :=
    contDiff_fst.pull contDiff_snd
  exact (hp.prodMk hq.tendsCAt).andThen h.contDiffAt.tendsCAt

private theorem tends_matrix_pull {p : ι → Glass} {q : Glass}
    (hp : TendsCAt k l p 0 x) (hq : ContDiffAt ℝ k q x) :
    TendsCAt k l (fun i y => pull (p i y) (q y)) 0 x := by
  exact (tends_matrix hp hq).congr
    (.of_forall fun _ => rfl) (.of_forall fun _ => zero_pull _)

theorem Side.tends_pull (s : Side) {a b : ι → Fabric} {r : ι → ℝ}
    (h : TendsCOn k l (fun i => r i • (met (a i) - met (b i))) 0 X) :
    TendsCOn k l (fun i => r i • (s.pull (a i) - s.pull (b i))) 0 univ := by
  intro y _
  have h1 := (s.cd_point.contDiffAt.of_le (finite_le k)).tendsCAt.andThen (h _ (s.point_X y))
  have h2 := tends_matrix_pull h1 (s.cd_basis.contDiffAt.of_le (finite_le k))
  refine h2.congr (.of_forall fun z => ?_) (.refl ..)
  rw [Pi.smul_apply, smul_pull, Pi.sub_apply, sub_pull, Pi.smul_apply, Pi.sub_apply,
    s.pull_eq, s.pull_eq]

theorem Side.tends_push [Setup] (s : Side) {d : ι → Glass} {r : ι → ℝ} {n : ι → ℤ}
    (hcap : ∀ᶠ i in l, ∀ y, cut 0.192 < lat y → s.push (d i) y = 0)
    (h : TendsCOn k l (fun i => r i • (fun y => d i (y + tx (len (n i)) 0))) 0 univ) :
    TendsCOn k l (fun i => r i • (s.push (d i) ∘ zoom (n i))) 0 X := by
  intro y hy
  rcases chart_or_cap hy with hm|hc
  · have h1 := tends_matrix_pull (h _ (mem_univ (s.inv y)))
      ((s.cd_basis.contDiffAt.of_le (finite_le k)).matrix_inv (s.det_basis _))
    have h2 := ((s.cd_inv hm).of_le (finite_le k)).tendsCAt.andThen h1
    refine h2.congr ?_ (.refl ..)
    have he : ∀ᶠ z in 𝓝 y, z ∈ domI := isOpen_domI.mem_nhds hm
    filter_upwards [tendsto_snd.eventually he] with z hz
    rw [Pi.smul_apply, smul_pull, Pi.smul_apply, Function.comp_apply, s.push_zoom _ hz]
  · refine (contDiffAt_const (c := 0)).tendsCAt.congr ?_ (.refl ..)
    have he := (contDiffAt_lat (k := 0) hy).continuousAt.eventually (lt_mem_nhds hc)
    filter_upwards [tendsto_fst.eventually hcap, tendsto_snd.eventually he] with z hz hl
    rw [Pi.smul_apply, Function.comp_apply, hz, smul_zero]
    rwa [lat_zoom]

/-! ## Parameter continuity -/

theorem tends_roll [Setup] {a : ι → Fabric} {b : Fabric}
    (h : TendsCOn k l (met ∘ a) (met b) X) (n : ℤ) :
    TendsCOn k l (fun i => met (roll (a i) n)) (met (roll b n)) X :=
  fun _ hx => (cd_zoom n).contDiffAt.tendsCAt.andThen (h _ ((zoom_X n).mpr hx))

theorem Side.tends (s : Side) {a : ι → Fabric} {b : Fabric}
    (h : TendsCOn k l (met ∘ a) (met b) X) :
    TendsCOn k l (s.pull ∘ a) (s.pull b) univ := by
  intro y _
  have h1 := (s.cd_point.contDiffAt.of_le (finite_le k)).tendsCAt.andThen (h _ (s.point_X y))
  exact (tends_matrix h1 (s.cd_basis.contDiffAt.of_le (finite_le k))).congr
    (.of_forall fun z => (s.pull_eq _ _).symm)
    (.of_forall fun z => (s.pull_eq _ _).symm)

variable [TopologicalSpace ι] {i : ι}

private theorem family_eq {a b : ι → Glass}
    (h : TendsCAt k (𝓝 i) a (a i) x) (e : ∀ᶠ y in 𝓝 x, ∀ j, b j y = a j y) :
    TendsCAt k (𝓝 i) b (b i) x :=
  h.congr ((tendsto_snd.eventually e).mono fun _ h => (h _).symm)
    (e.mono fun _ h => (h _).symm)

private theorem Film.tends {s : Side} {B σ c : ℝ} {g h d : ι → Glass}
    (hf : ∀ j, Film s k B σ c (g j) (h j) (d j)) (hσ : 0 < σ)
    {m : ℕ} (hg : TendsCOn m (𝓝 i) g (g i) univ)
    (hh : TendsCOn m (𝓝 i) h (h i) (interior (s.work B))) :
    TendsCOn m (𝓝 i) d (d i) univ := by
  intro y _
  rcases le_or_gt (s.dist y) 0 with hy|hy
  · refine family_eq (contDiffAt_const (c := 0)).tendsCAt ?_
    have hy' : s.dist y < σ / 8 := hy.trans_lt (by positivity)
    filter_upwards [s.continuous_dist.continuousAt.eventually (gt_mem_nhds hy')] with z hz j
    exact not_not.mp fun hn => ((hf j).support _ hn).2.1.not_ge hz.le
  have pos : ∀ᶠ z in 𝓝 y, 0 < s.dist z :=
    s.continuous_dist.continuousAt.eventually (lt_mem_nhds hy)
  by_cases hi : y 0 < B ∧ R y < 0.19
  · have hw : y ∈ interior (s.work B) := by
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds hi.1), pos,
        continuous_R.continuousAt.eventually (gt_mem_nhds hi.2)] with z h1 h2 h3
      exact ⟨h1.le, h2.le, h3.le⟩
    refine family_eq ((taper_cd m B).contDiffAt.tendsCAt.smul
      ((hh y hw).sub (hg y trivial))) ?_
    exact pos.mono fun _ hz j => (hf j).formula _ hz.le
  have out : ∀ᶠ z in 𝓝 y, B - 0.5 < z 0 ∨ 0.1895 < R z := by
    rcases lt_or_ge (y 0) B with hl|hl
    · have : 0.1895 < R y := lt_of_lt_of_le (by norm_num : (0.1895:ℝ) < 0.19)
        (le_of_not_gt fun h => hi ⟨hl, h⟩)
      exact (continuous_R.continuousAt.eventually (lt_mem_nhds this)).mono fun _ => Or.inr
    · have : B - 0.5 < y 0 := by linarith only [hl]
      exact ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds this)).mono fun _ => Or.inl
  refine family_eq (contDiffAt_const (c := 0)).tendsCAt ?_
  filter_upwards [pos, out] with z hz ho j
  rw [(hf j).formula _ hz.le, taper_off ho, zero_smul]

theorem Pasted.tends {B σ c : ℝ} {g f : ι → Fabric} {h d : ι → Side → Glass}
    (hf : ∀ j, Pasted k B σ c (g j) (h j) (d j) (f j))
    {m : ℕ} (hg : TendsCOn m (𝓝 i) (met ∘ g) (met (g i)) X)
    (hh : ∀ s, TendsCOn m (𝓝 i) (fun j => h j s) (h i s) (interior (s.work B))) :
    TendsCOn m (𝓝 i) (met ∘ f) (met (f i)) X := by
  intro y hy
  have hp (s : Side) :
      TendsCAt m (𝓝 i) (fun j => s.push (d j s)) (s.push (d i s)) y := by
    rcases chart_or_cap hy with hm|hc
    · have hd := Film.tends (fun j => (hf j).film s) (hf i).width (s.tends hg) (hh s)
      have h1 := tends_matrix (hd _ (mem_univ (s.inv y)))
        ((s.cd_basis.contDiffAt.of_le (finite_le m)).matrix_inv (s.det_basis _))
      refine family_eq (((s.cd_inv hm).of_le (finite_le m)).tendsCAt.andThen h1) ?_
      filter_upwards [isOpen_domI.mem_nhds hm] with z hz j
      exact s.push_eq _ hz
    refine family_eq (contDiffAt_const (c := 0)).tendsCAt ?_
    filter_upwards [(contDiffAt_lat (k := 0) hy).continuousAt.eventually (lt_mem_nhds hc)]
      with z hz j
    exact ((hf j).film s).cap hz
  exact family_eq ((hg y hy).add ((hp .west).add (hp .east)))
    (.of_forall fun _ j => congrFun (hf j).met_eq _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll
