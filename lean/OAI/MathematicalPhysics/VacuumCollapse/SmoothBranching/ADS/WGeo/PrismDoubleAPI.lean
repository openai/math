module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyHalf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionFG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Yard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.ShortAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.TaylorAPI

/-!
# Mirror extension on the compact cylinder

`HalfDisk`: smooth symmetric tensor in compact disk coordinates.
`EvenDisk`: furthermore C² after mirror extension.

A tensor with quiet FG data is such an example (even has vanishing
jet through order two at the wall).

For a smooth (non-mirrored) extension in frame components we give
`develop` (using half-space extension), convenient e.g. for Taylor
expansion on a chord. This is normalized to **zero** near the south
pole, so best for extending perturbations, not full metrics.

This file includes conversion to frame components, symmetry,
periodicity, estimates and convergence to the empty metric. Assumptions
for some parts (particularly quantitative estimates and criteria on
boundary jets) are collected in the class `DoubleTheory`.

See especially ADS qquartic for extensions used in computing the
optical response; ysetup for ray geometry and choice of
extensions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Set Filter Matrix Ultra
open scoped Real ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-- A smooth symmetric tensor on the disk. -/
structure HalfDisk (g : Rep) : Prop where
  smooth : ∀ x ∈ tube, Cal.niceM g x
  symm : ∀ x ∈ tube, (g x).IsSymm

structure EvenDisk (g : Rep) : Prop extends HalfDisk g where
  cm : Cm ESU 2 (doubled g)
  mirror (p : ESU) : pull (doubled g (ESU.mirror p)) (ESU.mirrorRot p) = doubled g p

/-- Smooth extension in frame. See note above on normalization. -/
def develop (g : Rep) : Ray.Metric := halfExt (framed g)

/-- Mirror isometry acting on frame components. -/
def mirrorTensor (g : Ray.Metric) : Ray.Metric :=
  fun p => pull (g (ESU.mirror p)) (ESU.mirrorRot p)

def diskFrame (x : V 4) : Mat 4 4 :=
  let p := ESU.stereo.symm x
  jac ESU (flat 4) ESU.stereo p * ESU.frame p

def diskCo (x : V 4) : Mat 4 4 :=
  ESU.coframe (ESU.stereo.symm x) * jac (flat 4) ESU ESU.stereo.symm x

/-- Convert back from frame components on the cylinder. -/
def unframed (g : Ray.Metric) : Rep :=
  fun x => pull (g (ESU.stereo.symm x)) (diskCo x)

/-- Underlying map into the disk, folding in the south half. -/
def foldDisk (p : ESU) : V 4 :=
  if 0 ≤ ESU.z p then ESU.stereo p else ESU.stereo (ESU.mirror p)

/-- Frame-to-disk matrix, mirror convention in the south. -/
def foldFrame (p : ESU) : Mat 4 4 :=
  if 0 ≤ ESU.z p then diskFrame (ESU.stereo p)
  else diskFrame (ESU.stereo (ESU.mirror p)) * ESU.mirrorRot p

/-! ## Folding identities -/

variable {g h : Rep} {x : V 4} {p : ESU}

namespace DiskChart

lemma tube_iff : x ∈ tube ↔ 0 ≤ defZ x := by
  change _ ≤ (1 : ℝ) ↔ _
  rw [defZ, sph.factor, sub_nonneg, le_div_iff₀ (sph.one_add_dot_pos _)]
  constructor <;> intro a <;> linarith only [a]

lemma target (x : V 4) : x ∈ ESU.stereo.target := by rw [ESU.stereo_target]; trivial

lemma source (hp : 0 ≤ ESU.z p) : p ∈ ESU.stereo.source := by
  rw [ESU.mem_stereo]
  positivity

lemma z_unstereo (x : V 4) : ESU.z (ESU.stereo.symm x) = defZ x := by
  rw [ESU.stereo_symm]
  change sph.param true (sp x) (Fin.last 3) = _
  rw [sph.param_last, show sph.sign true = 1 from rfl, one_mul, defZ]

lemma z_stereo (hp : p ∈ ESU.stereo.source) : defZ (ESU.stereo p) = ESU.z p := by
  rw [← z_unstereo, ESU.stereo.left_inv hp]

lemma stereo_mem (hp : 0 ≤ ESU.z p) : ESU.stereo p ∈ tube := by
  rwa [tube_iff, z_stereo (source hp)]

lemma vecT_tx (t : ℝ) (v : V 3) : vecT t v = tx t v :=
  funext fun i => by fin_cases i <;> rfl

lemma stereo_shift (r : ℝ) (p : ESU) :
    ESU.stereo (ESU.shift r p) = ESU.stereo p + tx r 0 := by
  rw [ESU.stereo_apply, ESU.stereo_apply, vecT_tx, vecT_tx, ← tx_add, add_zero]
  rfl

lemma pull_pull (a b c : Mat 4 4) : pull (pull a b) c = pull a (b * c) := by
  simp only [pull, transpose_mul, Matrix.mul_assoc]

lemma pull_symm (a b : Mat 4 4) (h : a.IsSymm) : (pull a b).IsSymm := by
  rw [Matrix.IsSymm, pull, transpose_mul, transpose_mul, transpose_transpose, h.eq,
    Matrix.mul_assoc]

lemma pull_one (a : Mat 4 4) : pull a 1 = a := by rw [pull, transpose_one, one_mul, mul_one]

end DiskChart

open DiskChart

lemma framed_eq (hp : p ∈ ESU.stereo.source) :
    framed g p = pull (g (ESU.stereo p)) (diskFrame (ESU.stereo p)) := by
  have hz : ESU.z p ≠ -1 := fun e => ESU.mem_stereo.mp hp (by rw [e, add_neg_cancel])
  simp only [framed, ite_eq_right hz, diskFrame, ESU.stereo.left_inv hp]

lemma framed_unstereo (g : Rep) (x : V 4) :
    framed g (ESU.stereo.symm x) = pull (g x) (diskFrame x) := by
  rw [framed_eq (ESU.stereo.map_target (target x)), ESU.stereo.right_inv (target x)]

lemma doubled_pos (hp : 0 ≤ ESU.z p) : doubled g p = framed g p :=
  ite_eq_left hp

lemma develop_pos (hp : 0 ≤ ESU.z p) : develop g p = doubled g p := by
  rw [doubled_pos hp]
  exact halfExt_half hp

lemma doubled_unstereo (hx : x ∈ tube) :
    doubled g (ESU.stereo.symm x) = pull (g x) (diskFrame x) := by
  rw [doubled_pos, framed_unstereo]
  rwa [z_unstereo, ← tube_iff]

lemma foldDisk_mem (p : ESU) : foldDisk p ∈ tube := by
  unfold foldDisk
  split_ifs with h
  · exact stereo_mem h
  · exact stereo_mem (by rw [ESU.z_mirror]; exact neg_nonneg.mpr (le_of_not_ge h))

lemma foldDisk_unstereo (hx : x ∈ tube) : foldDisk (ESU.stereo.symm x) = x := by
  rw [foldDisk, z_unstereo, ite_eq_left (tube_iff.mp hx), ESU.stereo.right_inv (target x)]

lemma foldDisk_mirror (p : ESU) : foldDisk (ESU.mirror p) = foldDisk p := by
  rcases lt_trichotomy (ESU.z p) 0 with h|h|h
  · rw [foldDisk, foldDisk, ESU.z_mirror, ite_eq_left (neg_nonneg.mpr h.le), ite_eq_right h.not_ge]
  · rw [ESU.mirror_eq_self_iff.mpr h]
  · rw [foldDisk, foldDisk, ESU.z_mirror, ite_eq_right (neg_neg_of_pos h).not_ge,
      ite_eq_left h.le, ESU.mirror_mirror]

lemma foldDisk_time (p : ESU) : foldDisk p 0 = p.1 := by
  unfold foldDisk
  split_ifs <;> rw [ESU.stereo_apply] <;> rfl

lemma foldDisk_shift (r : ℝ) (p : ESU) : foldDisk (ESU.shift r p) = foldDisk p + tx r 0 := by
  rw [foldDisk, foldDisk, show ESU.z (ESU.shift r p) = ESU.z p from rfl]
  split_ifs
  · exact stereo_shift ..
  · exact stereo_shift r (ESU.mirror p)

lemma DiskChart.continuousAt_ite {F : Type*} [TopologicalSpace F] {f g : ESU → F}
    (hf : 0 ≤ ESU.z p → ContinuousAt f p) (hg : ESU.z p ≤ 0 → ContinuousAt g p)
    (he : ESU.z p = 0 → f p = g p) :
    ContinuousAt (fun x => if 0 ≤ ESU.z x then f x else g x) p := by
  have hc : ContinuousAt ESU.z p := (ESU.cm_z (k := ∞)).continuous.continuousAt
  rcases lt_trichotomy (ESU.z p) 0 with h|h|h
  · exact (hg h.le).congr <| (hc.eventually (gt_mem_nhds h)).mono
      fun _ hz => (ite_eq_right (not_le.mpr hz)).symm
  · intro s hs
    change s ∈ 𝓝 (if _ then _ else _) at hs
    rw [ite_eq_left h.ge] at hs
    have hs' : s ∈ 𝓝 (g p) := he h ▸ hs
    have h₁ : ∀ᶠ x in 𝓝 p, f x ∈ s := hf h.ge hs
    have h₂ : ∀ᶠ x in 𝓝 p, g x ∈ s := hg h.le hs'
    change ∀ᶠ x in 𝓝 p, _ ∈ s
    filter_upwards [h₁, h₂] with x h₁ h₂
    split_ifs
    · exact h₁
    · exact h₂
  · exact (hf h.le).congr <| (hc.eventually (lt_mem_nhds h)).mono
      fun _ hz => (ite_eq_left (le_of_lt hz)).symm

lemma continuous_foldDisk : Continuous foldDisk := by
  refine continuous_iff_continuousAt.2 (fun p => DiskChart.continuousAt_ite
    (fun hp => ESU.stereo.continuousAt (source hp)) (fun hp => ?_) (fun hp => ?_))
  · exact (ESU.stereo.continuousAt (source (by rw [ESU.z_mirror]; exact neg_nonneg.mpr hp))).comp
      (ESU.cd_mirror (k := ∞)).continuous.continuousAt
  · rw [ESU.mirror_eq_self_iff.mpr hp]

lemma doubled_fold (g : Rep) (p : ESU) :
    doubled g p = pull (g (foldDisk p)) (foldFrame p) := by
  unfold doubled doubleAcross foldDisk foldFrame
  split_ifs with h
  · exact framed_eq (source h)
  · rw [framed_eq, DiskChart.pull_pull]
    exact source (by rw [ESU.z_mirror]; exact neg_nonneg.mpr (le_of_not_ge h))

lemma doubled_symm (hg : ∀ x ∈ tube, (g x).IsSymm) (p : ESU) :
    (doubled g p).IsSymm := by
  rw [doubled_fold]
  exact pull_symm _ _ (hg _ (foldDisk_mem _))

lemma doubled_congr (he : EqOn g h tube) : doubled g = doubled h := by
  funext p
  rw [doubled_fold, doubled_fold, he (foldDisk_mem p)]

lemma doubled_zero : doubled 0 = 0 := by
  funext p
  simp only [doubled_fold, pull, Pi.zero_apply, mul_zero, zero_mul]

lemma doubled_add (g h : Rep) : doubled (g+h) = doubled g + doubled h := by
  funext p
  simp only [doubled_fold, pull, Pi.add_apply, mul_add, add_mul]

lemma doubled_sub (g h : Rep) : doubled (g-h) = doubled g - doubled h := by
  funext p
  simp only [doubled_fold, pull, Pi.sub_apply, mul_sub, sub_mul]

lemma doubled_smul (c : ℝ) (g : Rep) : doubled (c • g) = c • doubled g := by
  funext p
  simp only [doubled_fold, pull, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]

/-! ## The mirror -/

lemma continuous_mirrorTensor {g : Ray.Metric} (hg : Continuous g) :
    Continuous (mirrorTensor g) :=
  have hm := (ESU.cm_mirrorRot (k := ∞)).continuous
  (hm.matrix_transpose.matrix_mul (hg.comp (ESU.cd_mirror (k := ∞)).continuous)).matrix_mul hm

lemma mirrorTensor_twice (g : Ray.Metric) : mirrorTensor (mirrorTensor g) = g := by
  funext p
  rw [mirrorTensor, mirrorTensor, ESU.mirror_mirror, DiskChart.pull_pull, ESU.mirrorRot_mirror,
    ESU.mirrorRot_transpose_mul, DiskChart.pull_one]

lemma DiskChart.closure_off_wall (p : ESU) : p ∈ closure {x | ESU.z x ≠ 0} := by
  by_cases hp : ESU.z p = 0
  · let u := S3.foot p.2
    let f : ℝ → ESU := fun t => (p.1, S3.latitude u t)
    have hc : Continuous fun r => S3.polar r u :=
      continuous_iff_continuousAt.2 fun r =>
        (S3.cdAt_polar ((reg_line (k := ∞)) r).cmAt cdAt_const).continuousAt
    have hf : Continuous f := continuous_const.prodMk (hc.comp Real.continuous_arccos)
    have h0 : Tendsto f (𝓝[>] 0) (𝓝 p) := by
      have he : f 0 = p := Prod.ext rfl (by rw [← hp]; exact S3.latitude_foot _)
      exact he ▸ hf.continuousAt.continuousWithinAt
    refine mem_closure_of_tendsto h0 ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    change S3.z (S3.latitude ..) ≠ 0
    rw [S3.z_latitude]
    · exact ht.1.ne'
    · exact ⟨(neg_one_lt_zero.trans ht.1).le, ht.2⟩
  · exact subset_closure hp

lemma mirror_doubled (h : Continuous (doubled g)) (p : ESU) :
    pull (doubled g (ESU.mirror p)) (ESU.mirrorRot p) = doubled g p := by
  have he : EqOn (mirrorTensor (doubled g)) (doubled g) {x | ESU.z x ≠ 0} := by
    intro x hx
    rw [mirrorTensor, doubled, doubleAcross, doubleAcross, ESU.z_mirror]
    rcases lt_or_gt_of_ne hx with h|h
    · rw [ite_eq_left (neg_nonneg.mpr h.le), ite_eq_right h.not_ge]
    · rw [ite_eq_left h.le, ite_eq_right (neg_neg_of_pos h).not_ge, ESU.mirror_mirror, DiskChart.pull_pull,
        ESU.mirrorRot_mirror, ESU.mirrorRot_transpose_mul, DiskChart.pull_one]
  exact he.closure (continuous_mirrorTensor h) h (closure_off_wall p)

lemma EvenDisk.of_cm (hg : HalfDisk g) (h : Cm ESU 2 (doubled g)) : EvenDisk g :=
  ⟨hg, h, mirror_doubled h.continuous⟩

lemma EvenDisk.congr (hg : EvenDisk g) (hh : HalfDisk h) (he : EqOn g h tube) :
    EvenDisk h :=
  .of_cm hh (doubled_congr he ▸ hg.cm)

lemma EvenDisk.develop_neg (hg : EvenDisk g) (hp : ESU.z p ≤ 0) :
    mirrorTensor (develop g) p = doubled g p := by
  rw [mirrorTensor, develop_pos (by rw [ESU.z_mirror]; exact neg_nonneg.mpr hp), hg.mirror]

/-! ## Disk algebra -/

lemma doubled_scale (a : V 4 → ℝ) (g : Rep) :
    doubled (fun x => a x • g x) = fun x => a (foldDisk x) • doubled g x := by
  funext p
  rw [doubled_fold, doubled_fold, pull, Matrix.mul_smul, Matrix.smul_mul, pull]

namespace HalfDisk

lemma of_contDiff (hf : ContDiff ℝ ∞ g) (hs : ∀ x ∈ tube, (g x).IsSymm) :
    HalfDisk g :=
  ⟨fun _ _ => Cal.niceM_real.2 (.of_contDiff hf), hs⟩

lemma cd (hg : HalfDisk g) (hx : x ∈ tube) : ContDiffAt ℝ ∞ g x :=
  (Cal.niceM_real.1 (hg.smooth x hx)).contDiffAt

lemma zero : HalfDisk 0 := of_contDiff contDiff_const (fun _ _ => transpose_zero)

lemma add (hg : HalfDisk g) (hh : HalfDisk h) : HalfDisk (g + h) :=
  ⟨fun x hx => (hg.smooth x hx).add (hh.smooth x hx),
    fun x hx => (hg.symm x hx).add (hh.symm x hx)⟩

lemma sub (hg : HalfDisk g) (hh : HalfDisk h) : HalfDisk (g - h) :=
  ⟨fun x hx => (hg.smooth x hx).sub (hh.smooth x hx),
    fun x hx => (hg.symm x hx).sub (hh.symm x hx)⟩

lemma scale (hg : HalfDisk g) {a : V 4 → ℝ} (ha : ∀ x ∈ tube, Cal.nice a x) :
    HalfDisk (fun x => a x • g x) :=
  ⟨fun x hx => (hg.smooth x hx).smul (ha x hx), fun x hx => (hg.symm x hx).smul _⟩

lemma smul (hg : HalfDisk g) (c : ℝ) : HalfDisk (c • g) :=
  hg.scale (fun _ _ => Cal.Laws.nice_const c)

end HalfDisk

namespace EvenDisk

lemma zero : EvenDisk 0 :=
  .of_cm .zero (doubled_zero.symm ▸ cm_const)

lemma add (hg : EvenDisk g) (hh : EvenDisk h) : EvenDisk (g + h) := by
  apply of_cm (hg.toHalfDisk.add hh.toHalfDisk)
  rw [doubled_add]
  exact hg.cm.add hh.cm

lemma sub (hg : EvenDisk g) (hh : EvenDisk h) : EvenDisk (g - h) := by
  apply of_cm (hg.toHalfDisk.sub hh.toHalfDisk)
  rw [doubled_sub]
  exact hg.cm.sub hh.cm

lemma scale (hg : EvenDisk g) {a : V 4 → ℝ} (ha : ∀ x ∈ tube, Cal.nice a x)
    (hc : Cm ESU 2 (a ∘ foldDisk)) : EvenDisk (fun x => a x • g x) := by
  apply of_cm (hg.toHalfDisk.scale ha)
  rw [doubled_scale]
  exact hc.smul hg.cm

lemma smul (hg : EvenDisk g) (c : ℝ) : EvenDisk (c • g) :=
  hg.scale (fun _ _ => Cal.Laws.nice_const c) cm_const

lemma lift (hg : EvenDisk g) : Ray.Metric.Regular (doubled g) 2 :=
  ⟨fun p => doubled_symm hg.symm p, fun _ hy => Ray.cd_lift (hg.cm _) hy⟩

end EvenDisk

/-! ## Half-extension identities -/

lemma DiskChart.z_lat {v : ℝ} (hv : 0 ≤ v) (t : ℝ) (u : S2) :
    0 ≤ ESU.z (t, S3.latitude u v) := by
  change 0 ≤ Real.cos (Real.arccos v)
  rcases le_total v 1 with h|h
  · rwa [Real.cos_arccos (neg_one_lt_zero.le.trans hv) h]
  · rw [Real.arccos_of_one_le h, Real.cos_zero]
    exact zero_le_one

lemma DiskChart.halfExt_congr {F : Type*} [AddCommGroup F] [Module ℝ F]
    {f g : ESU → F} (h : ∀ x : ESU, 0 ≤ ESU.z x → f x = g x) (p : ESU) :
    halfExt f p = halfExt g p := by
  unfold halfExt
  exact Seeley.line_congr fun _ hv => h _ (z_lat (Seeley.nonneg_of_mem hv) ..)

lemma DiskChart.halfExt_map {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (T : F →ₗ[ℝ] G) (f : ESU → F) (p : ESU) :
    halfExt (fun x => T (f x)) p = T (halfExt f p) :=
  Seeley.extend_map T (fun q => f (p.1, S3.latitude (S3.foot p.2) q.2)) ((), ESU.z p)

lemma develop_symm (hs : ∀ x ∈ tube, (g x).IsSymm) (p : ESU) : (develop g p).IsSymm :=
  (halfExt_map (transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ).toLinearMap (framed g) p).symm.trans
    (halfExt_congr (fun x hx => show (framed g x).IsSymm from by
      rw [← doubled_pos hx]; exact doubled_symm hs x) p)

/-! ## Conversion to and from the disk -/

lemma diskCo_diskFrame (x : V 4) : diskCo x * diskFrame x = 1 := by
  have e := ESU.isChart_stereo.jac_left_inv (ESU.stereo.map_target (target x))
  rw [ESU.stereo.right_inv (target x)] at e
  dsimp only [diskCo, diskFrame]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (jac (flat 4) ESU _ x), e, one_mul]
  exact ESU.isDFrame.co_fr _

lemma diskFrame_diskCo (x : V 4) : diskFrame x * diskCo x = 1 :=
  mul_eq_one_comm.mp (diskCo_diskFrame x)

lemma det_diskFrame (x : V 4) : (diskFrame x).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (diskCo_diskFrame x)

lemma det_foldFrame (p : ESU) : (foldFrame p).det ≠ 0 := by
  unfold foldFrame
  split_ifs
  · exact det_diskFrame _
  · rw [det_mul, ESU.mirrorRot_det]
    exact mul_ne_zero (det_diskFrame _) (neg_ne_zero.mpr one_ne_zero)

lemma cd_diskFrame {k : ℕ∞ω} : ContDiff ℝ k diskFrame :=
  contDiff_iff_contDiffAt.2 fun x => cmAt_flat_iff.1
    ((ESU.isDFrame.cmAt_fr (ESU.isChart_stereo (k := ω))
      (ESU.stereo.map_target (target x)) le_top).comp x (ESU.cd_stereo_symm _))

lemma cd_diskCo {k : ℕ∞ω} : ContDiff ℝ k diskCo :=
  contDiff_iff_contDiffAt.2 fun x => cmAt_flat_iff.1
    ((ESU.cd_stereo_symm (k := ω) x).co_mat ESU.isDFrame le_top)

lemma framed_unframed (f : Ray.Metric) (hp : p ∈ ESU.stereo.source) :
    framed (unframed f) p = f p := by
  rw [framed_eq hp, unframed, ESU.stereo.left_inv hp, DiskChart.pull_pull, diskCo_diskFrame,
    DiskChart.pull_one]

lemma unframed_framed (g : Rep) : unframed (framed g) = g := by
  funext x
  rw [unframed, framed_unstereo, DiskChart.pull_pull, diskFrame_diskCo, DiskChart.pull_one]

lemma unframed_doubled (hx : x ∈ tube) : unframed (doubled g) x = g x := by
  rw [unframed, doubled_unstereo hx, DiskChart.pull_pull, diskFrame_diskCo, DiskChart.pull_one]

lemma unframed_develop (hx : x ∈ tube) : unframed (develop g) x = g x := by
  rw [unframed, develop_pos]
  · exact unframed_doubled hx
  · exact (z_unstereo x).symm ▸ tube_iff.mp hx

lemma DiskChart.cmAt_pull {m : ℕ} {N : Mfd m} {x : N} {A B : N → Mat 4 4} {k : ℕ∞ω}
    (hA : CmAt N k A x) (hB : CmAt N k B x) :
    CmAt N k (fun x => pull (A x) (B x)) x :=
  (hB.matrix_transpose.matrix_mul hA).matrix_mul hB

lemma cmAt_framed {k : ℕ∞ω} (hp : p ∈ ESU.stereo.source)
    (hc : ContDiffAt ℝ k g (ESU.stereo p)) :
    CmAt ESU k (framed g) p :=
  (cmAt_pull
    ((cmAt_flat_iff.mpr hc).comp p (ESU.isChart_stereo.cdAt hp))
    ((cmAt_flat_iff.mpr cd_diskFrame.contDiffAt).comp p (ESU.isChart_stereo.cdAt hp))
  ).congr_of_eventuallyEq <| (ESU.stereo.open_source.eventually_mem hp).mono fun _ => framed_eq

lemma HalfDisk.cmAt (hg : HalfDisk g) (hp : 0 ≤ ESU.z p) :
    CmAt ESU ∞ (framed g) p :=
  cmAt_framed (source hp) (hg.cd (stereo_mem hp))

lemma cd_unframed {k : ℕ∞ω} {f : Ray.Metric} (hc : Cm ESU k f) :
    ContDiff ℝ k (unframed f) :=
  contDiff_iff_contDiffAt.2 fun x => cmAt_flat_iff.1
    (cmAt_pull ((hc _).comp (M := flat 4) (p := ESU.stereo.symm) x (ESU.cd_stereo_symm x))
      (cmAt_flat_iff.mpr cd_diskCo.contDiffAt))

lemma cmAt_mirrorTensor {k : ℕ∞ω} {f : Ray.Metric} (hc : CmAt ESU k f (ESU.mirror p)) :
    CmAt ESU k (mirrorTensor f) p :=
  cmAt_pull (hc.comp p (ESU.cd_mirror p)) (ESU.cm_mirrorRot p)

/-! ## Continuity -/

lemma DiskChart.continuous_pull : Continuous (fun p : Mat 4 4 × Mat 4 4 => pull p.1 p.2) :=
  (continuous_snd.matrix_transpose.matrix_mul continuous_fst).matrix_mul continuous_snd

lemma DiskChart.continuousAt_pull {E : Type*} [TopologicalSpace E]
    {a b : E → Mat 4 4} {x : E}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) :
    ContinuousAt (fun y => pull (a y) (b y)) x :=
  continuous_pull.continuousAt.comp (f := fun y => (a y, b y)) (ha.prodMk hb)

lemma continuousAt_doubled (hc : ContinuousAt g (foldDisk p))
    (hz : ESU.z p = 0 → g (foldDisk p) = 0) :
    ContinuousAt (doubled g) p := by
  let f := fun x => pull (g (foldDisk x)) (diskFrame (foldDisk x))
  let h := fun x => pull (f x) (ESU.mirrorRot x)
  have hf : ContinuousAt f p :=
    DiskChart.continuousAt_pull (hc.comp continuous_foldDisk.continuousAt)
      (((cd_diskFrame (k := ∞)).continuous.comp continuous_foldDisk).continuousAt)
  have hh : ContinuousAt h p :=
    DiskChart.continuousAt_pull hf (ESU.cm_mirrorRot (k := ∞)).continuous.continuousAt
  have he : doubled g = fun x => if 0 ≤ ESU.z x then f x else h x := by
    funext x
    dsimp only [f, h]
    rw [doubled_fold, foldFrame, DiskChart.pull_pull, foldDisk]
    split_ifs <;> rfl
  rw [he]
  exact DiskChart.continuousAt_ite (fun _ => hf) (fun _ => hh) fun hw => by
    simp only [h, f, hz hw, pull, mul_zero, zero_mul]

lemma continuous_doubled (hc : ∀ x ∈ tube, ContinuousAt g x)
    (hz : ∀ x, defZ x = 0 → g x = 0) :
    Continuous (doubled g) :=
  continuous_iff_continuousAt.2 fun _ =>
    continuousAt_doubled (hc _ (foldDisk_mem _)) fun hp => hz _ (by
      rw [foldDisk, ite_eq_left hp.ge, z_stereo (source hp.ge), hp])

/-! ## Time translation -/

lemma DiskChart.unstereo_shift (x : V 4) (r : ℝ) :
    ESU.stereo.symm (x + tx r 0) = ESU.shift r (ESU.stereo.symm x) := by
  have h := ESU.stereo.map_target (target x)
  have hs : ESU.shift r (ESU.stereo.symm x) ∈ ESU.stereo.source :=
    ESU.mem_stereo.mpr (ESU.mem_stereo.mp h)
  have he := ESU.stereo.left_inv hs
  rwa [stereo_shift, ESU.stereo.right_inv (target x)] at he

lemma diskFrame_shift (x : V 4) (r : ℝ) : diskFrame (x + tx r 0) = diskFrame x := by
  let p := ESU.stereo.symm x
  have h := ESU.stereo.map_target (target x)
  have hs : ESU.shift r p ∈ ESU.stereo.source := ESU.mem_stereo.mpr (ESU.mem_stereo.mp h)
  have e := jac_comp p (ESU.isChart_stereo.cdAt hs) (ESU.cd_shift r p)
  rw [ESU.jac_shift, mul_one] at e
  dsimp only [diskFrame]
  rw [unstereo_shift, ← e]
  suffices jac ESU (flat 4) (ESU.stereo ∘ ESU.shift r) p =
      jac ESU (flat 4) ESU.stereo p by
    rw [this]; rfl
  rw [jac_eq_fderiv_chart, jac_eq_fderiv_chart]
  rw [show (ESU.stereo ∘ ESU.shift r) ∘ (ESU.chart p).symm =
      fun x => (ESU.stereo ∘ (ESU.chart p).symm) x + tx r 0 from
      funext fun x => stereo_shift r _, fderiv_add_const]

lemma diskCo_shift (x : V 4) (r : ℝ) : diskCo (x + tx r 0) = diskCo x := by
  have inv (y : V 4) := Matrix.inv_eq_left_inv (diskCo_diskFrame y)
  rw [← inv, ← inv x, diskFrame_shift]

lemma framed_shift (g : Rep) (r : ℝ) (p : ESU) :
    framed g (ESU.shift r p) = framed (fun x => g (x + tx r 0)) p := by
  by_cases hz : ESU.z p = -1
  · rw [framed, ite_eq_left (show ESU.z (ESU.shift r p) = -1 from hz), framed, ite_eq_left hz]
  · have hp : p ∈ ESU.stereo.source :=
      ESU.mem_stereo.mpr fun h => hz (by linarith only [h])
    rw [framed_eq, framed_eq hp, stereo_shift, diskFrame_shift]
    exact ESU.mem_stereo.mpr (ESU.mem_stereo.mp hp)

lemma doubled_shift (g : Rep) (r : ℝ) (p : ESU) :
    doubled g (ESU.shift r p) = doubled (fun x => g (x + tx r 0)) p := by
  unfold doubled doubleAcross
  rw [show ESU.z (ESU.shift r p) = ESU.z p from rfl,
    show ESU.mirror (ESU.shift r p) = ESU.shift r (ESU.mirror p) from rfl,
    framed_shift, framed_shift]
  rfl

lemma DiskChart.halfExt_shift {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : ESU → F) (r : ℝ) (p : ESU) :
    halfExt f (ESU.shift r p) = halfExt (f ∘ ESU.shift r) p := rfl

lemma develop_shift (g : Rep) (r : ℝ) (p : ESU) :
    develop g (ESU.shift r p) = develop (fun x => g (x + tx r 0)) p := by
  have e : framed g ∘ ESU.shift r = _ := funext (framed_shift g r)
  rw [develop, halfExt_shift, e]
  rfl

lemma develop_congr (he : EqOn g h tube) : develop g = develop h :=
  funext (halfExt_congr (fun _ hp => by
    rw [← doubled_pos hp, ← doubled_pos hp, doubled_congr he]))

lemma doubled_periodic {r : ℝ} (he : ∀ x ∈ tube, g (x + tx r 0) = g x)
    (t : ℝ) (q : S3) : doubled g (t+r, q) = doubled g (t, q) :=
  (doubled_shift g r (t, q)).trans (congrFun (doubled_congr he) _)

lemma develop_periodic {r : ℝ} (he : ∀ x ∈ tube, g (x + tx r 0) = g x)
    (t : ℝ) (q : S3) : develop g (t+r, q) = develop g (t, q) :=
  (develop_shift g r (t, q)).trans (congrFun (develop_congr he) _)

lemma EvenDisk.coeff (hg : EvenDisk g) (he : ∀ x ∈ tube, g (x + tx (2*π) 0) = g x) :
    Ray.Coeff (doubled g) :=
  ⟨hg.lift, doubled_periodic he⟩

lemma Yard.Setup.dome_periodic [Request] [Design] [Scene] [Yard] [UIdx] (h : Yard.Setup)
    (t : ℝ) (q : S3) :
    Yard.dome (t + Years.Yperiod, q) = Yard.dome (t, q) :=
  doubled_periodic (fun _ _ => h.periodic _) t q

/-! ## Half-side comparison -/

namespace Ray

def faceSide (s : Sense) : Set (ℝ × V 4) :=
  {x | 0 ≤ s.val * reQ x.2} ∩ {x | x.2 ≠ 0}

lemma faceSide_mem {x : ℝ × V 4} (hx : x.2 ≠ 0) (s : Sense) :
    x ∈ faceSide s ↔ 0 ≤ s.val * ESU.z (project x) := by
  change (0 ≤ s.val * x.2 3 ∧ x.2 ≠ 0) ↔ 0 ≤ s.val * (unit x.2).1 3
  rw [and_iff_left hx, unit_val hx, dir, Pi.smul_apply, smul_eq_mul, mul_left_comm,
    mul_nonneg_iff_of_pos_left (inv_pos.mpr (rad_pos_iff.mpr hx))]

lemma uniqueDiff_faceSide (s : Sense) : UniqueDiffOn ℝ (faceSide s) := by
  refine (uniqueDiffOn_convex (convex_halfSpace_ge ⟨?_, ?_⟩ _) ?_).inter
    (isOpen_ne_fun continuous_snd continuous_const)
  · intro x y; exact mul_add _ _ _
  · intro a x; exact mul_left_comm _ _ _
  · refine ⟨(0, fun _ => s.val), mem_interior_iff_mem_nhds.mpr ?_⟩
    have h : Continuous (fun x : ℝ × V 4 => s.val * reQ x.2) :=
      continuous_const.mul ((continuous_apply _).comp continuous_snd)
    exact h.continuousAt.preimage_mem_nhds (Ici_mem_nhds (show 0 < s.val * s.val by
      cases s <;> norm_num [Sense.val]))

lemma JetEq.of_side {f g : Metric} {p : ESU} (hf : f.Regular 2) (hg : g.Regular 2)
    {s : Sense} (he : ∀ x, 0 ≤ s.val * ESU.z x → f x = g x)
    (hp : 0 ≤ s.val * ESU.z p) :
    JetEq f g p := by
  refine ⟨he _ hp, ?_⟩
  have hm : incl p ∈ faceSide s := by rwa [faceSide_mem (incl_ne p), project_incl]
  have hu := uniqueDiff_faceSide s _ hm
  have he' : EqOn (lift f) (lift g) (faceSide s) :=
    fun _ hx => he _ ((faceSide_mem hx.2 s).mp hx)
  rw [← ((hf.cd _ hm.2).differentiableAt (by decide)).fderivWithin hu,
      ← ((hg.cd _ hm.2).differentiableAt (by decide)).fderivWithin hu]
  exact fderivWithin_congr he' (he' hm)

end Ray

/-! ## Mirror contract -/

/-- Jet estimate on the double is pointwise — no need to sample a
large jet of the metric off the actual ray. Side estimates to all
orders use extended disks and therefore sample away from the ray. -/
structure DoubleBounds (n : ℕ) (C : ℝ) : Prop where
  pos : 0 < C
  norm (g : Rep) (p : ESU) :
    ‖doubled g p‖ ≤ C * ‖g (foldDisk p)‖
  jet (hn : n ≤ 2) {g : Rep} (hg : EvenDisk g) (x : ℝ × V 4)
      (hx : rad x.2 ∈ Icc (1/2) 2) :
    jnorm n (Ray.lift (doubled g)) x ≤ C * jnorm n g (foldDisk (Ray.project x))
  side {g : Rep} (hg : HalfDisk g) {r : ℝ} (hr : ∀ x ∈ tube, jnorm n g x ≤ r)
      (x : ℝ × V 4) (hx : rad x.2 ∈ Icc (1/2) 2) :
    jnorm n (Ray.lift (develop g)) x ≤ C * r ∧
    jnorm n (Ray.lift (mirrorTensor (develop g))) x ≤ C * r
  yard {g : Rep} (hg : Yard.Nice g) {r : ℝ} (hr : ∀ x, jnorm n (g - bg) x ≤ r)
      (is : List (Fin 4)) (hi : is.length ≤ n) (p : ESU) :
    ‖Ederivs is (framed g - Ray.empty) p‖ ≤ C * r

class DoubleTheory : Prop where
  -- Frame
  diskFrame_time (x : V 4) (v : V 4) : (diskFrame x *ᵥ v) 0 = v 0
  framed_bg : framed bg = Ray.empty
  doubled_bg : doubled bg = Ray.empty
  half_bg : HalfDisk bg
  framed_inversion {g : Rep} (p : ESU)
    (hf : pull (g (Yard.flip (ESU.stereo p))) (-eta 4) = g (ESU.stereo p)) :
    pull (framed g (ESU.inversion p)) (ESU.mirrorRot p) = framed g p
  yard_nice : ∃ δ : ℝ, 0 < δ ∧ ∀ g : Rep, ContDiff ℝ ∞ g → (∀ x, (g x).IsSymm) →
    (∀ x, pull (g (Yard.flip x)) (-eta 4) = g x) →
    (∀ x, defZ x ≤ -0.4 → g x = bg x) →
    (∀ x, ‖g x - bg x‖ ≤ δ) → Yard.Nice g
  -- Doubling
  of_flat {g : Rep} (hg : HalfDisk g) (he : ∀ x, defZ x = 0 → jnorm 2 g x = 0) :
    EvenDisk g
  quiet_flat {g : Rep} (hg : HalfDisk g) (hq : ∀ t w, w ⬝ᵥ w = 1 → FG.Quiet g t w) :
    ∀ x, defZ x = 0 → jnorm 2 g x = 0
  even_tilt (d : ℝ) (v : V 3) : EvenDisk (Collar.shift d v)
  develop_cm {g : Rep} (hg : HalfDisk g) : Cm ESU ∞ (develop g)
  bounds (n : ℕ) : ∃ C, DoubleBounds n C

export DoubleTheory (diskFrame_time framed_bg doubled_bg half_bg framed_inversion
  yard_nice even_tilt)

namespace HalfDisk
export DoubleTheory (of_flat quiet_flat develop_cm)
end HalfDisk

lemma DoubleBounds.at_incl {n : ℕ} {C : ℝ} (hb : DoubleBounds n C) (hn : n ≤ 2)
    (hg : EvenDisk g) (p : ESU) :
    jnorm n (Ray.lift (doubled g)) (Ray.incl p) ≤ C * jnorm n g (foldDisk p) := by
  have hr : rad (Ray.incl p).2 = 1 := rad_eq_one.mpr p.2.2
  simpa only [Ray.project_incl] using hb.jet hn hg (Ray.incl p)
    (by rw [hr, mem_Icc]; norm_num)

/-! ## Inversion and antipodal symmetry -/

namespace DiskChart

lemma mirrorRot_opposite (p : ESU) : ESU.mirrorRot (ESU.opposite p) = ESU.mirrorRot p := by
  rw [ESU.mirrorRot_eq, ESU.mirrorRot_eq, ESU.mirrorO_eq, ESU.mirrorO_eq,
    show (ESU.opposite p).2 = -p.2 from rfl, S3.rotate_neg]

lemma mirrorRot_inv_mul (p : ESU) :
    ESU.mirrorRot (ESU.inversion p) * ESU.mirrorRot p = 1 := by
  rw [← mirrorRot_opposite (ESU.inversion p),
    show ESU.opposite (ESU.inversion p) = ESU.mirror p from rfl,
    ESU.mirrorRot_mirror, ESU.mirrorRot_transpose_mul]

lemma mirror_inv (p : ESU) : ESU.mirror (ESU.inversion p) = ESU.opposite p :=
  congrArg ESU.opposite (ESU.inversion_inversion p)

lemma inv_opposite (p : ESU) : ESU.inversion (ESU.opposite p) = ESU.mirror p := by
  rw [← ESU.mirror_mirror (ESU.inversion _), mirror_inv, ESU.opposite_opposite]

end DiskChart

variable [DoubleTheory]

lemma doubled_inversion
    (h : ∀ x ∈ tube, pull (g (Yard.flip x)) (-eta 4) = g x) (p : ESU) :
    pull (doubled g (ESU.inversion p)) (ESU.mirrorRot p) = doubled g p := by
  unfold doubled doubleAcross
  rw [ESU.z_inversion]
  split_ifs with hp
  · exact framed_inversion p (h _ (stereo_mem hp))
  · rw [DiskChart.pull_pull, mirrorRot_inv_mul, DiskChart.pull_one, mirror_inv,
      ← inv_opposite, ← mirrorRot_opposite]
    refine (framed_inversion _ (h _ (stereo_mem ?_))).symm
    rw [ESU.z_opposite]
    exact neg_nonneg.mpr (le_of_not_ge hp)

lemma doubled_opposite
    (h : ∀ x ∈ tube, pull (g (Yard.flip x)) (-eta 4) = g x)
    (hc : Continuous (doubled g)) (p : ESU) :
    doubled g (ESU.opposite p) = doubled g p := by
  rw [← doubled_inversion h (ESU.opposite p), inv_opposite, mirrorRot_opposite,
    mirror_doubled hc]

/-! ## Smooth developments -/

lemma HalfDisk.develop (hg : HalfDisk g) :
    (develop g).Smooth :=
  ⟨develop_symm hg.symm, fun _ hx => Ray.cd_lift (hg.develop_cm _) hx⟩

lemma HalfDisk.develop_mirrorTensor (hg : HalfDisk g) :
    (mirrorTensor (WGeo.develop g)).Smooth :=
  ⟨fun _ => pull_symm _ _ (hg.develop.symm _),
    fun _ hx => Ray.cd_lift (cmAt_mirrorTensor (hg.develop_cm _)) hx⟩

lemma EvenDisk.develop_jet (hg : EvenDisk g) (hp : 0 ≤ ESU.z p) :
    Ray.JetEq (develop g) (doubled g) p := by
  apply Ray.JetEq.of_side (s := .pos) (hg.toHalfDisk.develop.of_le (by decide)) hg.lift
  · intro x hx
    exact develop_pos (by simpa only [Sense.val, one_mul] using hx)
  · simpa only [Sense.val, one_mul] using hp

lemma EvenDisk.develop_jet_neg (hg : EvenDisk g) (hp : ESU.z p ≤ 0) :
    Ray.JetEq (mirrorTensor (develop g)) (doubled g) p := by
  apply Ray.JetEq.of_side (s := .neg) (hg.toHalfDisk.develop_mirrorTensor.of_le (by decide)) hg.lift
  · intro x hx
    exact hg.develop_neg (by simpa only [Sense.val, neg_one_mul, neg_nonneg] using hx)
  · simpa only [Sense.val, neg_one_mul, neg_nonneg] using hp

/-! ## Quiet data -/

lemma HalfDisk.quiet (hg : HalfDisk g) (hq : ∀ t w, w ⬝ᵥ w = 1 → FG.Quiet g t w) :
    EvenDisk g :=
  hg.of_flat (hg.quiet_flat hq)

lemma HalfDisk.quiet_wall (hg : HalfDisk g) (hq : ∀ t w, w ⬝ᵥ w = 1 → FG.Quiet g t w)
    (hp : ESU.z p = 0) :
    jnorm 2 (Ray.lift (doubled g)) (Ray.incl p) = 0 := by
  obtain ⟨C, hC⟩ := DoubleTheory.bounds 2
  refine le_antisymm ((hC.at_incl le_rfl (hg.quiet hq) p).trans ?_) (jnorm_nonneg ..)
  rw [hg.quiet_flat hq, mul_zero]
  rw [foldDisk, ite_eq_left hp.ge, z_stereo (source hp.ge), hp]

/-! ## Piecewise bounds for small perturbations -/

lemma even_bg : EvenDisk bg := by
  apply EvenDisk.of_cm half_bg
  rw [doubled_bg]
  exact cm_const

lemma doubled_sub_bg (g : Rep) : doubled (g - bg) = doubled g - Ray.empty := by
  rw [doubled_sub, doubled_bg]

lemma DoubleBounds.small {n : ℕ} {C : ℝ} (hb : DoubleBounds n C) (hn : n ≤ 2)
    (hg : EvenDisk g) {r : ℝ} (hr : ∀ x ∈ tube, jnorm n (g - bg) x ≤ r) :
    Ray.Small (doubled g) n (C*r) := by
  intro x hx hX
  change jnorm n (Ray.lift (doubled g - Ray.empty)) x ≤ _
  rw [← doubled_sub_bg]
  exact (hb.jet hn (hg.sub even_bg) x ⟨hx, hX⟩).trans
    (mul_le_mul_of_nonneg_left (hr _ (foldDisk_mem _)) hb.pos.le)

lemma good_disk_radius : ∃ δ : ℝ, 0 < δ ∧ ∀ g : Rep, EvenDisk g →
    (∀ x ∈ tube, ‖g x - bg x‖ ≤ δ) → Ray.Good (doubled g) := by
  obtain ⟨r, hr, h⟩ := Ray.near_empty_good
  obtain ⟨C, hC⟩ := DoubleTheory.bounds 0
  refine ⟨(r/2)/C, div_pos (half_pos hr) hC.pos, fun g hg he => h _ hg.lift fun p => ?_⟩
  change ‖(doubled g - Ray.empty) p‖ < r
  rw [← doubled_sub_bg]
  refine (hC.norm _ _).trans_lt (lt_of_le_of_lt ?_ (half_lt_self hr))
  rw [mul_comm, ← le_div_iff₀ hC.pos]
  exact he _ (foldDisk_mem _)

def sideExt (s : Sense) (g : Rep) : Ray.Metric :=
  match s with
  | .pos => develop g
  | .neg => mirrorTensor (develop g)

lemma HalfDisk.side_smooth (hg : HalfDisk g) (s : Sense) : (sideExt s g).Smooth := by
  cases s
  · exact hg.develop
  · exact hg.develop_mirrorTensor

omit [DoubleTheory] in
lemma EvenDisk.side_eq (hg : EvenDisk g) (s : Sense) (hp : 0 ≤ s.val * ESU.z p) :
    doubled g p = sideExt s g p := by
  cases s
  · exact (develop_pos (by simpa only [Sense.val, one_mul] using hp)).symm
  · exact (hg.develop_neg (by simpa only [Sense.val, neg_one_mul, neg_nonneg] using hp)).symm

omit [DoubleTheory] in
lemma DoubleBounds.ext_bound {n : ℕ} {C : ℝ} (hb : DoubleBounds n C)
    (hg : HalfDisk g) {r : ℝ} (hr : ∀ x ∈ tube, jnorm n g x ≤ r)
    (s : Sense) (x : ℝ × V 4) (hx : 1/2 ≤ rad x.2) (hX : rad x.2 ≤ 2) :
    jnorm n (Ray.lift (sideExt s g)) x ≤ C * r := by
  cases s
  · exact (hb.side hg hr x ⟨hx, hX⟩).1
  · exact (hb.side hg hr x ⟨hx, hX⟩).2

lemma DoubleBounds.cover {n : ℕ} {C : ℝ} (hb : DoubleBounds n C)
    (hg : EvenDisk g) {r : ℝ} (hr : ∀ x ∈ tube, jnorm n g x ≤ r) :
    Ray.Cover (doubled g) n (C * r) :=
  fun s => ⟨_, hg.side_smooth s, hb.ext_bound hg.toHalfDisk hr s, fun _ => hg.side_eq s⟩

lemma close_doubled {g : Hy Rep} (hg : Ev (EvenDisk g))
    (h : ∀ (k : ℕ) (ε : ℝ), 0 < ε → Ev (∀ x ∈ tube, jnorm k (g - bg) x ≤ ε)) :
    Ray.Close (doubled g) := by
  have he : Ev (EvenDisk (g - bg)) := hg.mono fun he => he.sub even_bg
  let e (s : Sense) : Hy Ray.Metric := sideExt s (g - bg) + Ray.empty
  have hc (s : Sense) : Ray.CloseSmooth (e s) := by
    constructor
    · exact he.mono fun he x hx => ((he.side_smooth s).cd x hx).add contDiffAt_const
    · intro k ε hε
      obtain ⟨C, hC⟩ := DoubleTheory.bounds k
      apply (he.and (h k _ (div_pos (half_pos hε) hC.pos))).mono
      intro i hi x hx hX
      have hs := hC.ext_bound hi.1.toHalfDisk hi.2 s x hx hX
      rw [mul_div_cancel₀ _ hC.pos.ne'] at hs
      change ‖iteratedFDeriv ℝ k (Ray.lift (_ + Ray.empty - Ray.empty)) x‖ < ε
      rw [add_sub_cancel_right]
      exact ((iteratedFDeriv_le_jnorm le_rfl).trans hs).trans_lt (half_lt_self hε)
  have hEq (s : Sense) : Ev (∀ x : ESU, 0 ≤ s.val * ESU.z x → doubled g x = e s x) := by
    apply he.mono
    intro i hi x hx
    have := hi.side_eq s hx
    rw [doubled_sub_bg] at this
    exact sub_eq_iff_eq_add.mp this
  constructor
  · obtain ⟨δ, hδ, hg'⟩ := good_disk_radius
    apply (hg.and (h 0 δ hδ)).mono
    intro i hi
    exact hg' _ hi.1 (fun x hx => (norm_le_jnorm 0 (g - bg) x).trans (hi.2 x hx))
  · exact ⟨_, hc .pos, by simpa only [Sense.val, one_mul] using hEq .pos⟩
  · exact ⟨_, hc .neg, by simpa only [Sense.val, neg_one_mul, neg_nonneg] using hEq .neg⟩

/-! ## Reversal metrics -/

omit [DoubleTheory] in
lemma Yard.Nice.halfDisk (h : Yard.Nice g) : HalfDisk g :=
  .of_contDiff h.smooth fun x _ => (h.sliced x).isSymm

omit [DoubleTheory] in
lemma Yard.Aligned.evenDisk (h : Yard.Aligned g) : EvenDisk g :=
  ⟨h.halfDisk, h.cd_double, h.mirror⟩

section

variable [Request] [Design] [Scene]

omit [DoubleTheory] in
private lemma small_d (ε : ℝ) (hε : 0 < ε) : Ev (d ≤ ε) :=
  (little_one_iff.mpr d_small hε).mono fun h => by
    rwa [abs_of_pos d_pos, abs_one, mul_one] at h

omit [DoubleTheory] in
lemma DiskChart.small_sqrt [Sparse] (b ε : ℝ) (hε : 0 < ε) :
    Ev (√M * d ^ (-b) ≤ ε) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b+1)*2)
  apply ((Sparse.infinite (q := 600) (by decide) (by decide) n).and (small_d ε hε)).mono
  intro i hi
  rw [M, Real.sqrt_eq_rpow, ← Real.rpow_mul d_pos.le, ← Real.rpow_add d_pos]
  have h : (1 : ℝ) < ↑(S 600) * (1/2 : ℝ) + -b := by
    linarith only [hn.trans_le (Nat.cast_le.mpr hi.1)]
  have h' := Real.rpow_lt_rpow_of_exponent_gt d_pos d_lt_one h
  rw [Real.rpow_one] at h'
  exact h'.le.trans hi.2

lemma Yard.Close.of_disk {g : Hy Rep} {T : Hy ℝ} (hg : Ev (Yard.Nice g))
    (h : Yard.Small (g - bg) T) :
    Yard.Close g T := by
  refine ⟨h, fun l => ?_⟩
  obtain ⟨b, hb⟩ := h.bound l.length
  obtain ⟨C, hC⟩ := DoubleTheory.bounds l.length
  refine ⟨b+1, ?_⟩
  apply ((hg.and hb).and (small_d (1/C) (one_div_pos.mpr hC.pos))).mono
  intro i hi p
  have hC' : C ≤ d ^ (-1 : ℝ) := by
    rw [Real.rpow_neg d_pos.le, Real.rpow_one, ← one_div, le_div_iff₀ d_pos, mul_comm]
    exact (le_div_iff₀ hC.pos).mp hi.2
  calc
    _ ≤ C * (√M * d ^ (-b)) := hC.yard hi.1.1 hi.1.2 l le_rfl p
    _ = √M * d ^ (-b) * C := mul_comm ..
    _ ≤ √M * d ^ (-b) * d ^ (-1 : ℝ) :=
      mul_le_mul_of_nonneg_left hC' (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg d_pos.le _))
    _ = _ := by rw [mul_assoc, ← Real.rpow_add d_pos, neg_add]

lemma Yard.Close.ray [Sparse] {g : Hy Rep} {T : Hy ℝ}
    (h : Yard.Close g T) (hg : Ev (EvenDisk g)) :
    Ray.Close (doubled g) := by
  apply close_doubled hg
  intro k ε hε
  obtain ⟨b, hb⟩ := h.small.bound k
  exact (hb.and (small_sqrt b ε hε)).mono fun hi x _ => (hi.1 x).trans hi.2

lemma YardOK.ray_sky [Sparse] [Yard] [YardOK] : Ray.Close Yard.sky :=
  YardOK.long.ray (YardOK.setup.mono fun h => h.long.evenDisk)

lemma YardOK.ray_dome [Sparse] [Yard] [YardOK] : Ray.Close Yard.dome :=
  YardOK.circ.ray (YardOK.setup.mono fun h => h.circ.evenDisk)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
