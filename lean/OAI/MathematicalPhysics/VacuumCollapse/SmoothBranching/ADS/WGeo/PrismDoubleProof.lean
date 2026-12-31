module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismDoubleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoRealAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismWindowAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismBridgeProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionPack
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.RealFactor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Reflecting doubles

We prove `DoubleTheory`. In particular, here is
the C² glueing at the reflecting wall for quiet data and for background
tilts. We compute the tilt in right frame coordinates (kinetic term
of the delay expansion; see ADS qquartic).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix
open scoped Real ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace DoubleAux
open SmoothBranching.Extensions

open DiskChart Ray

variable {g : Rep} {p : ESU} {x : V 4}

/-! ## Empty-coordinate match -/

lemma put (t : ℝ) (x : V 3) : Collar.put t x = vecT t x :=
  funext fun i => by fin_cases i <;> rfl

lemma border (A : Mat 3 3) (t : ℝ) (x : V 3) :
    Collar.border A *ᵥ vecT t x = vecT t (A *ᵥ x) := by
  rw [Collar.border, ← put, Collar.block_mulVec, one_mul, zero_dotProduct, add_zero,
    smul_zero, zero_add, put]

lemma disk_frame [Hyp.RealAPI] (x : V 4) : diskFrame x = Hyp.frame x := by
  simpa only [diskFrame, ESU.stereo.right_inv (target x)]
    using Hyp.frame_stereo (ESU.stereo.map_target (target x))

lemma disk_time [Hyp.RealAPI] (x v : V 4) : (diskFrame x *ᵥ v) 0 = v 0 := by
  rw [disk_frame, Hyp.frame, ← vecT_space v, border]; rfl

lemma pull_bg [Hyp.RealAPI] [Hyp.API] (x : V 4) :
    pull (bg x) (diskFrame x) = ESU.eta := by
  rw [disk_frame, pull, show bg = Collar.g from rfl, Hyp.frame_metric, Hyp.η4, put]
  rfl

lemma off (hp : p ∉ ESU.stereo.source) : framed g p = ESU.eta := by
  rw [ESU.mem_stereo, not_not] at hp
  rw [framed, ite_eq_left (by linarith only [hp])]

open Classical in
lemma frame_bg [Hyp.RealAPI] [Hyp.API] : framed bg = empty :=
  funext fun p => if hp : p ∈ ESU.stereo.source then
    (framed_eq hp).trans (pull_bg _) else off hp

lemma pull_mirror (p : ESU) : pull ESU.eta (ESU.mirrorRot p) = ESU.eta := by
  have h : ESU.eta * ESU.mirrorRot p = ESU.mirrorRot p * ESU.eta := by
    refine ext_of_mulVec_single fun i => ?_
    rw [ESU.mirrorRot_eq, ← vecT_space (Pi.single i 1 : V 4)]
    simp only [← mulVec_mulVec, ESU.spatialBlock_mulVec_vecT, eta_vecT]
  rw [pull, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ESU.mirrorRot_transpose_mul, one_mul]

lemma both_bg [Hyp.RealAPI] [Hyp.API] : doubled bg = empty := by
  funext p
  rw [doubled, doubleAcross, frame_bg]
  split_ifs
  · rfl
  · exact pull_mirror p

lemma inversion (p : ESU)
    (hf : pull (g (Yard.flip (ESU.stereo p))) (-eta 4) = g (ESU.stereo p)) :
    pull (framed g (ESU.inversion p)) (ESU.mirrorRot p) = framed g p := by
  by_cases hp : p ∈ ESU.stereo.source
  · rw [framed_inversion_pull g hp, hf, framed_eq hp]
  · rw [off hp, off, pull_mirror]
    rwa [ESU.mem_stereo, ESU.z_inversion, ← ESU.mem_stereo]

/-! ## Tilt in right frame -/

section

variable (d : ℝ) (w : V 3)

lemma rotor_unit (q : S3) :
    let x := imQ q.1
    rotor w q = reQ q.1 • cross3 w x + cross3 x (cross3 w x) := by
  dsimp only
  rw [rotor_eq, Ray.coframe, q.2, inv_one, one_smul, mulQ_im, reQ_packQ, imQ_packQ,
    zero_smul, zero_add, conjQ, reQ_packQ, imQ_packQ, cross3_neg,
    cross3_swap (cross3 _ _), neg_neg]

lemma rotor_axes [Hyp.RealAPI] (x : V 4) :
    rotor w (ESU.stereo.symm x).2 =
      Collar.factor (Collar.tail x) • (Hyp.axes x *ᵥ cross3 w (Collar.tail x)) := by
  have hn (v : V 3) : Collar.nn v *ᵥ cross3 w v = 0 := by
    rw [Collar.nn, vecMulVec_mulVec, cross3_swap, dotProduct_neg, dot_cross3_self, neg_zero]
    funext i; exact mul_zero _
  rw [rotor_unit, Hyp.val_unstereo, imQ_packQ, reQ_packQ, Hyp.spatial, cross3_smul,
    smul_cross3, cross3_smul, smul_comm (Collar.z _),
    Hyp.axes, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, add_mulVec, hn, zero_add,
    show Hyp.crossMat _ = cross3Mat _ from rfl, cross3Mat_mulVec, ← smul_add]

lemma disk_rotor [Hyp.RealAPI] (x : V 4) :
    diskFrame x *ᵥ vecT d (-rotor w (ESU.stereo.symm x).2) =
      vecT d (-cross3 w (Collar.tail x)) := by
  have h : diskCo x *ᵥ vecT d (-cross3 w (Collar.tail x)) =
      vecT d (-rotor w (ESU.stereo.symm x).2) := by
    rw [diskCo, Hyp.coframe_unstereo, Hyp.coframe, border, mulVec_neg, smul_mulVec, rotor_axes]
  rw [← h, mulVec_mulVec, diskFrame_diskCo, one_mulVec]

lemma tilt_vec (x : V 3) (v : V 4) :
    Collar.tilt d w x *ᵥ v = v + v 0 • vecT d (-cross3 w x) := by
  rw [← vecT_space v, vecT_zero, Collar.tilt, ← vecT_smul, ← vecT_add, ← put,
    Collar.block_mulVec, add_mul, one_mul, zero_dotProduct, add_zero, mul_comm d,
    one_mulVec, add_comm (_ • (-_)), put]
  rfl

lemma tilt_drift [Hyp.RealAPI] (x : V 4) :
    Collar.tilt d w (Collar.tail x) * diskFrame x =
      diskFrame x * (1 + drift d w (ESU.stereo.symm x).2) := by
  refine ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, tilt_vec, disk_time, add_mulVec, one_mulVec,
    drift_mulVec, mulVec_add, mulVec_smul, disk_rotor]

def shifted : Ray.Metric :=
  fun p => pull ESU.eta (1 + drift d w p.2)

lemma pull_shift [Hyp.RealAPI] [Hyp.API] (x : V 4) :
    pull (Collar.shift d w x) (diskFrame x) = shifted d w (ESU.stereo.symm x) := by
  change pull (pull (bg x) _) _ = pull ESU.eta _
  rw [DiskChart.pull_pull, tilt_drift, ← DiskChart.pull_pull, pull_bg]

lemma rotor_mirror (p : ESU) :
    ESU.mirrorO p *ᵥ rotor w p.2 = rotor w (ESU.mirror p).2 := by
  rw [rotor, rotor, mulVec_smul, ESU.mirrorO_eq, neg_mulVec, mulVec_sub,
    mulVec_mulVec, S3.rotate_transpose_mul, one_mulVec, neg_sub, ← S3.rotate_mirror]
  rfl

lemma drift_mirror (p : ESU) :
    drift d w (ESU.mirror p).2 * ESU.mirrorRot p = ESU.mirrorRot p * drift d w p.2 := by
  refine ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, drift_mulVec, drift_mulVec, mulVec_smul,
    ESU.mirrorRot_eq, ESU.spatialBlock_mulVec_vecT, mulVec_neg, rotor_mirror,
    ESU.spatialBlock_mulVec, vecT_zero]

lemma shifted_mirror : mirrorTensor (shifted d w) = shifted d w := by
  funext p
  rw [mirrorTensor, shifted, DiskChart.pull_pull, add_mul, drift_mirror, one_mul,
    ← mul_one_add,
    ← DiskChart.pull_pull, pull_mirror, shifted]

lemma cm_lift {f : Ray.Metric} {k : ℕ∞ω} (h : ContDiffAt ℝ k (lift f) (incl p)) :
    CmAt ESU k f p :=
  ((Ray.cm_incl p).postcomp h).congr_of_eventuallyEq (.of_forall fun _ =>
    (congrArg f (project_incl _)).symm)

lemma cm_shifted : Cm ESU ∞ (shifted d w) := by
  intro p
  apply DiskChart.cmAt_pull cmAt_const (cmAt_const.add ?_)
  exact cm_lift (cd_drift contDiffAt_const contDiffAt_const (cd_lift_incl (Ray.cm_incl p)).snd)

variable [Hyp.RealAPI] [Hyp.API]

lemma framed_shifted {p : ESU} (hp : p ∈ ESU.stereo.source) :
    framed (Collar.shift d w) p = shifted d w p := by
  rw [framed_eq hp, pull_shift, ESU.stereo.left_inv hp]

lemma both_shift : doubled (Collar.shift d w) = shifted d w := by
  funext p
  unfold doubled doubleAcross
  split_ifs with hp
  · exact framed_shifted d w (source hp)
  · rw [framed_shifted]
    · exact congrFun (shifted_mirror d w) p
    · exact source (by rw [ESU.z_mirror]; exact neg_nonneg.mpr (le_of_not_ge hp))

lemma even_shift : EvenDisk (Collar.shift d w) := by
  refine EvenDisk.of_cm (.of_contDiff ?_ ?_) ?_
  · have he : Collar.shift d w = unframed (shifted d w) := funext fun x => by
      rw [unframed, ← pull_shift, DiskChart.pull_pull, diskFrame_diskCo, DiskChart.pull_one]
    rw [he]
    exact cd_unframed (cm_shifted d w)
  · exact fun _ _ => pull_symm _ _ (isSymm_diagonal _)
  · rw [both_shift]
    exact (cm_shifted d w).of_le (by decide)

lemma cd_bg : ContDiff ℝ ∞ bg :=
  unframed_framed bg ▸ cd_unframed (frame_bg.symm ▸ cm_const)

lemma half_bg : HalfDisk bg :=
  .of_contDiff cd_bg (fun _ _ => isSymm_diagonal _)

public theorem doubled_tilt :
    doubled (Collar.shift d w) = empty + kinetic d w + centrifugal d w := by
  rw [both_shift]
  exact funext (kinetic_pair d w)

end

/-! ## Two estimate conversions

Frame-word estimates are convenient to use across half extension.
Here we convert

1. disk estimate → word estimate;
2. word estimate → lift estimate (on either side).

Both are pointwise in the patch coordinate. Uniformity in time
uses shift equivariance.
-/

open Panel

variable {n : ℕ} {A B : ℝ} {s : Sense} {f : Ray.Metric}

def North (p : ESU) : Prop := -0.6 ≤ ESU.z p

lemma North.source (hp : North p) : p ∈ ESU.stereo.source := by
  unfold North at hp
  rw [ESU.mem_stereo]
  linarith only [hp]

lemma north (hp : 0 ≤ ESU.z p) : North p := le_trans (by norm_num) hp

structure DiskCost (n : ℕ) (A : ℝ) : Prop where
  pos : 0 < A
  bound {p : ESU} (hp : North p) {g : Rep} {r : ℝ}
    (hg : JetOK n g (ESU.stereo p) r) :
    eNorm n (framed g) p ≤ A * r

def packer (x : V 4 × Mat 4 4) : Mat 4 4 := pull x.2 (diskFrame x.1)

lemma smooth_packer : Smooth packer where
  cd := by
    have h := (cd_diskFrame (k := ∞)).comp
      (contDiff_fst (F := Mat 4 4))
    exact (h.matrix_transpose.matrix_mul contDiff_snd).matrix_mul h
  shift x r y := by simp only [packer, diskFrame_shift]

lemma disk_cost (n : ℕ) : ∃ A, DiskCost n A := by
  obtain ⟨C,hC,hc⟩ := ESU.exists_compare_stereo n (Mat 4 4) (c := -0.6) (by norm_num)
  obtain ⟨P,hP,hp⟩ := patch_linear smooth_packer
    (by intros; simp only [packer, pull, Matrix.mul_smul, Matrix.smul_mul]) n .pos

  have hk : IsCompact {p : ESU | p.1 = 0 ∧ North p} :=
    (isCompact_singleton.prod isCompact_univ).of_isClosed_subset
      ((isClosed_eq continuous_fst continuous_const).inter
        (isClosed_le continuous_const (ESU.cm_z (k := ∞)).continuous))
      fun _ h => ⟨h.1,trivial⟩
  have hd : ContDiff ℝ n (incl ∘ ESU.stereo.symm) :=
    cm_flat_iff.mp (fun x => (Ray.cm_incl _).comp x (ESU.cd_stereo_symm _))
  obtain ⟨D,-,hD⟩ := JetOK.compact
    (hk.image_of_continuousOn (ESU.stereo.continuousOn.mono fun _ h => h.2.source))
    fun _ _ => hd.contDiffAt
  refine ⟨C * (jetFee n D * P), mul_pos hC (mul_pos (jetFee_pos ..) hP), ?_⟩
  suffices ∀ (p : ESU), p.1 = 0 → North p → ∀ {g : Rep} {r : ℝ},
      JetOK n g (ESU.stereo p) r →
      eNorm n (framed g) p ≤ C * (jetFee n D * P) * r by
    rintro ⟨t,q⟩ h g r
    rw [show (t,q) = ESU.shift t (0,q) by simp [ESU.shift], stereo_shift, ← eNorm_shift]
    simp only [framed_shift]
    exact fun hg => this (0,q) rfl h hg.shift

  intro p h0 h g r hg
  have h₁ : Here .pos (incl p) := ⟨ann_incl p, by rw [project_incl]; exact h⟩
  have h₂ : JetOK n (lift (patch packer .pos g)) (incl p) (P * r) :=
    hp h₁ (by rw [project_incl]; exact hg)
  have he : lift (patch packer .pos g) ∘ (incl ∘ ESU.stereo.symm) =
      framed g ∘ ESU.stereo.symm := funext fun x => by
    change patch _ _ _ (project (incl _)) = framed _ _
    rw [project_incl, framed_unstereo, patch]
    have e : coord .pos (ESU.stereo.symm x) = x := ESU.stereo.right_inv (target x)
    rw [e]
    rfl
  rw [mul_assoc, mul_assoc]
  refine (hc p h _ (cmAt_framed h.source hg.cd)).1.trans
    (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [← he]
  exact ((hD _ ⟨p,⟨h0,h⟩,rfl⟩).comp
    (by rw [Function.comp_apply, ESU.stereo.left_inv h.source]; exact h₂)).2

def face : Sense → Ray.Metric → Ray.Metric
  | .pos => id
  | .neg => mirrorTensor

def unpacker : Sense → V 4 × Mat 4 4 → Mat 4 4
  | .pos => Prod.snd
  | .neg => fun y => pull y.2 (ESU.mirrorRot (fromCoord .neg y.1))

lemma smooth_unpacker : Smooth (unpacker s) where
  cd := by
    cases s
    · exact contDiff_snd
    · have h := (cm_flat_iff.mp ((ESU.cm_mirrorRot (k := ∞)).comp (cd_from .neg))).comp
        (contDiff_fst (F := Mat 4 4))
      exact (h.matrix_transpose.matrix_mul contDiff_snd).matrix_mul h
  shift x r y := by
    cases s
    · rfl
    · simp only [unpacker, from_shift]; rfl

lemma face_eq (hp : Panel.flip s p ∈ ESU.stereo.source) :
    face s f p = patch (unpacker s) s (f ∘ ESU.stereo.symm) p := by
  rw [patch, Function.comp_apply, coord, Function.comp_apply, ESU.stereo.left_inv hp]
  cases s
  · rfl
  · change pull _ _ = pull _ (ESU.mirrorRot (fromCoord .neg (coord .neg p)))
    rw [from_coord hp]
    rfl

structure LiftCost (n : ℕ) (B : ℝ) : Prop where
  pos : 0 < B
  bound {s : Sense} {y : ℝ × V 4} (hy : Here s y) {f : Ray.Metric} {r : ℝ}
    (hc : CmAt ESU n f (Panel.flip s (project y)))
    (he : eNorm n f (Panel.flip s (project y)) ≤ r) :
    JetOK n (lift (face s f)) y (B * r)

variable {y : ℝ × V 4}

lemma cont (s : Sense) (hy : y.2 ≠ 0) : ContinuousAt (Panel.flip s ∘ project) y :=
  ((Panel.cd_flip (k := ∞) s _).comp y (cd_project hy)).continuousAt

lemma lift_cost (n : ℕ) : ∃ B, LiftCost n B := by
  obtain ⟨C,hC,h⟩ := ESU.exists_compare_stereo n (Mat 4 4) (c := -0.6) (by norm_num)
  choose D hD hd using fun s => patch_linear (smooth_unpacker (s := s))
    (by
      intros; cases s
      · rfl
      · simp only [unpacker,pull,Matrix.mul_smul,Matrix.smul_mul]) n s
  refine ⟨max (D .pos) (D .neg) * C, mul_pos ((hD .pos).trans_le (le_max_left ..)) hC, ?_⟩
  intro s y hy f r hc he
  have hm : D s ≤ max (D .pos) (D .neg) := by cases s <;> simp
  have hf : JetOK n (f ∘ ESU.stereo.symm) (coord s (project y)) (C * r) := by
    refine ⟨cmAt_flat_iff.mp ((show CmAt ESU n f _ from ?_).comp _ (ESU.cd_stereo_symm _)),
      (h _ hy.margin f hc).2.trans (mul_le_mul_of_nonneg_left he hC.le)⟩
    rwa [coord, Function.comp_apply, ESU.stereo.left_inv hy.source]
  rw [mul_assoc]
  exact ((hd s hy hf).congr (((cont s (ann_ne hy.ann)).eventually
    (ESU.stereo.open_source.eventually_mem hy.source)).mono fun _ hz => face_eq hz)).mono
    (mul_le_mul_of_nonneg_right hm hf.nonneg)

lemma piece (ha : DiskCost n A) (hb : LiftCost n B) (hy : Here s y)
    {r : ℝ} (hg : JetOK n g (coord s (project y)) r) :
    JetOK n (lift (face s (framed g))) y (B * A * r) := by
  rw [mul_assoc]
  exact hb.bound hy (cmAt_framed hy.source hg.cd) (ha.bound hy.margin hg)

lemma norm_piece (ha : DiskCost n A) (hb : LiftCost n B) {p : ESU}
    (hp : North (Panel.flip s p)) :
    ‖face s (framed g) p‖ ≤ B * A * ‖g (coord s p)‖ := by
  let u : Rep := fun _ => g (coord s p)
  have he : face s (framed g) p = face s (framed u) p := by
    have he : framed g (Panel.flip s p) = framed u (Panel.flip s p) := by
      rw [framed_eq hp.source, framed_eq hp.source]
      rfl
    cases s
    · exact he
    · exact congrArg (pull · (ESU.mirrorRot p)) he
  have hy : Here s (incl p) := ⟨ann_incl p, by rw [project_incl]; exact hp⟩
  rw [he]
  have h := (piece ha hb hy (g := u) (JetOK.const le_rfl)).norm
  change ‖face _ _ (project _)‖ ≤ _ at h
  rwa [project_incl] at h

lemma norm_double (ha : DiskCost n A) (hb : LiftCost n B) :
    ‖doubled g p‖ ≤ B * A * ‖g (foldDisk p)‖ := by
  rw [doubled,doubleAcross,foldDisk]
  split_ifs with hp
  · exact norm_piece ha hb (s := .pos) (north hp)
  · exact norm_piece ha hb (s := .neg) (north (by
      change 0 ≤ ESU.z (ESU.mirror _)
      rw [ESU.z_mirror]; linarith only [hp]))

lemma double_face (hg : EvenDisk g) (hp : 0 ≤ ESU.z (Panel.flip s p)) :
    doubled g p = face s (framed g) p := by
  cases s
  · exact doubled_pos hp
  · change 0 ≤ ESU.z (ESU.mirror _) at hp
    rw [← hg.mirror p, doubled_pos hp]; rfl

lemma ord : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma disk_cd (hg : HalfDisk g) (hx : x ∈ tube) : ContDiffAt ℝ n g x :=
  (hg.cd hx).of_le ord

lemma jet_double (ha : DiskCost n A) (hb : LiftCost n B) (hn : n ≤ 2) (hg : EvenDisk g)
    (hy : rad y.2 ∈ Icc (1/2) 2) :
    jnorm n (lift (doubled g)) y ≤ B * A * jnorm n g (foldDisk (project y)) := by
  obtain ⟨s,hs⟩ := some_side (project y)
  rw [← coord_eq_fold hs]
  exact ((piece ha hb (here hy hs)
    (.self (disk_cd hg.toHalfDisk (stereo_mem hs)))).on
    (uniqueDiff_faceSide s) ((face_mem (ann_ne hy)).mpr hs)
    ((hg.lift.cd _ (ann_ne hy)).of_le (by exact_mod_cast hn))
    (fun _ hz => double_face hg ((face_mem hz.2).mp hz))).2

/-! ## Side extensions -/

lemma radius_nonneg {r : ℝ} (hr : ∀ x ∈ tube, jnorm n g x ≤ r) : 0 ≤ r :=
  (jnorm_nonneg ..).trans (hr _ (foldDisk_mem (Classical.ofNonempty : ESU)))

section Half

variable [HalfTheory]

lemma develop_cm (hg : HalfDisk g) : Cm ESU ∞ (develop g) :=
  fun p => (halfExtension (lt_add_one p.1)).cmAt le_rfl (fun _ h => hg.cmAt h.2)
    p ⟨le_rfl,(lt_add_one _).le⟩

lemma develop_word (ha : DiskCost n A) (hg : HalfDisk g)
    {r : ℝ} (hr : ∀ x ∈ tube, jnorm n g x ≤ r) (p : ESU) :
    eNorm n (develop g) p ≤ extCost n * (A*r) := by
  have hr0 := radius_nonneg hr
  have hd : DSup n (framed g) (iSlab (Icc p.1 (p.1+1))) (A*r) := by
    intro w hw x hx
    have h := stereo_mem hx.2
    exact frNorm_le_iff.mp (ha.bound (north hx.2) ⟨disk_cd hg h, hr _ h⟩) w hw
  rw [eNorm, frNorm_le_iff]
  exact fun w hw => (halfExtension (lt_add_one p.1)).dSup_le
    (fun _ h => (hg.cmAt h.2).of_le ord) (mul_nonneg ha.pos.le hr0) hd w hw p
    ⟨le_rfl,(lt_add_one _).le⟩

omit [HalfTheory] in
lemma develop_far (hp : ESU.z (Panel.flip s p) < -0.6) :
    face s (develop g) p = 0 := by
  have h : develop g (Panel.flip s p) = 0 := halfExt_far (hp.trans (by norm_num))
  cases s
  · exact h
  · change pull (develop g (Panel.flip .neg p)) _ = _
    rw [h,pull,mul_zero,zero_mul]

lemma develop_jet (ha : DiskCost n A) (hb : LiftCost n B) (hg : HalfDisk g)
    {r : ℝ} (hr : ∀ x ∈ tube, jnorm n g x ≤ r) (hy : rad y.2 ∈ Icc (1/2) 2) (s : Sense) :
    jnorm n (lift (face s (develop g))) y ≤ B * (extCost n * A) * r := by
  rw [mul_assoc, mul_assoc (extCost _)]
  have hm := develop_word ha hg hr (Panel.flip s (project y))
  rcases le_or_gt (-0.6) (ESU.z (Panel.flip s (project y))) with hz|hz
  · exact (hb.bound ⟨hy,hz⟩ ((develop_cm hg _).of_le ord) hm).2
  · have hc := (ESU.cm_z (k := ∞) _).continuousAt.comp (cont s (ann_ne hy))
    have he : lift (face s (develop g)) =ᶠ[𝓝 y] 0 :=
      (hc.eventually (gt_mem_nhds hz)).mono fun _ h => develop_far h
    rw [jnorm_congr he, jnorm_zero_fun]
    exact mul_nonneg hb.pos.le (frNorm_nonneg.trans hm)

end Half

/-! ## South-patched metrics -/

section

variable [Hyp.RealAPI] [Hyp.API]

def South (g : Rep) : Prop :=
  ∀ x, defZ x ≤ -0.4 → g x = bg x

lemma South.frame (h : South g) (hp : ESU.z p < -0.6) :
    framed g =ᶠ[𝓝 p] empty := by
  rw [← frame_bg]
  apply (((ESU.cm_z (k := ∞) _).continuousAt).eventually (gt_mem_nhds hp)).mono
  intro q hq
  by_cases hsrc : q ∈ ESU.stereo.source
  · rw [framed_eq hsrc, framed_eq hsrc, h]
    rw [z_stereo hsrc]
    exact le_trans (le_of_lt hq) (by norm_num)
  · rw [off hsrc, off hsrc]

lemma South.cm (h : South g) (hc : ContDiff ℝ ∞ g) :
    Cm ESU ∞ (framed g) := by
  intro p
  rcases le_or_gt (-0.6) (ESU.z p) with hp|hp
  · exact cmAt_framed (North.source hp) hc.contDiffAt
  · exact cmAt_const.congr_of_eventuallyEq (h.frame hp)

lemma frame_sub (hp : North p) :
    framed g - empty =ᶠ[𝓝 p] framed (g-bg) := by
  rw [← frame_bg]
  exact (ESU.stereo.open_source.eventually_mem hp.source).mono fun q hq => by
    rw [Pi.sub_apply, framed_eq hq, framed_eq hq, framed_eq hq, Pi.sub_apply]
    simp only [pull,mul_sub,sub_mul]

lemma South.cost (h : South g) (hc : ContDiff ℝ ∞ g) (ha : DiskCost n A)
    {r : ℝ} (hr : ∀ x, jnorm n (g - bg) x ≤ r) (p : ESU) :
    eNorm n (framed g - empty) p ≤ A * r := by
  rcases le_or_gt (-0.6) (ESU.z p) with hp|hp
  · rw [eNorm, frNorm_congr (frame_sub hp)]
    exact ha.bound hp ⟨(hc.sub cd_bg).contDiffAt.of_le ord, hr _⟩
  · have he : framed g - empty =ᶠ[𝓝 p] 0 := (h.frame hp).mono fun _ => sub_eq_zero.mpr
    rw [eNorm, frNorm_congr he, frNorm_zero_fun]
    exact mul_nonneg ha.pos.le ((jnorm_nonneg ..).trans (hr 0))

lemma nice : ∃ δ : ℝ, 0 < δ ∧ ∀ g : Rep, ContDiff ℝ ∞ g → (∀ x, (g x).IsSymm) →
    (∀ x, pull (g (Yard.flip x)) (-eta 4) = g x) → South g →
    (∀ x, ‖g x - bg x‖ ≤ δ) → Yard.Nice g := by
  have hs : Sliced ESU.eta := by
    have he : ESU.eta = eta 4 :=
      congrArg diagonal (funext fun i => by fin_cases i <;> rfl)
    rw [he]
    exact sliced_eta _
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs.eventually_symm
  obtain ⟨A,hA⟩ := disk_cost 0
  refine ⟨r/A, div_pos hr hA.pos, fun g hc hy hf h hδ => ?_⟩
  have hs' (p) : Sliced (framed g p) := by
    apply hr'
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have h₁ (x) : jnorm 0 (g - bg) x ≤ r/A := (jnorm_zero ..).trans_le (hδ x)
      have h₂ := h.cost hc hA h₁ p
      rwa [eNorm, frNorm_zero, mul_div_cancel₀ _ hA.pos.ne'] at h₂
    · by_cases hp : p ∈ ESU.stereo.source
      · rw [framed_eq hp]; exact pull_symm _ _ (hy _)
      · rw [off hp]; exact hs.isSymm
  refine ⟨hc, ?_, h, hf, h.cm hc, hs', fun p => inversion p (hf _)⟩
  rw [← unframed_framed g]
  intro x
  refine (hs' _).pull_of_zero (det_ne_zero_of_left_inverse (diskFrame_diskCo x)) ?_
  intro v hv
  rwa [← disk_time x (_ *ᵥ v), mulVec_mulVec, diskFrame_diskCo, one_mulVec]

end

lemma bounds [Hyp.RealAPI] [Hyp.API] [HalfTheory] (n : ℕ) : ∃ C, DoubleBounds n C := by
  obtain ⟨A,ha⟩ := disk_cost n
  obtain ⟨B,hb⟩ := lift_cost n
  let C := max (B * A) (max (B * (extCost n * A)) A)
  have h₁ : B * A ≤ C := le_max_left ..
  have h₂ : B * (extCost n * A) ≤ C := le_max_of_le_right (le_max_left ..)
  have h₃ : A ≤ C := le_max_of_le_right (le_max_right ..)
  refine ⟨C, ha.pos.trans_le h₃, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => (norm_double ha hb).trans
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  · exact fun hn _ hg _ hx => (jet_double ha hb hn hg hx).trans
      (mul_le_mul_of_nonneg_right h₁ (jnorm_nonneg ..))
  · intro g hg r hr x hx
    have h := mul_le_mul_of_nonneg_right h₂ (radius_nonneg hr)
    exact ⟨(develop_jet ha hb hg hr hx .pos).trans h, (develop_jet ha hb hg hr hx .neg).trans h⟩
  · intro g hg r hr is hi p
    exact (frNorm_le_iff.mp (South.cost hg.south hg.smooth ha hr p) is hi).trans
      (mul_le_mul_of_nonneg_right h₃ ((jnorm_nonneg ..).trans (hr 0)))

/-! ## Glueing across a wall with flat jet -/

namespace Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def join (z : E → ℝ) (f g : E → F) (x : E) :=
  if 0 ≤ z x then f x else g x

/-- Hypothesis at a point, including both sides at a wall. -/
structure Compatible (n : ℕ) (z : E → ℝ) (f g : E → F) (x : E) : Prop where
  cont : ContinuousAt z x
  pos : 0 ≤ z x → ContDiffAt ℝ n f x
  neg : z x ≤ 0 → ContDiffAt ℝ n g x
  flat : z x = 0 → JetOK n f x 0 ∧ JetOK n g x 0

variable {z : E → ℝ} {f g : E → F} {x : E}

namespace Compatible

lemma deriv (h : Compatible (n+1) z f g x) :
    Compatible n z (fderiv ℝ f) (fderiv ℝ g) x :=
  ⟨h.cont, fun hp => (h.pos hp).fderiv_right (by simp),
    fun hp => (h.neg hp).fderiv_right (by simp),
    fun hp => ⟨(h.flat hp).1.derivJet,(h.flat hp).2.derivJet⟩⟩

lemma right (h : Compatible n z f g x) (hp : 0 < z x) :
    join z f g =ᶠ[𝓝 x] f :=
  (h.cont.eventually (lt_mem_nhds hp)).mono fun _ hz => ite_eq_left hz.le

lemma left (h : Compatible n z f g x) (hp : z x < 0) :
    join z f g =ᶠ[𝓝 x] g :=
  (h.cont.eventually (gt_mem_nhds hp)).mono fun _ hz => ite_eq_right hz.not_ge

lemma eq (h : Compatible n z f g x) (hp : z x = 0) : f x = g x := by
  rw [norm_le_zero_iff.mp (h.flat hp).1.norm, norm_le_zero_iff.mp (h.flat hp).2.norm]

lemma continuous (h : Compatible n z f g x) : ContinuousAt (join z f g) x := by
  rcases lt_trichotomy (z x) 0 with hp|hp|hp
  · exact (h.neg hp.le).continuousAt.congr (h.left hp).symm
  · unfold ContinuousAt
    rw [join, ite_eq_left hp.ge]
    have hg := (h.neg hp.le).continuousAt.tendsto
    rw [← h.eq hp] at hg
    exact (h.pos hp.ge).continuousAt.continuousWithinAt.tendsto.if
      (hg.mono_left inf_le_left)
  · exact (h.pos hp.le).continuousAt.congr (h.right hp).symm

lemma has (h : Compatible (n+1) z f g x) :
    HasFDerivAt (join z f g) (join z (fderiv ℝ f) (fderiv ℝ g) x) x := by
  have hf hp := ((h.pos hp).differentiableAt (by simp)).hasFDerivAt
  have hg hp := ((h.neg hp).differentiableAt (by simp)).hasFDerivAt
  rw [join]
  rcases lt_trichotomy (z x) 0 with hp|hp|hp
  · rw [ite_eq_right hp.not_ge]
    exact (hg hp.le).congr_of_eventuallyEq (h.left hp)
  · rw [ite_eq_left hp.ge, ← hasFDerivWithinAt_univ, ← union_compl_self {y | 0 ≤ z y}]
    refine ((hf hp.ge).hasFDerivWithinAt.congr (fun _ hz => ite_eq_left hz) (ite_eq_left hp.ge)).union ?_
    rw [h.deriv.eq hp]
    exact (hg hp.le).hasFDerivWithinAt.congr (fun _ hz => ite_eq_right hz)
      ((ite_eq_left hp.ge).trans (h.eq hp))
  · rw [ite_eq_left hp.le]
    exact (hf hp.le).congr_of_eventuallyEq (h.right hp)

end Compatible

lemma cd (h : ∀ᶠ y in 𝓝 x, Compatible n z f g y) :
    ContDiffAt ℝ n (join z f g) x := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    obtain ⟨s,hs,h⟩ := h.exists_mem
    exact ⟨s,hs,fun _ hy => (h _ hy).continuous.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨_,(h.mono fun _ h => h.has).exists_mem,ih (h.mono fun _ h => h.deriv)⟩

end Glue

lemma of_flat (hg : HalfDisk g) (he : ∀ x, defZ x = 0 → jnorm 2 g x = 0) :
    EvenDisk g := by
  obtain ⟨A,ha⟩ := disk_cost 2
  obtain ⟨B,hb⟩ := lift_cost 2
  let F (s : Sense) := lift (face s (framed g))
  refine EvenDisk.of_cm hg fun p => cm_lift ?_
  change ContDiffAt ℝ (↑(2:ℕ)) (Glue.join (ESU.z ∘ project) (F .pos) (F .neg)) (incl p)
  have hr : rad (incl p).2 = 1 := rad_eq_one.mpr p.2.2
  refine Glue.cd (((continuous_rad.comp continuous_snd).continuousAt.eventually
    (Icc_mem_nhds (a := (1/2:ℝ)) (b := 2) ?_ ?_)).mono fun y hy => ?_)
  · rw [Function.comp_apply, hr]; norm_num
  · rw [Function.comp_apply, hr]; norm_num
  · have h (s) (hz : 0 ≤ ESU.z (Panel.flip s (project y))) :=
      piece ha hb (here hy hz) (JetOK.self (disk_cd hg (stereo_mem hz)))
    have hf (s) (hz : ESU.z (Panel.flip s (project y)) = 0) : JetOK 2 (F s) y 0 := by
      have hw : defZ (coord s (project y)) = 0 := (z_stereo (source hz.ge)).trans hz
      have := h s hz.ge
      rwa [he _ hw, mul_zero] at this
    have hn : ESU.z (Panel.flip .neg (project y)) = -ESU.z (project y) :=
      ESU.z_mirror _
    exact ⟨(cd_lift (ESU.cm_z (k := ∞) _) (ann_ne hy)).continuousAt,
      fun hz => (h .pos hz).cd,
      fun hz => (h .neg (hn.symm ▸ neg_nonneg.mpr hz)).cd,
      fun hz => ⟨hf .pos hz, hf .neg (hn.trans (neg_eq_zero.mpr hz))⟩⟩

/-! ## The quiet case -/

variable [Collar.Theory]

lemma vanishing {f : V 4 → ℝ} (hf : FG.Order n f x) (hx : defZ x = 0)
    (l : List (Fin 4)) (hl : l.length < n) :
    pds l f x = 0 := by
  induction l using List.reverseRecOn generalizing f n with
  | nil => exact hf.eq_zero hx hl
  | append_singleton l i ih =>
    rw [List.length_append, List.length_singleton] at hl
    obtain _|n := n
    · exact False.elim ((Nat.not_lt_zero _) hl)
    rw [pds_append, show pds [i] f = Cal.D i f from funext fun y => (Cal.D_real i f y).symm]
    exact ih (hf.diff i) (Nat.lt_of_succ_lt_succ hl)

lemma quiet_flat (hg : HalfDisk g) (hq : ∀ t w, w ⬝ᵥ w = 1 → FG.Quiet g t w)
    (x : V 4) (hx : defZ x = 0) :
    jnorm 2 g x = 0 := by
  have ht := tube_iff.mpr hx.ge
  have ho : FG.OrderM 3 g x := by
    rw [← Collar.put_tail x]
    exact (FG.Here.of_forall hq).order_quiet (by rw [Collar.put_tail]; exact hg.smooth x ht)
  refine le_antisymm (jnorm_le_iff.mpr fun i hi =>
    (norm_iteratedFDeriv_le_of_pds (M := 0) (disk_cd hg ht) ?_).trans_eq (mul_zero _))
    (jnorm_nonneg ..)
  rintro l rfl
  rw [norm_le_zero_iff]
  ext a b
  exact (pds_clm_comp (l := l) (entryLinearMap ℝ ℝ a b).toContinuousLinearMap
    (disk_cd hg ht)).symm.trans
    (vanishing (ho a b) hx l (Nat.lt_succ_of_le hi))

end DoubleAux

open DoubleAux

public theorem makeDoubleTheory [Hyp.RealAPI] [Hyp.API] [Collar.Theory] [HalfTheory] :
    DoubleTheory where
  diskFrame_time := disk_time
  framed_bg := frame_bg
  doubled_bg := both_bg
  half_bg := DoubleAux.half_bg
  framed_inversion := inversion
  yard_nice := nice
  of_flat := of_flat
  quiet_flat := quiet_flat
  even_tilt d w := even_shift d w
  develop_cm := develop_cm
  bounds := bounds

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.makeDoubleTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
