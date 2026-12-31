module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPortControlNode
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Node geometry

Proofs for `Node.Theory`, transition between sky charts, and
`mixed_detect`, the link between mixed derivatives and PBH sky tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Node

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set _root_.Matrix
open scoped FastInstances
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

variable {g : Bichar.Met} {a : Node}

/-! ## Spatial frame -/

variable {G : Mat 4 4}

public lemma base_det (h : Sliced G) : (base G).det ≠ 0 :=
  mat_inv_det_ne (det_cholesky_pos h.sliceMetric_posDef).ne'

public lemma base_pull (h : Sliced G) : pull (sliceMetric G) (base G) = 1 := by
  have eq : pull 1 (cholesky (sliceMetric G)) = sliceMetric G := by
    simpa only [pull, mul_one, one_mul] using cholesky_spec h.sliceMetric_posDef
  rw [← eq]
  exact pull_pull_inv 1 (det_cholesky_pos h.sliceMetric_posDef).ne'

public lemma cd_base (h : Sliced G) : ContDiffAt ℝ ∞ base G :=
  ((contDiffAt_cholesky h.sliceMetric_posDef).comp G contDiffAt_id.sliceMetric).matrix_inv
    (det_cholesky_pos h.sliceMetric_posDef).ne'

namespace Good

variable (h : a.Good g)
include h

public lemma sliced : Sliced (g a.event) := h.smooth.self_of_nhds.2

lemma cd_base_event : ContDiffAt ℝ ∞ (fun b : Node => base (g b.event)) a :=
  (cd_base h.sliced).comp (f := g ∘ event) a (h.smooth.self_of_nhds.1.comp a contDiffAt_fst)

public lemma dir_ne : -((base (g a.event))ᵀ *ᵥ a.p) ≠ 0 :=
  neg_ne_zero.mpr <| mulVec_ne_zero
    (mulVec_injective_iff_det_ne.mpr <| by rw [det_transpose]; exact base_det h.sliced) h.p_ne

public lemma rad_pole : rad (a.pole g) = 1 := rad_dir h.dir_ne

public lemma cd_pole : ContDiffAt ℝ ∞ (pole g) a :=
  (contDiffAt_dir h.dir_ne).comp a
    ((h.cd_base_event.matrix_transpose.matrix_mulVec contDiffAt_snd.fst).neg)

lemma cd_reference : ContDiffAt ℝ ∞ (reference g) a :=
  contDiffAt_snd.snd.sub ((h.cd_pole.dotProduct contDiffAt_snd.snd).smul h.cd_pole)

lemma nearby : ∀ᶠ b in 𝓝 a, b.Good g := by
  have pc : ContinuousAt p a := continuousAt_snd.fst
  filter_upwards [pc.eventually_ne h.p_ne, h.cd_reference.continuousAt.eventually_ne h.reference_ne,
    continuousAt_fst.eventually h.smooth.eventually_nhds] with b hp hr hm
  exact ⟨⟨hp, hr⟩, hm⟩

omit h in
public lemma rot_orth_aux (d e : V 3) (hd : d ⬝ᵥ d = 1) (he : e ⬝ᵥ e = 1) (hp : d ⬝ᵥ e = 0) :
    let R := Matrix.of ![e, d ⨯₃ e, d]
    R * Rᵀ = 1 := by
  intro R
  ext i j
  change R i ⬝ᵥ R j = _
  have hp' : e ⬝ᵥ d = 0 := (dotProduct_comm ..).trans hp
  fin_cases i <;> fin_cases j
  · exact he
  · exact dot_cross_self ..
  · exact hp'
  · exact (dotProduct_comm ..).trans (dot_cross_self ..)
  · change d ⨯₃ e ⬝ᵥ d ⨯₃ e = 1
    rw [cross_dot_cross, hd, he, hp, one_mul, zero_mul, sub_zero]
  · exact (dotProduct_comm ..).trans (dot_self_cross ..)
  · exact hp
  · exact dot_self_cross ..
  · exact hd

public lemma rot_orth : (a.rot g)ᵀ * a.rot g = 1 := by
  have hd := rad_eq_one.mp h.rad_pole
  refine rot_orth_aux _ _ hd (rad_eq_one.mp (rad_dir h.reference_ne)) ?_
  rw [dir, dotProduct_smul, reference, dotProduct_sub, dotProduct_smul, hd, smul_eq_mul _ 1, mul_one,
    sub_self, smul_zero]

public lemma cd_rot : ContDiffAt ℝ ∞ (rot g) a := by
  let d := pole g
  let e := dir ∘ reference g
  have hd : ContDiffAt ℝ ∞ d a := h.cd_pole
  have he : ContDiffAt ℝ ∞ e a := (contDiffAt_dir h.reference_ne).comp a h.cd_reference
  have hm : ContDiffAt ℝ ∞ (fun b => d b ⨯₃ e b) a :=
    (isBoundedBilinearMap_of_linear crossProduct).contDiffAt_comp
      (B := fun x y : V 3 => x ⨯₃ y) hd he
  apply contDiffAt_matrix.mpr
  intro i j
  fin_cases j
  · exact contDiffAt_pi.mp he i
  · exact contDiffAt_pi.mp hm i
  · exact contDiffAt_pi.mp hd i

end Good

public lemma rot_top : a.rot g *ᵥ skyDir 0 = a.pole g := by
  have e : skyDir 0 = Pi.single 2 1 := by
    rw [skyDir, rad_zero, sq, mul_zero, sub_zero, Real.sqrt_one]
    funext i
    fin_cases i <;> rfl
  rw [e, mulVec_single_one]
  rfl

@[elab_without_expected_type]
lemma chain {E F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : E → F} {g : F → H}
    (x : E) {y : F} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g y) (e : f x = y) :
    ContDiffAt ℝ ∞ (fun w => g (f w)) x :=
  (e.symm ▸ hg : ContDiffAt ℝ ∞ g (f x)).comp x hf

/-! ## Axis flow -/

set_option genSizeOf false
set_option genInjectivity false

variable {t : ℝ}

/-- Basic inputs at one axis point. -/
public structure Basic (g : Bichar.Met) (a : Node) (t : ℝ) : Prop where
  good : a.Good g
  smooth : ContDiffAt ℝ ∞ g (a.center g t)
  sliced : Sliced (g (a.center g t))
  cd_center : ContDiffAt ℝ ∞ (fun b : Node × ℝ => b.1.center g b.2) (a, t)
  velocity : HasDerivAt (a.center g) (sliceNormal (g (a.center g t))) t

lemma smaller {P : Node × ℝ → Prop} (h : ∀ᶠ b in 𝓝 (a, 0), P b) :
    ∀ᶠ b in 𝓝 (a, 0), ∀ t : ℝ, |t| ≤ |b.2| → P (b.1, t) := by
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp h
  refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun b hb t ht => he (lt_of_le_of_lt ?_ hb)⟩
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_le_max le_rfl (by simpa only [Real.dist_eq, sub_zero] using ht)

lemma Good.basic (h : a.Good g) :
    ∀ᶠ b : Node × ℝ in 𝓝 (a, 0), Basic g b.1 b.2 := by
  let v := fun z : ℝ × V 4 => sliceNormal (g z.2)
  have dv (t : ℝ) (x : V 4) (hx : ContDiffAt ℝ ∞ g x ∧ Sliced (g x)) :
      ContDiffAt ℝ ∞ v (t, x) :=
    chain (t, x) contDiffAt_snd (hx.1.sliceNormal hx.2) rfl
  have o := odeC_good v
  let I := fun b : Node × ℝ => ((0 : ℝ), b.1.event, b.2)
  have cdI : ContDiff ℝ ∞ I :=
    contDiff_const.prodMk (contDiff_fst.fst.prodMk contDiff_snd)
  have lives : I (a, 0) ∈ (odeC v).flowSet :=
    o.lives_refl ((dv 0 _ h.smooth.self_of_nhds).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by decide))
  have c : Tendsto (fun b : Node × ℝ => b.1.center g b.2) (𝓝 (a, 0)) (𝓝 a.event) := by
    rw [show a.event = (odeC v).flowMap (I (a, 0)) from (center_zero g a).symm]
    exact (o.continuousAt_flowMap lives).comp cdI.continuous.continuousAt
  filter_upwards [continuousAt_fst.eventually h.nearby, smaller (c.eventually h.smooth),
    cdI.continuous.continuousAt.eventually (o.isOpen_flowSet.mem_nhds lives)] with b hb hs hl
  refine ⟨hb, (hs _ le_rfl).1, (hs _ le_rfl).2, ?_, o.hasDerivAt hl⟩
  have cd : ContDiffAt ℝ ∞ (odeC v).flowMap (I b) :=
    o.contDiffAt_flowMap hl (by decide) (by decide) fun t ht =>
      dv _ _ (hs t <| by simpa only [sub_zero] using abs_sub_left_of_mem_uIcc ht)
  exact chain b cdI.contDiffAt cd rfl

/-! ## Time inversion -/

def clock (g : Bichar.Met) (b : Node × ℝ) := (b.1, b.1.stamp g b.2)

namespace Basic

variable (h : Basic g a t)
include h

public lemma stamp_pos : 0 < deriv (a.stamp g) t := by
  unfold stamp
  rw [(hasDerivAt_pi.mp h.velocity 0).deriv, h.sliced.sliceNormal_zero]
  exact inv_pos.mpr h.sliced.lapse_pos

lemma cd_stamp : ContDiffAt ℝ ∞ (fun b : Node × ℝ => b.1.stamp g b.2) (a, t) :=
  contDiffAt_pi.mp h.cd_center 0

lemma cd_clock : ContDiffAt ℝ ∞ (clock g) (a, t) :=
  contDiffAt_fst.prodMk h.cd_stamp

lemma clock_deriv :
    ∃ e : (Node × ℝ) ≃L[ℝ] (Node × ℝ), HasFDerivAt (clock g) (e : _ →L[ℝ] _) (a, t) := by
  let A := fderiv ℝ (fun b : Node × ℝ => b.1.stamp g b.2) (a, t)
  have d : HasFDerivAt _ A _ := (h.cd_stamp.differentiableAt (by decide)).hasFDerivAt
  have e : deriv (a.stamp g) t = A (0, 1) :=
    (d.comp_hasDerivAt (f := fun s => (a, s)) t
      ((hasDerivAt_const t a).prodMk (hasDerivAt_id t))).deriv
  let L := (ContinuousLinearMap.fst ℝ Node ℝ).prod A
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨x, s⟩ he
    have hx : x = 0 := congrArg Prod.fst he
    subst x
    have hs : A (0, s) = 0 := congrArg Prod.snd he
    rw [show (0, s) = s • ((0 : Node), (1 : ℝ)) by simp, map_smul, ← e, smul_eq_mul] at hs
    exact Prod.ext rfl ((mul_eq_zero.mp hs).resolve_right h.stamp_pos.ne')
  exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap inj).toContinuousLinearEquiv,
    hasFDerivAt_fst.prodMk d⟩

end Basic

lemma Basic.clock_local (h : Basic g a t) :
    ∃ e : OpenPartialHomeomorph (Node × ℝ) (Node × ℝ),
      (e : _ → _) = clock g ∧ (a, t) ∈ e.source := by
  obtain ⟨L, hL⟩ := h.clock_deriv
  exact ⟨_, rfl, h.cd_clock.mem_toOpenPartialHomeomorph_source hL (by decide)⟩

lemma Good.proper_stamp_joint (h : a.Good g) :
    ∀ᶠ b : Node × ℝ in 𝓝 (a, 0), b.1.proper g (b.1.stamp g b.2) = b.2 := by
  obtain ⟨e, he, hs⟩ := h.basic.self_of_nhds.clock_local
  filter_upwards [smaller (e.open_source.mem_nhds hs)] with b hb
  have uniq u (hu : b.1.stamp g u = b.1.stamp g b.2) (hle : |u| ≤ |b.2|) : u = b.2 := by
    apply congrArg Prod.snd (e.injOn (hb _ hle) (hb _ le_rfl) ?_)
    rw [he]
    exact Prod.ext rfl hu
  let P v := b.1.stamp g v = b.1.stamp g b.2
  have m u (hu : P u) : |b.2| ≤ |u| :=
    le_of_not_gt fun hl => hl.ne (congrArg (|·|) (uniq u hu hl.le))
  have hp := Classical.epsilon_spec (p := fun v => P v ∧ ∀ u, P u → |v| ≤ |u|) ⟨b.2, rfl, m⟩
  exact uniq _ hp.1 (hp.2 b.2 rfl)

public structure Zone (g : Bichar.Met) (a : Node) (t : ℝ) : Prop where
  patch : ∀ᶠ b : Node × ℝ in 𝓝 (a, t), Basic g b.1 b.2 ∧ b.1.proper g (b.1.stamp g b.2) = b.2

lemma Good.zone (h : a.Good g) : ∀ᶠ b : Node × ℝ in 𝓝 (a, 0), Zone g b.1 b.2 :=
  ((h.basic.and h.proper_stamp_joint).eventually_nhds).mono fun _ hb => ⟨hb⟩

namespace Zone

variable (h : Zone g a t)
include h

lemma basic : Basic g a t := h.patch.self_of_nhds.1

lemma proper_stamp : a.proper g (a.stamp g t) = t := h.patch.self_of_nhds.2

lemma cd_proper : ContDiffAt ℝ ∞ (fun b : Node × ℝ => b.1.proper g b.2) (clock g (a, t)) := by
  obtain ⟨e, he, hs⟩ := h.basic.clock_local
  obtain ⟨L, hL⟩ := h.basic.clock_deriv
  rw [← he]
  apply ContDiffAt.congr_of_eventuallyEq
    (e.contDiffAt_symm (f₀' := L) (e.map_source hs) ?_ ?_).snd
  · rw [← e.map_nhds_eq hs]
    apply eventually_map.mpr
    filter_upwards [h.patch, e.open_source.mem_nhds hs] with b hb hb'
    rw [e.left_inv hb', he]
    exact hb.2
  · rw [e.left_inv hs, he]; exact hL
  · rw [e.left_inv hs, he]; exact h.basic.cd_clock

end Zone

/-! ## Smoothness -/

namespace Basic

variable (h : Basic g a t)
include h

lemma mat_pull : pull (sliceMetric (g (a.center g t))) (a.mat g t) = 1 := by
  rw [mat, pull_mul, base_pull h.sliced]
  simpa only [pull, mul_one, one_mul] using h.good.rot_orth

lemma mat_det : (a.mat g t).det ≠ 0 := by
  have e := congrArg det h.mat_pull
  rw [det_one] at e
  exact (pull_det_ne_iff.mp (ne_zero_of_eq_one e)).2

lemma cd_mat : ContDiffAt ℝ ∞ (fun b : Node × ℝ => b.1.mat g b.2) (a, t) :=
  (chain _ (chain (a, t) h.cd_center h.smooth rfl) (cd_base h.sliced) rfl).matrix_mul
    (chain (a, t) contDiffAt_fst h.good.cd_rot rfl)

lemma cd_place (x : V 3) :
    ContDiffAt ℝ ∞ (fun b : Node × V 4 => b.1.place g b.2) (a, tx t x) := by
  have p : ContDiffAt ℝ ∞ (fun b : Node × V 4 => (b.1, b.2 0)) (a, tx t x) :=
    contDiffAt_fst.prodMk (contDiffAt_pi.mp contDiffAt_snd 0)
  exact (chain _ p h.cd_center rfl).add
    (contDiffAt_const.tx ((chain _ p h.cd_mat rfl).matrix_mulVec contDiffAt_snd.sp))

lemma d_place (x : V 3) : DifferentiableAt ℝ (a.place g) (tx t x) :=
  (chain (tx t x) (contDiffAt_const.prodMk contDiffAt_id) (h.cd_place x) rfl).differentiableAt
    (by decide)

lemma cd_momentum (d : V 3) :
    ContDiffAt ℝ ∞ (fun b : Node × ℝ × V 3 => b.1.momentum g b.2.1 b.2.2) (a, t, d) :=
  let hinv := chain (a, t, d) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
    (h.cd_mat.matrix_inv h.mat_det) rfl
  (hinv.matrix_transpose.matrix_mulVec contDiffAt_snd.snd).neg

lemma cd_spot {w : V 2} (hw : rad w < 1) :
    ContDiffAt ℝ ∞ (fun b : Node × ℝ × V 2 => b.1.spot g b.2) (a, t, w) :=
  (chain (a, t, w) (contDiffAt_fst.prodMk contDiffAt_snd.fst) h.cd_center rfl).prodMk
    (chain (a, t, w) (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
      (chain _ contDiffAt_snd.snd (cd_skyDir hw) rfl))) (h.cd_momentum _) rfl)

lemma cd_frame : ContDiffAt ℝ ∞ (fun b : Node × ℝ => b.1.frame g b.2) (a, t) := by
  have cd : ContDiffAt ℝ ∞ (fun b : Node × ℝ => fderiv ℝ (b.1.place g) (tx b.2 0)) (a, t) :=
    ContDiffAt.fderiv (g := fun b : Node × ℝ => tx b.2 0) (f := fun b => b.1.place g)
      (chain ((a, t), tx t 0) (contDiffAt_fst.fst.prodMk contDiffAt_snd) (h.cd_place _) rfl)
      (contDiffAt_snd.tx contDiffAt_const) (by decide)
  exact contDiffAt_matrix.mpr fun i j =>
    contDiffAt_pi.mp (cd.clm_apply (contDiffAt_const (c := Pi.single j 1))) i

end Basic

/-! ## Chart inversion -/

namespace Zone

variable (h : Zone g a t)
include h

lemma cd_locate {y : V 4} (hy : y 0 = a.stamp g t) :
    ContDiffAt ℝ ∞ (fun b : Node × V 4 => b.1.locate g b.2) (a, y) := by
  have p : ContDiffAt ℝ ∞ (fun b : Node × V 4 => b.1.proper g (b.2 0)) (a, y) :=
    chain (a, y) (contDiffAt_fst.prodMk (contDiffAt_pi.mp contDiffAt_snd 0))
      h.cd_proper (Prod.ext rfl hy)
  have eq : (a, a.proper g (y 0)) = (a, t) := by rw [hy, h.proper_stamp]
  have inv := chain (a, y) (contDiffAt_fst.prodMk p) (h.basic.cd_mat.matrix_inv h.basic.mat_det) eq
  exact p.tx (inv.matrix_mulVec
    (contDiffAt_snd.sub (chain (a, y) (contDiffAt_fst.prodMk p) h.basic.cd_center eq)).sp)

lemma locate_place (x : V 3) : a.locate g (a.place g (tx t x)) = tx t x := by
  simp only [locate, time_place, tx_zero, h.proper_stamp]
  rw [place_tx, add_sub_cancel_left, sp_tx, inv_mulVec_mulVec₀ h.basic.mat_det]

public lemma slice : a.Slice g (a.stamp g t) := by
  refine ⟨h.cd_proper, fun _ => h.cd_locate rfl, by rw [h.proper_stamp], fun x => ?_⟩
  simp only [locate, tx_zero, h.proper_stamp]
  rw [place_tx, mulVec_inv_mulVec₀ h.basic.mat_det]
  let w := tx (a.stamp g t) x - a.center g t
  have wz : w 0 = 0 := sub_self _
  rw [show tx 0 (sp w) = w from by rw [← wz, tx_sp]]
  exact add_sub_cancel ..

lemma jac (x : V 3) :
    jacmat (a.locate g) (a.place g (tx t x)) * jacmat (a.place g) (tx t x) = 1 := by
  have left : a.locate g ∘ a.place g =ᶠ[𝓝 (tx t x)] id := by
    have c : Tendsto (fun z => (a, z 0)) (𝓝 (tx t x)) (𝓝 (a, t)) :=
      tendsto_const_nhds.prodMk_nhds (continuous_apply 0).continuousAt
    filter_upwards [c.eventually h.patch.eventually_nhds] with z hz
    have hz' : Zone g a (z 0) := ⟨hz⟩
    rw [← tx_sp z]
    exact hz'.locate_place _
  rw [← jacmat_comp _ (h.basic.d_place x), left.jacmat_eq, jacmat_id]
  exact (chain _ (contDiffAt_const.prodMk contDiffAt_id)
    (h.cd_locate (time_place g a (tx t x))) rfl).differentiableAt (by decide)

end Zone

/-! ## Spacetime frame -/

namespace Basic

variable (h : Basic g a t)
include h

lemma frame_tx (s : ℝ) (x : V 3) :
    a.frame g t *ᵥ tx s x =
      s • sliceNormal (g (a.center g t)) + tx 0 (a.mat g t *ᵥ x) := by
  rw [frame, jacmat_mulVec]
  let D := fderiv ℝ (a.place g) (tx t 0)
  have d : HasFDerivAt (a.place g) D (tx t 0) := (h.d_place 0).hasFDerivAt
  have d₁ : D (tx 1 0) = sliceNormal (g (a.center g t)) := by
    apply HasDerivAt.unique
      (d.comp_hasDerivAt (f := fun s => tx s 0) t
        ((hasDerivAt_id t).tx (hasDerivAt_const t 0)))
    simpa only [Function.comp_def, place_center] using h.velocity
  have d₂ : D (tx 0 x) = tx 0 (a.mat g t *ᵥ x) := by
    have line (x : V 3) : HasDerivAt (fun r : ℝ => r • x) x 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const x
    apply HasDerivAt.unique (HasFDerivAt.comp_hasDerivAt (l := a.place g) (l' := D) 0 ?_
      ((hasDerivAt_const _ t).tx (line x)))
    · simp only [Function.comp_def, place_tx, mulVec_smul]
      exact ((hasDerivAt_const _ 0).tx (line _)).const_add _
    · rwa [zero_smul]
  change D (tx s x) = _
  rw [show tx s x = s • tx 1 0 + tx 0 x by rw [← tx_smul, ← tx_add]; simp,
    map_add, map_smul, d₁, d₂]

lemma frame_pull : pull (g (a.center g t)) (a.frame g t) = eta 4 := by
  apply bil_ext
  intro v w
  rw [← tx_sp v, ← tx_sp w, bil_eta_tx, bil_pull, h.frame_tx, h.frame_tx,
    bil_add_left, bil_add_right, bil_add_right]
  simp only [bil_smul_left, bil_smul_right]
  rw [h.sliced.sliceNormal_unit, h.sliced.bil_sliceNormal, tx_zero,
    bil_comm h.sliced.isSymm (tx _ _) (sliceNormal _), h.sliced.bil_sliceNormal, tx_zero,
    ← bil_sliceMetric, ← bil_pull, h.mat_pull, bil_one]
  ring

omit h in
lemma tx_dot (p : V 4) (x : V 3) : p ⬝ᵥ tx 0 x = sp p ⬝ᵥ x := by
  rw [dotProduct, Fin.sum_univ_succ, tx_zero, mul_zero, zero_add]
  rfl

lemma wav {d : V 3} (hd : rad d = 1) :
    let G := g (a.center g t)
    let k := Bichar.wav G (a.momentum g t d)
    (a.frame g t)ᵀ *ᵥ k = tx 1 (-d) ∧ G⁻¹ *ᵥ k = -(a.frame g t *ᵥ tx 1 d) := by
  intro G
  let p := G *ᵥ -(a.frame g t *ᵥ tx 1 d)
  have null : bil G⁻¹ p p = 0 := by
    dsimp only [p, G]
    rw [bil_lower h.sliced.isSymm h.sliced.det_ne, bil_neg_neg, ← bil_pull, h.frame_pull,
      bil_eta_tx, rad_eq_one.mp hd, one_mul, neg_add_cancel]
  have raise : G⁻¹ *ᵥ p = -(a.frame g t *ᵥ tx 1 d) :=
    inv_mulVec_mulVec₀ h.sliced.det_ne _
  have nonpos : (G⁻¹ *ᵥ p) 0 ≤ 0 := by
    rw [raise, h.frame_tx, one_smul, Pi.neg_apply, Pi.add_apply, tx_zero, add_zero,
      h.sliced.sliceNormal_zero]
    exact neg_nonpos.mpr (inv_nonneg.mpr h.sliced.lapse_pos.le)
  have coords : (a.frame g t)ᵀ *ᵥ p = tx 1 (-d) := by
    dsimp only [p, G]
    rw [mulVec_neg, mulVec_neg, ← pull_mulVec, h.frame_pull]
    funext i
    rw [Pi.neg_apply, eta_mulVec_apply]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  have spat : sp p = a.momentum g t d := by
    have aux x : sp p ⬝ᵥ x = a.momentum g t d ⬝ᵥ x := by
      rw [momentum, neg_dotProduct, transpose_mulVec_dot, ← neg_dotProduct,
        ← sp_tx 1 (-d), ← tx_dot (tx _ _), ← coords, transpose_mulVec_dot, h.frame_tx, zero_smul, zero_add,
        mulVec_inv_mulVec₀ h.mat_det, tx_dot]
    funext i
    simpa only [dotProduct_single_one] using aux (Pi.single i 1)
  have eq := h.sliced.minCov_sp_of_null null nonpos
  rw [minCov_tx_zero, spat] at eq
  change Bichar.wav G (a.momentum g t d) = p at eq
  rw [eq]
  exact ⟨coords, raise⟩

end Basic

public lemma Zone.axis (h : Zone g a t) : a.Axis g t where
  sliced := h.basic.sliced
  cd_center := h.basic.cd_center
  cd_mat := h.basic.cd_mat
  cd_place := h.basic.cd_place
  cd_momentum := h.basic.cd_momentum
  cd_spot := h.basic.cd_spot
  cd_frame := h.basic.cd_frame
  center_velocity := h.basic.velocity
  stamp_pos := h.basic.stamp_pos
  mat_pull := h.basic.mat_pull
  mat_det := h.basic.mat_det
  frame_tx := h.basic.frame_tx
  frame_pull := h.basic.frame_pull
  place_det x := det_ne_zero_of_left_inverse (h.jac x)
  locate_jacmat x := (inv_eq_left_inv (h.jac x)).symm
  frame_wav hd := (h.basic.wav hd).1
  raise_wav hd := (h.basic.wav hd).2
  proper_stamp := h.proper_stamp
  locate_place := h.locate_place

public lemma Good.momentum_base (h : a.Good g) (hs : Sliced (g (a.center g t))) (d : V 3) :
    -((base (g (a.center g t)))ᵀ *ᵥ a.momentum g t d) = a.rot g *ᵥ d := by
  rw [momentum, mulVec_neg, neg_neg, mat, Matrix.mul_inv_rev, inv_eq_left_inv h.rot_orth,
    transpose_mul, transpose_transpose, mulVec_mulVec, ← mul_assoc, ← transpose_mul,
    mat_inv_mul (base_det hs), transpose_one, one_mul]

public lemma Good.spot_zero_eq (h : a.Good g) :
    a.spot g 0 = (a.event, (rad (-((base (g a.event))ᵀ *ᵥ a.p)))⁻¹ • a.p) := by
  have e := h.momentum_base (t := 0) (by rw [center_zero]; exact h.sliced) (skyDir 0)
  rw [rot_top, center_zero, pole, dir] at e
  have inj := mulVec_injective_iff_det_ne.mpr
    (show ((base (g a.event))ᵀ).det ≠ 0 from by rw [det_transpose]; exact base_det h.sliced)
  refine Prod.ext (center_zero ..) (inj ?_)
  rw [smul_neg, neg_inj] at e
  rw [mulVec_smul]
  exact e

/-! ## Echo -/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

lemma periodic_cd {f : E → F} {p : E} (h : Function.Periodic f p) (x : E)
    (k : WithTop ℕ∞) : ContDiffAt ℝ k f (x + p) ↔ ContDiffAt ℝ k f x := by
  have one {p : E} (h : Function.Periodic f p) (x : E) (d : ContDiffAt ℝ k f (x + p)) :
      ContDiffAt ℝ k f x := by
    have e : f ∘ (· + p) = f := funext h
    rw [← e]
    exact d.comp x (contDiffAt_id.add contDiffAt_const)
  exact ⟨one h x, fun d => one h.neg _ (by rwa [add_neg_cancel_right])⟩

variable {v : ℝ × E → E} {p : E}

lemma sol_add (hv : Function.Periodic v (0, p)) {γ : ℝ → E} {I : Set ℝ}
    (h : (odeC v).Sol γ I) : (odeC v).Sol (fun t => γ t + p) I := by
  intro t ht
  obtain ⟨d, d'⟩ := h t ht
  rw [show (t, γ t + p) = (t, γ t) + (0, p) from Prod.ext (add_zero t).symm rfl, hv]
  exact ⟨(periodic_cd hv _ 1).mpr d, d'.add_const _⟩

lemma flow_add [CompleteSpace E] (hv : Function.Periodic v (0, p)) (s : ℝ) (x : E) (t : ℝ) :
    (odeC v).flow s (x + p) t = (odeC v).flow s x t + p := by
  by_cases h : (odeC v).Lives s x t
  · obtain ⟨γ, hγ, rfl, e⟩ := h.exists_sol
    rw [← e]
    exact (odeC_good v).eq_of_sol isPreconnected_uIcc (sol_add hv hγ) left_mem_uIcc right_mem_uIcc
  · rw [Evolution.flow, Evolution.flow, dite_eq_right h, dite_eq_right]
    rintro ⟨γ, hγ, e⟩
    have neg : Function.Periodic v (0, -p) := by simpa using hv.neg
    exact h ⟨_, sol_add neg hγ, by rw [e, add_neg_cancel_right]⟩

end

lemma echo_aux {T : ℝ} (hg : Function.Periodic g (tx T 0)) (a : Node) : a.Echo g T := by
  let b := a.shift T
  have ev : b.event = a.event + tx T 0 := rfl
  have po : b.pole g = a.pole g := by rw [pole, ev, hg]; rfl
  have re : b.reference g = a.reference g := by rw [reference, po]; rfl
  have ro : b.rot g = a.rot g := by rw [rot, po, re]; rfl
  have va : b.Valid g ↔ a.Valid g :=
    ⟨fun h => ⟨h.p_ne, re ▸ h.reference_ne⟩, fun h => ⟨h.p_ne, re.symm ▸ h.reference_ne⟩⟩
  have ce (t : ℝ) : b.center g t = a.center g t + tx T 0 :=
    flow_add (v := fun z => sliceNormal (g z.2)) (fun z => congrArg _ (hg z.2)) 0 a.event t
  have st (t : ℝ) : b.stamp g t = a.stamp g t + T := by rw [stamp, ce]; rfl
  have pr (s : ℝ) : b.proper g (s + T) = a.proper g s := by
    simp only [proper, st, add_left_inj]
  have ma (t : ℝ) : b.mat g t = a.mat g t := by rw [mat, ce, hg, ro]; rfl
  have pl (z : V 4) : b.place g z = a.place g z + tx T 0 := by
    rw [place, ce, ma, add_right_comm]; rfl
  have mo t d : b.momentum g t d = a.momentum g t d := by rw [momentum, ma]; rfl
  refine ⟨va, ?_, ce, st, pr, ma, pl, ?_, ?_, mo, ?_⟩
  · let P z := ContDiffAt ℝ ∞ g z ∧ Sliced (g z)
    have sm : (∀ᶠ z in 𝓝 b.event, P z) ↔ (∀ᶠ z in 𝓝 a.event, P z) := by
      have map : map (· + tx T 0) (𝓝 a.event) = 𝓝 b.event :=
        (Homeomorph.addRight (tx T 0)).map_nhds_eq _
      rw [← map, eventually_map]
      simp only [P, periodic_cd hg, hg _]
    exact ⟨fun h => ⟨va.mp h.toValid, sm.mp h.smooth⟩, fun h => ⟨va.mpr h.toValid, sm.mpr h.smooth⟩⟩
  · intro y
    change b.locate g _ = _
    simp only [locate, Pi.add_apply, tx_zero, pr, ma, ce, add_sub_add_right_eq_sub]
  · intro t
    rw [frame, frame, funext pl]
    ext i j
    simp only [jacmat_apply, pd, fderiv_add_const]
  · intro w; rw [spot, ce, mo]; rfl

public theorem makeTheory : Theory where
  near := Good.nearby
  spot_zero h := ⟨_, inv_pos.mpr (rad_pos_iff.mpr h.dir_ne), h.spot_zero_eq⟩
  axis_joint h := h.zone.mono fun _ => Zone.axis
  slice_joint {g a} h := by
    obtain ⟨e, he, hs⟩ := h.basic.self_of_nhds.clock_local
    rw [show (a, a.time) = e (a, 0) from by rw [he, clock, stamp_zero],
      ← e.map_nhds_eq hs, he, eventually_map]
    exact h.zone.mono fun _ => Zone.slice
  echo := echo_aux

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Port.Node.makeTheory

/-! ## Sky transitions

For use at contacts. To test different nearby emission directions
in the original chart, we need the mixed angular derivative at
the origin of a *nearby node's own* sky chart.
-/

@[expose] public section

def amount (g : Bichar.Met) (a : Node) : ℝ :=
  rad (-((base (g a.event))ᵀ *ᵥ a.p))

/-- Shift center along the axis, shift sky chart, keep the original momentum normalization. -/
def slide (g : Bichar.Met) (a : Node) (q : ℝ × V 2) : Node :=
  ((a.spot g q).1, a.amount g • (a.spot g q).2, a.2.2)

/-- From the shifted sky chart to the original one. -/
def turn (g : Bichar.Met) (a : Node) (q : ℝ × V 2) (δ : V 2) : V 2 :=
  skyDrop ((a.rot g)ᵀ *ᵥ (a.slide g q).rot g *ᵥ skyDir δ)

namespace Good

variable (h : a.Good g)
include h

lemma amount_pos : 0 < a.amount g := rad_pos_iff.mpr h.dir_ne

lemma cd_amount : ContDiffAt ℝ ∞ (amount g) a :=
  (contDiffAt_rad h.dir_ne).comp a
    ((h.cd_base_event.matrix_transpose.matrix_mulVec contDiffAt_snd.fst).neg)

lemma slide_zero : a.slide g 0 = a := by
  rw [slide, h.spot_zero_eq]
  exact Prod.ext rfl (Prod.ext (smul_inv_smul₀ h.amount_pos.ne' _) rfl)

lemma turn_base (δ : V 2) : a.turn g 0 δ = δ := by
  rw [turn, h.slide_zero, mulVec_mulVec, h.rot_orth, one_mulVec, skyDrop_skyDir]

omit h in
private lemma rad_pres {v : V 3} {R : Mat 3 3} (hR : Rᵀ * R = 1) (hv : rad v = 1) :
    rad (R *ᵥ v) = 1 := by
  rw [rad_eq_one, ← dot_transpose_mulVec, mulVec_mulVec, hR, one_mulVec]
  exact rad_eq_one.mp hv

lemma rad_rot {v : V 3} (hv : rad v = 1) : rad (a.rot g *ᵥ v) = 1 :=
  rad_pres h.rot_orth hv

lemma rot_orth' : a.rot g * (a.rot g)ᵀ = 1 :=
  mul_eq_one_comm.mp h.rot_orth

lemma slide_germs :
    ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ (a.slide g) q ∧ (a.slide g q).Good g ∧ a.turn g q 0 = q.2 := by
  have ax : ∀ᶠ q : ℝ × V 2 in 𝓝 0, Basic g a q.1 ∧ rad q.2 < 1 := by
    have c : Tendsto (fun q : ℝ × V 2 => (a, q.1)) (𝓝 0) (𝓝 (a, 0)) :=
      tendsto_const_nhds.prodMk_nhds continuousAt_fst
    refine (c.eventually h.basic).and ?_
    exact (continuous_rad.comp continuous_snd).continuousAt.eventually
      (gt_mem_nhds (by change rad (0 : V 2) < 1; simp))
  have cd : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ (a.slide g) q := by
    filter_upwards [ax] with q hq
    have cd := chain q (contDiffAt_const.prodMk contDiffAt_id) (hq.1.cd_spot hq.2) rfl
    exact cd.fst.prodMk ((cd.snd.const_smul (a.amount g)).prodMk contDiffAt_const)
  have co : Tendsto (a.slide g) (𝓝 0) (𝓝 a) := by
    simpa only [ContinuousAt, h.slide_zero] using cd.self_of_nhds.continuousAt
  filter_upwards [ax, cd, co.eventually h.nearby] with q hq cdq hq'
  refine ⟨cdq, hq', ?_⟩
  have e : (a.slide g q).pole g = a.rot g *ᵥ skyDir q.2 := by
    change dir (-((base (g (a.center g q.1)))ᵀ *ᵥ (a.amount g • a.momentum g q.1 (skyDir q.2)))) = _
    rw [mulVec_smul, ← smul_neg, dir_smul h.amount_pos,
      h.momentum_base hq.1.sliced, dir_eq]
    exact h.rad_rot (rad_skyDir hq.2.le)
  rw [turn, rot_top, e, mulVec_mulVec, h.rot_orth, one_mulVec, skyDrop_skyDir]

lemma turn_germs :
    ∀ᶠ z : (ℝ × V 2) × V 2 in 𝓝 0,
      ContDiffAt ℝ ∞ (fun y => a.turn g y.1 y.2) z ∧
      (a.slide g z.1).spot g (0, z.2) = a.spot g (z.1.1, a.turn g z.1 z.2) := by
  let d (z : (ℝ × V 2) × V 2) := (a.rot g)ᵀ *ᵥ (a.slide g z.1).rot g *ᵥ skyDir z.2
  have patch : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ d z ∧ rad (d z) = 1 ∧ (a.slide g z.1).Good g := by
    have angle : ∀ᶠ z : (ℝ × V 2) × V 2 in 𝓝 0, rad z.2 < 1 :=
      (continuous_rad.comp continuous_snd).continuousAt.eventually
        (gt_mem_nhds (by change rad (0 : V 2) < 1; simp))
    filter_upwards [continuousAt_fst.eventually h.slide_germs, angle] with z hz hd
    have cr := chain z contDiffAt_fst (chain z.1 hz.1 hz.2.1.cd_rot rfl) rfl
    exact ⟨contDiffAt_const.matrix_mulVec
      (cr.matrix_mulVec (chain z contDiffAt_snd (cd_skyDir hd) rfl)),
      rad_pres (by rw [transpose_transpose, h.rot_orth'])
        (hz.2.1.rad_rot (rad_skyDir hd.le)), hz.2.1⟩
  have pos : 0 < d 0 2 := by
    dsimp only [d, Prod.fst_zero, Prod.snd_zero]
    rw [h.slide_zero, mulVec_mulVec, h.rot_orth, one_mulVec]
    exact skyDir_pos (by simp)
  filter_upwards [patch, (contDiffAt_pi.mp patch.self_of_nhds.1 2).continuousAt.eventually
    (lt_mem_nhds pos)] with z hz hp
  refine ⟨chain z hz.1 cd_skyDrop.contDiffAt rfl, ?_⟩
  let b := a.slide g z.1
  have hb : b.Good g := hz.2.2
  have inj := mulVec_injective_iff_det_ne.mpr
    (show ((base (g b.event))ᵀ).det ≠ 0 from by rw [det_transpose]; exact base_det hb.sliced)
  refine Prod.ext (center_zero g b) (inj (neg_inj.mp ?_))
  have dl := hb.momentum_base (t := 0) (by rw [center_zero]; exact hb.sliced) (skyDir z.2)
  rw [center_zero] at dl
  refine dl.trans (Eq.trans ?_ (h.momentum_base (t := z.1.1) hb.sliced _).symm)
  rw [show skyDir (a.turn g z.1 z.2) = d z from skyDir_skyDrop hz.2.1 hp.le]
  dsimp only [d]
  rw [mulVec_mulVec, h.rot_orth', one_mulVec]

end Good

end

/-! ## Effectiveness of the mixed sky test

Suppose a smooth homogeneous profile on momentum space tests to zero
for every choice of horizontal frame at a fixed port (event, momentum).
In any such frame the transverse off-diagonal entry of its Hessian
vanishes; thus it has isotropic transverse Hessian and so does the time
component of the wave covector. Therefore the coordinate sky tests vanish
at the port. Here we state this in terms of the second derivative; we will
use it to apply the PBH hypotheses.
-/

namespace Isotropy

lemma ref_unit (d : V 3) : ∃ e : V 3, rad e = 1 ∧ d ⬝ᵥ e = 0 := by
  by_cases h : d 0 = 0
  · refine ⟨Pi.single 0 1, ?_, ?_⟩
    · rw [rad_eq_one, dotProduct_single_one, Pi.single_eq_same]
    · rwa [dotProduct_single_one]
  let e : V 3 := ![-d 1, d 0, 0]
  refine ⟨dir e, rad_dir (fun hz => h (congrFun hz 1)), ?_⟩
  rw [dir, dotProduct_smul]
  simp [e, dotProduct, Fin.sum_univ_three, mul_comm]

lemma decomp (d e : V 3) (hd : d ⬝ᵥ d = 1) (he : e ⬝ᵥ e = 1) (hp : d ⬝ᵥ e = 0)
    (v : V 3) :
    let f := d ⨯₃ e
    v = (e ⬝ᵥ v) • e + (f ⬝ᵥ v) • f + (d ⬝ᵥ v) • d := by
  intro f
  let R := Matrix.of ![e, f, d]
  have r : Rᵀ * R = 1 := mul_eq_one_comm.mp (Good.rot_orth_aux d e hd he hp)
  calc
    v = Rᵀ *ᵥ R *ᵥ v := by rw [mulVec_mulVec, r, one_mulVec]
    _ = _ := by
      funext i
      change Rᵀ i ⬝ᵥ (R *ᵥ v) = _
      rw [dotProduct_comm, dotProduct, Fin.sum_univ_three]
      rfl

lemma plane_form {d : V 3} (hd : rad d = 1) (H : V 3 →L[ℝ] V 3 →L[ℝ] ℝ)
    (hs : ∀ u v, H u v = H v u)
    (hr : ∀ u, H u d = 0)
    (mix : ∀ e : V 3, rad e = 1 → d ⬝ᵥ e = 0 → H e (d ⨯₃ e) = 0) :
    ∃ c : ℝ, ∀ u v, H u v = c * (u ⬝ᵥ v - (d ⬝ᵥ u) * (d ⬝ᵥ v)) := by
  have mx (x : V 3) (hx : d ⬝ᵥ x = 0) : H x (d ⨯₃ x) = 0 := by
    by_cases h : x = 0
    · rw [h, map_zero]; rfl
    have o : d ⬝ᵥ dir x = 0 := by rw [dir, dotProduct_smul, hx, smul_zero]
    rw [← rad_smul_dir x, map_smul, map_smul, _root_.smul_apply, map_smul,
      mix _ (rad_dir h) o, smul_zero, smul_zero]
  obtain ⟨e, he, oe⟩ := ref_unit d
  let f := d ⨯₃ e
  have ef : H e f = 0 := mx e oe
  have fe : H f e = 0 := (hs _ _).trans ef
  have ff : H f f = H e e := by
    have h := mx (e + f) (by rw [dotProduct_add, oe, dot_self_cross, add_zero])
    have cf : d ⨯₃ f = -e := by
      rw [cross_cross_eq_smul_sub_smul', oe, rad_eq_one.mp hd, zero_smul, one_smul, zero_sub]
    rw [map_add (crossProduct d), cf, map_add H, _root_.add_apply,
      map_add, map_add, map_neg, map_neg, ef, fe, neg_zero, zero_add, add_zero, add_comm] at h
    exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])
  have dec := decomp d e (rad_eq_one.mp hd) (rad_eq_one.mp he) oe
  have eval u v :
      H u v = (e ⬝ᵥ v) * H u e + (f ⬝ᵥ v) * H u f := by
    conv => lhs; arg 2; rw [dec v]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hr, smul_zero, add_zero]
    rfl
  refine ⟨H e e, fun u v => ?_⟩
  have uv : u ⬝ᵥ v = ((e ⬝ᵥ u) • e + (f ⬝ᵥ u) • f + (d ⬝ᵥ u) • d) ⬝ᵥ v :=
    congrArg (· ⬝ᵥ v) (dec u)
  rw [eval u v, hs u e, hs u f, eval e u, eval f u, ef, fe, ff, uv]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

local notation "X" => V 4 × V 3

abbrev Hess {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (y : E → ℝ) :=
  fderiv ℝ (fderiv ℝ y)

abbrev e (i : Fin 2) : V 2 := Pi.single i 1
def xy (y : V 2 → ℝ) := Hess y 0 (e 0) (e 1)

def Homog (z : X) (y : X → ℝ) : Prop :=
  ∀ᶠ w in 𝓝 z, ∀ r : ℝ, 0 < r → y (w.1, r • w.2) = r * y w

lemma radial {y : X → ℝ} {z : X} (cd : ContDiffAt ℝ ∞ y z)
    (hy : Homog z y) (u : V 3) :
    Hess y z (0, u) (0, z.2) = 0 := by
  let A : (X) →L[ℝ] (X) := ContinuousLinearMap.prod 0 (ContinuousLinearMap.snd ..)
  have euler : (fun w => fderiv ℝ y w (A w)) =ᶠ[𝓝 z] y := by
    filter_upwards [hy, (cd.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by decide)).eventually (by decide)]
      with w hw cdw
    apply HasDerivAt.unique (f := fun r => y (w.1, r • w.2)) (x := (1 : ℝ))
    · have d : HasDerivAt (fun r : ℝ => (w.1, r • w.2)) (A w) 1 :=
        (hasDerivAt_const _ _).prodMk (by simpa using (hasDerivAt_id' (1 : ℝ)).smul_const w.2)
      exact HasFDerivAt.comp_hasDerivAt 1
        (by simpa using (cdw.differentiableAt one_ne_zero).hasFDerivAt) d
    · have d : HasDerivAt (fun r => r * y w) (y w) 1 := by
        simpa using (hasDerivAt_id' (1 : ℝ)).mul_const (y w)
      exact d.congr_of_eventuallyEq ((eventually_gt_nhds zero_lt_one).mono fun r hr => hw r hr)
  have h := congrArg (· (0, u)) (euler.fderiv_eq (𝕜 := ℝ))
  have d : DifferentiableAt ℝ (fderiv ℝ y) z :=
    (cd.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply d A.differentiableAt, A.fderiv, _root_.add_apply] at h
  exact (add_eq_left.mp h)

lemma d_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ → E} {u : E} (hp : HasDerivAt p u 0)
    {y : E → ℝ} (hy : ContDiffAt ℝ ∞ y (p 0)) (v : E) :
    HasDerivAt (fun t => fderiv ℝ y (p t) v) (Hess y (p 0) u v) 0 := by
  have d := ((hy.fderiv_right (m := 1) (by decide)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hp
  simpa using d.clm_apply (hasDerivAt_const _ v)

lemma xy_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (L : V 3 →L[ℝ] E) {y : E → ℝ}
    (hy : ContDiffAt ℝ ∞ y (x + L (skyDir 0))) :
    xy (fun w => y (x + L (skyDir w))) =
      Hess y (x + L (skyDir 0)) (L (Pi.single 0 1)) (L (Pi.single 1 1)) := by
  let f w := x + L (skyDir w)
  have df {w} (hw : rad w < 1) : HasFDerivAt f (L.comp (fderiv ℝ skyDir w)) w :=
    (L.hasFDerivAt.comp w
      (((cd_skyDir hw (n := 1)).differentiableAt one_ne_zero).hasFDerivAt)).const_add x
  have c : rad (0 : V 2) < 1 := by simp
  let p := fun t : ℝ => t • e 0
  have p0 : p 0 = 0 := zero_smul ..
  have dp : HasDerivAt p (e 0) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (e 0)
  have pc : Tendsto p (𝓝 0) (𝓝 0) := p0 ▸ dp.continuousAt
  have dp' : HasDerivAt (fun t => f (p t)) (L (Pi.single 0 1)) 0 := by
    have h := (df (w := p 0) (by rwa [p0])).comp_hasDerivAt 0 dp
    rw [ContinuousLinearMap.comp_apply, p0, fderiv_skyDir c, zero_dotProduct, neg_zero,
      zero_div] at h
    have : ![e 0 0, e 0 1, (0 : ℝ)] = Pi.single 0 1 := by funext i; fin_cases i <;> simp [e]
    rwa [this] at h
  have cf : ContDiffAt ℝ ∞ f 0 :=
    contDiffAt_const.add (L.contDiff.contDiffAt.comp _ (cd_skyDir c))
  have lhs := d_path dp (y := y ∘ f) (by rw [p0]; exact hy.comp (f := f) 0 cf) (e 1)
  have rhs := d_path dp' (y := y) (by rwa [p0]) (L (Pi.single 1 1))
  rw [p0] at lhs rhs
  apply lhs.unique (rhs.congr_of_eventuallyEq ?_)
  have dy : ∀ᶠ z in 𝓝 (f 0), DifferentiableAt ℝ y z :=
    ((hy.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by decide)).eventually (by decide)).mono fun _ hz =>
      hz.differentiableAt one_ne_zero
  filter_upwards [(continuous_rad.continuousAt.tendsto.comp pc).eventually (gt_mem_nhds c),
    (cf.continuousAt.tendsto.comp pc).eventually dy] with t ht d
  simp only [Function.comp_apply] at ht d
  rw [(d.hasFDerivAt.comp _ (df ht)).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, fderiv_skyDir ht]
  simp [e, p]
  congr
  funext i; fin_cases i <;> simp

lemma xy_congr {y z : V 2 → ℝ} (h : y =ᶠ[𝓝 0] z) : xy y = xy z := by
  unfold xy Hess
  rw [h.fderiv.fderiv_eq]

lemma xy_smul {y : V 2 → ℝ} (h : ContDiffAt ℝ ∞ y 0) (r : ℝ) :
    xy (r • y) = r * xy y := by
  have eq (f : V 2 → ℝ) : xy f = iteratedFDeriv ℝ 2 f 0 e :=
    (iteratedFDeriv_two_apply f _ _).symm
  rw [eq, eq, iteratedFDeriv_const_smul_apply (h.of_le (by decide))]
  rfl

def link (g : Bichar.Met) (a : Node) : V 3 →L[ℝ] V 3 :=
  a.amount g • -matCL 3 3 ((base (g a.event))⁻¹)ᵀ

lemma link_apply (v : V 3) :
    link g a v = a.amount g • -(((base (g a.event))⁻¹)ᵀ *ᵥ v) := rfl

lemma link_dir (h : a.Good g) (d : V 3) :
    link g a (a.rot g *ᵥ d) = a.amount g • a.momentum g 0 d := by
  rw [link_apply, mulVec_mulVec, momentum, mat, Matrix.mul_inv_rev, inv_eq_left_inv h.rot_orth,
    transpose_mul, transpose_transpose, center_zero]

lemma link_pole (h : a.Good g) : link g a (a.pole g) = a.p := by
  rw [← rot_top, link_dir h]
  have e : a.momentum g 0 (skyDir 0) = (a.amount g)⁻¹ • a.p :=
    congrArg Prod.snd h.spot_zero_eq
  rw [e, smul_inv_smul₀ h.amount_pos.ne']

lemma link_surj (h : a.Good g) : Function.Surjective (link g a) := by
  intro p
  refine ⟨(base (g a.event))ᵀ *ᵥ (-((a.amount g)⁻¹ • p)), ?_⟩
  rw [link_apply, mulVec_mulVec, ← transpose_mul, mat_mul_inv (base_det h.sliced), transpose_one,
    one_mulVec, neg_neg, smul_inv_smul₀ h.amount_pos.ne']

def shape (g : Bichar.Met) (a : Node) (y : X → ℝ) :=
  let L := (0 : V 3 →L[ℝ] V 4).prod (link g a)
  Hess y a.ray |>.bilinearComp L L

def graph (g : Bichar.Met) (a : Node) : V 3 →L[ℝ] (X) :=
  (0 : V 3 →L[ℝ] V 4).prod ((link g a).comp (matCL 3 3 (a.rot g)))

lemma graph_apply (h : a.Good g) (w : V 2) :
    (a.event, 0) + graph g a (skyDir w) =
      ((a.spot g (0, w)).1, a.amount g • (a.spot g (0, w)).2) := by
  change (a.event + 0, 0 + link g a (a.rot g *ᵥ skyDir w)) = _
  rw [add_zero, zero_add, link_dir h, spot]
  simp only [center_zero]

lemma shape_mix {y : X → ℝ} (h : a.Good g) (cd : ContDiffAt ℝ ∞ y a.ray)
    (hy : Homog a.ray y) (zero : xy (fun w => y (a.spot g (0, w))) = 0) :
    shape g a y (a.rot g *ᵥ Pi.single 0 1) (a.rot g *ᵥ Pi.single 1 1) = 0 := by
  let x : X := (a.event, 0)
  let L := graph g a
  let f w := x + L (skyDir w)
  have e : x + L (skyDir 0) = a.ray := by
    change (a.event + 0, 0 + link g a (a.rot g *ᵥ skyDir 0)) = _
    rw [rot_top, link_pole h, add_zero, zero_add]; rfl
  have cf : ContDiffAt ℝ ∞ f 0 :=
    contDiffAt_const.add (L.contDiff.contDiffAt.comp _ (cd_skyDir (by simp)))
  have cy : ContDiffAt ℝ ∞ y (f 0) := by rwa [show f 0 = _ from e]
  have eq : (fun w => y (a.spot g (0, w))) =ᶠ[𝓝 0] (a.amount g)⁻¹ • (y ∘ f) := by
    have co : Tendsto f (𝓝 0) (𝓝 a.ray) := e ▸ cf.continuousAt
    filter_upwards [co.eventually hy] with w hw
    change _ = _ * y (f w)
    rw [← hw _ (inv_pos.mpr h.amount_pos), show f w = _ from graph_apply h w]
    dsimp
    rw [inv_smul_smul₀ h.amount_pos.ne']
  have sm := xy_smul (cy.comp (f := f) 0 cf) (a.amount g)⁻¹
  rw [xy_congr eq, sm] at zero
  have mz : xy (fun w => y (x + L (skyDir w))) = 0 :=
    (mul_eq_zero.mp zero).resolve_left (inv_ne_zero h.amount_pos.ne')
  rw [xy_comp x L cy, e] at mz
  exact mz

def Blank (g : Bichar.Met) (z : X) (y : X → ℝ) : Prop :=
  ∀ b : Node, b.ray = z → b.Good g → xy (fun w => y (b.spot g (0, w))) = 0

lemma isotropic {y : X → ℝ} (h : a.Good g) (cd : ContDiffAt ℝ ∞ y a.ray)
    (hy : Homog a.ray y) (hb : Blank g a.ray y) :
    ∃ c : ℝ, ∀ u v, shape g a y u v =
      c * (u ⬝ᵥ v - (a.pole g ⬝ᵥ u) * (a.pole g ⬝ᵥ v)) := by
  refine plane_form h.rad_pole _ (fun _ _ => ?_) (fun u => ?_) (fun e he hp => ?_)
  · exact cd.isSymmSndFDerivAt (by simp) _ _
  · change Hess y a.ray (0, link g a u) (0, link g a _) = _
    rw [link_pole h]
    exact radial cd hy _
  · let b : Node := (a.event, a.p, e)
    have ref : b.reference g = e := by
      change e - (a.pole g ⬝ᵥ e) • _ = _
      rw [hp, zero_smul, sub_zero]
    have bg : b.Good g := ⟨⟨h.p_ne, ref.symm ▸ rad_pos_iff.mp (he.symm ▸ zero_lt_one)⟩, h.smooth⟩
    have eq := shape_mix bg cd hy (hb b rfl bg)
    rw [mulVec_single_one, mulVec_single_one, rot, ref, dir_eq he] at eq
    exact eq

def Q (g : Bichar.Met) (z : X) : ℝ := Bichar.wav (g z.1) z.2 0

lemma Q_homog (z : X) : Homog z (Q g) := by
  refine .of_forall (fun w r hr => ?_)
  simp only [Q, Bichar.wav, Bichar.ham, tx_zero]
  rw [show tx 0 (r • w.2) = r • tx 0 w.2 by rw [← tx_smul, mul_zero],
    minSpeed_smul_covector _ _ _ hr.le, mul_neg]

lemma Q_cd (h : a.Good g) : ContDiffAt ℝ ∞ (Q g) a.ray :=
  ((h.smooth.self_of_nhds.1.comp (f := Prod.fst) a.ray contDiffAt_fst).minSpeed contDiffAt_const
    (contDiffAt_const.tx contDiffAt_snd) (h.sliced.speedData_tx _ h.p_ne)).neg

lemma Q_mix (h : a.Good g) : xy (fun w => Q g (a.spot g (0, w))) = 0 := by
  let G := g a.event
  let n := sliceNormal G
  let M := -matCL 3 3 ((a.mat g 0)⁻¹)ᵀ
  let L : V 3 →L[ℝ] ℝ := (n 0)⁻¹ • -(dotProductB (sp n)).comp M
  let c := (n 0)⁻¹
  have eq : (fun w => Q g (a.spot g (0, w))) =ᶠ[𝓝 0] (fun w => c + L (skyDir w)) := by
    have hn : 0 < n 0 := by unfold n G; rw [h.sliced.sliceNormal_zero]; exact inv_pos.mpr h.sliced.lapse_pos
    let := makeTheory
    filter_upwards [continuous_rad.continuousAt.eventually
      (gt_mem_nhds (show rad (0 : V 2) < 1 by simp))] with w hw
    let k := Bichar.wav G (M (skyDir w))
    have val : n ⬝ᵥ k = 1 := by
      have ax := h.origin
      have t := ax.frame_tx 1 0
      rw [center_zero, mulVec_zero, tx_zero_zero, one_smul, add_zero] at t
      have cov := ax.frame_wav (rad_skyDir hw.le)
      rw [center_zero] at cov
      change (a.frame g 0)ᵀ *ᵥ k = _ at cov
      rw [show n = _ from t.symm, dotProduct_comm, ← transpose_mulVec_dot, cov,
        tx_single_zero, dotProduct_single_one, tx_zero]
    rw [dotProduct, Fin.sum_univ_succ] at val
    simp only [spot, center_zero]
    change n 0 * k 0 + sp n ⬝ᵥ M (skyDir w) = 1 at val
    change k 0 = (n 0)⁻¹ + (n 0)⁻¹ * -(sp n ⬝ᵥ M (skyDir w))
    apply mul_left_cancel₀ hn.ne'
    rw [mul_add, mul_inv_cancel₀ hn.ne', ← mul_assoc, mul_inv_cancel₀ hn.ne',
      one_mul, ← sub_eq_add_neg, eq_sub_iff_add_eq]
    exact val
  refine (xy_congr eq).trans ((xy_comp c L contDiffAt_id).trans ?_)
  simp only [Hess]
  rw [show fderiv ℝ (id : ℝ → ℝ) = fun _ => ContinuousLinearMap.id ℝ ℝ from
    funext fun _ => fderiv_id, fderiv_fun_const]
  rfl

end Isotropy

open Isotropy

public lemma exists_valid (g : Bichar.Met) (x : V 4) {p : V 3} (hp : p ≠ 0) :
    ∃ v, Valid g (x, p, v) := by
  let d := pole g (x, p, 0)
  obtain ⟨e, he, h⟩ := ref_unit d
  refine ⟨e, hp, ?_⟩
  change e - (d ⬝ᵥ e) • d ≠ 0
  rw [h, zero_smul, sub_zero, ← rad_pos_iff, he]
  exact zero_lt_one

/-- If mixed sky measurements vanish at a port, then so do coordinate measurements. -/
public theorem mixed_detect {y : V 4 × V 3 → ℝ} (h : a.Good g)
    (cd : ContDiffAt ℝ ∞ y a.ray)
    (hy : ∀ᶠ z in 𝓝 a.ray, ∀ r : ℝ, 0 < r → y (z.1, r • z.2) = r * y z)
    (zero : ∀ b : Node, b.ray = a.ray → b.Good g →
      iteratedFDeriv ℝ 2 (fun w => y (b.spot g (0, w))) 0 (fun i => Pi.single i 1) = 0)
    (i j k l : V 3) :
    let q := fun z : V 4 × V 3 => Bichar.wav (g z.1) z.2 0
    let test (f : V 4 × V 3 → ℝ) u v := fderiv ℝ (fderiv ℝ f) a.ray (0, u) (0, v)
    test q i j * test y k l = test q k l * test y i j := by
  have blank : Blank g a.ray y := by
    intro b eq hb
    have h := zero b eq hb
    rw [iteratedFDeriv_two_apply] at h
    exact h
  obtain ⟨c, hc⟩ := isotropic h cd hy blank
  obtain ⟨d, hd⟩ := isotropic h (Q_cd h) (Q_homog _) (fun _ _ hb => Q_mix hb)
  obtain ⟨i, rfl⟩ := link_surj h i
  obtain ⟨j, rfl⟩ := link_surj h j
  obtain ⟨k, rfl⟩ := link_surj h k
  obtain ⟨l, rfl⟩ := link_surj h l
  change shape g a (Q g) i j * shape g a y k l = shape g a (Q g) k l * shape g a y i j
  rw [hd, hc, hd, hc]
  exact mul_mul_mul_comm .. |>.trans (by rw [mul_comm (i ⬝ᵥ j - _), mul_mul_mul_comm])

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Node
