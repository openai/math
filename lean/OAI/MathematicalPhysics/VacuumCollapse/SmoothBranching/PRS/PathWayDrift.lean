module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathWayData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooting.PathWaySpot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lens
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Node
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Axis, frame and spot geometry

The Cholesky basis; continuity of the node chart data including center
and spot as metric and node vary; certification of the launch coordinates
and their transport along rays. This file works also at finite regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter _root_.Matrix Stab.Port Stab.Laser.Ray Bichar Ultra
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

namespace Way.Mesh

/-! ## Basis -/

variable {G : Mat 4 4}

lemma basisMatrix_col (h : Sliced G) (i) (hi : i ≠ 1) : basisMatrix G i 1 = 0 := by
  have d := (isUnit_iff_isUnit_det _).mpr (isUnit_det_cholesky h.sliceMetric_posDef)
  let := d.invertible
  have tri : (Node.base G).BlockTriangular id :=
    blockTriangular_inv_of_blockTriangular (fun {_ _} e => cholesky_upper _ _ _ e)
  induction i using Fin.cases with
  | zero => rfl
  | succ i => exact tri (Fin.pos_of_ne_zero fun (e : i = 0) => hi (by rw [e]; rfl))

lemma basisMatrix_pos (h : Sliced G) : 0 < basisMatrix G 0 0 := by
  change 0 < sliceNormal G 0
  rw [h.sliceNormal_zero]
  exact inv_pos.mpr h.lapse_pos

lemma basisMatrix_tx (G : Mat 4 4) (t) (x) :
    basisMatrix G *ᵥ tx t x = t • sliceNormal G + tx 0 (Node.base G *ᵥ x) := by
  ext i
  induction i using Fin.cases <;>
    simp [basisMatrix, mulVec, dotProduct, Fin.sum_univ_succ, mul_comm t]

lemma bil_frame {B : Mat 3 3} (h : Sliced G) (b : pull (sliceMetric G) B = 1)
    (s t : ℝ) (x y : V 3) :
    bil G (s • sliceNormal G + tx 0 (B *ᵥ x)) (t • sliceNormal G + tx 0 (B *ᵥ y)) =
      -(s * t) + x ⬝ᵥ y := by
  rw [bil_add_left, bil_add_right, bil_add_right]
  simp only [bil_smul_left, bil_smul_right]
  rw [h.sliceNormal_unit, bil_comm h.isSymm (tx _ _) (sliceNormal _),
    h.bil_sliceNormal, h.bil_sliceNormal, tx_zero, tx_zero,
    ← bil_sliceMetric, ← bil_pull, b, bil_one]
  ring

lemma basisMatrix_ortho (h : Sliced G) : pull G (basisMatrix G) = eta 4 :=
  bil_ext fun v w => by
    rw [← tx_sp v, ← tx_sp w, bil_eta_tx, bil_pull, basisMatrix_tx, basisMatrix_tx,
      bil_frame h (Node.base_pull h)]

lemma basisMatrix_det (h : Sliced G) : (basisMatrix G).det ≠ 0 :=
  det_ne_of_pull_eta (basisMatrix_ortho h)

lemma basisMatrix_cd (h : Sliced G) : ContDiffAt ℝ ∞ basisMatrix G := by
  apply contDiffAt_matrix.mpr
  intro i j
  induction j using Fin.cases with
  | zero => exact contDiffAt_pi.mp (contDiffAt_id.sliceNormal h) i
  | succ j =>
    induction i using Fin.cases with
    | zero => exact contDiffAt_const (c := 0)
    | succ i => exact contDiffAt_matrix.mp (Node.cd_base h) i j

end Way.Mesh

namespace Shooting

private lemma wav_frame {G : Mat 4 4} {B : Mat 3 3} (h : Sliced G)
    (b : pull (sliceMetric G) B = 1) {d} (hd : rad d = 1) :
    let p := -((B⁻¹)ᵀ *ᵥ d)
    p ≠ 0 ∧ wav G p ⬝ᵥ sliceNormal G = 1 := by
  intro p
  have size : bil (sliceMetric G)⁻¹ p p = 1 := by
    rw [bil_neg_neg, bil_mulVec_left, transpose_transpose, bil_mulVec_right, ← inv_pull,
      b, inv_one, bil_one]
    exact rad_eq_one.mp hd
  have hp : p ≠ 0 := by
    intro e
    rw [e, bil_zero_left] at size
    exact zero_ne_one size
  have w := wav_spec h hp
  have q := w.null
  rw [h.bil_inv_decomp, sp_wav, size, ← sq, sub_eq_zero] at q
  have pos := h.good.mono_dot_pos (w.mono h) w.ne h.sliceNormal_time
  exact ⟨hp, (sq_eq_sq₀ pos.le zero_le_one).mp (q.symm.trans (one_pow _).symm)⟩

private lemma vertical_dir {w u : V 2} {r : ℝ} (hw : rad w < 1)
    (hu : fderiv ℝ skyDir w u = r • skyDir w) : u = 0 := by
  have e : skyDir w ⬝ᵥ fderiv ℝ skyDir w u = 0 := by
    rw [fderiv_skyDir hw, dotProduct, Fin.sum_univ_three]
    change w 0 * u 0 + w 1 * u 1 + skyDir w 2 * (-(w ⬝ᵥ u) / skyDir w 2) = 0
    rw [mul_div_cancel₀ _ (skyDir_pos hw).ne', dotProduct, Fin.sum_univ_two]
    exact add_neg_cancel _
  rw [hu, dotProduct_smul, rad_eq_one.mp (rad_skyDir hw.le), smul_eq_mul, mul_one] at e
  rw [e, zero_smul, fderiv_skyDir hw] at hu
  ext i
  fin_cases i
  · exact congrFun hu 0
  · exact congrFun hu 1

variable {g : Met} {a : Node} {l : Label} {t : ℝ}

private lemma live_of (hl : rad l.2 < 1) (h : Sliced (g (a.center g l.1)))
    (b : pull (sliceMetric (g (a.center g l.1))) (a.mat g l.1) = 1)
    (vel : HasDerivAt (a.center g) (sliceNormal (g (a.center g l.1))) l.1)
    (d : DifferentiableAt ℝ (a.spot g) l) :
    Live g a l := by
  have c (v) : (fderiv ℝ (a.spot g) l v).1 = v.1 • sliceNormal (g (a.center g l.1)) :=
    congrArg (· v) (d.hasFDerivAt.fst.unique (vel.hasFDerivAt.comp l hasFDerivAt_fst))
  obtain ⟨nz, one⟩ := wav_frame h b (rad_skyDir hl.le)
  refine ⟨d, nz, c, fun v => ?_, ?_⟩
  · change Sky.cov g (a.spot g l) ⬝ᵥ sliceNormal (g (a.center g l.1)) = _ at one
    rw [c, dotProduct_smul, one, smul_eq_mul, mul_one]
  rintro ⟨s, v⟩ (rfl : s = 0) r hv
  let B := ((a.mat g l.1)⁻¹)ᵀ
  let L := B.mulVecLin.toContinuousLinearMap
  have d₁ := d.hasFDerivAt.snd.comp (f := fun x => (l.1, x)) l.2
    ((hasFDerivAt_const l.1 l.2).prodMk (hasFDerivAt_id _))
  have d₂ := (L.hasFDerivAt.comp l.2 ((cd_skyDir (n := 1) hl).differentiableAt
    one_ne_zero).hasFDerivAt).neg
  have e := congrArg (· v) (d₁.unique d₂)
  refine Prod.ext rfl (vertical_dir (r := r) hl ?_)
  change (fderiv ℝ (a.spot g) l (0, v)).2 = -(B *ᵥ fderiv ℝ skyDir l.2 v) at e
  rw [hv] at e
  change r • -(B *ᵥ skyDir l.2) = _ at e
  rw [smul_neg, ← mulVec_smul, neg_inj] at e
  have hb : B.det ≠ 0 := by rw [det_transpose]; exact mat_inv_det_ne (det_ne_of_pull_one b)
  simpa only [inv_mulVec_mulVec₀ hb] using congrArg (B⁻¹ *ᵥ ·) e.symm

lemma live_of_axis (hl : rad l.2 < 1) (h : a.Axis g l.1) : Live g a l := by
  apply live_of hl h.sliced h.mat_pull h.center_velocity
  exact ((h.cd_spot hl).comp (f := fun l => (a, l)) l
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)

/-! ## The axis under perturbations -/

/-- The reference axis up to time `t`, either sign. -/
structure Walk (k : ℕ∞ω) (g : Met) (a : Node) (t : ℝ) : Prop where
  k1 : 1 ≤ k
  order : k ≤ ∞
  valid : a.Valid g
  run : (Node.drift g).Lives 0 a.event t
  along : ∀ s ∈ uIcc 0 t, Sliced (g (a.center g s)) ∧ ContDiffAt ℝ k g (a.center g s)

/-- Convergence along that axis. Only the reference metric need be sliced. -/
structure Visit (k : ℕ∞ω) (g : Met) (a : Node) (t : ℝ) (g' : Hy Met) (a' : Hy Node) : Prop
    extends Walk k g a t where
  node : Near (𝓝 a) a'
  metric : ∀ s ∈ uIcc 0 t, TendsCAt k uf (@g') g (a.center g s)

variable {k : ℕ∞ω} {g' : Hy Met} {a' : Hy Node}

/-- Velocity field for `center`. -/
private def vel (g : Met) (p : ℝ × V 4) := sliceNormal (g p.2)

lemma drift_good (g : Met) : (Node.drift g).Good := odeC_good (vel g)

namespace Walk

variable (w : Walk k g a t)
include w

lemma start : Sliced (g a.event) := by simpa using (w.along _ left_mem_uIcc).1
lemma sliced : Sliced (g (a.center g t)) := (w.along _ right_mem_uIcc).1
lemma k0 : k ≠ 0 := (zero_lt_one.trans_le w.k1).ne'

/-- We can apply the node basics at the initial metric *value*. -/
lemma flat : a.Good (fun _ => g a.event) :=
  ⟨⟨w.valid.p_ne, w.valid.reference_ne⟩, Eventually.of_forall fun _ => ⟨contDiffAt_const, w.start⟩⟩

lemma mat_pull : pull (sliceMetric (g (a.center g t))) (a.mat g t) = 1 := by
  rw [Node.mat, pull_mul, Node.base_pull w.sliced, pull, mul_one]
  exact w.flat.rot_orth

lemma mat_det : (a.mat g t).det ≠ 0 := det_ne_of_pull_one w.mat_pull

lemma static : Visit k g a t g a := ⟨w, .const a, fun s hs => (w.along s hs).2.tendsCAt⟩

end Walk

namespace Visit

variable (v : Visit k g a t g' a')
include v

private lemma field (s) (hs : s ∈ uIcc 0 t) :
    TendsCAt k uf (fun _ => vel g') (vel g) (s, a.center g s) :=
  ((v.metric s hs).snd' (y := s)).post
    (contDiffAt_id.sliceNormal (v.along s hs).1)

lemma center_run :
    TendsCAt k uf (fun _ => a'.center g') (a.center g) t ∧
      ∀ u : Hy ℝ, Near (𝓝 t) u → Ev ((Node.drift g').Lives 0 a'.event u) := by
  obtain ⟨p, q⟩ := (odeC_good (vel g)).tendsCAt_flowMap
    (w := fun i => vel (@g' i)) (l := uf)
    (D' := fun i => {x | ContDiffAt ℝ 1 (vel (@g' i)) x})
    v.run (Eventually.of_forall fun _ => odeC_good _)
    v.k1 (v.order.trans_lt (by simp)).ne
    (fun s hs => (v.field s hs).eventually_contDiffAt v.k1 (by simp)) v.field
  have n : Near (𝓝 a.event) a'.event := v.node.fst
  constructor
  · exact (contDiffAt_const.tendsCAt.prodMk
      ((tendsCAt_const n).prodMk tendsCAt_id)).andThen p
  · exact fun u hu => ((Near.const (0 : ℝ)).prodMk (n.prodMk hu)).index_pair.ev q

lemma center : TendsCAt k uf (fun _ => a'.center g') (a.center g) t := v.center_run.1

lemma base :
    TendsCAt k uf (fun _ s => Node.base (g' (a'.center g' s)))
      (fun s => Node.base (g (a.center g s))) t :=
  (v.center.andThen (v.metric t right_mem_uIcc)).post ((Node.cd_base v.sliced).of_le v.order)

lemma pole : Near (𝓝 (a.pole g)) (a'.pole g') := by
  have m := v.metric 0 left_mem_uIcc
  rw [Node.center_zero] at m
  have b := (m.near v.node.fst).map_nhds (Node.cd_base v.start).continuousAt
  have d := (contDiffAt_dir (k := 1) v.flat.dir_ne).continuousAt
  exact d.tendsto.comp (((Filter.Tendsto.matrix_transpose b).matrix_mulVec v.node.snd.fst).neg)

lemma reference : Near (𝓝 (a.reference g)) (a'.reference g') :=
  Tendsto.sub v.node.snd.snd ((Filter.Tendsto.dotProduct v.pole v.node.snd.snd).smul v.pole)

lemma ev_valid : Ev (a'.Valid g') :=
  ((v.reference.ev_ne (.const _) v.valid.reference_ne).and
    (v.node.snd.fst.ev_ne (.const _) v.valid.p_ne)).mono fun h => ⟨h.2, h.1⟩

lemma rot : Near (𝓝 (a.rot g)) (a'.rot g') := by
  have e := v.reference.map_nhds (contDiffAt_dir (k := 1) v.valid.reference_ne).continuousAt
  have c : Continuous (fun p : V 3 × V 3 => p.1 ⨯₃ p.2) :=
    (isBoundedBilinearMap_of_linear crossProduct).continuous
  have x := (v.pole.prodMk e).map_nhds c.continuousAt
  apply tendsto_matrix.mpr
  intro i j
  fin_cases j
  · exact near_pi.mp e i
  · exact near_pi.mp x i
  · exact near_pi.mp v.pole i

lemma mat : TendsCAt k uf (fun _ => a'.mat g') (a.mat g) t :=
  (v.base.prodMk (tendsCAt_const v.rot)).post
    (contDiffAt_fst.matrix_mul contDiffAt_snd)

lemma spot (ht : l.1 = t) (hl : rad l.2 < 1) :
    TendsCAt k uf (fun _ => a'.spot g') (a.spot g) l := by
  subst t
  have m := (v.mat.fst' (y := l.2)).prodMk
    (tendsCAt_snd.post (cd_skyDir hl))
  exact v.center.fst'.prodMk (m.post
    (((contDiffAt_fst.matrix_inv v.mat_det).matrix_transpose.matrix_mulVec contDiffAt_snd).neg))

end Visit

lemma Walk.velocity (w : Walk k g a t) :
    HasDerivAt (a.center g) (sliceNormal (g (a.center g t))) t :=
  (odeC_good (vel g)).hasDerivAt w.run

lemma Walk.cd_spot (w : Walk k g a l.1) (hl : rad l.2 < 1) : ContDiffAt ℝ k (a.spot g) l :=
  (w.static.spot rfl hl).contDiffAt

lemma Walk.live (w : Walk k g a l.1) (hl : rad l.2 < 1) : Live g a l :=
  live_of hl w.sliced w.mat_pull w.velocity ((w.cd_spot hl).differentiableAt w.k0)

lemma Visit.ev_walk_zero (v : Visit k g a 0 g' a') {j : ℕ∞ω} (j1 : 1 ≤ j) (hj : j ≤ ∞)
    (hg : ∀ x : Hy (V 4), Near (𝓝 a.event) x → Ev (Sliced (g' x) ∧ ContDiffAt ℝ j g' x))
    {t : Hy ℝ} (ht : Near (𝓝 0) t) :
    Ev (Walk j g' a' t) := by
  have H : Ev (∀ s ∈ uIcc 0 t,
      Sliced (g' (a'.center g' s)) ∧ ContDiffAt ℝ j g' (a'.center g' s)) := by
    refine ev_forall.mpr fun s => ev_imp.mpr fun hs => hg _ ?_
    rw [← Node.center_zero g]
    apply v.center.near
    exact (tendsto_const_nhds.uIcc ht).of_smallSets hs
  exact ((v.ev_valid.and (v.center_run.2 t ht)).and H).mono fun h => ⟨j1, hj, h.1.1, h.1.2, h.2⟩

section

variable (k1 : 1 ≤ k) (hk : k ≤ ∞) (hv : a.Valid g) (ha : Near (𝓝 a) a')
include k1 hk hv ha

lemma mkVisit (along : ∀ s ∈ uIcc 0 t,
    Sliced (g (a.center g s)) ∧ TendsCAt k uf (@g') g (a.center g s))
    (run : (Node.drift g).Lives 0 a.event t) : Visit k g a t g' a' where
  k1 := k1
  order := hk
  valid := hv
  run := run
  along s h := ⟨(along s h).1, (along s h).2.contDiffAt⟩
  node := ha
  metric s h := (along s h).2

omit hk hv ha in
private lemma domain {s : ℝ} {x} (hs : Sliced (g x)) (hg : ContDiffAt ℝ k g x) :
    (s, x) ∈ (Node.drift g).domain :=
  ((hg.of_le k1).sliceNormal hs).comp (f := Prod.snd) (s, x) contDiffAt_snd

lemma visit_zero (hs : Sliced (g a.event)) (hg : TendsCAt k uf (@g') g a.event) :
    Visit k g a 0 g' a' :=
  mkVisit k1 hk hv ha (by simpa using And.intro hs hg)
    ((drift_good g).lives_refl (domain k1 hs hg.contDiffAt))

lemma visit_near (hs : ∀ᶠ x in 𝓝 a.event, Sliced (g x))
    (hg : ∀ᶠ x in 𝓝 a.event, TendsCAt k uf (@g') g x) :
    ∀ᶠ t in 𝓝 0, Visit k g a t g' a' := by
  have w := visit_zero k1 hk hv ha hs.self_of_nhds hg.self_of_nhds
  have n := w.center.contDiffAt.continuousAt.tendsto
  rw [Node.center_zero] at n
  filter_upwards [(tendsto_const_nhds.uIcc tendsto_id).eventually
    (n.eventually (hs.and hg)).smallSets,
    ((drift_good g).isOpen_life _ _).mem_nhds w.run] with t H r
  exact mkVisit k1 hk hv ha H r

lemma visit_axis (ax : ∀ s ∈ uIcc 0 t, a.Axis g s)
    (hg : ∀ s ∈ uIcc 0 t, TendsCAt k uf (@g') g (a.center g s)) :
    Visit k g a t g' a' := by
  refine mkVisit k1 hk hv ha (fun s h => ⟨(ax s h).sliced, hg s h⟩) ?_
  exact ⟨a.center g, fun s h =>
    ⟨domain k1 (ax s h).sliced (hg s h).contDiffAt,
     (ax s h).center_velocity.hasDerivWithinAt⟩, Node.center_zero ..⟩

end

/-! ### Convergence corollaries -/

private lemma cap : ∀ᶠ l : Label in 𝓝 0, rad l.2 < 1 :=
  (continuous_rad.comp continuous_snd).continuousAt.eventually (gt_mem_nhds (by simp))

private lemma order1 {m : ℕ} (hm : 2 ≤ m) : 1 ≤ (m : ℕ∞ω) := by
  exact_mod_cast show 1 ≤ m by omega

theorem tends_spot {g : Met} {a : Node} {l : Label} (hv : a.Valid g)
    {g' : Hy Met} {a' : Hy Node} (ha : Near (𝓝 a) a') {m : ℕ} (hm : 2 ≤ m)
    (hl : rad l.2 < 1)
    (hc : ∀ s ∈ uIcc 0 l.1, a.Axis g s)
    (hg : ∀ s ∈ uIcc 0 l.1, TendsCAt m uf (@g') g (a.center g s)) :
    TendsCAt m uf (fun _ => a'.spot g') (a.spot g) l :=
  (visit_axis (order1 hm) (WithTop.coe_le_coe.mpr le_top) hv ha hc hg).spot rfl hl

lemma spot_near (hv : a.Valid g) (ha : Near (𝓝 a) a') {m : ℕ} (hm : 2 ≤ m)
    (hg : ∀ᶠ x in 𝓝 a.event, TendsCAt m uf (@g') g x)
    (hs : ∀ᶠ x in 𝓝 a.event, Sliced (g x)) :
    ∀ᶠ l in 𝓝 (0 : Label), TendsCAt m uf (fun _ => a'.spot g') (a.spot g) l := by
  have v := visit_near (order1 hm) (WithTop.coe_le_coe.mpr le_top) hv ha hs hg
  filter_upwards [cap, (continuous_fst.tendsto (0 : Label)).eventually v] with l hl w
    using w.spot rfl hl

lemma live_near (hr : Regular g a.event) (hv : a.Valid g) :
    ∀ᶠ l in 𝓝 (0 : Label), Live g a l := by
  have v := visit_near (k := 2) (g' := g) (by decide) (by decide) hv (.const a) hr.sliced_near
    ((hr.cd.eventually (by simp)).mono fun _ h => h.tendsCAt)
  filter_upwards [cap, (continuous_fst.tendsto (0 : Label)).eventually v] with l hl w
    using w.live hl

/-! ## Contact and nonconjugacy

The transversality test at the destination is phrased
independently of how many charts the flight uses. First a vertical test
fixing the event, then with the proper-time parameter. -/

/-- Differential properties of a shot ending at `F (u, t)` with covector `q`. -/
structure Shot (F : Sky × ℝ → V 4) (g : Met) (u : Sky) (t : ℝ) (q : V 4) : Prop where
  diff : DifferentiableAt ℝ F (u, t)
  time (v) : fderiv ℝ F (u, t) v 0 = v.2
  contact (v) : q ⬝ᵥ fderiv ℝ F (u, t) v = u.cov g ⬝ᵥ v.1.1

def VerticalOK (F : Sky × ℝ → V 4) (u : Sky) (t : ℝ) : Prop :=
  ∀ w, fderiv ℝ F (u, t) ((0, w), 0) = 0 → ∃ r : ℝ, w = r • u.2

def beam (F : Sky × ℝ → V 4) (g : Met) (a : Node) (x : V 4) : V 4 :=
  F (a.spot g (Label.unpack x), x 0)

/-- Spatial part as a label. -/
def unpackL : V 4 →L[ℝ] Label :=
  ((ContinuousLinearMap.proj 0).prod (spCLM 2)).comp (spCLM 3)

namespace Shot

variable {F : Sky × ℝ → V 4} {q : V 4}
variable (s : Shot F g (a.spot g l) t q) (h : Live g a l)
include s h

lemma beam_D (v) :
    fderiv ℝ (beam F g a) (l.pack t) v =
      fderiv ℝ F (a.spot g l, t) (fderiv ℝ (a.spot g) l (Label.unpack v), v 0) := by
  have e : unpackL (l.pack t) = l := Label.unpack_pack l t
  have d := h.diff.hasFDerivAt
  have d' := s.diff.hasFDerivAt
  rw [← e] at d d'
  have j := (d.comp _ unpackL.hasFDerivAt).prodMk (hasFDerivAt_apply 0 _)
  have r := (d'.comp (f := fun x => (a.spot g (unpackL x), x 0)) (l.pack t) j).fderiv
  rw [e] at r
  exact congrArg (· v) r

lemma beam_contact (v) :
    q ⬝ᵥ fderiv ℝ (beam F g a) (l.pack t) v = (Label.unpack v).1 := by
  rw [s.beam_D h, s.contact, h.contact]

lemma beam_time (v) :
    fderiv ℝ (beam F g a) (l.pack t) v 0 = v 0 := by rw [s.beam_D h, s.time]

lemma beam_inj (z : VerticalOK F (a.spot g l) t) {v : V 4}
    (e : fderiv ℝ (beam F g a) (l.pack t) v = 0) : v = 0 := by
  have c : (Label.unpack v).1 = 0 := by rw [← s.beam_contact h, e, dotProduct_zero]
  have τ : v 0 = 0 := by rw [← s.beam_time h v, e]; rfl
  rw [s.beam_D h, τ, ← Prod.eta (fderiv ℝ _ _ _), h.center, c, zero_smul] at e
  obtain ⟨r, hr⟩ := z _ e
  rw [← Label.pack_unpack v, τ, h.vertical _ c r hr]
  exact Label.pack_unpack 0

lemma beam_det (z : VerticalOK F (a.spot g l) t) :
    (jacmat (beam F g a) (l.pack t)).det ≠ 0 := by
  refine mulVec_injective_iff_det_ne.mp fun v w e => sub_eq_zero.mp (s.beam_inj h z ?_)
  rw [← jacmat_mulVec, mulVec_sub, e, sub_self]

end Shot

/-! ### One chart -/

def endpoint (g : Met) (u : Sky × ℝ) : V 4 := (Sky.atTime g u.1 u.2).1

private def castL : Sky × ℝ →L[ℝ] ℝ × Phase × ℝ :=
  open ContinuousLinearMap in
  let x := (fst ℝ (V 4) (V 3)).comp (fst ℝ Sky ℝ)
  ((ContinuousLinearMap.proj 0).comp x).prod
    ((((spCLM 3).comp x).prod ((snd ..).comp (fst ..))).prod (snd ..))

variable {u : Sky}

section
variable (h : Lives g u.t u.phase t)
include h

private lemma d_endpoint : HasFDerivAt (endpoint g)
    ((fderiv ℝ (inputs (event g)) (u.t, u.phase, t)).comp castL) (u, t) :=
  (h.cd1_event.differentiableAt one_ne_zero).hasFDerivAt.comp (f := castL) (u, t)
    castL.hasFDerivAt

lemma shot :
    Shot (endpoint g) g u t ((Sky.atTime g u t).cov g) := by
  have d := (d_endpoint h).differentiableAt
  refine ⟨d, fun v => ?_, fun v => ?_⟩
  · have e := (hasFDerivAt_apply 0 _).comp _ d.hasFDerivAt
    exact congrArg (· v) (e.unique hasFDerivAt_snd)
  · have c := h.contact (v.1.1 0) v.1.phase v.2
    have b : cov g u.t u.phase = u.cov g := by rw [cov, Sky.phase, Sky.t, tx_sp]; rfl
    rw [b, show v.1.phase.1 = sp v.1.1 from rfl, tx_sp] at c
    rw [(d_endpoint h).fderiv]
    exact c

lemma d_vertical (w) :
    fderiv ℝ (endpoint g) (u, t) ((0, w), 0) =
      tx 0 (phaseD (ray g) u.t u.phase t (0, w)).1 := by
  have d := (txCLE 3).hasFDerivAt.comp (u.t, u.phase, t) (hasFDerivAt_snd.snd.prodMk
    (h.cd1.differentiableAt one_ne_zero).hasFDerivAt.fst)
  rw [(d_endpoint h).fderiv, phaseD_eq h.cd1]
  exact congrArg (· (0, (0, w), 0)) d.fderiv

lemma vertical_lens [LensAPI] (hl : Geometry.Lens g u.t u.phase t) :
    VerticalOK (endpoint g) u t := by
  intro w hw
  refine h.lens_radial_iff.mp hl w ?_
  rw [d_vertical h] at hw
  rw [← sp_tx 0 (phaseD (ray g) _ _ _ _).1, hw]
  rfl

end

/-! ## Assembly -/

theorem makeAPI [LensAPI] : API where
  live hr hv := (live_near hr hv).self_of_nhds
  spot hv _ _ ha _ hm hg hs hs' := by
    have visit := visit_zero (order1 hm) (WithTop.coe_le_coe.mpr le_top) hv ha hs hg
    refine ⟨visit.spot rfl cap.self_of_nhds, fun l hl => ?_, fun cd l hl => ?_⟩
    · have w := visit.ev_walk_zero visit.k1 visit.order
        (fun x hx => (hs' x hx).and (hg.ev_contDiffAt hx (by simp))) hl.fst
      exact (w.and (hl.ev cap)).mono fun h => h.1.live h.2
    · have w := visit.ev_walk_zero (j := ∞) (by decide) le_rfl
        (fun x hx => (hs' x hx).and (cd x hx)) hl.fst
      exact (w.and (hl.ev cap)).mono fun h => h.1.cd_spot h.2
  map_contact h ht := (shot ht).beam_contact h
  lens h ht hl := (shot ht).beam_det h (vertical_lens ht hl)

end Shooting
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Shooting.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
