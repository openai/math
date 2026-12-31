module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Cut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.DilationAPI
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CylLocUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDiffeo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Assemble
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Active
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatCNice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SphereStress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasCoeff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts

/-!
# Recording

Exact fields and prices for the trace theorem (part of Ri1; Ri6.2).
Here we do not use the statistical form of the waves: only the
remainder estimates, equation, and size information at the anchor.
Includes the argument selecting the offsets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Recording

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Micro Render Stat Stat.D _root_.Set _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
  Topology _root_.ContDiff
sb_fix_matrix

local notation "N" => Freq.N

/-!
## The macroscopic frame on the trace disks

This includes the extension of the effective fields and the stress
response law in their coordinates.
-/

section

open EAlg Attach.Door
local notation "M" => Mat 4 4
local notation "W" => Ten ℝ

/-! ### Room and uprightness -/

local notation "mat₄" => EAlg.mat

def metrics : Set W := {a | Sliced (mat₄ a)}

theorem sliced_open : IsOpen metrics := by
  rw [show metrics = mat₄ ⁻¹' {g | g.IsSymm → Sliced g} by
    ext x
    exact (imp_iff_right (isSymm_mat x)).symm]
  exact isOpen_sliced.preimage EAlg.mat.continuous

private def safe (k : ℝ) (g : W) : Prop :=
  ∀ Q : Pattern, Q.Good → k * Q.u < Q.B → Q.Upright (fun _ => mat₄ g)

private theorem threshold (g : W) :
    ∃ k : ℝ, g ∈ metrics → ∀ᶠ g' in 𝓝 g, safe k g' := by
  by_cases hs : g ∈ metrics
  · obtain ⟨C,hC,hv⟩ := Sliced.eventually_speed hs
    obtain ⟨k,-,hk⟩ := Pattern.gentle _ hC
    use k
    intro _
    filter_upwards [EAlg.mat.continuous.continuousAt.eventually hv,
      sliced_open.eventually_mem hs] with g' hv hs Q hQ h
    refine hk _ _ hQ h (fun _ _ => hs) (fun _ _ v hh => (norm_sp_le v).trans ?_)
    obtain ⟨hb,hn⟩ := (Sliced.causal_iff hs).mp hh
    exact hv v hn hb
  · exact ⟨0, fun h => False.elim (hs h)⟩

variable {P : Hy Plan} {ℓ : Hy ℝ}

theorem upright_const (r : Room P ℓ) {g : Hy W} (h : Halo 1 metrics g) :
    Ev ((P.pat ℓ).Upright (fun _ => mat₄ g)) := by
  choose k hk using threshold
  obtain ⟨a,ha,hs,hn⟩ := h
  filter_upwards [r.good, r.large _ (ha.map k),
    hn.ev ((ha.map k).map safe) (hs.mono fun h => hk a h)] with _ hg hl h
  exact h _ hg (by change _ * 1 < _; rwa [mul_one])

theorem clean (r : Room P ℓ) {g : Hy Tensor} (n : ℕ)
    (cd : Ev (∀ z, z ≠ 0 → ContDiffAt ℝ n g z))
    (hs : ∀ z : Hy (V 4), Ev (z ≠ 0) → Halo 1 metrics (g z)) :
    Ev (P.Clean n ℓ (Cyl.met g)) := by
  have he : Ev (∀ z : V 4, z ≠ 0 → g z ∈ metrics ∧
      (P.pat ℓ).Upright (fun _ => mat₄ (g z))) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz =>
      ((hs z hz).mem sliced_open).and (upright_const r (hs z hz))
  filter_upwards [r.good, r.rpos, he, cd] with _ hg hr h hc
  exact ⟨hr,hg,fun z hz => (h z hz).2 z hz,fun hz => (h _ hz).1,
    fun hz => EAlg.mat.contDiff.comp_contDiffAt _ (hc _ hz)⟩

open Ultra.Budget

theorem sliced_pane (r : Room P ℓ) (i : Side) {x : Hy (V 3)}
    (hx : ‖x‖ ≲[sharp] 1) {g : Hy W}
    (h₁ : Halo 1 metrics g) (h₂ : Halo 2 metrics g) :
    Halo 2 {H | Sliced H} (pull (mat₄ g) (pane P ℓ i x)) := by
  let f : Hy (W × V 3 → M) := fun z => pull (mat₄ z.1) (pane P ℓ i z.2)
  obtain ⟨a,ha,-,hn⟩ := h₂.prod (.univ_of_norm hx)
  have hag : Halo 1 metrics a.1 := by
    apply h₁.perturb
    have h := (nearAt_nhds_iff (ha.map Prod.fst)).mp
      (hn.map (.const Prod.fst) (.of_forall (fun [_] => continuous_fst.continuousAt)))
    simp only [dist_comm] at h ⊢
    exact fun hh => h (hh.mono (level_mono (by decide)))
  have hp : Std 2 (pane P ℓ i) := by
    refine (r.plan.map (fun P => pane P 0 i)).congr (.of_forall ?_)
    intro; funext x; unfold pane; rw [Plan.jac_cut_eq P ℓ i]
  have hf : Std 2 f := by unfold f; ustd [hp]
  refine ⟨f a, by ustd [ha, hf], ?_, hn.map hf ?_⟩
  · exact (clean r (g := fun _ => a.1) 1 (.of_forall (fun [_] _ _ => contDiffAt_const))
      (fun _ _ => hag)).mono fun h => h.sliced_cut i _
  · filter_upwards [r.big] with _ hb
    exact ((EAlg.mat.continuous.comp continuous_fst).pull
      ((Plan.cd_jac_cut hb i).continuous.comp
        (continuous_const.prodMk (continuous_const.tx continuous_snd)))).continuousAt

/-! ### Algebra of the densitized stress -/

/-- Sending the cylinder stress field (with its conventions on slots and weights)
into disk coordinates for a densitized contravariant tensor. -/
def send (z : V 4) (F : M) : W →L[ℝ] M :=
  (|F.det| / rad z ^ 2) • (frame F⁻¹ᵀ).comp dualMat

/-- Reading a metric perturbation back into cylinder slots. -/
def receive (F : M) : M →L[ℝ] W :=
  ten.comp (frame F⁻¹)

theorem receive_frame {F : M} (hF : F.det ≠ 0) (u : W) :
    receive F (frame F (mat₄ u)) = u := by
  have he := Matrix.mul_nonsing_inv F (isUnit_iff_ne_zero.mpr hF)
  change ten (pull (pull _ _) _) = _
  rw [pull, pull, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, he,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, he, Matrix.mul_one, ten_mat]

theorem pull_eq {F : M} (hF : F.det ≠ 0) {z : V 4} (hz : z ≠ 0) {g : W}
    (hd : (mat₄ g).det ≠ 0) {T : M} (hs : T.IsSymm) {c : W}
    (hc : c = rad z ^ 2 • (raise g *ᵥ ten T)) :
    pull T F = lower (pull (mat₄ g) F) (send z F c) := by
  rw [lower, det_pull, abs_mul, abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, hc, send, smul_apply,
    ContinuousLinearMap.comp_apply, map_smul, dualMat_raise, mat_ten_of_isSymm hs]
  simp only [dvol, frame_apply, pull, Matrix.transpose_transpose, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  have hz' := (rad_eq_zero.not.mpr hz)
  have hf := abs_ne_zero.mpr hF
  have hg := Real.sqrt_pos.mpr (abs_pos.mpr hd)
  rw [show _ * _ = (1 : ℝ) from ?_, one_smul]
  · have ft (A : M) : F⁻¹ᵀ * (Fᵀ * A) = A := by
      rw [← Matrix.mul_assoc, ← Matrix.transpose_mul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF),
        Matrix.transpose_one, Matrix.one_mul]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _
      (isUnit_iff_ne_zero.mpr hF), ft]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd),
      Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]
  · field_simp

theorem ein_symm [CurvatureAPI] {g : Tensor} {z : V 4}
    (hs : Sliced (Cyl.met g z)) (hc : ContDiffAt ℝ 2 g z) :
    (Coord.einstein (Cyl.met g) z).IsSymm := by
  have hm : Coord.IsMetricAt 2 (Cyl.met g) z := mat_isMetricAt hc hs.det_ne
  exact hm.isSymm_ricci.sub (hs.isSymm.smul _)

theorem pull_grav [GeometryAPI] [CurvatureAPI] {g : Tensor} {z : V 4} (hz : z ≠ 0)
    (hs : Sliced (Cyl.met g z)) (hc : ContDiffAt ℝ 2 g z)
    {F : M} (hF : F.det ≠ 0) :
    pull (Coord.einstein (Cyl.met g) z) F =
      lower (pull (Cyl.met g z) F) (send z F (grav g z)) :=
  pull_eq hF hz hs.det_ne (ein_symm hs hc) (grav_einstein hz hs.det_ne hc)

variable {d : Hy Core}

private theorem profiles (h : Context d) :
    Ev (∀ z, Gas.Profile 2 (Gas.light d.g (d.launch ^ 2) z)) := by
  filter_upwards [h.sound, (h.launch 1).mem] with _ hs hb
  obtain ⟨_, hs⟩ := hs
  obtain ⟨_, hb⟩ := hb
  have hb₂ := (Gas.phaseGauge_ball.mp hb).mul (Gas.phaseGauge_ball.mp hb)
  obtain ⟨_,hr⟩ := (hs.sol (B := d.launch ^ 2)
    ⟨_, by rw [sq]; exact hb₂⟩).reg
  exact (Gas.phaseGauge_ball.mp hr).isPhase.profile

theorem defects [GeometryAPI] [CurvatureAPI] (h : Context d)
    (cd : Ev (∀ z, z ≠ 0 → ContDiffAt ℝ 2 d.g z)) :
    Ev (∀ z, z ≠ 0 → ∀ F : M, F.det ≠ 0 →
      pull (cylDefect (Cyl.met d.g) (glow d) z) F =
        lower (pull (Cyl.met d.g z) F) (send z F (d.stress z))) := by
  filter_upwards [cd, h.good, h.exact, profiles h] with _ hc hs he hp z hz F hF
  have hm := hs z hz
  refine pull_eq hF hz hm.det_ne
    ((ein_symm hm (hc _ hz)).sub (Gas.isSymm_tensor _ _)) ?_
  exact (congrFun (Eq.symm he) z).trans (stressOp_apply hz hm (hc _ hz) (hp z))

/-! ### Fields on the torus -/

def feedback (g s : W) : W →L[ℝ] W :=
  (Gravity.stressJ g s).mulVecLin.toContinuousLinearMap

theorem cd_frame : ContDiff ℝ ∞ frame :=
  contDiff_clm_apply_iff.mpr fun _ => contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_const.pull contDiffAt_id

theorem cd_feedback (y : W × W) (hy : y.1 ∈ metrics) :
    ContDiffAt ℝ ∞ (fun x : W × W => feedback x.1 x.2) y := by
  have hm : ContDiff ℝ ∞ (fun A : Matrix _ _ ℝ =>
      (A.mulVecLin.toContinuousLinearMap : W →L[ℝ] W)) :=
    contDiff_clm_apply_iff.mpr fun _ => contDiff_iff_contDiffAt.mpr fun _ =>
      contDiffAt_id.matrix_mulVec contDiffAt_const
  exact hm.comp_contDiffAt y (Gravity.stressJ_cd contDiffAt_fst contDiffAt_snd
    (show Sliced _ from hy).det_ne)

theorem cd_send (y : V 4 × M) (hz : y.1 ≠ 0) (hf : y.2.det ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : V 4 × M => send x.1 x.2) y :=
  ((contDiffAt_snd.matrix_det.norm ℝ hf).div (((contDiffAt_rad hz).comp _ contDiffAt_fst).pow 2)
    (pow_ne_zero _ (rad_eq_zero.not.mpr hz))).smul
    ((cd_frame.comp_contDiffAt y (contDiffAt_snd.matrix_inv hf).matrix_transpose).clm_comp
      contDiffAt_const)

theorem cd_receive (F : M) (h : F.det ≠ 0) : ContDiffAt ℝ ∞ receive F :=
  contDiffAt_const.clm_comp (cd_frame.comp_contDiffAt F (contDiffAt_id.matrix_inv h))

section
variable (P : Plan) (ℓ : ℝ) (i : Side)

def post (x : V 3) := site P ℓ i (retract x)
def glass (x : V 3) := pane P ℓ i (retract x)
def image (x : V 3) := (frame (glass P ℓ i x)).comp mat₄
def stamp (x : V 3) := send (post P ℓ i x) (glass P ℓ i x)
end

/-- Periodic background fields and stress response. -/
def scenery (d : Hy Core) (P : Hy Plan) (ℓ : Hy ℝ) (i : Side) : Fields where
  base0 x := image P ℓ i x (d.g (post P ℓ i x))
  base1 x := i.sign • image P ℓ i x (pd 0 d.g (post P ℓ i x))
  stress0 x := stamp P ℓ i x (d.stress (post P ℓ i x))
  respond x := ((stamp P ℓ i x).comp
    (feedback (d.g (post P ℓ i x)) (d.stress (post P ℓ i x)))).comp
      (receive (glass P ℓ i x))

section
open Rh
variable (r : Room P ℓ) (i : Side)
include r

theorem floors : Ev (∀ x, 0.9 ≤ ‖site P ℓ i x‖) :=
  (r.big.and r.offset).mono fun h => site_floor h.1 h.2.le i

theorem sites : Ev (∀ x, site P ℓ i x ≠ 0) :=
  (floors r i).mono fun h x => norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (h x))

variable [TorBoxAPI]

omit r in
private theorem retract_macro : Macro retract 1 :=
  .of_jet (.of_forall per_retract) retract_jet

theorem post_macro : Macro (post P ℓ i) 1 :=
  retract_macro.comp fun x => r.site_jet i (retract_macro.bound x)

theorem post_halo (x : Hy (V 3)) : Halo 2 {a | a ≠ 0} (post P ℓ i x) := by
  apply (Halo.univ_of_norm ((post_macro r i).bound x)).punctured
  have h : Ev (0.9 ≤ ‖post P ℓ i x‖) := (floors r i).mono fun h => h _
  ugrow [h]

theorem glass_macro : Macro (glass P ℓ i) 1 :=
  retract_macro.comp fun x => r.pane_jet i (retract_macro.bound x)

theorem glass_halo (x : Hy (V 3)) : Halo 2 {F | F.det ≠ 0} (glass P ℓ i x) :=
  r.pane_halo i (retract_macro.bound x)

theorem image_macro : Macro (image P ℓ i) 1 :=
  (glass_macro r i).comp fun x => (glass_halo r i x).allJetAt
    (fun _ _ => cd_frame.contDiffAt.clm_comp contDiffAt_const)

theorem stamp_macro : Macro (stamp P ℓ i) 1 :=
  ((post_macro r i).prod (glass_macro r i)).comp
    (φ := fun y => send y.1 y.2) fun x =>
      ((post_halo r i x).prod (glass_halo r i x)).allJetAt
        (fun _ h => cd_send _ h.1 h.2)

theorem post_cn {f : Hy Tensor} (h : CNice sharp 1 1 f) (x : Hy (V 3)) :
    AllJetAt sharp 1 f (post P ℓ i x) := by
  have hd : rad (post P ℓ i x) ≐[sharp] 1 := r.site_rad i (retract_macro.bound x)
  apply NiceAt.one_iff.mp
  exact (h.niceAt ((sites r i).mono fun h => h (retract x))).mono_freq
    (by unfold post at hd; ugrow [hd]) (by unfold post at hd; ugrow [hd])

end

/-! ### Staging and coordinate identities -/

theorem zone_small (r : Room P ℓ) : Ev (∀ x, region P x → rad x ≤ 0.01) := by
  filter_upwards [r.room, r.rpos] with _ h hr x hx
  exact ρ_small hr (le_trans hx (by linarith only [h,hr]))

theorem zone_retract (r : Room P ℓ) : Ev (∀ x, region P x → retract x = x) :=
  (zone_small r).mono fun h x hx => retract_id ((h x hx).trans (by norm_num))

theorem cutMetric_site (P : Plan) (ℓ : ℝ) (i : Side) (g) (x) :
    P.cutMetric ℓ i g (tx 0 x) = pull (g (site P ℓ i x)) (pane P ℓ i x) := rfl

theorem cutMetric_dt {P : Plan} {ℓ : ℝ} (i : Side)
    (hb : 2 < P.B) (hp : (P.pat ℓ).Good) {g : Tensor} {x}
    (hg : DifferentiableAt ℝ g (site P ℓ i x)) :
    pd 0 (P.cutMetric ℓ i (Cyl.met g)) (tx 0 x) =
      i.sign • frame (pane P ℓ i x) (mat₄ (pd 0 g (site P ℓ i x))) := by
  let f y := (frame (pane P ℓ i y)).comp mat₄
  have hb' : 0 < P.B := by linarith only [hb]
  rw [show P.cutMetric ℓ i (Cyl.met g) =
    fun z => (f ∘ sp) z ((g ∘ P.cut ℓ i) z) by
    funext z
    change pull _ (jacmat _ _) = _
    rw [jac_cut _ _ _ hb']; rfl]
  have hd : ContDiff ℝ ∞ f :=
    (cd_frame.comp ((Plan.cd_jac_cut hb i).comp
      (contDiff_const.prodMk (contDiff_const.tx contDiff_id)))).clm_comp contDiff_const
  have hs := (spCLM 3).differentiableAt (x := tx 0 x)
  have hf := hd.differentiable (by simp) (sp (tx 0 x))
  have hc := (Plan.cd_cut hp i).differentiable (by simp) (tx 0 x)
  unfold site at hg
  rw [pd_clm_apply (hf.comp _ hs) (hg.comp _ hc), pd_comp hf hs, pd_comp hg hc]
  have hsp : pd 0 sp (tx 0 x) = 0 := by
    change fderiv ℝ (spCLM 3) _ _ = _
    rw [ContinuousLinearMap.fderiv]
    exact sp_single_zero 1
  have hcut : pd 0 (P.cut ℓ i) (tx 0 x) = i.sign • Pi.single 0 1 := by
    rw [pd, ← jacmat_mulVec, cut_mulVec _ _ _ hb']
    simp [sp_single_zero, tx_single_zero, ← Pi.single_smul]
  rw [hsp, map_zero, zero_apply, zero_add, hcut, map_smul,
    map_smul, Function.comp_apply, sp_tx]
  rfl

open Rh ContinuousLinearMap

section
variable [TorBoxAPI] {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

private theorem act {L : Stage (E →L[ℝ] F)} {v}
    (hl : Macro L 1) (hv : Macro v 1) : Macro (fun x => L x (v x)) 1 :=
  (hl.bilin hv (ContinuousLinearMap.id ℝ _)).trans (by ugrow [])

private theorem comp {L : Stage (F →L[ℝ] G)} {v : Stage (E →L[ℝ] F)}
    (hl : Macro L 1) (hv : Macro v 1) : Macro (fun x => (L x).comp (v x)) 1 :=
  (hl.bilin hv (compL ℝ _ _ _)).trans (by ugrow [])
end

theorem panes (r : Room P ℓ) (i : Side) :
    Ev (∀ x, (pane P ℓ i x).det ≠ 0) :=
  (r.good.and r.rpos).mono fun h _ => Plan.det_cut h.1 i h.2 _

theorem staging [TorBoxAPI] [GeometryAPI] [CurvatureAPI]
    (r : Room P ℓ) (h : Context d) : Staging d P ℓ (scenery d P ℓ) := by
  have hc (n : ℕ) : Ev (∀ z, z ≠ 0 → ContDiffAt ℝ n d.g z) :=
    (h.g.cd (.of_forall one_ne_zero) n).mono fun h _ => h.contDiffAt
  have hc₂ : Ev (∀ z, z ≠ 0 → ContDiffAt ℝ 2 d.g z) := by exact_mod_cast hc 2
  have cl n := clean r n (hc n) (fun _ => h.halo)
  refine ⟨r,cl,fun i => ?_,fun _ => .of_forall rfl⟩
  have mg := (post_macro r i).comp (post_cn r i h.g)
  have ms := (post_macro r i).comp (post_cn r i h.stress)
  have hn (x : Hy (V 3)) : Ev (post P ℓ i x ≠ 0) := (sites r i).mono fun h => h _
  constructor
  · exact act (image_macro r i) mg
  · exact (act (image_macro r i) ((post_macro r i).comp
      (fun x => (post_cn r i h.g x).pd 0))).map (i.sign • ContinuousLinearMap.id ℝ _)
  · exact act (stamp_macro r i) ms
  · exact comp (comp (stamp_macro r i)
      ((mg.prod ms).comp (φ := fun y => feedback y.1 y.2) fun x =>
        ((h.metric (hn x)).prod (.univ_of_norm (ms.bound x))).allJetAt
          (fun _ h => cd_feedback _ h.1)))
        ((glass_macro r i).comp fun x =>
          (glass_halo r i x).allJetAt cd_receive)
  · exact (cl 0).mono fun h x => h.sliced_cut i (retract x)
  · exact fun x => sliced_pane r i (retract_jet x).val (h.halo (hn x)) (h.metric (hn x))
  · exact .of_forall fun [_] _ => ((isSymm_mat _).pull _).smul _
  · filter_upwards [zone_retract r] with _ hr x hx
    change _ = P.cutMetric ℓ i (Cyl.met d.g) (tx 0 (retract x))
    rw [hr x hx]
  · filter_upwards [zone_retract r, hc₂, sites r i, r.big, r.good] with _ hr hc hs hb hp x hx
    rw [cutMetric_dt i hb hp ((hc _ (hs x)).differentiableAt (by decide))]
    simp only [scenery, image, post, glass, hr x hx, comp_apply]
  · filter_upwards [zone_retract r, defects h hc₂, sites r i, panes r i] with _ hr he hs hp x hx
    simp only [scenery, stamp, image, post, glass, hr x hx]
    exact he _ (hs x) _ (hp x)

end

/-!
## Sampling on a mesh of times

We need an internal good-slice ticket; the fields to which we apply this
are internal. Evaluate the sliced cost (spatial Sobolev norm) via a
finite spacetime Fourier polynomial with large bandwidth, much larger
than the effective spectrum. On an even finer grid, character
orthogonality gives exact averaging.
-/

section

open scoped ComplexConjugate

def time (q j : ℕ) := (j : ℝ) / q

def spindle (m : ℤ) (t : ℝ) := cis (2 * Real.pi * m * t)

private theorem spindle_sum_zero {m : ℤ} (hn : m ≠ 0) {q : ℕ} (hq : |m| < q) :
    (∑ j ∈ Finset.range q, spindle m (time q j)) = 0 := by
  have hp : 0 < q := by have := abs_nonneg m; omega
  have hz : (q : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let ζ : ℂ := Complex.exp (m / q * (2 * Real.pi * Complex.I))
  have he (j : ℕ) : spindle m (time q j) = ζ ^ j := by
    rw [spindle, time, cis]; unfold ζ; rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have h1 : ζ ^ q = 1 := by
    unfold ζ
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨m, by field_simp⟩
  have hne : ζ ≠ 1 := by
    intro h
    obtain ⟨n, he⟩ := Complex.exp_eq_one_iff.mp h
    have ht : (m : ℂ) = n * q :=
      (div_eq_iff hz).mp (mul_right_cancel₀ (by
        exact mul_ne_zero (mul_ne_zero (by norm_num)
          (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) he)
    have het : m = n * (q : ℤ) := by exact_mod_cast ht
    rw [het, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ q)] at hq
    have hnp : n ≠ 0 := fun h => hn (by rw [het, h, zero_mul])
    exact hq.not_ge (le_mul_of_one_le_left (by omega) (by have := abs_pos.mpr hnp; omega))
  simp only [he]; rw [geom_sum_eq hne, h1, sub_self, zero_div]

private theorem average_row (I : Finset ℤ) (c : ℤ → ℂ) {q : ℕ}
    (hq : ∀ m ∈ I, ∀ n ∈ I, |m - n| < q) :
    (∑ j ∈ Finset.range q, ‖∑ m ∈ I, c m * spindle m (time q j)‖ ^ 2) =
      q * ∑ m ∈ I, ‖c m‖ ^ 2 := by
  have he (m n : ℤ) (t : ℝ) :
      c m * spindle m t * (conj (c n) * conj (spindle n t)) =
      c m * conj (c n) * spindle (m - n) t := by
    rw [mul_mul_mul_comm, spindle, spindle, conj_cis, ← cis_add, spindle,
      Int.cast_sub]; ring_nf
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum, he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m hm
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem m hm]
  · simp [spindle]
  · intro n hn hne
    rw [← Finset.mul_sum, spindle_sum_zero (sub_ne_zero.mpr hne) (hq n hn m hm),
      mul_zero]

variable (B : ℕ)

def interval := Finset.Icc (-(B : ℤ)) B

def cluster : Finset (Λ 3) :=
  Fintype.piFinset fun _ => interval B

def stack := Fin.consEquiv (n := 3) (fun _ => ℤ)

def rack : Finset (Λ 4) :=
  (interval B ×ˢ (cluster B)).map stack.toEmbedding

def cropper (a : Arr (Λ 4)) : Arr (Λ 4) :=
  (rack B : Set (Λ 4)).indicator a

def march (a : Arr (Λ 4)) (t : ℝ) (k : Λ 3) : ℂ :=
  ∑ m ∈ interval B, a (stack (m,k)) * spindle m t

/-- Spatial Fourier data on a slice, after spacetime frequency cutoff. -/
def reel (a : Arr (Λ 4)) (t : ℝ) : Arr (Λ 3) :=
  (cluster B : Set (Λ 3)).indicator (march B a t)

private theorem phase (m : ℤ) (k : Λ 3) (t : ℝ) (x : V 3) :
    osc (stack (m,k)) (tx t x) = spindle m t * osc k x := by
  rw [osc, spindle, osc, ← cis_add]
  simp [stack, freq, dotProduct, Fin.sum_univ_succ]

private theorem synth_cut {n} (s : Finset (Λ n)) (a : Arr (Λ n)) (z) :
    synth ((s : Set (Λ n)).indicator a) z = ∑ k ∈ s, osc k z * a k := by
  rw [synth_eq (summable_of_ne_finset_zero (s := s) (fun k h => indicator_of_notMem h _)),
    tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun _ hk => by rw [indicator_of_mem (Finset.mem_coe.mpr hk)]
  · intro k hk; simp [hk]

theorem synth_slice (a : Arr (Λ 4)) (t : ℝ) :
    (fun x => synth (cropper B a) (tx t x)) = synth (reel B a t) := by
  funext x
  rw [cropper, reel, synth_cut, synth_cut, rack, Finset.sum_map, Finset.sum_product,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [march, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  change osc (stack (m,k)) _ * a (stack (m,k)) = _
  rw [phase]; ring

/-- Sliced squared Sobolev norm. -/
def score (s : ℝ) (a : Arr (Λ 4)) (t : ℝ) : ℝ :=
  ∑ k ∈ cluster B, (sob s k * ‖march B a t k‖)^2

theorem score_nonneg (s a t) : 0 ≤ score B s a t :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem weight_stack {s} (hs : 0 ≤ s) (k : Λ 3) (m) :
    sob s k ≤ sob s (stack (m,k)) := by
  apply Real.rpow_le_rpow (brk_pos _).le _ hs
  apply Real.sqrt_le_sqrt
  simpa [stack, freq, Fin.sum_univ_succ] using
    (show 0 ≤ (2 * Real.pi * m)^2 from sq_nonneg _)

theorem average_score {s} (hs : 0 ≤ s) {a : Arr (Λ 4)} {r}
    (ha : Ball (sob s) a r) {q : ℕ} (hq : B * 2 < q) :
    ∑ j ∈ Finset.range q, score B s a (time q j) ≤ q * r ^ 2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (ha.bound (rack B)) (by positivity))
  rw [rack, Finset.sum_map, Finset.sum_product, Finset.sum_comm (s := interval B)]
  unfold score
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  simp only [mul_pow, march, ← Finset.mul_sum]
  rw [average_row _ (fun m => a (stack (m,k))), mul_left_comm]
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ((sob s).pos k).le (weight_stack hs k m) 2) (sq_nonneg _)
  · intro m hm n hn; rw [interval, Finset.mem_Icc] at hm hn; rw [abs_lt]; omega

theorem reel_cost {s} {a : Arr (Λ 4)} {r} {t} (hr : 0 ≤ r)
    (h : score B s a t ≤ r ^ 2) :
    TorBall (sob s) (synth (reel B a t)) r := by
  have hz k (hk : k ∉ cluster B) : reel B a t k = 0 := indicator_of_notMem hk _
  apply Ball.torBall_synth _ (summable_of_ne_finset_zero hz) (by simp)
  refine ⟨hr,fun S => ?_⟩
  rw [← Finset.sum_subset (Finset.inter_subset_left (s₂ := cluster B))]
  · refine le_trans ?_ h
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun _ _ _ => sq_nonneg _)) ?_
    exact (Finset.sum_congr rfl (fun k hk => by rw [reel,
      indicator_of_mem (Finset.mem_coe.mpr hk)])).le
  · intro k hk hn
    rw [hz k (fun hm => hn (Finset.mem_inter.mpr ⟨hk,hm⟩))]
    simp

variable [Freq]

def span : Hy ℕ := ⌈N ^ 2⌉₊
def mesh : Hy (Finset ℕ) := Finset.range span
def atDay : Hy (ℕ → ℝ) := time (8 * span)

private theorem in_rack {k : Hy (Λ 4)} (hk : ‖freq k‖ ≲ₛ N) : Ev (k ∈ rack span) := by
  have hb : Ev (‖freq k‖ < N ^ 2) := by ugrow [hk, freq_hints]
  filter_upwards [hb] with _ hh
  suffices ∀ j, k j ∈ interval span by
    refine Finset.mem_map.mpr ⟨(k 0, fun j => k j.succ), Finset.mem_product.mpr
      ⟨this _, Fintype.mem_piFinset.mpr fun _ => this _⟩, ?_⟩
    funext j
    cases j using Fin.cases <;> rfl
  intro j
  have h : |(k j : ℝ)| ≤ span := calc
    _ ≤ 2 * Real.pi * |(k j : ℝ)| :=
      le_mul_of_one_le_left (abs_nonneg _) (by linarith only [Real.two_le_pi])
    _ = ‖freq k j‖ := by simp [freq, abs_of_pos Real.pi_pos]
    _ ≤ _ := (norm_le_pi_norm (freq k) j).trans (hh.le.trans (Nat.le_ceil _))
  exact Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast h))

open Rh Ultra.Budget

theorem sample [TorBoxAPI] [PacketAPI] {s : ℝ} {r : Hy ℝ}
    (hr : Tame r) (hp : Ev (0 ≤ r))
    {f : Hy (V 4 → ℂ)} (hf : Low N f) {t : Hy ℝ}
    (h : Ev (score span s (analyze f) t ≤ r ^ 2)) :
    Sob subpow.Bound s (fun x => f (tx t x)) r := by
  let a : Hy (Arr (Λ 4)) := cropper span (analyze f)
  have ha : Soft a := hf.reg.soft.of_le fun k =>
    .of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_indicator_le_norm_self ..))
  have hd := hf.reg.sub ha.reg_synth
  have ht (k : Hy (Λ 4)) : Tiny ‖analyze (f - synth a) k‖ := by
    by_cases hk : Ev (k ∈ rack span)
    · have he : Ev (analyze (f - synth a) k = 0) := by
        filter_upwards [ha.analyze_synth, hk] with _ he hk
        rw [map_sub, he, Pi.sub_apply, sub_eq_zero]
        exact (indicator_of_mem (Finset.mem_coe.mpr hk) _).symm
      have he' := he.mono (fun h => congrArg norm h)
      simp only [norm_zero] at he'
      unfold Tiny
      ugrow [he']
    · have he : Ev (analyze (f - synth a) k = analyze f k) := by
        filter_upwards [ha.analyze_synth, ev_not.mpr hk] with _ he hk
        rw [map_sub, he, Pi.sub_apply, sub_eq_self]
        exact indicator_of_notMem hk _
      have ht : Tiny ‖analyze f k‖ := by
        by_contra hn
        exact hk (in_rack (hf.spect (spect_complex.mpr (.inl hn))))
      have he' := he.mono (fun h => congrArg norm h)
      unfold Tiny at ht ⊢
      ugrow [he',ht]
  have he := hd.fuzz_iff.mpr fun k hs =>
    (spect_complex.mp hs).elim (· (ht _)) (· (ht _))
  have hc := hd.slice t
  have hn := hc.mod.nice_of_tiny (b := subpow) (fun x => he (tx t x)) .one hr
  have hd' : Sob subpow.Bound s (fun x => (f - synth a) (tx t x)) r :=
    .lower (GBound.tor_of_jetAt hc.per fun x => NiceAt.one_iff.mp (hn x) ⌈s⌉₊) (Nat.le_ceil s)
  have hm : Sob subpow.Bound s (fun x => synth a (tx t x)) r := by
    apply GBound.of_ball
    filter_upwards [hp,h] with _ hp h
    rw [synth_slice]
    exact reel_cost span hp h
  exact (hd'.add hm).congr (.of_forall (funext fun _ => sub_add_cancel _ _))

theorem span_pos : Ev (0 < span) :=
  Freq.huge.pos.mono fun hp => Nat.ceil_pos.mpr (pow_pos hp 2)

theorem mesh_nonempty : Ev mesh.Nonempty :=
  span_pos.mono fun hp => ⟨0, Finset.mem_range.mpr hp⟩

theorem mesh_days {j : Hy ℕ} (h : Ev (j ∈ mesh)) : Ev (|atDay j| ≤ 1 / 8) := by
  filter_upwards [span_pos,h] with _ hp h
  have hh : (j : ℝ) < span := by exact_mod_cast Finset.mem_range.mp h
  unfold atDay time; push_cast; rw [abs_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)]
  linarith only [hh]

private theorem score_sum {f : Hy (V 4 → ℂ)} {s} (hs : 0 ≤ s) {R : Hy ℝ}
    (hf : f ≲g[subpow, torGauge (sob s)] R) :
    ∑ j ∈ mesh, score span s (analyze f) (atDay j) ≲ₛ span * R ^ 2 := by
  obtain ⟨A,h,hA⟩ := hf
  have he : Ev ((∑ j ∈ mesh, score span s (analyze f) (atDay j)) ≤
      8 * span * (2 * A)^2) := by
    filter_upwards [h,span_pos] with _ hf hp
    have hg := average_score span hs (TorBall.analyze_ball hf) (q := 8 * span) (by omega)
    push_cast at hg
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun _ _ _ => score_nonneg ..)) hg
  exact .trans (.of_le (.of_forall (Finset.sum_nonneg (fun _ _ => score_nonneg ..))) he)
    (by ugrow [hA])

variable {ι : Type} [Fintype ι]

theorem majority {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) {R r : Hy ℝ}
    (hr : R ≺ₛ r) {f : Hy (ι → V 4 → ℂ)}
    (hf : ∀ i, f i ≲g[subpow, torGauge (sob (s i))] R) :
    Ev (Majority mesh fun j => ∀ i, score span (s i) (analyze (f i)) (atDay j) ≤ r ^ 2) := by
  let c : Hy (ℕ → ℝ) := fun j => ∑ i, score span (s i) (analyze (f i)) (atDay j)
  have hb : ∑ j ∈ mesh, c j ≲ₛ span * R ^ 2 := by
    classical
    suffices ∀ u : Finset ι,
        ∑ i ∈ u, ∑ j ∈ mesh, score span (s i) (analyze (f i)) (atDay j) ≲ₛ span * R ^ 2 from
      .trans (.of_ev_eq (.of_forall Finset.sum_comm)) (this Finset.univ)
    intro u
    induction u using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact .zero
    | @insert i u hi ih =>
      simp only [Finset.sum_insert hi]
      exact (score_sum (hs i) (hf i)).add ih
  have hp : Ev ((0 : ℝ) < span) := span_pos.mono fun h => by exact_mod_cast h
  have hq : Ev (0 < r ^ 2) := by ugrow [hr]
  have ht : Ev ((∑ j ∈ mesh, c j) / r ^ 2 ≤ span / 2) := by ugrow [hb,hp,hr]
  filter_upwards [hq,ht] with _ hq ht
  apply majority_of_sum_le (fun j => c j / r ^ 2)
  · exact fun j _ => div_nonneg (Finset.sum_nonneg fun _ _ => score_nonneg ..) hq.le
  · intro j _ h i
    exact le_trans (Finset.single_le_sum
      (fun k _ => score_nonneg span (s k) (analyze (f k)) (atDay j)) (Finset.mem_univ i))
      ((div_lt_one hq).mp h).le
  · rwa [← Finset.sum_div, mesh, Finset.card_range]

end

/-!
## Recording on film

Put the tensor fields on a spacetime torus whose time levels will give our
disk data. The sample times above convert into small deck offsets.
-/

section

open Cyl Ultra.Budget

def shutter : ContDiffBump (0 : ℝ) := ⟨0.15, 0.2, by norm_num, by norm_num⟩

def gate (z : V 4) : ℝ := shutter (z 0) * seat (sp z)

theorem cd_gate : ContDiff ℝ ∞ gate :=
  (shutter.contDiff.comp (by fun_prop)).mul (cd_seat.comp (spCLM 3).contDiff)

theorem gate_short : Short gate := by
  intro z hz
  have h := mul_ne_zero_iff.mp hz
  have ht : ‖z 0‖ < 0.2 := by
    have hmem : z 0 ∈ Function.support ⇑shutter := h.1
    rwa [shutter.support_eq, Metric.mem_ball, dist_zero_right] at hmem
  have hx : rad (sp z) < 0.02 := not_le.mp fun hn => h.2 (seat_zero hn)
  rw [← tx_sp z, norm_tx]
  exact max_le (ht.le.trans (by norm_num))
    (((norm_le_rad _).trans hx.le).trans (by norm_num))

section
variable (P : Plan) (τ : ℝ) (i : Side)

def path (z : V 4) := site P (τ * z 0) i (sp z)

def back (z : V 4) : V 4 :=
  tx ((z 0 - rise P i (P.W⁻¹ • sp z)) / τ) (P.W⁻¹ • sp z)

/-- Put field components on the spacetime torus. -/
def film (f : Tensor) := wrapFun fun z => gate z • f (path P τ i z)

theorem film_per (f : Tensor) : TPer (film P τ i f) := tPer_wrapFun _

theorem path_cd (hb : 0 < P.B) : ContDiff ℝ ∞ (path P τ i) := by
  unfold path
  simp only [site_eq]
  have := cd_rise P i hb
  have hs : ContDiff ℝ ∞ sp := (spCLM 3).contDiff
  exact ((contDiff_const.mul (by fun_prop)).add (this.comp hs)).tx
    (hs.const_smul _)

private theorem change_mask (hb : 0 < P.B) (hw : P.W ≠ 0) (ht : τ ≠ 0) (j : ℤ) :
    MaskChange ∞ univ univ (dy (-j) ∘ path P τ i) (back P τ i ∘ dy j) gate := by
  have hs : ContDiff ℝ ∞ (fun z => P.W⁻¹ • sp z) :=
    (spCLM 3).contDiff.const_smul _
  have hc : ContDiff ℝ ∞ (back P τ i) :=
    ((show ContDiff ℝ ∞ (fun z : V 4 => z 0) from by fun_prop).sub
      ((cd_rise P i hb).comp hs) |>.div_const τ).tx hs
  have hd (j : ℤ) : ContDiff ℝ ∞ (dy (n := 4) j) := contDiff_id.const_smul _
  refine ⟨isOpen_univ, isOpen_univ, mapsTo_univ .., mapsTo_univ .., ?_, ?_, ?_, ?_,
    cd_gate, gate_short.compact, subset_univ _⟩
  · intro z _
    rw [Function.comp_apply, Function.comp_apply, dy_dy_neg, back, path, site_eq, tx_zero,
      sp_tx, inv_smul_smul₀ hw, add_sub_cancel_right, mul_div_cancel_left₀ _ ht, tx_sp]
  · intro z _
    rw [Function.comp_apply, Function.comp_apply, path, site_eq, back, sp_tx, tx_zero,
      smul_inv_smul₀ hw, mul_div_cancel₀ _ ht, sub_add_cancel, tx_sp, dy_neg_dy]
  · simpa using ((hd _).comp (path_cd _ _ _ hb)).contDiffOn
  · simpa using (hc.comp (hd _)).contDiffOn

theorem path_bound (hb : 2 < P.B) (ht : τ ∈ Ioc 0 0.001)
    {z} (hz : ‖z‖ ≤ 1) : 0.9 ≤ ‖path P τ i z‖ := by
  apply site_floor hb
  rw [abs_mul, abs_of_pos ht.1]
  exact (mul_le_of_le_one_right ht.1.le ((norm_le_pi_norm z 0).trans hz)).trans ht.2

def filmLaw (s C : ℝ) : Prop :=
  ∀ (r : ℝ) (f : Tensor), LocBall (sob s) f r →
    TorBall (sob s) (film P τ i f) (C*r)

theorem film_cost [DilationAPI] (hb : 2 < P.B) (hw : P.W ≠ 0)
    (ht : τ ∈ Ioc 0 0.001) (s : ℝ) : ∃ C, filmLaw P τ i s C := by
  have hb' : 0 < P.B := by linarith only [hb]
  have hc := (path_cd P τ i hb').continuous
  obtain ⟨R,hR⟩ := gate_short.compact.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (4*R) one_lt_two
  let g := dy (-↑n) ∘ path P τ i
  have hg : Continuous g := hc.const_smul ((2 : ℝ)^(-(n : ℤ)))
  have hv {z} (hz : z ∈ tsupport gate) : g z ≠ 0 ∧ ‖g z‖ < 1/4 := by
    have hl := path_bound P τ i hb ht (z := z) (by
      have hm := gate_short.tsupp hz; rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hm.trans (by norm_num))
    dsimp [g, dy]
    rw [norm_smul, zpow_neg, zpow_natCast, Real.norm_of_nonneg (by positivity)]
    refine ⟨smul_ne_zero (by positivity) (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hl)),
      (inv_mul_lt_iff₀ (by positivity)).mpr ?_⟩
    linarith only [hR z hz, hn]
  obtain ⟨η,hη,he,-⟩ := exists_mask (gate_short.compact.image hg)
    (by rintro y ⟨z,hz,rfl⟩; exact hv hz)
  obtain ⟨C,_,hc⟩ := look_loc_bound (E := EAlg.Ten ℝ) hη s
  obtain ⟨D,_,hd⟩ := (change_mask P τ i hb' hw ht.1.ne' n).torBall (E := EAlg.Ten ℝ) s
  refine ⟨D*C, fun r f hf => ?_⟩
  have heq : pullMask g gate (look n η f) = film P τ i f := by
    rw [pullMask, (gate_short.of_vanish (fun z h => by rw [h, zero_smul])).periodSum_eq, film]
    congr 1
    funext z
    by_cases hz : gate z = 0
    · simp [hz]
    have hz' := subset_tsupport gate hz
    rw [look_eq _ _ _ ((hv hz').2.trans (by norm_num)),
      (show η (g z) = 1 from subset_of_mem_nhdsSet he (mem_image_of_mem g hz')), one_smul]
    simp only [g, Function.comp_apply, dy_dy_neg]
  rw [← heq, mul_assoc]
  exact hd (hc hf n)

end

structure Screen (P : Hy Plan) (τ : Hy ℝ) : Prop extends Room P 0 where
  std : Std 2 τ
  small : Ev (τ ∈ Ioc 0 0.001)

section
variable [Freq] {P : Hy Plan} {τ : Hy ℝ} (h : Screen P τ) (i : Side)
include h

theorem film_sob [Later] [DilationAPI] {s : ℝ} {R : Hy ℝ} {f : Hy Tensor}
    (hf : f ≲g[subpow, hLoc s] R) :
    film P τ i f ≲g[subpow, torGauge (sob s)] R := by
  have he (p : Plan) (t : ℝ) : ∃ C, 2 < p.B → p.W ≠ 0 → t ∈ Ioc 0 0.001 →
      filmLaw p t i s C := by
    by_cases hy : 2 < p.B ∧ p.W ≠ 0 ∧ t ∈ Ioc 0 0.001
    · obtain ⟨C,hC⟩ := film_cost p t i hy.1 hy.2.1 hy.2.2 s
      exact ⟨C, fun _ _ _ => hC⟩
    · exact ⟨0,fun a b c => False.elim (hy ⟨a,b,c⟩)⟩
  choose C hC using he
  have hb := (show Std 2 (C P τ) from by ustd [h.plan,h.std]).level_bound.mono sharp_le
  obtain ⟨A,hA,ha⟩ := hf
  refine ⟨C P τ * A, ?_, by ugrow [hb,ha]⟩
  filter_upwards [h.big,h.wpos,h.small,hA] with _ hb hw ht hf
  exact hC P τ hb hw.ne' ht _ _ hf

theorem film_nice [Later] {R : Hy ℝ} {f : Hy Tensor}
    (hf : CNice subpow N R f) : Nice subpow N R (film P τ i f) := by
  intro x
  have he : Ev (∃ j, ‖grid j + x‖ < 3 / 4) := .of_forall (by
    intro; obtain ⟨j,hj⟩ := exists_wrap_grid x
    exact ⟨j, by rw [add_comm, hj]; exact (norm_wrap _).trans_lt (by norm_num)⟩)
  obtain ⟨j,hj⟩ := ev_exists.mp he
  have hx : ‖grid j + x‖ ≲[sharp] 1 := by ugrow [hj]
  have hp := vary_jet (f := path P τ i) (by ustd [h.plan,h.std])
    (h.bpos.mono fun hb => path_cd _ _ _ hb) hx
  have hr : Ev (0.9 ≤ rad (path P τ i (grid j + x))) := by
    filter_upwards [h.big,h.small,hj] with _ hb ht hx
    exact (path_bound P τ i hb ht (hx.le.trans (by norm_num))).trans (norm_le_rad _)
  have hn : Ev (path P τ i (grid j + x) ≠ 0) := hr.mono fun hh =>
    rad_eq_zero.not.mp (lt_of_lt_of_le (by norm_num) hh).ne'
  have hl : 1 ≲ₛ N := by ugrow [freq_hints]
  have hh := ((hf.niceAt hn).mono_freq (by ugrow [freq_hints,hr])
    (by ugrow [hr])).comp_slow hl (hp.mono_budget sharp_le)
  have hg := (NiceAt.one_iff.mpr ((vary_jet (.const gate) (.of_forall cd_gate) hx).mono_budget
    sharp_le)).mono_freq (.of_forall one_ne_zero) hl
  refine (((hg.smul hh).comp_add_left _).mono (by ugrow [])).congr ?_
  filter_upwards [hj] with _ hj
  have hs : Short (fun z => gate z • f (path P τ i z)) :=
    gate_short.of_vanish (fun _ h => by rw [h, zero_smul])
  rw [add_comm] at hj
  exact (hs.wrap_ev hj).mono fun y hy => by beta_reduce; rw [add_comm]; exact hy

end -- section

/-- Put field components on the disk. -/
def shot (P : Plan) (ℓ : ℝ) (i : Side) (f : Tensor) :=
  wrapFun fun x => seat x • f (site P ℓ i x)

theorem shot_per (P : Plan) (ℓ : ℝ) (i : Side) (f) : TPer (shot P ℓ i f) :=
  tPer_wrapFun _

section
variable (P : Plan) (τ : ℝ) (i : Side)

theorem picture (f : Tensor) {t : ℝ} (ht : |t| < 0.15) (x) :
    film P τ i f (tx t x) = shot P (τ*t) i f x := by
  have hw : wrap (tx t x) = tx t (wrap x) := by
    funext j; cases j using Fin.cases <;> simp [wrap, grid]
    rw [abs_lt] at ht; constructor <;> linarith only [ht]
  have hsh : shutter t = 1 :=
    shutter.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact ht.le)
  simp only [film, shot, wrapFun, path, hw, gate, tx_zero, sp_tx, hsh, one_mul]

theorem qdiff_pd {f : Tensor} {z} (h : ContDiffAt ℝ 1 f z) :
    qdiff f z = pd 0 f z := by
  rw [qdiff_eq, hpds_eq _ _ (by simpa using h), one_pow, one_smul]
  rfl

theorem picture_dt {f : Tensor} (hm : Differentiable ℝ (film P τ i f)) {t}
    (ht : |t| < 0.15) (hc : ∀ x, ContDiffAt ℝ 1 f (site P (τ*t) i x)) (x) :
    pd 0 (film P τ i f) (tx t x) = τ • shot P (τ*t) i (qdiff f) x := by
  have h₁ := (hm _).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).tx (hasDerivAt_const _ x))
  rw [tx_single_zero] at h₁
  apply h₁.unique
  have hs : HasDerivAt (fun s => site P (τ*s) i (wrap x)) (τ • Pi.single 0 1) t := by
    simp only [site_eq]
    rw [← Pi.single_smul, smul_eq_mul, mul_one, ← tx_single_zero]
    exact ((hasDerivAt_id' t |>.const_mul τ |>.congr_deriv (mul_one _)).add_const _).tx
      (hasDerivAt_const _ _)
  have h₂ := (((hc (wrap x)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t hs).const_smul (seat (wrap x))
  rw [shot, wrapFun, qdiff_pd (hc _), smul_comm]
  rw [map_smul] at h₂
  exact h₂.congr_of_eventuallyEq ((continuous_abs.continuousAt.eventually
    (gt_mem_nhds ht)).mono fun _ hj => picture _ _ _ _ hj _)

end

variable [Freq] {P : Hy Plan} {τ : Hy ℝ} {d : Hy Core} {δ : ℝ}
  {X u c h : Hy Tensor}

private theorem nz : Ev (N ≠ 0) := by ugrow [freq_hints]

private theorem of_scaled {A : Hy ℝ} {f : Hy Tensor}
    (hf : ∀ k : ℕ, f ≲g[subpow, cdGauge k] (A * N ^ k)) :
    CNice subpow N A f := by
  obtain ⟨_,hz,_⟩ := hf 0
  refine .of_niceAt (hz.mono fun h => (CdBall.isCd h).at_zero) fun x hx =>
    niceAt_unit.mp ?_
  have hj (k : ℕ) : JetAt subpow k (A * N ^ k) (fun y => f (rad x • y)) (dir x) := by
    obtain ⟨_,hd,hc⟩ := hf k
    exact .of_bound hc ((hd.and hx).mono fun ⟨h,hx⟩ =>
      ⟨(CdBall.isCd h).unit hx, CdBall.bound h hx⟩)
  exact .of_iter nz (fun k => (hj k).cd) fun k => (hj k).iter (.of_forall le_rfl)

theorem radius_small (a : ℝ) (ha : 0 < a) : radius N a ≺ₛ N⁻¹ := by
  unfold radius
  ugrow [freq_lt (show -1-a < -1 by linarith only [ha]), freq_hints]

theorem val_nice (hf : Holds d δ X u c h) (hd : 0 < δ) :
    CNice subpow N N⁻¹ u := by
  have hr := radius_small _ (half_pos hd)
  apply of_scaled
  intro k
  exact GBound.trans ((gbound_scC Freq.huge.pos).mp (hf.peak k) k le_rfl) (by ugrow [hr])

def coarse (δ : ℝ) : Hy ℝ := N ^ (3-sExp) * radius N (δ/2)

theorem coarse_tame (δ) : Tame (coarse δ) :=
  (freq_tame _).mul (radius_tame _)

theorem stress_nice (hf : Holds d δ X u c h) :
    CNice subpow N (coarse δ) c := by
  apply of_scaled
  intro k
  have hs := ((gbound_twoG Freq.huge.pos).mp (hf.stressCost (k+3) (by omega))).2
  refine (hs.loc_cd (k := k) (by push_cast; linarith only)).trans (.of_ev_eq ?_)
  filter_upwards [Freq.huge.pos] with _ hp
  unfold coarse
  push_cast
  rw [add_sub_assoc, Real.rpow_add hp, Real.rpow_natCast]
  ring

/-! ### Ticket and prices -/

def price (δ : ℝ) : Hy ℝ := radius N (δ/4)

theorem price_tame (δ) : Tame (price δ) := radius_tame _

theorem price_small (hd : 0 < δ) : price δ ≺ₛ N⁻¹ := radius_small _ (by positivity)

abbrev Slot := Option Bool

def weight : Slot → ℝ
  | none => sExp
  | some false => sExp
  | some true => sExp + 1

def strip (P : Plan) (τ : ℝ) (u c : Tensor) (i : Side) : Slot → Tensor
  | none => film P τ i c
  | some false => pd 0 (film P τ i u)
  | some true => film P τ i u

def entry (j : EAlg.SymIx) : EAlg.Ten ℝ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)

/-- Internal test sufficient for the remainder prices. -/
def ticket (P : Plan) (τ δ : ℝ) (L : ℝ) (B : ℕ) (u c : Tensor) (t : ℝ) : Prop :=
  ∀ j : Side × Slot × EAlg.SymIx,
    score B (weight j.2.1) (analyze (entry j.2.2 ∘ strip P τ u c j.1 j.2.1)) t ≤
      (radius L (δ/4))^2

open Rh

section
variable [Later]
  (hs : Screen P τ) (hf : Holds d δ X u c h) (hd : 0 < δ) (i : Side)

include hs hf hd

private theorem strip_low [PacketAPI] (k : Slot) :
    Low N (strip P τ u c i k) :=
  let hu := Speed.low ⟨_, Freq.tame.inv, film_nice hs i (val_nice hf hd)⟩
    Freq.scale (.of_forall (film_per _ _ _ _))
  match k with
  | none => Speed.low ⟨_, coarse_tame δ, film_nice hs i (stress_nice hf)⟩
      Freq.scale (.of_forall (film_per _ _ _ _))
  | some true => hu
  | some false => hu.pd 0

private theorem strip_sob [TorBoxAPI] [DilationAPI] (k : Slot) :
    (strip P τ u c i k) ≲g[subpow, torGauge (sob (weight k))] radius N (δ/2) := by
  have hu := film_sob hs i ((gbound_metricG Freq.huge.pos).mp (hf.val 1 le_rfl)).1
  rcases k with _|(_|_)
  · exact film_sob hs i ((gbound_twoG Freq.huge.pos).mp (hf.stressCost 1 le_rfl)).1
  · simpa only [add_sub_cancel_right,strip,weight] using
      hu.tor_pd (by simpa using (film_nice hs i (val_nice hf hd)).cd nz 1) 0
  · exact hu

theorem frequent_ticket [TorBoxAPI] [DilationAPI] :
    Ev (Majority mesh fun j => ticket P τ δ N span u c (atDay j)) := by
  let : Fintype Side := ⟨{.past,.future}, fun i => by cases i <;> simp⟩
  refine majority (s := fun j : Side × Slot × EAlg.SymIx => weight j.2.1)
    (R := radius N (δ/2)) (r := price δ)
    (f := fun j => entry j.2.2 ∘ strip P τ u c j.1 j.2.1) ?_ ?_ ?_
  · rintro ⟨_, (_ | (_|_)), _⟩ <;> norm_num [weight,sExp]
  · exact freq_lt (by linarith only [hd])
  · exact fun j => (strip_sob hs hf hd j.1 j.2.1).tor_clm (entry j.2.2)

theorem paid_strip [TorBoxAPI] [PacketAPI] {t : Hy ℝ}
    (hp : Ev (ticket P τ δ N span u c t)) (k : Slot) :
    Sob subpow.Bound (weight k) (fun x => strip P τ u c i k (tx t x)) (price δ) := by
  apply Sob.pi
  intro j
  have hj := sample (price_tame _) ((radius_pos _).mono fun h => h.le)
    ((strip_low hs hf hd i k).map (entry j)) (s := weight k) (t := t)
    (hp.mono fun h => h (i,k,j))
  exact hj.map Complex.reCLM

end

/-- The resulting Sobolev prices on the disk, in original tensor slots. -/
structure Sale (P : Hy Plan) (ℓ : Hy ℝ) (δ : ℝ) (i : Side) (u c : Hy Tensor) :
    Prop where
  val : Sob subpow.Bound (sExp+1) (shot P ℓ i u) (price δ)
  dt : Sob subpow.Bound sExp (shot P ℓ i (qdiff u)) (price δ)
  stress : Sob subpow.Bound sExp (shot P ℓ i c) (price δ)

/-- A screen with selected slice at time `t`. -/
structure Selection (P : Hy Plan) (τ t : Hy ℝ) : Prop extends Screen P τ where
  time : Ev (|t| ≤ 1 / 8)

variable {t : Hy ℝ} (s : Selection P τ t)
include s

omit [Freq] in
theorem selected : Room P (τ*t) := {s.toRoom with
  offset := (s.small.and s.time).mono fun ⟨hh, ht⟩ => by
    rw [abs_mul, abs_of_pos hh.1]
    exact (mul_le_mul hh.2 ht (abs_nonneg _) (by norm_num)).trans_lt (by norm_num)}

omit [Freq] in
theorem selected_picture (i : Side) (f : Hy Tensor) :
    Ev ((fun x => film P τ i f (tx t x)) = shot P (τ*t) i f) :=
  s.time.mono fun ht => funext (picture _ _ _ _ (ht.trans_lt (by norm_num)))

variable [Later] (i : Side) {A : Hy ℝ} {f : Hy Tensor}

private theorem fee : τ⁻¹ ≲ₛ 1 :=
  (s.std.map Inv.inv).level_bound.mono sharp_le

theorem selected_dt (hf : CNice subpow N A f) :
    Ev ((fun x => τ⁻¹ • pd 0 (film P τ i f) (tx t x)) = shot P (τ*t) i (qdiff f)) := by
  filter_upwards [s.time,s.small,sites (selected s) i,hf.cd nz 1,
    (film_nice s.toScreen i hf).cd nz 1] with _ ht hp he hc hm
  rw [Nat.cast_one] at hc hm
  funext x
  rw [picture_dt _ _ _ (hm.differentiable one_ne_zero) (ht.trans_lt (by norm_num))
    (fun _ => hc.contDiffAt (he _)), inv_smul_smul₀ hp.1.ne']

variable [TorBoxAPI]

theorem shot_active (hf : CNice subpow N A f) :
    Active (shot P (τ*t) i f) A :=
  let h := ((film_nice s.toScreen i hf).slice t).congr (selected_picture s i f)
  (Wide.of_jet (.of_forall (shot_per _ _ _ _)) h).active

theorem shot_dt_active (hf : CNice subpow N A f) :
    Active (shot P (τ*t) i (qdiff f)) (A*N) :=
  let h := ((((film_nice s.toScreen i hf).pd nz 0).slice t).const_smul
    (fee s)).congr (selected_dt s i hf)
  (Wide.of_jet (.of_forall (shot_per _ _ _ _)) h).active.trans (by ugrow [])

theorem sale [PacketAPI] (hf : Holds d δ X u c h) (hd : 0 < δ)
    (hp : Ev (ticket P τ δ N span u c t)) : Sale P (τ*t) δ i u c := by
  have h := paid_strip s.toScreen hf hd i hp
  constructor
  · exact (h (some true)).congr (selected_picture s i u)
  · exact (((torGauge_evValid _).smul (fee s) (h (some false))).trans
      (by ugrow [])).congr (selected_dt s i (val_nice hf hd))
  · exact (h none).congr (selected_picture s i c)

end

/-!
## Taking the readings

At a sampled offset we read the torus data and stress in the required
slots, including the raw-slot Fourier estimates. This finishes
`Ri.Recording`; in particular it lets us use an internal ticket without
ever requiring measurability of the final success event.
-/

open Rh
local notation "M" => Mat 4 4

/-! ### Raw slots -/

def elt (a b : Fin 4) : M →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun u := u a b
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

section
variable (P : Plan) (ℓ : ℝ) (i : Side)

theorem prBase (f : Tensor) (a b) :
    pr (.inl (true,a,b)) (traceRaw P ℓ i f) =
      weightOp (sob 1) (analyze fun x => (elt a b (traceBase P ℓ i f x) : ℂ)) := rfl

theorem prDt (f : Tensor) (a b) :
    pr (.inl (false,a,b)) (traceRaw P ℓ i f) =
      analyze fun x => (elt a b (traceDt P ℓ i f x) : ℂ) := by
  rw [traceRaw_pr, order, ite_eq_right (by decide), sob_zero, weightOp_one]; rfl

theorem pad (f : Tensor) (j) : pr (.inr j) (traceRaw P ℓ i f) = 0 := by
  rw [traceRaw_pr]
  change weightOp _ (analyze 0) = _
  rw [map_zero,map_zero]

theorem trace_film (f : Tensor) :
    traceBase P ℓ i f = fun x => image P ℓ i x (shot P ℓ i f x) := by
  funext x
  rw [traceBase_eq, shot, Cyl.wrapFun, Cyl.wrapFun, map_smul]
  by_cases h : 0.02 ≤ rad (Cyl.wrap x)
  · rw [seat_zero h, zero_smul, zero_smul]
  have he : retract x = Cyl.wrap x :=
    (show retract x = retract (Cyl.wrap x) by
      obtain ⟨j,hj⟩ := Cyl.exists_wrap_grid x; rw [← hj, per_retract]).trans
      (retract_id ((not_le.mp h).le.trans (by norm_num)))
  rw [image, glass, he]; rfl

end

section
variable {P : Hy Plan} {ℓ : Hy ℝ} {i : Side} {f : Hy Tensor}

private theorem inv_real (u : V 3 → M) (hp : TPer u) (hc : ContDiff ℝ (2:ℕ) u)
    (x : V 3) (L : M →L[ℝ] ℝ) :
    (synth (analyze fun y => (L (u y) : ℂ)) x).re = L (u x) := by
  have hp' : TPer fun y => (L (u y) : ℂ) := fun y k => by beta_reduce; rw [hp]
  have hc' := (Complex.ofRealCLM.comp L).contDiff.comp hc
  rw [synth_analyze hp' hc'.continuous (summable_analyze hp' hc' (by norm_num))]
  rfl

theorem playback (hb : Smooth (traceBase P ℓ i f)) (hd : Smooth (traceDt P ℓ i f)) :
    Ev (reported (traceRaw P ℓ i f) = traceBase P ℓ i f ∧
      reportedDt (traceRaw P ℓ i f) = traceDt P ℓ i f) := by
  filter_upwards [hb.per,hb.cd 2,hd.per,hd.cd 2] with _ bp bc dp dc
  constructor
  · ext x a b
    rw [reported, Matrix.of_apply, prBase, ← LinearMap.comp_apply (weightOp _), ← weightOp_mul,
      ← sob_add, neg_add_cancel, sob_zero, weightOp_one, LinearMap.id_apply]
    exact inv_real _ bp bc x _
  · ext x a b
    rw [reportedDt, Matrix.of_apply, prDt]
    exact inv_real _ dp dc x _

variable [Freq]

theorem raw_cost {s : ℝ} {R : Hy ℝ}
    (hb : Sob subpow.Bound (s+1) (traceBase P ℓ i f) R)
    (hd : Sob subpow.Bound s (traceDt P ℓ i f) R) :
    OBall subpow (vsob s) (traceRaw P ℓ i f) R := by
  have aux {u : Stage ℝ} {t : ℝ} (h : Sob subpow.Bound t u R) :
      OBall subpow (sob t) (analyze fun x => (u x : ℂ)) R := by
    obtain ⟨A,ha,hc⟩ := h
    exact ⟨A, ha.mono fun h => TorBall.analyze_real h, hc⟩
  have hc (j : RawIx) : OBall subpow (sob s) (pr j (traceRaw P ℓ i f)) R := by
    rcases j with ⟨(_|_),a,b⟩|j
    · simp only [prDt]; exact aux (hd.map (elt a b))
    · simp only [prBase]
      have h := aux (hb.map (elt a b))
      simp only [sob_add] at h
      exact (RBd.of_ball (.of_forall (bd_weightOp ..))).ap₁ h
    · simp only [pad]; exact RBall.zero
  exact (RBall.sum (t := Finset.univ)
    (fun j _ => (RBd.of_ball (.of_forall (bd_inj _ j))).ap₁ (hc j))).congr
    (.of_forall (sum_inj_pr _))

omit [Freq] in
private theorem tail_point {p : ℝ} (hp : 0 < p) (y : Report) (j) :
    vsob 0.505 j * ‖(y - lpLow p y) j‖ ≤ (p ^ 3)⁻¹ * (vsob (4:ℕ) j * ‖y j‖) := by
  rw [vsob_apply, vsob_apply, Pi.sub_apply, lpLow_apply]
  have hz := mul_nonneg ((sob (4:ℕ)).pos j.1).le (norm_nonneg (y j))
  rcases le_or_gt (eucl (freq j.1)) p with h|h
  · rw [lpLowSym_eq_one hp h, Complex.ofReal_one, one_mul, sub_self, norm_zero, mul_zero]
    positivity
  have hb := h.le.trans (eucl_le_brk _)
  rw [← one_sub_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (lpLowSym_le_one ..)),
    le_inv_mul_iff₀ (by positivity), ← mul_assoc]
  apply mul_le_mul _ (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (lpLowSym_nonneg ..)))
    (mul_nonneg (sub_nonneg.mpr (lpLowSym_le_one ..)) (norm_nonneg _)) ((sob _).pos _).le
  rw [sob_apply, sob_apply, Real.rpow_natCast]
  have hp' := brk_pos (freq j.1)
  have hh := mul_le_mul (pow_le_pow_left₀ hp.le hb 3)
    (Real.rpow_le_rpow_of_exponent_le (one_le_brk (freq j.1)) (show (0.505:ℝ) ≤ 1 by norm_num))
    (by positivity) (by positivity)
  simpa [← pow_succ] using hh

theorem tail {y : Hy Report} (h : Rf.Active y) :
    RBall subpow.Little (vsob 0.505) (y - lpLow (N^2/8) y) N⁻¹ := by
  apply RBall.trans_rel ((h 4).dom_mul (c := ((N^2/8)^3)⁻¹)
    (fun j => .of_le (.of_forall <| mul_nonneg ((vsob _).pos _).le (norm_nonneg _))
      (Freq.huge.pos.mono (fun hp => tail_point (by positivity) _ _))))
  ugrow [freq_hints]

section
variable [TorBoxAPI] [Later] {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {v : Stage E} {L : Stage (E →L[ℝ] F)} {R : Hy ℝ}

theorem cast_active (h : Active v R) (hL : Macro L 1) :
    Active (fun x => L x (v x)) R :=
  (h.bilin_macro hL (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).flip).trans (by ugrow [])

theorem cast_sob {s} (h : Sob subpow.Bound s v R) (hL : Macro L 1) :
    Sob subpow.Bound s (fun x => L x (v x)) R :=
  (h.bilin_macro hL (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).flip sharp_le).trans (by ugrow [])

end

structure Amplified (P : Hy Plan) (ℓ : Hy ℝ) (i : Side) (f : Hy Tensor) : Prop where
  val : Active (traceBase P ℓ i f) N⁻¹
  dt : Active (traceDt P ℓ i f) 1

theorem Amplified.cost (w : Amplified P ℓ i f) :
    Rf.Active (traceRaw P ℓ i f) := by
  intro j
  have hv := w.val (j+1); push_cast at hv
  exact raw_cost (hv.trans (by simp only [pow_succ]; ugrow [freq_hints])) ((w.dt j).trans (by ugrow []))

variable {τ t : Hy ℝ}

section
variable [TorBoxAPI] [Later] {u c : Hy Tensor} {δ : ℝ}

theorem amplified (s : Selection P τ t) (i : Side)
    (hf : CNice subpow N N⁻¹ f) :
    Amplified P (τ*t) i f := by
  have m := image_macro (selected s) i
  constructor
  · simp only [trace_film]
    exact cast_active (shot_active s i hf) m
  simp only [traceDt_eq, trace_film]
  exact ((cast_active (shot_dt_active s i hf) m).map
    (i.sign • ContinuousLinearMap.id ℝ M)).trans (by ugrow [freq_hints])

theorem Sale.val_cost (p : Sale P ℓ δ i u c) (r : Room P ℓ) :
    Sob subpow.Bound (sExp+1) (traceBase P ℓ i u) (price δ) := by
  simp only [trace_film]
  exact cast_sob p.val (image_macro r i)

theorem sale_difference (p : Sale P ℓ δ i u c) (hd : 0 < δ) (r : Room P ℓ)
    (w : Amplified P ℓ i f) :
    RBall subpow.Little (vsob 0.505)
      (traceRaw P ℓ i (u + f) - limited P ℓ i N f) N⁻¹ := by
  simp only [map_add, limited_apply, add_sub_assoc]
  refine RBall.add (RBall.trans_rel (raw_cost (p.val_cost r) ?_) ?_) (tail w.cost)
  · simp only [traceDt_eq, trace_film]
    exact (cast_sob p.dt (image_macro r i)).map (i.sign • ContinuousLinearMap.id ℝ M)
  · ugrow [price_small hd]

end

/-! ### Matching the geometric records -/

variable {d : Hy Core} {δ : ℝ} {X u c g : Hy Tensor}
  (hc : Context d) (hf : Holds d δ X u c g)
  (hd : 0 < δ) (hx : CNice subpow N N⁻¹ X)
include hc hf hd hx

theorem rendered_cd (n : ℕ) : Ev (Cyl.IsCd n g) := by
  have hn : Ev (N ≠ 0) := by ugrow [freq_hints]
  filter_upwards [hf.metric,hc.g.cd (.of_forall one_ne_zero) n,
    (val_nice hf hd).cd hn n, hx.cd hn n] with _ he hg hu hx
  rw [he]; exact (hg.add hu).add hx

theorem rendered_clean [Later] (r : Room P ℓ) (n : ℕ) :
    Ev (P.Clean n ℓ (Cyl.met g)) := by
  apply clean r n ((rendered_cd hc hf hd hx n).mono fun h _ => h.contDiffAt)
  intro z hz
  apply (hc.halo hz).perturb_norm
  have hb := ((val_nice hf hd).add hx).val z
  have he : Ev (‖g z - d.g z‖ = ‖(u+X) z‖) := hf.metric.mono fun h => by
    rw [h, add_assoc, Pi.add_apply, add_sub_cancel_left]
  have hs : ‖g z - d.g z‖ ≺ₛ 1 := by ugrow [freq_hints,he,hb]
  exact fun h => hs (h.mono ((Budget.level_mono (by decide : 1 ≤ 2)).trans sharp_le))

omit hc hf hd hx

omit [Freq] in
theorem symm_val (P : Plan) (ℓ : ℝ) (i : Side) (f : Tensor) (x) :
    (traceBase P ℓ i f x).IsSymm ∧ (traceDt P ℓ i f x).IsSymm := by
  have hb f : (traceBase P ℓ i f x).IsSymm := by
    rw [trace_film]
    exact (EAlg.isSymm_mat _).pull _
  rw [traceDt_eq, Pi.smul_apply]
  exact ⟨hb _, (hb _).smul _⟩

omit [Freq] in
theorem shot_here (P : Plan) (ℓ : ℝ) (i : Side) (f : Tensor)
    {x} (hx : rad x ≤ 0.01) :
    shot P ℓ i f x = f (site P ℓ i x) := by
  rw [shot, Cyl.wrapFun_eq _ (((norm_le_rad _).trans hx).trans_lt (by norm_num)),
    seat_one hx, one_smul]

omit [Freq] in
theorem here (P : Plan) (ℓ : ℝ) (i : Side) (f : Tensor)
    {x} (hx : rad x ≤ 0.01) :
    traceBase P ℓ i f x = P.cutMetric ℓ i (Cyl.met f) (tx 0 x) := by
  rw [trace_film]; beta_reduce
  rw [shot_here _ _ _ _ hx, image, glass,
    retract_id (hx.trans (by norm_num))]
  rfl

omit [Freq] in
theorem here_dt (r : Room P ℓ) (i : Side) (hc : Ev (Cyl.IsCd 1 f)) :
    Ev (∀ x, region P x → traceDt P ℓ i f x =
      pd 0 (P.cutMetric ℓ i (Cyl.met f)) (tx 0 x)) := by
  filter_upwards [hc,r.big,r.good,sites r i,zone_small r] with _ hc hb hp hs hr x hx
  have hm := hc.contDiffAt (hs x)
  rw [cutMetric_dt i hb hp (hm.differentiableAt one_ne_zero), traceDt_eq, Pi.smul_apply,
    here _ _ _ _ (hr x hx), cutMetric_site]
  change _ • pull (EAlg.mat (qdiff f _)) _ = _
  rw [qdiff_pd hm]; rfl

variable (i)

/-- Stress remainder on the disk. -/
def residue (P : Hy Plan) (ℓ : Hy ℝ) (i : Side) (b : Fields)
    (u c : Hy Tensor) : Stage M := fun x =>
  stamp P ℓ i x (shot P ℓ i c x) - b.respond x (traceBase P ℓ i u x)

include hf in
theorem stress_balance (r : Room P ℓ) :
    Ev (∀ x, region P x →
      (scenery d P ℓ i).stress0 x +
        (scenery d P ℓ i).respond x (traceBase P ℓ i (u+X) x) +
        residue P ℓ i (scenery d P ℓ i) u c x =
      send (site P ℓ i x) (pane P ℓ i x) (grav g (site P ℓ i x))) := by
  filter_upwards [hf.stress,sites r i,panes r i,zone_small r,zone_retract r]
    with _ he hs hp hr hre x hx
  rw [residue, map_add, Pi.add_apply, map_add, add_assoc, ← add_sub_assoc]
  rw [show ∀ a b c : M, a+b+c-a=b+c from fun a b c => by abel]
  rw [shot_here _ _ _ _ (hr x hx), trace_film]
  simp only [scenery, stamp, glass, post, image, shot_here _ _ _ _ (hr x hx),
    hre x hx, ContinuousLinearMap.comp_apply]
  rw [receive_frame (hp x), he, Pi.add_apply, Pi.add_apply, map_add, map_add]
  rw [impost]
  rw [Cyl.puncture_eq _ (hs x), ← add_assoc, add_right_comm]
  rfl

variable [TorBoxAPI] [Later]

include hf hd in
theorem residue_cost (s : Selection P τ t)
    (p : Sale P (τ*t) δ i u c) (b : Fields) (hb : Macro b.respond 1) :
    Active (residue P (τ*t) i b u c) 1 ∧
    Sob subpow.Little sExp (residue P (τ*t) i b u c) N⁻¹ := by
  have r := selected s
  have hv := cast_sob ((p.val_cost r).lower (show sExp ≤ _ by linarith only)) hb
  have hv' := cast_active (amplified s i (val_nice hf hd)).val hb
  have hw := cast_sob p.stress (stamp_macro r i)
  have ha := cast_active (shot_active s i (stress_nice hf)) (stamp_macro r i)
  have ha' := ha.improve (hw.lower (by norm_num [sExp]))
    (.trans (coarse_tame δ).1 (price_tame δ).2)
  exact ⟨(ha'.trans (by ugrow [freq_hints,price_small hd])).sub
      (hv'.trans (by ugrow [freq_hints])),
    (hw.sub hv).trans_rel (by ugrow [price_small hd])⟩

variable [CurvatureAPI] [EAlg.GeometryAPI]
include hc hf hd hx

theorem records (r : Room P ℓ) (a : Amplified P ℓ i (u + X))
    (hr : Active (residue P ℓ i (scenery d P ℓ i) u c) 1 ∧
      Sob subpow.Little sExp (residue P ℓ i (scenery d P ℓ i) u c) N⁻¹) :
    Records (scenery d P ℓ i) P ℓ (Cyl.met g) i (traceRaw P ℓ i (u + X)) := by
  have cl := rendered_clean hc hf hd hx r 2
  have cd := rendered_cd hc hf hd hx
  have pb := playback a.val.smooth a.dt.smooth
  have good := (staging r hc).good i
  have m : Ev (∀ x, region P x →
      P.cutMetric ℓ i (Cyl.met g) (tx 0 x) = (scenery d P ℓ i).base0 x +
        reported (traceRaw P ℓ i (u + X)) x) := by
    filter_upwards [good.metric, zone_small r, pb, hf.metric] with _ hb hz hp he x hx
    rw [hp.1, ← hb x hx, ← here _ _ _ _ (hz x hx), ← here _ _ _ _ (hz x hx), he,
      add_assoc, map_add, Pi.add_apply]
  refine ⟨.of_forall (fun _ => pad _ _ _ _ _), ?_, m, ?_, _,hr.1,hr.2, ?_⟩
  · exact pb.mono fun hp _ => by rw [hp.1,hp.2]; exact symm_val ..
  · have bgd := here_dt r i (f := d.g)
      (by simpa using hc.g.cd (.of_forall one_ne_zero) 1)
    have eld := here_dt r i (f := g) (by simpa using cd 1)
    filter_upwards [bgd, eld, good.dt,pb,hf.metric] with _ hb ha h hp he x hx
    rw [hp.2, ← h x hx, ← ha x hx, ← hb x hx, he, add_assoc, map_add, Pi.add_apply]
  · filter_upwards [m, pb, cl, cd 2, stress_balance i hf r,
      sites r i,panes r i] with _ hm hp hc hd he hs hf x hx
    rw [← hm x hx,hp.1,he x hx]
    exact pull_grav (hs x) (hc.sliced (hs x)) (by simpa using hd.contDiffAt (hs x)) (hf x)

theorem successful [PacketAPI] (s : Selection P τ t)
    (hp : Ev (ticket P τ δ N span u c t)) :
    Result P (τ*t) (scenery d P (τ*t)) X g := by
  have r := selected s
  refine ⟨rendered_clean hc hf hd hx r,fun i => ?_⟩
  have w := amplified s i ((val_nice hf hd).add hx)
  have p := sale s i hf hd hp
  exact ⟨_, w.cost, .of_forall (Assembly.raw_real ..),
    sale_difference p hd r (amplified s i hx),
    records i hc hf hd hx r w (residue_cost i hf hd s p _ ((staging r hc).good i).respond)⟩

end -- section

public theorem makeAPI [PacketAPI] [TorBoxAPI] [Cyl.DilationAPI]
    [CurvatureAPI] [EAlg.GeometryAPI] : API := by
  constructor
  intro _ _ d P τ u c δ hc plan ht pos large room hd h
  let a : Hy ℝ := min τ 0.001
  have hs : Screen P a :=
    ⟨⟨plan,large,room,.of_forall (by norm_num)⟩,ht.map (min · _),
      pos.mono fun hp => ⟨lt_min hp (by norm_num), min_le_right ..⟩⟩
  let check : Family (ℕ → Dice → Prop) :=
    fun j w => ticket P a δ N span (u w) (c w) (atDay j)
  have hj : ∀ᶠ (w : Family Dice) in odds, Ev (Majority mesh fun j => check j w) :=
    h.mono fun _ ⟨_, _, hf⟩ => frequent_ticket hs hf hd
  obtain ⟨j,hj,hp⟩ := exists_frequently_of_majority mesh_nonempty check hj
  have s : Selection P a (atDay j) := ⟨hs,mesh_days hj⟩
  refine ⟨_,_,?_,staging (selected s) hc,
    hp.mono fun _ hp _ _ hf hx => successful hc hf hd hx s hp⟩
  filter_upwards [hs.small,s.time] with _ ha ht
  rw [abs_mul, abs_of_pos ha.1]
  exact (mul_le_of_le_one_right ha.1.le (ht.trans (by norm_num))).trans (min_le_left ..)

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.DeckStat.Ri.Recording.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Recording
