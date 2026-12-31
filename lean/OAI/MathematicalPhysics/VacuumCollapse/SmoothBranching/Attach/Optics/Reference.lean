module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Optics.Correspondence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PastWedgeFar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import Mathlib.Analysis.Matrix.PosDef
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Reference bounds

We use physical vacuum to recognize nullness on Scri and, for an
optical defining function, vanishing of the unphysical Hessian there.
This last fact transports the angular metric along Scri, giving the
round metric everywhere from the static tail. Together with divided
curvature and the correspondence of optical coordinates this verifies the
reference assumptions of the far theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Optics

set_option autoImplicit false

@[expose] public section
noncomputable section
section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Host Far Static
open _root_.Matrix Bichar
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Coord

namespace Scale

/-! Work with the physical vacuum equation in regular compactified variables. -/

def physical (g : Met) (u : V 4 → ℝ) : Met :=
  fun x => (u x)⁻¹ ^ 2 • g x

structure Vacuum (g : Met) (u : V 4 → ℝ) (x : V 4) : Prop where
  metric : IsMetricAt 2 g x
  cd : ContDiffAt ℝ 2 u x
  dense : ∃ᶠ z in 𝓝 x, u z ≠ 0
  ric : ∀ᶠ z in 𝓝 x, u z ≠ 0 → ricci (physical g u) z = 0

variable {g : Met} {u : V 4 → ℝ} {x : V 4}

lemma physical_metric (hg : IsMetricAt 2 g x) (hu : ContDiffAt ℝ 2 u x) (hn : u x ≠ 0) :
    IsMetricAt 2 (physical g u) x where
  contDiffAt := ((hu.inv hn).pow _).smul hg.contDiffAt
  eventually_isSymm := hg.eventually_isSymm.mono fun _ h => h.smul _
  det_ne := by rw [physical, det_smul]; exact mul_ne_zero (by simp [hn]) hg.det_ne

def q (g : Met) (u : V 4 → ℝ) (x : V 4) : ℝ := bil (g x)⁻¹ (grad u x) (grad u x)

def traceTerm (g : Met) (u : V 4 → ℝ) (x : V 4) :=
  hessian g u x + u x • schouten g x

namespace Vacuum

variable (h : Vacuum g u x)
include h

lemma continuous_q : ContinuousAt (q g u) x :=
  (h.cd.grad (k := 1) le_rfl).continuousAt.dotProduct
    (((h.metric.of_le one_le_two).gradUp_contDiffAt h.cd).continuousAt)

lemma continuous_term : ContinuousAt (traceTerm g u) x :=
  ((h.metric.of_le one_le_two).hessian_contDiffAt (r := 0) h.cd).continuousAt.add
    (h.cd.continuousAt.smul (h.metric.schouten_contDiffAt (s := 0) le_rfl).continuousAt)

variable [CurvatureAPI]

lemma identity : ∃ᶠ z in 𝓝 x, u z ≠ 0 ∧ (2 * u z) • traceTerm g u z = q g u z • g z := by
  apply h.dense.mp
  filter_upwards [h.ric, h.metric.eventually (by decide), h.cd.eventually (by decide)]
    with z hz hg hu hn
  have he : ∀ᶠ a in 𝓝 z, g a = u a ^ 2 • physical g u a := by
    filter_upwards [hu.continuousAt.eventually_ne hn] with a ha
    rw [physical, inv_pow, smul_inv_smul₀ (pow_ne_zero _ ha)]
  have he' := (hg.conformal_ricci_iff (physical_metric hg hu hn) hu hn he 0).mp
    (by rw [hz hn, zero_smul])
  refine ⟨hn, ?_⟩
  rw [traceTerm, he', sub_add_cancel, smul_smul, scaleSlot_eq g hn, zero_div, zero_add]
  rfl

lemma null (hz : u x = 0) : q g u x = 0 := by
  have e : (2 * u x) • traceTerm g u x = q g u x • g x :=
    tendsto_nhds_unique_of_frequently_eq
      ((continuousAt_const.mul h.cd.continuousAt).smul h.continuous_term)
      (h.continuous_q.smul h.metric.contDiffAt.continuousAt) (h.identity.mono fun _ => And.right)
  rw [hz, mul_zero, zero_smul] at e
  exact (smul_eq_zero.mp e.symm).resolve_right fun he =>
    h.metric.det_ne (by rw [he, det_zero])

lemma hessian_zero (hz : u x = 0) (hq : ∀ᶠ z in 𝓝 x, q g u z = 0) :
    hessian g u x = 0 := by
  have e : traceTerm g u x = 0 := by
    apply tendsto_nhds_unique_of_frequently_eq h.continuous_term tendsto_const_nhds
    apply h.identity.mp
    filter_upwards [hq] with z hz' he
    obtain ⟨hn, he⟩ := he
    rw [hz', zero_smul] at he
    exact (smul_eq_zero.mp he).resolve_left (mul_ne_zero two_ne_zero hn)
  simpa [traceTerm, hz] using e

end Vacuum
end Scale

variable {v : Kite} {d : Chart} {k : ℕ} {X p : V 4}

lemma two30 (k : ℕ) : (2 : ℕ∞ω) ≤ ((k + 30 : ℕ) : ℕ∞ω) :=
  cast_order (by omega : 2 ≤ k + 30)

lemma of_vacuum {c : Cartan.Cap} (hc : c.Vacuum (k + 30 : ℕ) p) :
    Scale.Vacuum c.g c.Ω p where
  metric := ⟨hc.cd_g.of_le (two30 k), hc.sliced.mono fun _ hs => hs.isSymm,
    hc.sliced.self_of_nhds.det_ne⟩
  cd := hc.cd_Ω.of_le (two30 k)
  dense := mem_closure_iff_frequently.mp hc.dense.self_of_nhds
  ric := hc.ricci

lemma ready [CurvatureAPI] (hk : 6 ≤ k) (h : v.Ok (k + 30)) :
    Ready v k where
  toOk := h
  hk := hk
  scri_null hp := (h.vacuum (Or.inl (Or.inl hp))).mono fun _ hc => (of_vacuum hc).null

lemma pull4_zero (A : Mat 4 4) : pull4 0 A = 0 := by
  ext; simp [pull4, eval4]

namespace Draft

variable (h : Draft d v k)
include h

lemma metric (hx : X ∈ d.strip v) : IsMetricAt 2 d.href X where
  contDiffAt := (h.cd_ref hx).of_le (cast_order (by omega : 2 ≤ k + 19))
  eventually_isSymm := (h.dn hx).mono fun _ h => h.1.isSymm
  det_ne := (h.dn hx).self_of_nhds.1.det_ne

lemma rep (hx : X ∈ d.strip v) : ∃ p ∈ d.collar v, d.Δ p = X :=
  ⟨_, h.inv_maps hx, d.Δ.right_inv (h.target hx)⟩

variable [CurvatureAPI]

lemma vacuum_scale (hx : X ∈ d.strip v) : Scale.Vacuum d.href y X := by
  obtain ⟨p,hp,rfl⟩ := h.rep hx
  have hc := of_vacuum (h.n.vacuum hp.1).self_of_nhds
  refine ⟨h.metric hx, contDiffAt_y hx.1, ?_, ?_⟩
  · rw [← d.Δ.map_nhds_eq (h.source hp), frequently_map]
    apply hc.dense.mp
    filter_upwards [h.n.face hp] with q hf
    rw [hf.relates]; exact right_ne_zero_of_mul
  · rw [← d.Δ.map_nhds_eq (h.source hp), eventually_map]
    filter_upwards [h.n.face hp, hc.ric, (h.physical hp).eventuallyEq_nhds,
      (h.n.frame_at hp).cd.continuousAt.eventually ((h.metric hx).eventually (by decide))]
      with q hf hr he gm hy
    have met : IsMetricAt 2 (Far.phys d.href) (d.Δ q) :=
      Scale.physical_metric gm (contDiffAt_y hf.tripod.sp_ne) hy
    have he' : ricci (pullback d.Δ (Far.phys d.href)) q = 0 := by
      rw [← ricci_congr he]; exact hr (hf.relates.symm ▸ mul_ne_zero hf.pos.ne' hy)
    rw [met.ricci_pullback (hf.cd.of_le (cast_order (by omega : 3 ≤ k + 20))) hf.tripod.det]
      at he'
    exact (pull_eq_iff hf.tripod.det).mp (he'.trans (zero_pull _).symm)

lemma hessian (hx : X ∈ d.strip v) (hz : X 0 = 0) :
    Coord.hessian d.href y X = 0 :=
  (h.vacuum_scale hx).hessian_zero (y_eq_zero.mpr hz)
    ((h.dn hx).mono fun _ hd => hd.1.null_y)

lemma weyl [Quiet.WeylAPI] (hx : X ∈ d.strip v) (hz : X 0 = 0) :
    Coord.weyl d.href X = 0 := by
  let := makeConformalAPI
  obtain ⟨p,hp,rfl⟩ := h.rep hx
  have hc := (h.n.vacuum hp.1).self_of_nhds
  have hf := h.n.frame_at hp
  have hd := hf.tripod.det
  have cd := hf.cd.of_le (cast_order (by omega : 3 ≤ k + 20))
  have met := h.metric hx
  have he := (of_vacuum hc).metric.conformal_weyl (met.pullback cd hd)
    (hf.cd_w.of_le (cast_order (by omega : 2 ≤ k + 20))) hf.pos.ne'
    ((h.bridge hp).mono fun _ hb => hb.eq)
  rw [Quiet.WeylAPI.divided hc (two30 k), hf.relates, y_eq_zero.mpr hz, mul_zero, zero_smul,
    met.weyl_pullback cd hd, eq_comm, smul_eq_zero] at he
  rw [← pull4_one (Coord.weyl d.href _),
    ← mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), pull4_mul,
    he.resolve_left (pow_ne_zero _ hf.pos.ne'), pull4_zero]

end Draft

/-! ## Transporting the angular metric -/

variable {z : V 4} {b : Bool}

def line (a : V 2) (s : ℝ) : V 4 := tx 0 (tx s a)

lemma on_line (hz : z 0 = 0) : line (sp (sp z)) (z 1) = z := by
  rw [line, show z 1 = sp z 0 from rfl, tx_sp, ← hz, tx_sp]

lemma single_one : Pi.single (1 : Fin 4) (1 : ℝ) = tx 0 (Pi.single 0 1) := by
  ext i; fin_cases i <;> rfl

lemma deriv_line (a : V 2) (s : ℝ) : HasDerivAt (line a) (Pi.single 1 1) s := by
  rw [single_one]
  exact (hasDerivAt_const ..).tx (hasDerivAt_tx_left' ..)

lemma stereo_time (hz : z 0 = 0) (b : Bool) :
    jacmat (stereo b) z *ᵥ Pi.single 1 1 = -stereo b z := by
  suffices ∀ (a : V 2) s, HasDerivAt (stereo b ∘ line a) (-stereo b (line a s)) s by
    rw [jacmat_mulVec, ← on_line hz]
    exact ((differentiableAt_stereo ..).hasFDerivAt.comp_hasDerivAt _ (deriv_line ..)).unique
      (this _ _)
  intro a s
  simp only [Function.comp_def, stereo, line, tx_zero, tx_one, sp_tx]
  have := (hasDerivAt_const s (0 : ℝ)).tx
    (((hasDerivAt_id' s).neg.exp).smul_const (sph.param b a))
  rw [← tx_neg]
  simpa using this

def Flows (m : Mat 4 4) : Prop :=
  Shape m 0 ∧ nvec 0 (bsh m) = Pi.single 1 1

lemma flows {g : Met} (hd : DN (g (stereo b z)) (stereo b z))
    (hn : N (g (stereo b z)) (stereo b z) = -stereo b z) (hz : z 0 = 0) :
    Flows (localMetric b g z) := by
  rw [Flows, ← hz]
  refine ⟨dn_iff_shape.mp hd, mulVec_injective_iff_det_ne.mpr (det_stereo_ne b z) ?_⟩
  rw [← hd.N_stereo, hn, stereo_time hz]

lemma Flows.shift {m} (h : Flows m) : bsh m = 0 := by
  have he : (Pi.single (0 : Fin 3) (1 : ℝ)) = tx 1 0 := by ext i; fin_cases i <;> rfl
  simpa [nvec, single_one, he] using congrArg (fun v => sp (sp v)) h.2

lemma Flows.bil_time {m} (h : Flows m) (w : V 4) :
    bil m (Pi.single 1 1) w = f m * w 0 := by rw [← h.2, h.1.bil_nvec]; simp

lemma Flows.entry {m} (h : Flows m) (i : Fin 3) : m 1 i.succ = 0 := by
  rw [← bil_single m, h.bil_time, Pi.single_eq_of_ne i.succ_ne_zero.symm, mul_zero]

def localY (z : V 4) := Real.exp (z 1) * z 0

lemma pd_localY (hz : z 0 = 0) (i) :
    pd i localY z = if i = 0 then Real.exp (z 1) else 0 := by
  change pd i ((fun x : V 4 => Real.exp (x 1)) * (fun x => x 0)) z = _
  rw [pd_mul (by fun_prop) (by fun_prop), pd_proj, hz, mul_zero, zero_add]
  simp [eq_comm, mul_ite]

lemma pd_scri {u : V 4 → ℝ} (hu : DifferentiableAt ℝ u z) (hz : z 0 = 0)
    (he : ∀ᶠ x in 𝓝 z, x 0 = 0 → u x = 0) (i : Fin 3) :
    pd i.succ u z = 0 := by
  obtain ⟨x,rfl⟩ : ∃ x, z = tx 0 x := ⟨sp z, by rw [← hz, tx_sp]⟩
  have hu' : (fun y => u (tx 0 y)) =ᶠ[𝓝 x] fun _ => 0 :=
    ((show ContinuousAt (tx 0) x from continuousAt_const.tx continuousAt_id).eventually he).mono fun _ h => h rfl
  rw [← pd_tx_right hu, hu'.pd_eq, pd_const]

lemma pd_time [CurvatureAPI] {g : Met} (hg : IsMetricAt 1 g z)
    (hz : z 0 = 0) (hf : ∀ᶠ x in 𝓝 z, x 0 = 0 → Flows (g x))
    (he : hessian g localY z = 0) (i j : Fin 3) :
    pd 1 g z i.succ j.succ = 0 := by
  have hy : ContDiffAt ℝ 2 localY z := by unfold localY; fun_prop
  have hyy : pd i.succ (pd j.succ localY) z = 0 :=
    pd_scri ((hy.pd _ le_rfl).differentiableAt one_ne_zero) hz
      (Eventually.of_forall fun _ hx => by simp [pd_localY hx]) _
  have hc : christ g z 0 i.succ j.succ = 0 := by
    have e : hessian g localY z i.succ j.succ = 0 := by rw [he]; rfl
    simpa [hessian_apply, hyy, pd_localY hz, mul_ite, Real.exp_ne_zero] using e
  have e (i j : Fin 3) : pd i.succ g z 1 j.succ = 0 := by
    have hd := hg.contDiffAt.differentiableAt one_ne_zero
    rw [← pd_matrix_elem hd]
    exact pd_scri (hd.matrix_elem ..) hz (hf.mono fun _ h hx => (h hx).entry _) _
  have hb := hg.bil_christApply (Pi.single 1 1) (Pi.single i.succ 1) (Pi.single j.succ 1)
  rw [(hf.self_of_nhds hz).bil_time, christApply_single, hc,
    bil_single, bil_single, bil_single] at hb
  change _ = _ * (pd _ g z _ _ + pd _ g z _ _ - pd 1 g z _ _) at hb
  simpa [e] using hb.symm

namespace Draft

abbrev K (d : Chart) (b : Bool) := localMetric b d.href

lemma stereo_mem (hz : z 0 ∈ Icc 0 d.G₀) (ht : z 1 ≤ v.a / 2) (b : Bool) :
    stereo b z ∈ d.strip v :=
  ⟨sp_stereo_ne_zero b z, hz, by simpa⟩

variable (h : Draft d v k)
include h

lemma shape (hx : stereo b z ∈ d.strip v) : Shape (K d b z) (z 0) :=
  dn_iff_shape.mp (h.dn hx).self_of_nhds.1

lemma flowing (hx : stereo b z ∈ d.strip v) :
    ∀ᶠ x in 𝓝 z, x 0 = 0 → Flows (K d b x) :=
  ((differentiableAt_stereo ..).continuousAt.eventually (h.dn hx)).mono
    fun _ hd hz => flows hd.1 (hd.2 hz) hz

lemma metric_local (hx : stereo b z ∈ d.strip v) :
    IsMetricAt 2 (K d b) z :=
  (h.metric hx).pullback (contDiff_stereo b).contDiffAt (det_stereo_ne b z)

variable [CurvatureAPI]

lemma local_weyl [Quiet.WeylAPI] (hx : stereo b z ∈ d.strip v) (hz : z 0 = 0) :
    Coord.weyl (K d b) z = 0 := by
  change Coord.weyl (pullback _ d.href) z = 0
  rw [(h.metric hx).weyl_pullback (contDiff_stereo b).contDiffAt (det_stereo_ne b z),
    h.weyl hx hz, pull4_zero]

lemma local_pd (hx : stereo b z ∈ d.strip v) (hz : z 0 = 0) (i j : Fin 3) :
    pd 1 (K d b) z i.succ j.succ = 0 := by
  apply pd_time ((h.metric_local hx).of_le one_le_two) hz (h.flowing hx)
  change Coord.hessian (pullback (stereo b) d.href) localY z = 0
  rw [show localY = y ∘ stereo b from (funext (y_stereo b)).symm,
    ((h.metric hx).of_le one_le_two).hessian_pullback
      (contDiff_stereo b).contDiffAt (det_stereo_ne b z) (contDiffAt_y hx.1),
    h.hessian hx hz, zero_pull]

lemma transport (b : Bool) (a : V 2) {s t : ℝ} (hs : s < v.a / 2) (ht : t < v.a / 2) :
    σ (K d b (line a s)) = σ (K d b (line a t)) := by
  ext i j
  have he (u) (hu : u < v.a / 2) :
      HasDerivAt (fun r => K d b (line a r) i.succ.succ j.succ.succ) 0 u := by
    have hx : stereo b (line a u) ∈ d.strip v :=
      stereo_mem ⟨le_rfl, h.n.width_gate.1.le⟩ hu.le b
    rw [← h.local_pd hx rfl i.succ j.succ]
    exact (((h.metric_local hx).contDiffAt.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      _ (deriv_line ..)).matrix_elem _ _
  exact isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
    (fun u hu => (he u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (he u hu).deriv) hs ht

end Draft

/-! ## Uniform bounds -/

namespace Draft

def cost (k : ℕ) (g : Met) (x : V 4) :=
  max (jnorm k g x) (max (σ (g x)).det⁻¹ (f (g x))⁻¹)

lemma cost_le {C : ℝ} (hc : 0 < C) {g : Met} (hs : Shape (g z) (z 0)) :
    cost k g z ≤ C ↔ jnorm k g z ≤ C ∧ C⁻¹ ≤ (σ (g z)).det ∧ C⁻¹ ≤ f (g z) := by
  rw [cost, max_le_iff, max_le_iff,
    inv_le_comm₀ hs.posDef.det_pos hc, inv_le_comm₀ hs.f_pos hc]

def box (G S T : ℝ) : Set (V 4) :=
  {z | z 0 ∈ Icc 0 G ∧ z 1 ∈ Icc S T ∧ ‖sp (sp z)‖ ≤ 8}

lemma box_compact (G S T) : IsCompact (box G S T) := by
  have he : box G S T = (fun p : ℝ × ℝ × V 2 => tx p.1 (tx p.2.1 p.2.2)) ''
      (Icc 0 G ×ˢ Icc S T ×ˢ Metric.closedBall 0 8) := by
    ext z
    simp only [box, mem_ofPred_eq, mem_image, Prod.exists, mem_prod, Metric.mem_closedBall, dist_zero_right]
    constructor
    · exact fun hz => ⟨_, _, _, hz, by rw [show z 1 = sp z 0 from rfl, tx_sp, tx_sp]⟩
    · rintro ⟨a,b,c,hz,rfl⟩; simpa
  rw [he]
  exact (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall ..))).image
    (continuous_fst.tx (continuous_snd.fst.tx continuous_snd.snd))

variable (h : Draft d v k)
include h

lemma compact_cost (S : ℝ) :
    ∃ C, ∀ b, ∀ z ∈ box d.G₀ S (v.a / 2), cost k (K d b) z ≤ C := by
  have hc (b) : ContinuousOn (cost k (K d b)) (box d.G₀ S (v.a / 2)) := by
    intro z hz
    have hx := stereo_mem hz.1 hz.2.1.2 b
    have hs := h.shape hx
    have cd : ContDiffAt ℝ k (K d b) z :=
      (((h.cd_ref hx).of_le (cast_order (by omega))).comp z (contDiff_stereo b).contDiffAt).pull
        ((contDiff_stereo b).contDiffAt.jacmat le_rfl)
    have cc := cd.continuousAt
    apply ContinuousAt.continuousWithinAt
    exact (cd.continuousAt_jnorm.max
      (((cc.matrix_submatrix ..).matrix_det.inv₀ hs.posDef.det_pos.ne').max
        ((cc.matrix_elem ..).inv₀ hs.f_pos.ne')))
  obtain ⟨C,hC⟩ := (box_compact ..).bddAbove_image
    (f := fun z => max (cost k (K d false) z) (cost k (K d true) z))
    (fun z hz => (hc false z hz).max (hc true z hz))
  exact ⟨C, fun b z hz => le_trans (by cases b <;> simp) (hC (mem_image_of_mem _ hz))⟩

variable [Static.API] [Static.RefAPI]

lemma bounds_tail :
    ∃ S, S < v.a / 2 ∧ ∃ C, 0 < C ∧ ∀ b (z : V 4), z 0 ∈ Icc 0 d.G₀ →
      z 1 ≤ S → ‖sp (sp z)‖ ≤ 8 → RefBoundsAt k (K d b) z C := by
  let S := -Real.log (10 * v.R)
  have hs : S < v.a / 2 :=
    (neg_neg_of_pos (Real.log_pos (by linarith [h.n.large]))).trans (half_pos h.n.width.1)
  have he : Real.exp (-S) = 10 * v.R := by rw [neg_neg, Real.exp_log (by linarith [h.n.R])]
  obtain ⟨C,hC,hb⟩ := Static.RefAPI.bounds (T := S) k h.n.future.mass
    (by rw [he]; linarith [h.n.R, h.n.future.radius])
  refine ⟨S, hs, C, hC, ?_⟩
  intro b z hz ht ha
  have h0 := hb b z ⟨hz.1, by linarith [hz.2, h.n.width_gate.2]⟩ ht ha
  have hr : 10 * v.R ≤ rad (sp (stereo b z)) := by simpa [rad_stereo, ← he]
  have eq : K d b =ᶠ[𝓝 z] localMetric b (Static.h v.m) := by
    filter_upwards [(h.tail hr hz).comp_tendsto (differentiableAt_stereo ..).continuousAt] with x hx
    exact congrArg (pull · _) hx
  exact ⟨(jnorm_congr eq).le.trans h0.jet,
    eq.self_of_nhds.symm ▸ h0.det, eq.self_of_nhds.symm ▸ h0.lapse,
    eq.self_of_nhds.symm ▸ h0.shift, eq.self_of_nhds.symm ▸ h0.round,
    fun e => (weyl_congr eq).trans (h0.weyl e)⟩

lemma reference [CurvatureAPI] [Quiet.WeylAPI] :
    Ref k d.href d.G₀ (v.a / 2) where
  cd _ hx hy ht :=
    (h.cd_ref ⟨hx,Ico_subset_Icc_self hy,ht.le⟩).of_le (cast_order (by omega))
  dn _ hx hy ht := (h.dn ⟨hx,Ico_subset_Icc_self hy,ht.le⟩).self_of_nhds.1
  vacuum _ hx hy ht :=
    (h.vacuum_scale ⟨hx,Ioo_subset_Icc_self hy,ht.le⟩).ric.self_of_nhds
      (mt y_eq_zero.mp hy.1.ne')
  bounds := by
    obtain ⟨S,hS,C,hC,hb⟩ := h.bounds_tail
    obtain ⟨D,hd⟩ := h.compact_cost S
    have hp := hC.trans_le (le_max_left C D)
    refine ⟨_, hp, fun b z hz₀ ht ha => ?_⟩
    have hz := Ico_subset_Icc_self hz₀
    have hx := stereo_mem hz ht.le b
    have hs := h.shape hx
    have hc : cost k (K d b) z ≤ max C D := by
      rcases le_total S (z 1) with he|he
      · exact le_max_of_le_right (hd _ _ ⟨hz, ⟨he,ht.le⟩, ha.le⟩)
      · have hl := hb b _ hz he ha.le
        exact le_max_of_le_left ((cost_le hC hs).mpr ⟨hl.jet, hl.det, hl.lapse⟩)
    obtain ⟨hj,hdet,hl⟩ := (cost_le hp hs).mp hc
    refine ⟨hj, hdet, hl, fun e => ((h.flowing hx).self_of_nhds e).shift, ?_, h.local_weyl hx⟩
    intro e
    have he := h.transport b (sp (sp z)) ht hS
    rw [on_line e] at he
    refine he.trans ?_
    simpa [line] using (hb b (line (sp (sp z)) S) ⟨le_rfl,h.n.width_gate.1.le⟩ le_rfl
      (by simpa [line] using ha.le)).round rfl

end Draft

theorem provider [Static.API] [Static.RefAPI] [Quiet.EdgeAPI] [Eikonal.API]
    [CurvatureAPI] [Quiet.WeylAPI] : API where
  make hk _ h := by
    obtain ⟨d,hd⟩ := (ready hk h).draft
    exact ⟨d,hd.ok hd.reference⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Optics.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Optics
