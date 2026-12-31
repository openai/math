module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Uniform.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsQuot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Node
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Uniform cone chart: proof

We introduce an auxiliary parameter `s` and consider the metric
`η + s w⁻¹ (g−η)`. It converges smoothly enough also in this parameter.
This gives higher precision than the angular aperture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Uniform

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll

open _root_.Set _root_.Filter Stab.Port Stab.Laser.Ray Stab.Laser.Ray.Local Ultra Bichar
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## The limiting calculations -/

def flat : Met := fun _ => eta 4

lemma base_eta : Node.base (eta 4) = 1 := by
  rw [Node.base, sliceMetric_eta, cholesky_one, Matrix.inv_eq_left_inv (one_mul (1 : Mat 3 3))]

lemma flat_center (t : ℝ) :
    (Node.drift flat).Lives 0 0 t ∧ (Node.drift flat).flow 0 0 t = tx t 0 := by
  have h : (Node.drift flat).Sol (fun s => tx s 0) (uIcc 0 t) := by
    intro s _
    refine ⟨?_, ?_⟩
    · change ContDiffAt ℝ 1 (fun _ => sliceNormal (eta 4)) _
      exact contDiffAt_const
    change HasDerivWithinAt _ (sliceNormal (eta 4)) _ _
    rw [sliceNormal_eta, ← tx_single_zero]
    exact ((hasDerivAt_id' s).tx (hasDerivAt_const ..)).hasDerivWithinAt
  rw [← tx_zero_zero]
  exact ⟨⟨_, h, rfl⟩, (odeC_good _).eq_of_sol isPreconnected_uIcc h left_mem_uIcc right_mem_uIcc⟩

lemma raise_eta (v : V 3) : (eta 4)⁻¹ *ᵥ tx 1 (-v) = -tx 1 v := by
  rw [inv_eta]
  funext i
  rw [eta_mulVec_apply, Pi.neg_apply]
  exact Fin.cases (by simp) (fun j => by simp) i

variable {v : V 3}

lemma flat_wav (hv : rad v = 1) : wav (eta 4) (-v) = tx 1 (-v) := by
  have h : Wav (eta 4) (tx 1 (-v)) := by
    constructor
    · simp [inv_eta, bil_eta_tx, ← rad_sq, hv]
    · simp [raise_eta]
  simpa using (h.eq (sliced_eta _)).symm

lemma flat_ray (hv : rad v = 1) (s t : ℝ) :
    Lives flat s (0, -v) t ∧ ray flat s (0, -v) t = ((t - s) • v, -v) := by
  have hn : -v ≠ 0 := neg_ne_zero.mpr (rad_pos_iff.mp (hv.symm ▸ one_pos))
  have he := raise_wav (sliced_eta 4) hn
  rw [aff, flat_wav hv, raise_eta, Pi.neg_apply, tx_zero, neg_one_smul, neg_inj] at he
  have vel : Bichar.vel (eta 4) (-v) = v := by simpa using congrArg sp he.symm
  have h : (rays flat).Sol (fun u => ((u - s) • v, -v)) (uIcc s t) := by
    intro u _
    refine ⟨⟨⟨?_, .of_forall fun _ => sliced_eta _⟩, hn⟩, ?_⟩
    · unfold flat; exact contDiffAt_const
    · have hf : force flat (tx u ((u - s) • v)) (-v) = 0 := by
        funext i; simp [force, flat, sp_apply, grad, pd]
      change HasDerivWithinAt _ (Bichar.vel (eta 4) (-v), force flat _ _) _ _
      rw [hf, vel]
      have hu := ((hasDerivAt_id' u).sub_const s).smul_const v
      rw [one_smul] at hu
      exact (hu.prodMk (hasDerivAt_const u (-v))).hasDerivWithinAt
  rw [show (0 : V 3) = (s - s) • v by simp]
  exact ⟨⟨_, h, rfl⟩, (good _).eq_of_sol isPreconnected_uIcc h left_mem_uIcc right_mem_uIcc⟩

variable {R : Mat 3 3} {z : Pnt}

/-- Orthogonal launch direction in limiting coordinates. -/
def bearing (R : Mat 3 3) (z : Pnt) : V 3 := R *ᵥ dir z.u

def flatAim (R : Mat 3 3) (z : Pnt) : Sky := (tx z.t 0, -bearing R z)

lemma bearing_unit (hR : Rᵀ * R = 1) (hu : z.u ≠ 0) : rad (bearing R z) = 1 := by
  rw [bearing, rad_eq_one, ← dot_transpose_mulVec, Matrix.mulVec_mulVec, hR,
    Matrix.one_mulVec, ← rad_eq_one]
  exact rad_dir hu

lemma flat_target (hR : Rᵀ * R = 1) (hu : z.u ≠ 0) :
    (flatAim R z).atTime flat (Model.arrival z) = (straight R z, -bearing R z) := by
  simp only [Sky.atTime, flatAim, Sky.phase, Sky.t, sp_tx, tx_zero, Model.arrival,
    (flat_ray (bearing_unit hR hu) _ _).2, add_sub_cancel_left]
  rfl

lemma unrotate (hR : Rᵀ * R = 1) (x) : rotate Rᵀ (rotate R x) = x := by
  rw [rotate, rotate, tx_zero, sp_tx, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec, tx_sp]

lemma straight_sp (hR : Rᵀ * R = 1) (z) :
    sp (rotate Rᵀ (straight R z)) = z.r • dir z.u := by
  rw [rotate, straight, sp_tx, sp_tx, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    hR, Matrix.one_mulVec]

lemma flat_off {m : Model} (hg : m.g = flat) (hz : m.a.event = 0)
    (hr : (m.a.rot m.g)ᵀ * m.a.rot m.g = 1) (hu : z.u ≠ 0) :
    m.off z = z.r • dir z.u := by
  let R := m.a.rot m.g
  have hrT := Matrix.inv_eq_left_inv hr
  have hc (t) : m.a.center m.g t = tx t 0 := by
    rw [Node.center, hz, hg, (flat_center _).2]
  have hm (t) : m.a.mat m.g t = m.a.rot m.g := by
    rw [Node.mat, hg, flat, base_eta, one_mul]
  have ha : m.aim z = flatAim R z := by
    rw [Model.aim, Model.center, hc, Node.momentum, hm, hrT, Matrix.transpose_transpose]
    rfl
  have hs (t) : m.a.stamp m.g t = t := by rw [Node.stamp, hc, tx_zero]
  have hp (t) : m.a.proper m.g t = t := by
    unfold Node.proper
    simp only [hs]
    exact (Classical.epsilon_spec (p := fun r => r = t ∧ ∀ v, v = t → |r| ≤ |v|)
      ⟨_, rfl, by rintro _ rfl; exact le_rfl⟩).1
  have hX : m.X z = straight R z := by
    rw [Model.X, Model.target, ha, Model.clock, hs, hg]
    exact congrArg Prod.fst (flat_target hr hu)
  rw [Model.off, hX, Model.locate, Node.locate]
  simp only [hp, hc, hm, hrT, sp_sub, sp_tx, sub_zero]
  simpa only [rotate, sp_tx] using straight_sp hr z

/-! ## Along an axis -/

namespace Sleeve

open Stab.Port.Node

variable {M : Model} {T L t : ℝ}

/-- On slightly shortened axis intervals the basic frame hypotheses
persist under perturbing the node. -/
lemma panel (h : Sleeve M T) (hT : 0 < T) (hL : L < T) :
    ∀ᶠ a in 𝓝 M.a, ∀ t, |t| ≤ L → Basic M.g a t := by
  let I (b : Node × ℝ) := ((0 : ℝ), b.1.event, b.2)
  have ci : ContDiff ℝ ∞ I := contDiff_const.prodMk (contDiff_fst.fst.prodMk contDiff_snd)
  have o := odeC_good (fun z => sliceNormal (M.g z.2))
  have hg : M.a.Good M.g :=
    ⟨h.valid, by simpa only [Model.center, center_zero] using h.smooth 0 (by simpa)⟩
  have hn : ∀ᶠ a in 𝓝 M.a, ∀ t : ℝ, |t| ≤ L →
      (drift M.g).Lives 0 a.event t ∧ ContDiffAt ℝ ∞ M.g (a.center M.g t) ∧
      Sliced (M.g (a.center M.g t)) := by
    refine eventually_iff_near.mpr fun a ha => ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    obtain ⟨u, hu, hp⟩ := isCompact_Icc.exists_near (ht.mono abs_le.mp)
    have hb := (abs_le.mpr hu).trans_lt hL
    have hl : I (M.a, u) ∈ (drift M.g).flowSet := h.lives u hb
    have hi := (ha.prodMk hp).map_nhds ci.continuous.continuousAt
    exact (hi.open o.isOpen_flowSet hl).and
      ((hi.map_nhds (o.continuousAt_flowMap hl)).ev (h.smooth u hb))
  let := makeTheory
  filter_upwards [hg.near, hn] with a ha hn t ht
  obtain ⟨hl, hc, hs⟩ := hn t ht
  refine ⟨ha, hc, hs, ?_, o.hasDerivAt hl⟩
  have hd : ContDiffAt ℝ ∞ (drift M.g).flowMap (I (a, t)) := by
    refine o.contDiffAt_flowMap hl (by decide) (by decide) ?_
    intro u hu
    have hb : |u| ≤ |t| := by simpa only [sub_zero] using abs_sub_left_of_mem_uIcc hu
    obtain ⟨-, hc, hs⟩ := hn u (hb.trans ht)
    exact (hc.sliceNormal hs).comp (f := Prod.snd) (u, a.center M.g u) contDiffAt_snd
  exact hd.comp _ ci.contDiffAt

lemma first {g : Met} {a : Node} (h : ∀ t, |t| ≤ L → Basic g a t) (ht : |t| ≤ L) :
    a.proper g (a.stamp g t) = t := by
  have hm : StrictMonoOn (a.stamp g) (Icc (-L) L) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ..) ?_ (fun u hu =>
      (h _ (abs_le.mpr (show u ∈ Icc (-L) L from interior_subset hu))).stamp_pos)
    intro u hu
    exact ((continuous_apply 0).continuousAt.comp
      (h _ (abs_le.mpr hu)).velocity.continuousAt).continuousWithinAt
  have uniq u (he : a.stamp g u = a.stamp g t) (hb : |u| ≤ |t|) : u = t :=
    hm.injOn (abs_le.mp (hb.trans ht)) (abs_le.mp ht) he
  let P u := a.stamp g u = a.stamp g t
  have hp u (he : P u) : |t| ≤ |u| :=
    le_of_not_gt fun hb => hb.ne (congrArg _ (uniq u he hb.le))
  have hh := Classical.epsilon_spec (p := fun u => P u ∧ ∀ v, P v → |u| ≤ |v|) ⟨_, rfl, hp⟩
  exact uniq _ hh.1 (hh.2 _ rfl)

lemma zone (h : Sleeve M T) (ht : |t| < T) : Zone M.g M.a t := by
  obtain ⟨L, ht', hL⟩ := exists_between ht
  constructor
  filter_upwards [continuousAt_fst.eventually (h.panel ((abs_nonneg _).trans_lt ht) hL),
    continuousAt_snd.abs.eventually (gt_mem_nhds ht')] with b hb ht
  exact ⟨hb _ ht.le, first hb ht.le⟩

lemma axis (h : Sleeve M T) (ht : |t| < T) : M.Axis t := by
  have ha := (h.zone ht).axis
  refine ⟨ha, ?_⟩
  rw [← ((Model.cd_clock ha).hasStrictDerivAt (by decide)).map_nhds_eq ha.stamp_pos.ne',
    eventually_map]
  exact (continuousAt_id.abs.eventually (gt_mem_nhds ht)).mono fun _ hb => (h.zone hb).slice

end Sleeve

/-! ## The bridge -/

def bridge (M : Model) (w s : ℝ) : Model :=
  ⟨fun x => eta 4 + s • w⁻¹ • (M.g x - eta 4), M.a, M.radI⟩

structure Scene (M : Hy Model) (w : Hy ℝ) (k : ℕ) (R : Mat 3 3) : Prop
    extends Flat M w (k + 20) where
  rotation : Near (𝓝 R) (M.a.rot M.g)
  ortho : Rᵀ * R = 1

variable {M : Hy Model} {w s : Hy ℝ} {k : ℕ}

lemma Flat.good (h : Flat M w k) : Ev (M.a.Good M.g) :=
  filter_all _ => by
    refine ⟨¡(h.valid), ?_⟩
    rw [¡(h.at_zero)]
    exact (continuous_norm.continuousAt.eventually (gt_mem_nhds (a := 0.8) (by norm_num))).mono (¡(h.smooth))

lemma Flat.rot_orth (h : Flat M w k) : Ev ((M.a.rot M.g)ᵀ * M.a.rot M.g = 1) :=
  h.good.mono Node.Good.rot_orth

lemma ortho_norm (h : Rᵀ * R = 1) : ‖R‖ ≤ 1 := by
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  have : rad (Rᵀ j) = 1 :=
    rad_eq_one.mpr (show (Rᵀ * R) j j = 1 from by rw [h, Matrix.one_apply_eq])
  exact (norm_le_pi_norm (Rᵀ j) i).trans ((norm_le_rad _).trans_eq this)

lemma Flat.scene (h : Flat M w (k + 20)) : ∃ R, Scene M w k R := by
  obtain ⟨R, hR⟩ := exists_near_of_norm_le (h.rot_orth.mono ortho_norm)
  refine ⟨R, h, hR, ?_⟩
  exact (hR.map_nhds (f := fun Q => Qᵀ * Q) (by fun_prop)).eq_of_const h.rot_orth

/-! ## Halo helpers -/

lemma halo_nhds {E : Type} [TopologicalSpace E] {u : Hy E} {x : E}
    [(𝓝 x).IsCountablyGenerated] (p : Hy (E → Prop))
    (hp : ∀ v : Hy E, Near (𝓝 x) v → Ev (p v)) (hu : Near (𝓝 x) u) :
    Ev (∀ᶠ y in 𝓝 u, p y) :=
  hu.index_pair.ev ((eventually_prod_near p).mpr hp).eventually_snd

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Hy (E → F)} {f₀ g₀ : E → F} {x : E}

lemma lim_change (hf : Approach k f f₀ x) (h : f₀ =ᶠ[𝓝 x] g₀) :
    Approach k f g₀ x :=
  hf.congr (.of_forall fun _ => rfl) h

lemma halo_change (hf : Approach k f f₀ x)
    (h : ∀ v : Hy E, Near (𝓝 x) v → Ev (f v = g v)) :
    Approach k g f₀ x :=
  hf.congr ((eventually_prod_near (fun y => f y = g y)).mpr h) .rfl

lemma thin {n : ℕ} (hf : Approach k f f₀ x) (hn : n ≤ k := by omega) :
    Approach n f f₀ x :=
  hf.of_le (Nat.cast_le.mpr hn)
end

lemma one_le_order (h : 1 ≤ k := by omega) : (1 : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast h
lemma order_drop {n : ℕ} (h : k + 1 ≤ n := by omega) :
    (k : ℕ∞ω) + 1 ≤ (n : ℕ∞ω) := by exact_mod_cast h
lemma finite_order : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma inv_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : E → E} (h : Function.LeftInverse g f) {x}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    (fderiv ℝ f x).IsInvertible := by
  have hi : Function.LeftInverse (fderiv ℝ g (f x)) (fderiv ℝ f x) := by
    intro v
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp _ hg hf, h.id, fderiv_id]
    rfl
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hi.injective).toContinuousLinearEquiv, rfl⟩

lemma cd_rotate (R : Mat 3 3) : ContDiff ℝ ∞ (rotate R) :=
  contDiff_iff_contDiffAt.mpr fun _ => (contDiffAt_apply ..).tx
    (contDiffAt_const.matrix_mulVec contDiff_sp.contDiffAt)

/-! ## The bridge metric
Joint smooth convergence in the auxiliary parameter and space.
We can keep the same launch node even though we're changing the metric,
since on the nose the metric at the origin is unchanged.
There is no need for convergence of the node: we only need its rotation.
-/

local notation "B" => bridge M w

namespace Scene

variable (h : Scene M w k R)
include h

lemma width : Ev (B w = M) :=
  h.pos.mono fun hw => by
    simp only [bridge, smul_smul, mul_inv_cancel₀ hw.ne', one_smul, add_sub_cancel]

lemma varies (s : Hy ℝ) :
    Ev ((B s).a.Valid (B s).g ∧ (B s).a.rot (B s).g = M.a.rot M.g) :=
  filter_all _ => by
    have e : (B s).g M.a.event = M.g M.a.event := by
      rw [¡(h.at_zero)]
      simp [bridge, ¡(h.normalized)]
    refine ⟨⟨(¡(h.valid)).p_ne, ?_⟩, ?_⟩
    · simpa only [show (B s).a = M.a from rfl, Node.reference, Node.pole, e]
        using (¡(h.valid)).reference_ne
    · simp only [show (B s).a = M.a from rfl, Node.rot, Node.reference, Node.pole, e]

variable {x : V 4}

lemma metric (hx : ‖x‖ < 0.8) :
    Approach (k + 20) (fun p => (B p.1).g p.2) (fun _ => eta 4) ((0 : ℝ), x) := by
  refine lim_change ((tendsCAt_fixed (c := eta 4)).add
    ((tendsCAt_fst (p := ((0 : ℝ), x))).smul (h.close x hx).snd')) ?_
  exact .of_forall fun _ => by simp

lemma regular (hx : ‖x‖ < 0.8) (hs : Near (𝓝 0) s)
    {y : Hy (V 4)} (hy : Near (𝓝 x) y) :
    Ev (ContDiffAt ℝ ∞ (B s).g y ∧ Sliced ((B s).g y)) := by
  have he := (h.metric hx).near (hs.prodMk hy)
  have he : Ev (((B s).g y).IsSymm → Sliced ((B s).g y)) :=
    he.open isOpen_sliced (fun _ => sliced_eta _)
  have hb := hy.norm.ev_lt (.const _) hx
  exact filter_all _ => by
    obtain ⟨hc, hsl⟩ := (¡(h.smooth)) y ¡hb
    refine ⟨contDiffAt_const.add (contDiffAt_const.fun_smul (contDiffAt_const.fun_smul
      (hc.sub contDiffAt_const))), (¡he) ?_⟩
    have e := (sliced_eta 4).isSymm
    exact e.add (((hsl.isSymm.sub e).smul _).smul _)

/-! ## Center and chart -/

omit h in
lemma flow_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v : Hy (ℝ → ℝ × E → E)) {v₀ : ℝ × E → E} {t : ℝ} (hk : (1 : ℕ∞ω) ≤ k)
    (hl : (odeC v₀).Lives 0 0 t)
    (hv : ∀ u ∈ uIcc 0 t, Approach k (fun y => v y.1 y.2) (fun y => v₀ y.2)
      (0, u, (odeC v₀).flow 0 0 u)) :
    Approach k (fun p => (odeC (v p.1)).flowMap p.2) (fun p => (odeC v₀).flowMap p.2)
      (0, 0, 0, t) ∧
    (∀ p : Hy (ℝ × ℝ × E × ℝ), Near (𝓝 (0, 0, 0, t)) p →
      Ev (p.2 ∈ (odeC (v p.1)).flowSet)) := by
  obtain ⟨h₁, h₂, -⟩ := tendsCAt_flowMap_param
    (v := fun _ : ℝ => v₀) (w := @v)
    (D := fun _ => {y | ContDiffAt ℝ 1 v₀ y}) (D' := fun i a => {y | ContDiffAt ℝ 1 (@v i a) y})
    hl (.of_forall fun _ => odeC_good _) (.of_forall fun _ => odeC_good _) hk (by simp)
    (by
      intro u hu
      exact (((hv u hu).contDiffAt.of_le hk).eventually (by decide)).mono fun y h =>
        h.comp (f := fun u => (y.1, u)) y.2 (contDiffAt_const.prodMk contDiffAt_id))
    (by
      intro u hu
      exact ((hv u hu).eventually_contDiffAt hk (by decide)).mono fun z h =>
        h.comp (f := fun u => (z.2.1, u)) z.2.2 (contDiffAt_const.prodMk contDiffAt_id))
    hv
  exact ⟨h₁, fun _ hp => hp.index_pair.ev h₂⟩

variable {t : ℝ}

omit h in
lemma tx_bound (ht : |t| < 0.8) : ‖tx t (0 : V 3)‖ < 0.8 := by
  rw [norm_tx, Real.norm_eq_abs, norm_zero]
  exact max_lt ht (by norm_num)

lemma center_lives (ht : |t| < 0.8) :
    Approach (k + 20) (fun p => (B p.1).center p.2) (fun p => tx p.2 0) (0, t) ∧
    (∀ p : Hy (ℝ × ℝ), Near (𝓝 (0, t)) p →
      Ev ((Node.drift (B p.1).g).Lives 0 (B p.1).a.event p.2)) := by
  obtain ⟨hc, hl⟩ := flow_param (fun a y => sliceNormal ((B a).g y.2))
    (one_le_order (k := k + 20)) (flat_center t).1 (by
      intro u hu
      have hb : |u| < 0.8 := abs_lt.mpr <|
        (ordConnected_Ioo.uIcc_subset (abs_lt.mp (by norm_num)) (abs_lt.mp ht)) hu
      rw [← Node.drift, (flat_center u).2]
      exact (((tendsCAt_fst (p := ((0 : ℝ), u, tx u 0))).prodMk tendsCAt_snd.snd).andThen
        (h.metric (tx_bound hb))).post (contDiffAt_id.sliceNormal (sliced_eta _)))
  have he := (Near.const 0).congr (h.at_zero.mono Eq.symm)
  refine ⟨lim_change (((tendsCAt_fst (p := ((0 : ℝ), t))).prodMk
    ((tendsCAt_fixed (c := (0 : ℝ))).prodMk ((tendsCAt_const he.tendsto).prodMk tendsCAt_snd))).andThen hc)
    (.of_forall fun p => (flat_center p.2).2), ?_⟩
  exact fun p hp => hl (p.1, 0, M.a.event, p.2)
    (hp.fst.prodMk ((Near.const _).prodMk (he.prodMk hp.snd)))

lemma center (ht : |t| < 0.8) :
    Approach (k + 20) (fun p => (B p.1).center p.2) (fun p => tx p.2 0) (0, t) :=
  (h.center_lives ht).1

lemma clock (ht : |t| < 0.8) :
    Approach (k + 20) (fun p => (B p.1).clock p.2) Prod.snd (0, t) :=
  (h.center ht).apply 0

lemma sleeve (hs : Near (𝓝 0) s) : Ev (Sleeve (B s) 0.7) := by
  have haux : Ev (∀ t : ℝ, |t| < 0.7 →
      (Node.drift (B s).g).Lives 0 (B s).a.event t ∧
      ∀ᶠ z in 𝓝 ((B s).center t), ContDiffAt ℝ ∞ (B s).g z ∧ Sliced ((B s).g z)) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    obtain ⟨t₀, ht₀, hn⟩ := isCompact_Icc.exists_near (ht.mono fun hh => abs_le.mp hh.le)
    have hb := (abs_le.mpr ht₀).trans_lt (show (0.7 : ℝ) < 0.8 by norm_num)
    have hc := (h.center hb).near (hs.prodMk hn)
    exact ((h.center_lives hb).2 (s,t) (hs.prodMk hn)).and
      (halo_nhds (fun z => ContDiffAt ℝ ∞ (B s).g z ∧ Sliced ((B s).g z))
        (fun _ => h.regular (tx_bound hb) hs) hc)
  exact filter_all _ => ⟨¡((h.varies s).left), fun t ht => ((¡haux) t ht).1,
    fun t ht => ((¡haux) t ht).2⟩

lemma axis (hs : Near (𝓝 0) s) (ht : |t| < 0.7)
    {u : Hy ℝ} (hu : Near (𝓝 t) u) : Ev ((B s).Axis u) := by
  have hb := hu.norm.ev_lt (.const 0.7) (by simpa using ht)
  exact filter_all _ => (¡(h.sleeve hs)).axis ¡hb

attribute [local irreducible] Node.drift Node.base Node.rot Node.proper

lemma mat (ht : |t| < 0.8) :
    Approach (k + 20) (fun p => (B p.1).a.mat (B p.1).g p.2) (fun _ => R) (0, t) := by
  have hg := (tendsCAt_fst.prodMk (h.center ht)).andThen (h.metric (tx_bound ht))
  have hb := hg.post ((Node.cd_base (sliced_eta 4)).of_le finite_order)
  have hr : Approach (k + 20) (fun p => (B p.1).a.rot (B p.1).g) (fun _ => R) (0, t) :=
    halo_change (tendsCAt_const h.rotation.tendsto) fun _ _ =>
      (h.varies _).right.mono Eq.symm
  exact lim_change ((hb.prodMk hr).post (contDiffAt_fst.matrix_mul contDiffAt_snd))
    (.of_forall fun _ => by simp only [base_eta, one_mul])

lemma chart (hx : |x 0| < 0.8) :
    Approach (k + 20) (fun p => (B p.1).chart p.2) (fun p => rotate R p.2) (0, x) := by
  have hy : Approach (k + 20) _ _ ((0 : ℝ), x) := tendsCAt_snd
  have h₀ := tendsCAt_fst.prodMk (hy.apply 0)
  have hs := ((h₀.andThen (h.mat hx)).prodMk (hy.post contDiff_sp.contDiffAt)).post
    (contDiffAt_fst.matrix_mulVec contDiffAt_snd)
  exact lim_change ((h₀.andThen (h.center hx)).add
    (hs.post (g := tx 0) (contDiffAt_const.tx contDiffAt_id)))
    (.of_forall fun _ => by simp only [← tx_add, rotate, add_zero, zero_add])

lemma locate (hx : |x 0| < 0.7) :
    Approach (k + 20) (fun p => (B p.1).locate p.2) (fun p => rotate Rᵀ p.2) (0, x) := by
  let y := rotate Rᵀ x
  have he : rotate R y = x :=
    unrotate (R := Rᵀ) (mul_eq_one_comm.mp h.ortho) x
  have ha := tendsCAt_fst.prodMk (h.chart (x := y) (hx.trans (by norm_num)))
  have hi : Function.LeftInverse (fun p : ℝ × V 4 => (p.1, rotate Rᵀ p.2))
      (fun p => (p.1, rotate R p.2)) :=
    fun p => Prod.ext rfl (unrotate h.ortho p.2)
  rw [← he]
  suffices Approach (k + 20) (fun p => (p.1, (B p.1).locate p.2))
      (fun p => (p.1, rotate Rᵀ p.2)) (0, rotate R y) from this.snd
  have hd (Q : Mat 3 3) (p : ℝ × V 4) : DifferentiableAt ℝ (fun p => (p.1, rotate Q p.2)) p :=
    differentiableAt_fst.prodMk (((cd_rotate Q).differentiable (by decide) p.2).comp p differentiableAt_snd)
  refine ha.inverse one_le_order (inv_deriv hi (hd _ _) (hd _ _)) ?_ (.of_forall hi)
  · refine (eventually_prod_near (fun p => (p.1, (B p.1).locate ((B p.1).chart p.2)) = p)).mpr
      fun p hp => ?_
    exact (h.axis hp.fst hx (hp.snd.apply 0)).mono fun h => Prod.ext rfl (by
      simpa only [tx_sp] using h.axis.locate_place (sp p.2))

end Scene

/-! ## The shots -/

lemma Band.mono {T S : ℝ} (hz : Band T z) (ht : T ≤ S) : Band S z :=
  ⟨hz.1.trans ht, hz.2.1.trans ht, hz.2.2⟩

/-- The fixed band of raw variables on which we work. -/
abbrev Region := Band 0.25

namespace Region

lemma ne (hz : Region z) : z.u ≠ 0 := hz.2.2
lemma start (hz : Region z) : |z.t| < 0.7 := hz.1.trans_lt (by norm_num)
lemma finish (hz : Region z) : |Model.arrival z| < 0.7 :=
  (abs_add_le ..).trans_lt ((add_le_add hz.1 hz.2.1).trans_lt (by norm_num))

lemma straight_small (hz : Region z) (hR : Rᵀ * R = 1) : ‖straight R z‖ < 0.8 := by
  change ‖tx (Model.arrival z) (z.r • bearing R z)‖ < 0.8
  rw [norm_tx, Real.norm_eq_abs]
  refine max_lt (hz.finish.trans (by norm_num)) ((norm_le_rad _).trans_lt ?_)
  rw [rad_smul, bearing_unit hR hz.ne, mul_one]
  exact hz.2.1.trans_lt (by norm_num)

lemma leg_small (hz : Region z) (hR : Rᵀ * R = 1) {t}
    (ht : t ∈ uIcc z.t (Model.arrival z)) :
    let x := event flat z.t (0, -bearing R z) t
    ‖x‖ < 0.8 ∧ rad (sp x) < 1 := by
  have hdist : |t - z.t| ≤ 0.25 := by
    apply (abs_sub_left_of_mem_uIcc ht).trans
    rw [Model.arrival, add_sub_cancel_left]
    exact hz.2.1
  have htime : |t| < 0.7 := abs_lt.mpr <|
    ordConnected_Ioo.uIcc_subset (abs_lt.mp hz.start) (abs_lt.mp hz.finish) ht
  have hb := bearing_unit hR hz.ne
  have hr : rad ((t - z.t) • bearing R z) < 0.8 := by
    rw [rad_smul, hb, mul_one]; exact hdist.trans_lt (by norm_num)
  simp only [event, (flat_ray hb _ _).2, norm_tx, Real.norm_eq_abs, sp_tx]
  exact ⟨max_lt (htime.trans (by norm_num)) ((norm_le_rad _).trans_lt hr),
    hr.trans (by norm_num)⟩

end Region

lemma near_interval {a b : ℝ} {x y t : Hy ℝ}
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y) (ht : Ev (t ∈ uIcc x y)) :
    ∃ c ∈ uIcc a b, Near (𝓝 c) t := by
  simp only [← segment_eq_uIcc, segment_eq_image', mem_image] at ht ⊢
  obtain ⟨u, hu⟩ := ev_exists.mp ht
  obtain ⟨u₀, hu₀, hn⟩ := isCompact_Icc.exists_near hu.left
  exact ⟨_, ⟨_, hu₀, rfl⟩, (hx.add (hn.smul (hy.sub hx))).congr hu.right⟩

lemma direction (hne : z.u ≠ 0) : ∀ᶠ y : Pnt in 𝓝 z, y.u ≠ 0 :=
  continuous_snd.snd.continuousAt.eventually_ne hne

namespace Scene

variable (h : Scene M w k R)
include h

attribute [local irreducible] Node.drift Node.base Node.rot Node.proper Evolution.flow

lemma aim (hz : Region z) :
    Approach (k + 20) (fun p => (B p.1).aim p.2) (fun p => flatAim R p.2) (0, z) := by
  have ht := hz.start.trans (show (0.7 : ℝ) < 0.8 by norm_num)
  have hy : Approach (k + 20) _ _ ((0 : ℝ), z) := tendsCAt_snd
  have h₁ := tendsCAt_fst.prodMk hy.fst
  have hm := (h₁.andThen (h.mat ht)).post
    (contDiffAt_matrix_inv (Matrix.det_ne_zero_of_left_inverse h.ortho)).matrix_transpose
  have hd := hy.snd.snd.post (contDiffAt_dir hz.ne)
  refine lim_change ((h₁.andThen (h.center ht)).prodMk
    (((hm.prodMk hd).post (contDiffAt_fst.matrix_mulVec contDiffAt_snd)).neg)) ?_
  exact .of_forall fun p => by
    rw [Matrix.inv_eq_left_inv h.ortho, Matrix.transpose_transpose]
    rfl

lemma data (hz : Region z) :
    Approach (k + 20) (fun p => (B p.1).data p.2)
      (fun p => (p.2.t, (0, -bearing R p.2), Model.arrival p.2)) (0, z) := by
  have ha := h.aim hz
  have hy : Approach (k + 20) _ _ ((0 : ℝ), z) := tendsCAt_snd
  have ht := (tendsCAt_fst.prodMk (hy.fst.add hy.snd.fst)).andThen
    (h.clock (hz.finish.trans (by norm_num)))
  exact lim_change ((ha.fst.apply 0).prodMk
    (((ha.fst.post contDiff_sp.contDiffAt).prodMk ha.snd).prodMk ht))
      (.of_forall fun _ => by simp only [flatAim, tx_zero, sp_tx]; rfl)

lemma plot {x : V 4} (hx : ‖x‖ < 0.8) :
    PlotAt (((k + 19 : ℕ) : ℕ∞ω) + 1) uf
      (fun i a => (bridge (@M i) (@w i) a).g) (fun _ => flat) (0, x) := by
  refine ⟨(h.metric hx).of_le order_drop, .of_forall fun _ =>
    ⟨by unfold flat; exact contDiffAt_const, .of_forall fun _ => sliced_eta _⟩, ?_⟩
  refine (eventually_prod_near (fun p : ℝ × V 4 => Regular (B p.1).g p.2)).mpr fun p hp => ?_
  exact (halo_nhds (fun z => ContDiffAt ℝ ∞ (B p.1).g z ∧ Sliced ((B p.1).g z))
    (fun _ => h.regular hx hp.fst) hp.snd).mono fun h =>
      ⟨h.self_of_nhds.1.of_le (by decide), h.mono fun _ => And.right⟩

lemma rays (hz : Region z) {t : ℝ} (ht : t ∈ uIcc z.t (Model.arrival z)) :
    let p₀ := ((0 : ℝ), z.t, ((0, -bearing R z) : Phase), t)
    Approach (k + 19) (fun p => inputs (ray (B p.1).g) p.2)
      (fun p => inputs (ray flat) p.2) p₀ ∧
    ∀ p : Hy (ℝ × ℝ × Phase × ℝ), Near (𝓝 p₀) p →
      Ev (Lives (B p.1).g p.2.1 p.2.2.1 p.2.2.2) := by
  obtain ⟨ha, hb, -⟩ := (flat_ray (bearing_unit h.ortho hz.ne) z.t t).1.tends_param
    (G := fun _ : ℝ => flat) (a := 0) (one_le_order (k := k + 19)) (by simp)
    (fun u hu => h.plot (hz.leg_small h.ortho (uIcc_subset_uIcc left_mem_uIcc ht hu)).1)
  exact ⟨ha, fun _ hp => hp.index_pair.ev hb⟩

lemma target (hz : Region z) :
    Approach (k + 19) (fun p => (B p.1).target p.2)
      (fun p => (straight R p.2, -bearing R p.2)) (0, z) := by
  have hd := thin (n := k + 19) (h.data hz)
  have hr := (tendsCAt_fst.prodMk hd).andThen (h.rays hz right_mem_uIcc).1
  refine lim_change (((hd.snd.snd.prodMk hr.fst).post (contDiffAt_fst.tx contDiffAt_snd)).prodMk
    hr.snd) ?_
  refine (continuousAt_snd.eventually (direction hz.ne)).mono fun p hp => ?_
  simp only [inputs, (flat_ray (bearing_unit h.ortho hp) _ _).2, Model.arrival,
    add_sub_cancel_left]
  rfl

lemma X (hz : Region z) :
    Approach (k + 19) (fun p => (B p.1).X p.2) (fun p => straight R p.2) (0, z) :=
  (h.target hz).fst

lemma through (hz : Region z) (hs : Near (𝓝 0) s)
    {a b : Hy ℝ} {e : Hy Phase} (ha : Near (𝓝 z.t) a)
    (he : Near (𝓝 (0, -bearing R z)) e) (hb : Near (𝓝 (Model.arrival z)) b) :
    Ev (Through (B s).g (B s).patch a e b) := by
  have hl := (h.rays hz right_mem_uIcc).2 _ (hs.prodMk (ha.prodMk (he.prodMk hb)))
  suffices hm : Ev (∀ u ∈ uIcc a b, event (B s).g a e u ∈ (B s).patch) from
    (hl.and hm).mono fun h => ⟨h.1, h.2⟩
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
  obtain ⟨t, ht, hn⟩ := near_interval ha hb hu
  have hr := (h.rays hz ht).1.near (hs.prodMk (ha.prodMk (he.prodMk hn)))
  have hx : Near (𝓝 (event flat z.t (0, -bearing R z) t)) (event (B s).g a e u) :=
    (hn.prodMk hr.fst).map_nhds (txCLE 3).continuous.continuousAt
  obtain ⟨hc, hf⟩ := hz.leg_small h.ortho ht
  have hg := h.regular hc hs hx
  have hh := (hx.map_nhds (continuous_rad.comp continuous_sp).continuousAt).ev_lt
    ((Near.const 1).congr (h.radius.mono Eq.symm)) hf
  exact (hh.and hg.left).mono fun h => ⟨h.1, h.2⟩

variable {y : Hy Pnt}

lemma shot (hz : Region z) (hs : Near (𝓝 0) s) (hy : Near (𝓝 z) y) :
    Ev ((B s).Shot y) := by
  have hd := (h.data hz).near (hs.prodMk hy)
  have h₁ := h.axis hs hz.start hy.fst
  have h₂ := h.axis hs hz.finish (hy.fst.add hy.snd.fst)
  have h₃ := h.through hz hs hd.fst hd.snd.fst hd.snd.snd
  exact filter_all _ => ⟨¡(hy.ev (direction hz.ne)), ¡h₁, ¡h₂, ¡h₃⟩

lemma off (hz : Region z) :
    Approach (k + 19) (fun p => (B p.1).off p.2) (fun p => p.2.r • dir p.2.u) (0, z) := by
  have ht : |straight R z 0| < 0.7 := hz.finish
  have hl := (tendsCAt_fst.prodMk (h.X hz)).andThen (thin (h.locate ht))
  exact lim_change (hl.post contDiff_sp.contDiffAt)
    (.of_forall fun p => straight_sp h.ortho p.2)

end Scene

/-! ## Division with a parameter -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a : E → ℝ} {f : E → F} {x : E}

lemma quot_smul (ha : DifferentiableAt ℝ a x) (hn : fderiv ℝ a x ≠ 0)
    (hf : DifferentiableAt ℝ f x) :
    Division.quot a (fun y => a y • f y) x = f x := by
  by_cases h : a x = 0
  · refine Division.quot_eq h hn (fun v => ?_)
    rw [(ha.hasFDerivAt.fun_smul hf.hasFDerivAt).fderiv]
    simp [h]
  rw [Division.quot, ite_eq_right h, inv_smul_smul₀ h]

lemma quot_zero (a : E → ℝ) : Division.quot a (0 : E → F) x = 0 := by
  unfold Division.quot
  split <;> simp

lemma quot_slice {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace E]
    {j : D → E} {y : D} (hj : DifferentiableAt ℝ j y)
    (ha : ContDiffAt ℝ 1 a (j y)) (hn : fderiv ℝ a (j y) ≠ 0)
    (hm : fderiv ℝ (a ∘ j) y ≠ 0)
    (hf : DifferentiableAt ℝ f (j y))
    (he : ∀ᶠ x in 𝓝 (j y), a x = 0 → f x = 0) :
    Division.quot a f (j y) = Division.quot (a ∘ j) (f ∘ j) y := by
  by_cases h : a (j y) = 0
  · symm
    refine Division.quot_eq (show (a ∘ j) y = 0 from h) hm (fun v => ?_)
    rw [fderiv_comp y hf hj, fderiv_comp y (ha.differentiableAt one_ne_zero) hj]
    exact Division.fderiv_eq_smul_quot ha h hn hf he _
  · simp only [Division.quot, Function.comp_apply, ite_eq_right h]

lemma approach_quot [CompleteSpace E] [CompleteSpace F] {g : Hy (E → F)} {m : ℕ}
    (ha : ContDiffAt ℝ ∞ a x) (hn : fderiv ℝ a x ≠ 0)
    (hg : Approach m g f x)
    (he : ∀ y : Hy E, Near (𝓝 x) y → Ev (a y = 0 → g y = 0))
    (he₀ : ∀ᶠ y in 𝓝 x, a y = 0 → f y = 0)
    (hk : k + 1 ≤ m := by omega) :
    Approach k (Division.quot a g) (Division.quot a f) x :=
  (ha.of_le ((order_drop hk).trans finite_order)).tendsCAt.quot
    (hg.of_le (order_drop hk)) finite_order (fun _ => hn)
    ((eventually_prod_near (fun y => a y = 0 → g y = 0)).mpr he) he₀

lemma approach_quot_zero [CompleteSpace E] [CompleteSpace F] {g : Hy (E → F)} {m : ℕ}
    (ha : ContDiffAt ℝ ∞ a x) (hn : fderiv ℝ a x ≠ 0)
    (hg : Approach m g 0 x)
    (he : ∀ y : Hy E, Near (𝓝 x) y → Ev (a y = 0 → g y = 0)) (hk : k + 1 ≤ m := by omega) :
    Approach k (Division.quot a g) 0 x := by
  exact lim_change (approach_quot ha hn hg he (.of_forall fun _ _ => rfl) hk)
    (.of_forall fun _ => quot_zero _)

/-- Secant estimate from convergence smooth jointly with respect to
the auxiliary parameter. -/
lemma secant [CompleteSpace E] [CompleteSpace F] {g : Hy (ℝ × E → F)} {y : Hy E}
    (hg : Approach k g (fun p => f p.2) (0, x))
    (hy : Near (𝓝 x) y) (hw : Near (𝓝 0) w) (hp : Ev (0 < w)) (hk : 1 ≤ k := by omega) :
    Near (𝓝 0) (w⁻¹ • (g (w, y) - g (0, y))) := by
  have ha : Approach k (fun p => g p - g (0, p.2)) 0 (0, x) :=
    lim_change (hg.sub (((tendsCAt_fixed (c := (0 : ℝ))).prodMk tendsCAt_snd).andThen hg))
      (.of_forall fun _ => sub_self _)
  have hf : fderiv ℝ Prod.fst ((0 : ℝ), x) ≠ 0 := by
    rw [hasFDerivAt_fst.fderiv]
    exact fun h => one_ne_zero (DFunLike.congr_fun h (1, 0))
  have hd := approach_quot_zero (k := 0) contDiffAt_fst hf ha (fun p _ =>
    .of_forall (fun h => sub_eq_zero.mpr (congrArg g (Prod.ext h rfl)))) hk
  exact (hd.near (hw.prodMk hy)).congr (hp.mono fun h => by simp [Division.quot, h.ne'])

end

/-! ## The radial quotient

In `Y`, divide by radius *jointly*, so that we get joint
convergence. The face condition for division is exact throughout
the bridge family. At parameter zero, `Y` is exactly the normalized
angular variable; now apply the secant estimate.
-/

namespace Scene

def radiusFn (p : ℝ × Pnt) := p.2.r
lemma cd_radius {n : ℕ∞ω} {p} : ContDiffAt ℝ n radiusFn p := contDiffAt_snd.snd.fst
lemma dn_radius {p} : fderiv ℝ radiusFn p ≠ 0 := by
  have hd : HasFDerivAt (𝕜 := ℝ) radiusFn _ p := hasFDerivAt_snd.snd.fst
  rw [hd.fderiv]
  exact fun h => one_ne_zero (DFunLike.congr_fun h (0, er))

attribute [local irreducible] Model.off

variable (h : Scene M w k R)
include h

lemma Y (hz : Region z) :
    Approach (k + 18) (fun p => (B p.1).Y p.2) (fun p => dir p.2.u) (0, z) := by
  have he (p : Hy (ℝ × Pnt)) (hp : Near (𝓝 (0, z)) p) :
      Ev (radiusFn p = 0 → (B p.1).off p.2 = 0) :=
    (h.shot hz hp.fst hp.snd).mono fun h => h.off_face
  have hq := approach_quot (k := k + 18) cd_radius dn_radius (h.off hz) he
    (.of_forall fun p hp => by rw [show p.2.r = 0 from hp, zero_smul])
  refine halo_change (lim_change hq ?_) ?_
  · exact (continuousAt_snd.eventually (direction hz.ne)).mono fun p hp =>
      quot_smul ((cd_radius (n := 1)).differentiableAt one_ne_zero) dn_radius
        ((differentiableAt_dir hp).comp (f := fun q : ℝ × Pnt => q.2.u) p differentiableAt_snd.snd.snd)
  intro p hp
  have hd := hp.index_pair.ev ((h.off hz).eventually_differentiableAt one_le_order)
  have he' := halo_nhds (fun p => radiusFn p = 0 → (B p.1).off p.2 = 0) he hp
  exact filter_all _ => quot_slice (j := fun v : Pnt => (p.1, v)) (y := p.2)
    ((differentiableAt_const _).prodMk differentiableAt_id)
    cd_radius dn_radius (fd_r_ne p.2) ¡hd ¡he'

variable {y : Hy Pnt}

lemma Y_flat (hz : Region z) (hy : Near (𝓝 z) y) :
    Ev ((B 0).Y y = dir y.u) := by
  have hs := halo_nhds (B 0).Shot (fun _ => h.shot hz (.const 0)) hy
  exact filter_all _ => by
    by_cases hr : y.r = 0
    · exact Model.vertex_Y ¡hs hr
    have hg : (B 0).g = flat := by funext; simp [bridge, flat]
    have ho : ((B 0).a.rot (B 0).g)ᵀ * (B 0).a.rot (B 0).g = 1 := by
      rw [¡((h.varies 0).right), ¡(h.toFlat.rot_orth)]
    rw [Model.Y, Division.quot, ite_eq_right hr,
      flat_off hg ¡(h.at_zero) ho (¡hs).self_of_nhds.dir_ne, inv_smul_smul₀ hr]

lemma sharp (hz : Region z) (hy : Near (𝓝 z) y) :
    Near (𝓝 0) (w⁻¹ • (dir (M.Y y) - dir y.u)) := by
  have hd : dir z.u ≠ 0 := dir_eq_zero.not.mpr hz.ne
  have hs := secant (k := k + 18) (f := fun y : Pnt => dir (dir y.u))
    ((h.Y hz).post (contDiffAt_dir hd)) hy h.tiny h.pos
  exact hs.congr (filter_all _ => by rw [¡(h.width), ¡(h.Y_flat hz hy), dir_dir])

/-! ## Specializing the parameter -/

attribute [local irreducible] Node.drift Node.base Node.rot Node.proper Evolution.flow Division.quot
variable {t : ℝ} {x : V 4}

lemma at_width {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    (f : Model → E → F) {f₀ : E → F} {x : E}
    (hf : Approach m (fun p => f (B p.1) p.2) (fun p => f₀ p.2) (0, x)) :
    Approach m (f M) f₀ x :=
  halo_change ((((tendsCAt_const h.tiny.tendsto).prodMk (tendsCAt_id (x := x)))).andThen hf)
    (fun y _ => filter_all _ => congrArg (fun m => f m y) ¡(h.width))

lemma sleeve' : Ev (Sleeve M 0.7) :=
  filter_all _ => ¡(h.width) ▸ ¡(h.sleeve h.tiny)

lemma metric' (hx : ‖x‖ < 0.8) : Approach (k + 20) M.g flat x :=
  h.at_width Model.g (h.metric hx)

lemma clock' (ht : |t| < 0.8) : Approach (k + 20) M.clock id t :=
  h.at_width Model.clock (h.clock ht)

lemma chart' (hx : |x 0| < 0.8) : Approach (k + 20) M.chart (rotate R) x :=
  h.at_width Model.chart (h.chart hx)

lemma locate' (hx : |x 0| < 0.7) : Approach (k + 20) M.locate (rotate Rᵀ) x :=
  h.at_width Model.locate (h.locate hx)

lemma X' (hz : Region z) : Approach (k + 19) M.X (straight R) z :=
  h.at_width Model.X (h.X hz)

lemma Y' (hz : Region z) : Approach (k + 18) M.Y (fun p => dir p.u) z :=
  h.at_width Model.Y (h.Y hz)

lemma gX (hz : Region z) : Approach (k + 19) (fun p => M.g (M.X p)) (fun _ => eta 4) z :=
  (h.X' hz).andThen (thin (h.metric' (hz.straight_small h.ortho)))

lemma K (hz : Region z) : Approach (k + 19) M.K (cov R) z := by
  have htgt : Approach (k + 19) M.target (fun p => (straight R p, -bearing R p)) z :=
    h.at_width Model.target (h.target hz)
  have hn : -bearing R z ≠ 0 :=
    neg_ne_zero.mpr (rad_pos_iff.mp ((bearing_unit h.ortho hz.ne).symm ▸ one_pos))
  exact lim_change (((h.gX hz).prodMk htgt.snd).post (cd_wav (sliced_eta _) hn))
    ((direction hz.ne).mono fun _ hu => flat_wav (bearing_unit h.ortho hu))

lemma N (hz : Region z) : Approach (k + 19) M.N (fun p => tx 1 (bearing R p)) z := by
  have hg := (h.gX hz).post (contDiffAt_matrix_inv (sliced_eta 4).det_ne)
  refine lim_change (((hg.prodMk (h.K hz)).post (contDiffAt_fst.matrix_mulVec contDiffAt_snd)).neg)
    (.of_forall fun p => ?_)
  simp only [cov, raise_eta, neg_neg]
  rfl

lemma A (hz : Region z) : Approach (k + 19) M.A 1 z := by
  have ha : Approach (k + 19) Model.arrival Model.arrival z := tendsCAt_fst.add tendsCAt_snd.fst
  have hd := ha.andThen ((h.clock' (hz.finish.trans (by norm_num))).deriv_right order_drop)
  exact lim_change (hd.div ((h.N hz).apply 0) one_ne_zero) (.of_forall fun p => by simp)

lemma ρ (hz : Region z) : Approach (k + 18) M.ρ 1 z :=
  lim_change ((h.Y' hz).post (contDiffAt_rad (dir_eq_zero.not.mpr hz.ne)))
    ((direction hz.ne).mono fun _ => rad_dir)

lemma dirY (hz : Region z) :
    Approach (k + 18) (fun p => dir (M.Y p)) (fun p => dir p.u) z :=
  lim_change ((h.Y' hz).post (contDiffAt_dir (dir_eq_zero.not.mpr hz.ne)))
    (.of_forall fun _ => dir_dir _)

lemma arc (hz : Region z) (hy : Near (𝓝 z) y) : Ev (M.Arc y) := by
  have hs : Ev (∀ᶠ p in 𝓝 y, M.Shot p) :=
    halo_nhds M.Shot (fun _ hp =>
      filter_all _ => ¡(h.width) ▸ ¡(h.shot hz h.tiny hp)) hy
  have hb := ((h.ρ hz).near hy).open (isOpen_Ioo (a := 0.99) (b := 1.01)) (by norm_num)
  have hd := hy.snd.snd.map_nhds (differentiableAt_dir hz.ne).continuousAt
  have hc := ((hd.sub ((h.dirY hz).near hy)).map_nhds continuous_rad.continuousAt).ev_lt
    (.const 0.01) (by norm_num)
  exact filter_all _ => ⟨(¡hs).self_of_nhds, Model.vanishing ¡hs, ¡hb, ¡hc, Model.vertex_Y ¡hs⟩

lemma distR (hz : Region z) : Approach (k + 18) M.distR Pnt.r z :=
  lim_change (tendsCAt_snd.fst.mul (h.ρ hz)) (.of_forall fun _ => mul_one _)

lemma speed (hz : Region z) : Approach (k + 17) M.speed 1 z :=
  lim_change (((h.distR hz).fderiv_right order_drop).clm_apply (tendsCAt_fixed (c := er)))
    (.of_forall fun _ => fd_r _ _)

lemma ρ₁ (hz : Region z) : Approach (k + 17) M.ρ₁ 0 z :=
  approach_quot_zero cd_r.contDiffAt (fd_r_ne _)
    (lim_change ((h.ρ hz).sub (tendsCAt_fixed (c := 1))) (.of_forall fun _ => sub_self _))
    (fun _ hy => (h.arc hz hy).mono fun h hr => sub_eq_zero.mpr (h.ρ_face hr))

lemma spoke (hz : Region z) : Approach (k + 18) M.spoke id z :=
  tendsCAt_fst.prodMk ((h.distR hz).prodMk tendsCAt_snd.snd)

lemma point (hz : Region z) :
    Approach (k + 18) M.point (fun p => (p.t + p.r, p.r, p.u)) z := by
  have hu : Approach (k + 18) Pnt.u Pnt.u z := tendsCAt_snd.snd
  have hd := (hu.post (contDiffAt_rad hz.ne)).smul (h.dirY hz)
  exact (tendsCAt_fst.add tendsCAt_snd.fst).prodMk ((h.distR hz).prodMk
    (lim_change hd (.of_forall fun _ => rad_smul_dir _)))

end Scene

/-! ## Unit representatives -/

/-- Slice of Band with compact direction range. -/
def Edge (T : ℝ) (z : Pnt) : Prop :=
  |z.t| ≤ T ∧ |z.r| ≤ T ∧ rad z.u = 1

variable {T : ℝ}

lemma Edge.band (hz : Edge T z) : Band T z :=
  ⟨hz.1, hz.2.1, rad_pos_iff.mp (hz.2.2.symm ▸ one_pos)⟩

lemma Band.edge (hz : Band T z) : Edge T z.normal :=
  ⟨hz.1, hz.2.1, rad_dir hz.2.2⟩

lemma Edge.mono {S : ℝ} (hz : Edge T z) (ht : T ≤ S) : Edge S z :=
  ⟨hz.1.trans ht, hz.2.1.trans ht, hz.2.2⟩

lemma compact_edge (T) : IsCompact {z | Edge T z} := by
  simp only [Edge, abs_le]
  exact isCompact_Icc.prod (isCompact_Icc.prod (isCompact_rad_eq 1))

lemma on_edge (P : Hy (Pnt → Prop))
    (h : ∀ {z}, Edge T z → ∀ y : Hy Pnt, Near (𝓝 z) y → Ev (P y)) :
    Ev (∀ z, Edge T z → P z) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨z, he, hn⟩ := (compact_edge T).exists_near hy
  exact h he _ hn

lemma Scene.estimates (h : Scene M w k R) : Rays M k R where
  rotation := h.rotation
  ortho := h.ortho
  sleeve := h.sleeve'
  center _ ht := thin (h.at_width Model.center (h.center (ht.trans_lt (by norm_num))))
  clock _ ht := thin (h.clock' (ht.trans_lt (by norm_num)))
  chart _ hx := thin (h.chart' (hx.trans_lt (by norm_num)))
  locate _ hx := thin (h.locate' (hx.trans_lt (by norm_num)))
  arc := (on_edge M.Arc (T := 0.25) (fun he _ => h.arc he.band)).mono fun h _ hz hu =>
    h _ ⟨hz.1, hz.2.1, hu⟩
  X _ hz := thin (h.X' hz)
  K _ hz := thin (h.K hz)
  Y _ hz := thin (h.Y' hz)
  point _ hz := thin (h.point hz)

/-! ## Inverting near the face, uniformly

The `back` convention in `Shoot` is geometric (and well adapted
to the zero section), not coming with uniformity by definition.
Here we need it on a fixed patch, extending away from the face.
`preimage` compares two competing preimages. The distance criterion
lets us use what we already know on a slightly larger patch, where the
map tends to one with a manifest smooth inverse.
-/

structure Crossing (f : Hy (Pnt → Pnt)) (F G : Pnt → Pnt) (k : ℕ) : Prop where
  approaches {z : Pnt} : Region z → Approach (k + 18) f F z
  smooth {z : Pnt} : Region z → ∀ y : Hy Pnt, Near (𝓝 z) y → Ev (ContDiffAt ℝ ∞ f y)
  diff : Differentiable ℝ G
  left : Function.LeftInverse G F
  shift (z : Pnt) : dist z (F z) ≤ |z.r|

abbrev Small := Edge 0.05

lemma Small.region (hz : Small z) : Region z := hz.band.mono (by norm_num)

lemma Small.halo_cov {p : Pnt} (hz : Small z) (hd : dist p z ≤ 0.1) :
    Region p := by
  rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff] at hd
  have bound {a b : ℝ} (hd : dist a b ≤ 0.1) (hb : |b| ≤ 0.05) : |a| ≤ 0.25 := by
    rw [← sub_add_cancel a b]
    exact (abs_add_le ..).trans ((add_le_add hd hb).trans (by norm_num))
  refine ⟨bound hd.1 hz.1, bound hd.2.1 hz.2.1, fun he => ?_⟩
  have hn : ‖z.u‖ ≤ 0.1 := by
    simpa [he] using (show dist p.u z.u ≤ 0.1 from hd.2.2)
  have hroot : √(3 : ℕ) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  exact (show (2 : ℝ) * 0.1 < 1 from by norm_num).not_ge <|
    hz.2.2 ▸ (rad_le z.u).trans (mul_le_mul hroot hn (norm_nonneg _) (by norm_num))

variable {p : Pnt} {y : Hy Pnt}

namespace Crossing
variable {f : Hy (Pnt → Pnt)} {F G : Pnt → Pnt} (h : Crossing f F G k)
include h

lemma invertible (hz : Small z) : (fderiv ℝ F z).IsInvertible :=
  inv_deriv h.left ((h.approaches hz.region).contDiffAt.differentiableAt
    (zero_lt_one.trans_le one_le_order).ne') (h.diff _)

lemma preimage (hz : Small z) (hy : Near (𝓝 z) y)
    {x : Hy Pnt} (he : Ev (f x = f y)) (hd : Ev (dist x (f y) ≤ dist y (f y))) :
    Ev (x = y) := by
  have ha := h.approaches hz.region
  have hv := ha.near hy
  have hb := (h.shift z).trans hz.2.1
  have hbd := ((hy.dist hv).add (hv.dist (.const z))).ev_lt (.const 1)
    (by rw [dist_comm (F z)]; exact (add_le_add hb hb).trans_lt (by norm_num))
  have hx : Ev (x ∈ Metric.closedBall z 1) :=
    filter_all _ => (dist_triangle ..).trans ((add_le_add ¡hd le_rfl).trans (¡hbd).le)
  obtain ⟨p, -, hn⟩ := (isCompact_closedBall _ _).exists_near hx
  have hp := ((hn.dist hv).le (hy.dist hv) hd).trans hb
  have hreg := hz.halo_cov ((dist_triangle p (F z) z).trans
    ((add_le_add hp ((dist_comm _ _).trans_le hb)).trans (by norm_num)))
  obtain rfl : p = z := h.left.injective (((h.approaches hreg).near hn).eq_of_eq hv he)
  obtain ⟨s, hs, hi⟩ := ha.eventually_injOn one_le_order (h.invertible hz)
  exact filter_all _ => (¡hi) ¡(hn.mem hs) ¡(hy.mem hs) ¡he

lemma back_left (hz : Small z) (hy : Near (𝓝 z) y) :
    Ev (back f (f y) = y) := by
  have hu : Ev (∀ x, f x = f y → dist x (f y) ≤ dist y (f y) → x = y) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun he => ev_imp.mpr (h.preimage hz hy he)
  exact hu.mono (back_eq rfl)

lemma inverse (hz : Small z) :
    Approach (k + 18) (back f) G (F z) :=
  (h.approaches hz.region).inverse one_le_order (h.invertible hz)
    ((eventually_prod_near (fun y => back f (f y) = y)).mpr fun _ => h.back_left hz)
    (.of_forall h.left)

omit h in
lemma cd_of_left {f g : Pnt → Pnt} {x}
    (hf : ContDiffAt ℝ ∞ f x) (hi : (fderiv ℝ f x).IsInvertible)
    (hl : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    ContDiffAt ℝ ∞ g (f x) := by
  have h : TendsCAt ∞ uf (fun _ => f) f x := hf.tendsCAt
  exact (h.inverse (g := fun _ => g) (by decide) hi (tendsto_snd.eventually hl) hl).contDiffAt

lemma back_smooth (hz : Small z) (hy : Near (𝓝 z) y) :
    Ev (ContDiffAt ℝ ∞ (back f) (f y)) := by
  have hi := hy.index_pair.ev ((h.approaches hz.region).eventually_invertible one_le_order
    (h.invertible hz))
  have hl := halo_nhds (fun y => back f (f y) = y) (fun _ => h.back_left hz) hy
  exact filter_all _ => cd_of_left ¡(h.smooth hz.region y hy) ¡hi ¡hl

lemma transfer (hz : Small z) (P : Hy (Pnt → Prop))
    (hp : ∀ x : Hy Pnt, Near (𝓝 z) x → Ev (P (f x))) :
    ∀ y : Hy Pnt, Near (𝓝 (F z)) y → Ev (P y) := by
  apply (eventually_prod_near P).mp
  rw [← (h.approaches hz.region).map_eq one_le_order (h.invertible hz), eventually_map]
  exact (eventually_prod_near (fun x => P (f x))).mpr hp

lemma lift (hz : Small z) (hr : ∀ x : Hy Pnt, Near (𝓝 z) x → Ev (M.Raw x))
    (ep : F z = p.normal) (hu : p.u ≠ 0) (hy : Near (𝓝 p) y) :
    Ev (M.Lift f y) := by
  have hn : Near (𝓝 (F z)) y.normal :=
    ep.symm ▸ hy.map_nhds (Pnt.cd_normal (m := ∞) hu).continuousAt
  let P : Hy (Pnt → Prop) := fun w => f (back f w) = w ∧ M.Raw (back f w) ∧
    ContDiffAt ℝ ∞ (back f) w
  have ht := halo_nhds P (h.transfer hz P (fun x hx =>
    filter_all _ => by
      unfold P
      rw [¡(h.back_left hz hx)]
      exact ⟨rfl, ¡(hr x hx), ¡(h.back_smooth hz hx)⟩)) hn
  exact filter_all _ => ⟨¡(hy.ev (direction hu)), ¡ht⟩

end Crossing

def fwd (z : Pnt) : Pnt := (z.t + z.r, z.r, z.u)
def bwd (z : Pnt) : Pnt := (z.t - z.r, z.r, z.u)

lemma right (z) : fwd (bwd z) = z := Prod.ext (sub_add_cancel _ _) rfl

abbrev Inner := Band 0.025

lemma Inner.normal (hp : Inner p) : Inner p.normal := hp.edge.band
lemma Inner.src (hp : Inner p) : Small p.normal := hp.edge.mono (by norm_num)
lemma Inner.dst (hp : Inner p) : Small (bwd p.normal) :=
  ⟨(abs_sub _ _).trans ((add_le_add hp.1 hp.2.1).trans (by norm_num)), hp.src.2⟩
lemma Inner.ne (hp : Inner p) : p.u ≠ 0 := hp.2.2

namespace Scene

variable (h : Scene M w k R)
include h

attribute [local irreducible] back Model.Y Model.off Model.target Node.place Node.locate

lemma cross_spoke : Crossing M.spoke id id k where
  approaches := h.spoke
  smooth hz _ hy := (h.arc hz hy).mono Model.Arc.cd_spoke
  diff := differentiable_id
  left _ := rfl
  shift _ := by simp

lemma cross_point : Crossing M.point fwd bwd k where
  approaches := h.point
  smooth hz _ hy := (h.arc hz hy).mono Model.Arc.cd_pt
  diff := (differentiable_fst.sub differentiable_snd.fst).prodMk differentiable_snd
  left _ := Prod.ext (add_sub_cancel_right ..) rfl
  shift z := by
    rw [Prod.dist_eq, max_le_iff]
    exact ⟨by simp [fwd, Pnt.t], (dist_self _).trans_le (abs_nonneg _)⟩

lemma raw (hz : Small z) (hy : Near (𝓝 z) y) : Ev (M.Raw y) := by
  have ha := halo_nhds M.Arc (fun _ => h.arc hz.region) hy
  have hs := ((h.speed hz.region).near hy).open (isOpen_Ioo (a := 0.99) (b := 1.01)) (by norm_num)
  exact filter_all _ => by
    have hh := (¡ha).self_of_nhds
    exact ⟨hh, ¡(h.cross_spoke.back_left hz hy), ¡(h.cross_point.back_left hz hy), ¡hs,
      cd_quot (hh.cd_ρ.sub contDiffAt_const)
        ((¡ha).mono fun _ ha hr => sub_eq_zero.mpr (ha.ρ_face hr))⟩

lemma here (hp : Inner p) (hy : Near (𝓝 p) y) : Ev (M.Here y) :=
  h.cross_point.lift hp.dst (fun _ => h.raw hp.dst) (right _) hp.ne hy

lemma lifted (hp : Inner p) (hy : Near (𝓝 p) y) : Ev (M.Spoke y) :=
  h.cross_spoke.lift hp.src (fun _ => h.raw hp.src) rfl hp.ne hy

lemma ready : Ev (∀ T : ℝ, T ≤ 0.025 → M.Ready T) := by
  have hr := on_edge (T := 0.05) M.Raw (fun he _ => h.raw he)
  have hh := on_edge (T := 0.025) M.Here (fun he _ => h.here he.band)
  have hs := on_edge (T := 0.025) M.Spoke (fun he _ => h.lifted he.band)
  exact filter_all _ => by
    intro T hT
    refine ⟨fun ht => (¡(h.sleeve')).axis (ht.trans_le (hT.trans (by norm_num))), ?_, ?_, ?_⟩
    · intro z ht ha hu
      refine (¡hr) _ ⟨(ht.le.trans hT).trans (by norm_num), ?_, hu⟩
      have he := abs_sub (Model.arrival z) z.t
      rw [show Model.arrival z - z.t = z.r from add_sub_cancel_left _ _] at he
      exact he.trans ((add_le_add (ha.le.trans hT) (ht.le.trans hT)).trans (by norm_num))
    · rintro p ⟨hb, hu⟩
      have hp : Inner p := ⟨by linarith only [abs_nonneg p.r, hb, hT],
        by linarith only [abs_nonneg p.t, hb, hT, abs_nonneg p.r], hu⟩
      exact Model.Lift.of_normal ((¡hh) _ hp.edge)
    · intro p ht hr hu
      have hp : Inner p := ⟨ht.le.trans hT, hr.le.trans hT, hu⟩
      exact Model.Lift.of_normal ((¡hs) _ hp.edge)

/-! ## The fan -/

lemma dst (hp : Inner p) :
    Approach (k + 18) M.dst (fun q => bwd q.normal) p := by
  have hd := h.cross_point.inverse hp.dst
  rw [right] at hd
  exact (Pnt.cd_normal hp.ne).tendsCAt.andThen hd

lemma route (hp : Inner p) :
    Approach (k + 18) M.route (fun q => fwd q.normal) p := by
  have hs := (Pnt.cd_normal hp.ne).tendsCAt.andThen (h.cross_spoke.inverse hp.src)
  exact hs.andThen (h.point hp.src.region)

lemma launch (hp : Inner p) :
    Approach (k + 18) M.launch (fun q => bwd q.normal) p :=
  (h.dst hp).andThen (h.spoke hp.dst.region)

lemma angle (y : Hy Pnt) (hy : Ev (Inner y ∧ rad y.u = 1)) :
    Near (𝓝 0) (w⁻¹ • ((M.launch y).u - y.u)) := by
  obtain ⟨p, hp, hn⟩ := (compact_edge 0.025).exists_near (x := y)
    (hy.mono fun h => ⟨h.1.1, h.1.2.1, h.2⟩)
  have hp : Inner p := Edge.band hp
  have hs := h.sharp hp.dst.region ((h.dst hp).near hn)
  have hh := h.here hp hn
  have hm := hs.neg
  rw [neg_zero] at hm
  exact hm.congr (filter_all _ => by
    rw [dir_eq (¡hh).unit, ← M.point_unit (¡hh).unit, (¡hh).point,
        Model.normal_unit (¡hy).2, ← smul_neg, neg_sub]
    rfl)

lemma factor (hp : Inner p) : Approach (k + 17) M.factor 1 p :=
  (thin (h.dst hp)).andThen (lim_change
    ((thin (h.A hp.dst.region)).div (h.speed hp.dst.region) one_ne_zero)
    (.of_forall fun _ => div_one _))

lemma phase (hp : Inner p) : Approach (k + 17) M.phaseRem 0 p :=
  (thin (h.dst hp)).andThen (lim_change
    ((h.ρ₁ hp.dst.region).div ((thin (h.ρ hp.dst.region)).pow 2)
      (pow_ne_zero _ one_ne_zero))
    (.of_forall fun _ => zero_div _))

lemma wav (hp : Inner p) : Approach (k + 18) M.wavK (cov R) p :=
  lim_change ((h.dst hp).andThen (thin (h.K hp.dst.region))) (.of_forall fun _ => by
    simp only [cov, bwd, Pnt.normal, Pnt.u, dir_dir])

lemma image (hp : Inner p) :
    Approach (k + 18) M.image (fun q => straight R (bwd q.normal)) p :=
  halo_change ((h.dst hp).andThen (thin (h.X' hp.dst.region)))
    (fun _ hy => (h.here hp hy).mono fun h => h.image.symm)

omit h in
lemma cd_U {v} {n : ℕ∞ω} (hu : p.u ≠ 0) :
    ContDiffAt ℝ n (fun y => Model.U y.1 y.2) (p, v) := by
  have hd := (contDiffAt_dir (k := n) hu).comp (f := fun y : Pnt × V 4 => y.1.u)
    (p, v) contDiffAt_fst.snd.snd
  have hs : ContDiffAt ℝ n (fun y => sp y.2) (p, v) :=
    contDiff_sp.contDiffAt.comp _ contDiffAt_snd
  exact (contDiffAt_fst.snd.fst.mul ((contDiffAt_apply ..).comp _ contDiffAt_snd)).prodMk
    ((contDiffAt_fst.snd.fst.mul (hd.dotProduct hs)).prodMk (hs.sub ((hd.dotProduct hs).smul hd)))

lemma hes (hp : Inner p) : ∃ b, Approach (k + 17) M.hes b p := by
  refine ⟨fun q i => fderiv ℝ (cov R) q.normal (Model.U q
    (fderiv ℝ (rotate Rᵀ) (straight R (bwd q.normal)) (Pi.single i 1))), TendsCAt.pi fun i => ?_⟩
  have ht : |straight R (bwd p.normal) 0| < 0.7 := hp.dst.region.finish
  have hv := ((thin (n := k + 17) (h.image hp)).andThen
    ((h.locate' ht).fderiv_right order_drop)).clm_apply (tendsCAt_fixed (c := Pi.single i 1))
  exact ((Pnt.cd_normal hp.ne).tendsCAt.andThen
    ((h.wav hp.normal).fderiv_right order_drop)).clm_apply ((tendsCAt_id.prodMk hv).post (cd_U hp.ne))

lemma err (hp : Inner p) : ∃ b, Approach (k + 17) M.boxError b p := by
  obtain ⟨b, hb⟩ := h.hes hp
  have hx := hp.dst.region.straight_small h.ortho
  have hg := ((thin (n := k + 17) (h.image hp)).andThen (thin (h.metric' hx))).post
    (contDiffAt_matrix_inv (sliced_eta 4).det_ne)
  exact ⟨_, ((h.factor hp).mul ((hg.clm (WJ.boxJetL ℝ)).clm_apply hb)).add
    (tendsCAt_fixed (c := 2))⟩

/-- We don't need to compute the limiting expression in `boxError` explicitly.
Instead subtract its face value before dividing at the face: in the family this
is harmless by the exact face computation in `Shoot`. -/
lemma err_face (hp : Inner p) :
    ∃ b, Approach (k + 17) M.boxError b p ∧ (∀ᶠ q in 𝓝 p, q.r = 0 → b q = 0) := by
  obtain ⟨b, hb⟩ := h.err hp
  by_cases hf : p.r = 0
  · let j (q : Pnt) := setR q 0
    have hj : Approach (k + 17) j j p :=
      tendsCAt_fst.prodMk (tendsCAt_fixed.prodMk tendsCAt_snd.snd)
    have e : j p = p := Prod.ext rfl (Prod.ext hf.symm rfl)
    refine ⟨fun q => b q - b (j q),
      halo_change (hb.sub (hj.andThen (e.symm ▸ hb))) (fun y hy => ?_), ?_⟩
    · have hn := hj.near hy
      rw [e] at hn
      exact (h.here hp hn).mono fun h => by rw [h.error_zero rfl, sub_zero]
    · exact .of_forall fun q hq => by
        simp only [show j q = q from Prod.ext rfl (Prod.ext hq.symm rfl), sub_self]
  exact ⟨b, hb, (continuous_snd.fst.continuousAt.eventually_ne hf).mono fun _ h h' => (h h').elim⟩

lemma box (hp : Inner p) : ∃ b, Approach k M.boxRem b p := by
  obtain ⟨b, hb, hz⟩ := h.err_face hp.normal
  exact ⟨_, (Pnt.cd_normal hp.ne).tendsCAt.andThen
    (approach_quot cd_r.contDiffAt (fd_r_ne _) hb
      (fun _ hy => (h.here hp.normal hy).mono fun h => h.error_zero) hz)⟩

lemma cone : Cone M w k R where
  toRays := h.estimates
  ready := h.ready
  route _ hp := thin (h.route hp)
  launch _ hp := thin (h.launch hp)
  factor _ hp := thin (h.factor hp)
  phaseRem _ hp := thin (h.phase hp)
  wav _ hp := thin (h.wav hp)
  hes _ hp := (h.hes hp).imp fun _ hb => thin hb
  boxRem _ hp := h.box hp
  sharp := h.angle

end Scene

public lemma api : API where
  axis := Sleeve.axis
  near_flat h := h.scene.imp fun _ => Scene.cone

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Way.Uniform.api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Uniform
