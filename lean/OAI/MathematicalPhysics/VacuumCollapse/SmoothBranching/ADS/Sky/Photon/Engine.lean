module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Photon.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.RootAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Photon ring: optical evolution and barrier

We will rule out finite affine length escapes in the ring by the inability
of energies to cross a fast-growth barrier on a well-chosen window.
Here we develop kinematics and much of the barrier argument.


## The optical approximation to the equations of motion

In any temporal chart of the kind used in the ring (time coordinate and
time axis timelike), phase data of fast **massive** rays evolve by the
**null** Hamiltonian field up to errors. We keep the quadratic gain
to pay for the cost of the approximate actions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Photon

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section
open Ultra.Extensions
open scoped RealArith Ultra.Grow

section

open Ultra Coord Filter Set
open scoped Topology Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise

open WGeo.Ray hiding flow Good

section
variable {E : Type*} [SeminormedAddCommGroup E] {x y : Hy E} {z : E}

lemma tiny_iff : Near (𝓝 0) x ↔ ‖x‖ ≺ 1 := by
  rw [near_nhds_iff]
  simp only [dist_zero_right]

lemma shadow (h : Near (𝓝 z) x) (e : ‖y - x‖ ≺ 1) : Near (𝓝 z) y := by
  have := (tiny_iff.mpr e).add h
  rw [zero_add] at this
  exact this.congr (Ev.of_forall (sub_add_cancel ..))

lemma limited (h : Near (𝓝 z) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C, _, e⟩ := h.bounded
  ugrow [e]

lemma part [ProperSpace E] (h : ‖x‖ ≲ 1) : ∃ z, Near (𝓝 z) x := by
  obtain ⟨C, _, e⟩ := h
  exact exists_near_of_norm_le (C := C) (e.mono fun h => by simpa using h)

end

lemma limitedR {x : Hy ℝ} {z : ℝ} (h : Near (𝓝 z) x) : x ≲ 1 := by
  have := limited h
  simp only [Real.norm_eq_abs] at this
  ugrow [this]

lemma appreciable {x : Hy ℝ} {z : ℝ} (h : Near (𝓝 z) x) (hz : z ≠ 0) : x ≐ 1 := by
  ugrow [limitedR h, limitedR (h.inv hz), h.ev_ne (.const 0) hz]

structure Healthy (G : Mat 4 4) : Prop extends Sliced G where
  neg : G 0 0 < 0

section
variable {G : Mat 4 4}

lemma Healthy.reg (h : Healthy G) : RootReg G := by
  have hi : Sliced G⁻¹ := ⟨h.inv, h.inv_inv.symm ▸ h.neg⟩
  refine ⟨h.isSymm, h.det_ne, h.inv_neg, fun ξ hx =>
    hi.bil_pos (vecT_zero 0 ξ) (fun he => hx ?_)⟩
  rw [← space_vecT 0 ξ, he]
  rfl

lemma root_eq : Ext.OpticK.rootR G = hroot G .pos := by
  funext ξ
  unfold Ext.OpticK.rootR hroot
  rw [vecT_eq_tx]
  simp only [Sense.val, one_mul, div_neg, ← neg_div, neg_sub]

lemma ntime (h : RootReg G) {ξ} (hx : ξ ≠ 0) :
    0 < rootVec G .pos ξ 0 := by
  simpa only [Sense.val, one_mul] using h.base.time_mul_pos .pos hx

/-- Exact discrepancy of a vector with the null root at the same momentum. -/
lemma gap (h : RootReg G) (v : V 4) (ξ : V 3) (hξ : sp (G *ᵥ v) = ξ) :
    let n := rootVec G .pos ξ
    (v 0 + n 0) • (v - n) = bil G v v • (G⁻¹ *ᵥ Ax.dt) := by
  intro n
  have hn : G *ᵥ n = rootCov G .pos ξ := h.base.lower_rootVec ..
  have hnull : bil G n n = 0 := by rw [bil, hn, dotProduct_comm]; exact h.null ..
  let a := (G *ᵥ v) 0 - (G *ᵥ n) 0
  have hl : G *ᵥ (v - n) = a • Ax.dt := by
    rw [Matrix.mulVec_sub, Ax.dt_eq]
    ext i; cases i using Fin.cases
    · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      rfl
    · rename_i i
      rw [Pi.smul_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i), smul_zero,
        Pi.sub_apply, hn, rootCov, vecT_succ, sub_eq_zero]
      exact congrFun hξ i
  have ht : bil G v v = (v 0 + n 0) * a := by
    calc
      _ = bil G (v + n) (v - n) := by
        rw [bil_add_left, bil_sub_right, bil_sub_right, bil_comm h.symm n v, hnull]
        ring
      _ = _ := by
        rw [bil, hl, Ax.dt_eq, dotProduct_smul, dotProduct_single, mul_one,
          smul_eq_mul, mul_comm]
        rfl
  rw [ht, mul_smul, ← Matrix.mulVec_smul, ← hl, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_ne), Matrix.one_mulVec]

variable {g : Field4} {x : V 4} {ξ : V 3}

/-- The pair solving momentum dynamics for a chosen velocity. -/
def jet (g : Field4) (x v : V 4) (u : ℝ) : Pt :=
  (u⁻¹ • v, u⁻¹ • sp (force g x v))

lemma flow_root (h : RootReg (g x)) (hm : IsMetricAt 1 g x) (hx : ξ ≠ 0) :
    let n := rootVec (g x) .pos ξ
    flow g (x, ξ) = jet g x n (n 0) := by
  intro n
  have key (p : Pt) : fderiv ℝ (H g) (x, ξ) p =
      p.2 ⬝ᵥ space (rootRay (g x) .pos ξ) - readReal (g x) .pos ξ (fderiv ℝ g x p.1) := by
    rw [show H g = fun z => Sense.pos.val * hroot (g z.1) .pos z.2 by
          funext z; rw [H, root_eq, Sense.val, one_mul]]
    have hp := HasTan.id (x, ξ) p
    exact (tan_signed .pos (hp.fst.comp
      (.of_diff (hm.contDiffAt.differentiableAt one_ne_zero))) hp.snd h hx
      (fderiv_symm hm.eventually_isSymm p.1)).eq
  unfold flow jet
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · dsimp only
    cases i using Fin.cases
    · exact (h.base.time_rootRay .pos hx).symm
    · rw [tx_succ, key]
      simp only [map_zero, readReal_zero, sub_zero, single_dotProduct, one_mul]
      rfl
  · dsimp only
    rw [key, zero_dotProduct, zero_sub, neg_neg, readReal]
    unfold sp force
    dsimp [bil, n]
    ring

end

lemma vmax {n : ℕ} [NeZero n] (p : Hy (V n)) :
    ∃ i : Fin n, Ev (‖p‖ ≤ |p i|) := by
  have e : Ev (∃ i, ‖p‖ ≤ |p i|) := by
    apply Ev.of_forall; intro
    obtain ⟨i, _, h⟩ := Finset.univ.exists_max_image (fun i => ‖p i‖) Finset.univ_nonempty
    exact ⟨i, (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => h j (Finset.mem_univ _)⟩
  obtain ⟨i, h⟩ := ev_exists.mp e
  obtain ⟨i₀, h₀⟩ := exists_near_of_compactSpace i
  use i₀
  have e : Ev (i = i₀) := h₀.mem (s := {i₀}) (by simp)
  filter_upwards [e, h] with _ e h
  rwa [← e]

/-- Mixed version of spatial force. -/
def mixed (g : Field4) (x v y : V 4) : V 3 :=
  fun i => 2⁻¹ * bil (fderiv ℝ g x (Pi.single i.succ 1)) v y

lemma mixed_bound (g : Hy Field4) (x v y : Hy (V 4)) :
    ‖mixed g x v y‖ ≲ ‖fderiv ℝ g x‖ * ‖v‖ * ‖y‖ := by
  obtain ⟨i, h⟩ := vmax (mixed g x v y)
  change Ev (‖mixed g x v y‖ ≤ |2⁻¹ * dotProductB v (mulVecB
    (fderiv ℝ g x (Pi.single i.succ 1)) y)|) at h
  vgrow [h]

lemma mixed_sub (g : Field4) (x v n : V 4) :
    mixed g x v v - mixed g x n n = mixed g x (v-n) v + mixed g x n (v-n) := by
  ext; simp only [Pi.sub_apply, Pi.add_apply, mixed, bil_sub_left, bil_sub_right]; ring

def trim (p : Pt) (c : ℝ) : Pt := (p.1, c • p.2)

lemma jet_smul (g : Field4) (x v : V 4) (u c : ℝ) (hc : c ≠ 0) :
    jet g x (c • v) (c * u) = trim (jet g x v u) c := by
  rw [jet, jet, trim, smul_smul, mul_inv, mul_right_comm _ _ c, inv_mul_cancel₀ hc, one_mul]
  congr 1
  ext
  simp only [Pi.smul_apply, sp, force, bil_smul_left, bil_smul_right, smul_eq_mul]
  field_simp

lemma flow_trim {g : Field4} {x : V 4} {ξ : V 3} (h : RootReg (g x))
    (hm : IsMetricAt 1 g x) (hx : ξ ≠ 0) {c : ℝ} (hc : 0 < c) :
    flow g (trim (x, ξ) c) = trim (flow g (x, ξ)) c := by
  rw [flow_root h hm hx, trim, flow_root h hm (smul_ne_zero hc.ne' hx),
    rootVec_smul _ _ hc.le]
  exact jet_smul _ _ _ _ _ hc.ne'

/-! ### A general track at a fast instant -/

structure Track where
  g : Field4
  x : ℝ → V 4
  v : ℝ → V 4
  U : ℝ → ℝ

namespace Track
variable (r : Track) (t : ℝ)

def ξ : V 3 := momentum r.g r.x r.v t
def n : V 4 := rootVec (r.g (r.x t)) .pos (r.ξ t)
def phase : Pt := (r.x t, r.ξ t)
def velocity : Pt := jet r.g (r.x t) (r.v t) (r.U t)
def error : Pt := r.velocity t - flow r.g (r.phase t)
def tip (D : ℝ) : Pt := trim (r.phase t) D⁻¹
def kick (D : ℝ) : Pt := trim (r.velocity t) D⁻¹

def radialVec (p : Pt) : Pt := (0, p.2)

lemma log_view (hv : HasDerivAt r.phase (r.velocity t) t)
    (M : Pt → ℝ) (hom : ∀ (p : Pt) (c : ℝ), 0 < c → M (trim p c) = c * M p)
    (hD : 0 < M (r.phase t))
    (hm : DifferentiableAt ℝ M (r.tip t (M (r.phase t)))) :
    let D := M (r.phase t)
    let z := r.tip t D
    let b := fderiv ℝ M z (r.kick t D)
    HasDerivAt (M ∘ r.phase) (D * b) t ∧
    HasDerivAt (fun s => r.tip s (M (r.phase s)))
      (r.kick t D - b • radialVec z) t := by
  intro D z b
  have hx : HasDerivAt (fun s => (r.phase s).1) (r.velocity t).1 t :=
    (ContinuousLinearMap.fst ℝ (V 4) (V 3)).hasFDerivAt.comp_hasDerivAt t hv
  have hy : HasDerivAt (fun s => (r.phase s).2) (r.velocity t).2 t :=
    (ContinuousLinearMap.snd ℝ (V 4) (V 3)).hasFDerivAt.comp_hasDerivAt t hv
  have hD' : D ≠ 0 := hD.ne'
  have hd : HasDerivAt (M ∘ r.phase) (D * b) t := by
    have hp : HasDerivAt (fun s => r.tip s D) (r.kick t D) t :=
      hx.prodMk (hy.const_smul D⁻¹)
    refine ((hm.hasFDerivAt.comp_hasDerivAt (f := fun s => r.tip s D) t hp).const_mul D).congr_of_eventuallyEq
      (.of_forall fun s => ?_)
    dsimp only [Function.comp_apply]
    rw [ tip, hom _ _ (inv_pos.mpr hD),
      mul_inv_cancel_left₀ hD']
  refine ⟨hd, ?_⟩
  convert hx.prodMk ((hd.inv hD').smul hy) using 1
  · rfl
  · rw [kick, radialVec, trim]
    change ((r.velocity t).1 - b • 0, _ - b • (D⁻¹ • _)) = (_, _)
    congr 1
    · rw [smul_zero, sub_zero]
    dsimp [D]
    rw [smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp

end Track

/-- Hypotheses of fast kinematics at one (nonstandard) instant.
`B` controls the field to first order. -/
structure Fast (r : Hy Track) (t μ B : Hy ℝ) : Prop where
  Bpos : Ev (1 ≤ B)
  Upos : Ev (0 < r.U t)
  mass : Ev (0 ≤ μ)
  small : μ ≺ (r.U t)^2
  clock : Ev (r.v t 0 = r.U t)
  runs : Ev (Motion r.g μ r.x r.v (r.U t)⁻¹ t)
  metric : Ev (IsMetricAt 1 r.g (r.x t))
  world : ∃ G, Near (𝓝 G) (r.g (r.x t)) ∧ Healthy G
  bound : ‖fderiv ℝ r.g (r.x t)‖ ≲ B

namespace Fast
variable {r : Hy Track} {t μ B : Hy ℝ} (h : Fast r t μ B)
include h

theorem speed : ‖r.v t‖ ≲ r.U t := by
  obtain ⟨G, hg, hG⟩ := h.world
  obtain ⟨C, hC, q⟩ := hG.eventually_speed_abs
  refine ⟨C, hC, ?_⟩
  filter_upwards [hg.ev q, h.clock, h.mass, h.runs] with _ hs e hm hv
  rw [abs_of_nonneg (norm_nonneg _), ← e]
  exact hs _ (hv.mass.trans_le (neg_nonpos.mpr hm))

theorem limit {G} (hg : Near (𝓝 G) (r.g (r.x t))) :
    ∃ w : V 4, w 0 = 1 ∧ bil G w w = 0 ∧
      Near (𝓝 (G *ᵥ w)) ((r.U t)⁻¹ • lower r.g r.x r.v t) ∧
      Near (𝓝 (sp (G *ᵥ w))) ((r.U t)⁻¹ • r.ξ t) := by
  obtain ⟨w, hw⟩ := part (x := (r.U t)⁻¹ • r.v t) (by vgrow [h.speed])
  have hlow : Near (𝓝 (G *ᵥ w)) (r.g (r.x t) *ᵥ ((r.U t)⁻¹ • r.v t)) :=
    ((Near.const mulVecB).clm_apply hg).clm_apply hw
  have hlow' := hlow.congr (y := (r.U t)⁻¹ • lower r.g r.x r.v t)
    (.of_forall (Matrix.mulVec_smul ..))
  refine ⟨w, (hw.apply 0).eq_of_const ?_, ?_, hlow',
    (hlow'.map_nhds continuous_sp.continuousAt).congr (.of_forall (sp_smul ..))⟩
  · filter_upwards [h.Upos, h.clock] with _ hp e
    rw [Pi.smul_apply, smul_eq_mul, e, inv_mul_cancel₀ hp.ne']
  · have sm : Near (𝓝 0) ((r.U t)⁻¹*((r.U t)⁻¹ * -μ)) :=
      near_zero_iff.mpr (by ugrow [h.small])
    have hm : Near (𝓝 (bil G w w)) (bil (r.g (r.x t)) ((r.U t)⁻¹ • r.v t)
        ((r.U t)⁻¹ • r.v t)) :=
      ((Near.const dotProductB).clm_apply hw).clm_apply hlow
    exact hm.eq_of_eq sm (h.runs.mono fun hv => by
      rw [bil_smul_left, bil_smul_right, hv.mass])

theorem scale : rad (r.ξ t) ≐ r.U t := by
  obtain ⟨G, hg, hG⟩ := h.world
  obtain ⟨w, h1, h0, _, hx⟩ := h.limit hg
  have hi : G⁻¹ *ᵥ (G *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG.det_ne),
      Matrix.one_mulVec]
  have hn : sp (G *ᵥ w) ≠ 0 := by
    apply hG.reg.space_ne
    · rw [hi, dotProduct_comm]; exact h0
    · intro he
      rw [he, Matrix.mulVec_zero] at hi
      rw [← hi] at h1
      exact zero_ne_one h1
  have hp := (hx.map_nhds continuous_rad.continuousAt).congr (.of_forall (rad_smul ..))
  ugrow [appreciable hp (rad_pos_iff.mpr hn).ne']

theorem ξpos : Ev (0 < rad (r.ξ t)) := by
  have e : Ev (0 ≤ rad (r.ξ t)) := .of_forall (rad_nonneg _)
  ugrow [h.scale, h.Upos, e]

theorem ξne : Ev (r.ξ t ≠ 0) := h.ξpos.mono fun _h => rad_pos_iff.mp _h

theorem reg : Ev (RootReg (r.g (r.x t))) := by
  obtain ⟨G, hg, hG⟩ := h.world
  filter_upwards [hg.ev hG.reg.eventually, h.metric] with _ e m using e m.isSymm

theorem gap_est : ‖r.v t - r.n t‖ ≲ μ / r.U t := by
  obtain ⟨G, hg, hG⟩ := h.world
  have hi := limited (((Near.const mulVecB).clm_apply (hg.map_nhds
    ((contDiffAt_matrix_inv (k := 0) hG.det_ne).continuousAt))).clm_apply (.const Ax.dt))
  change ‖(r.g (r.x t))⁻¹ *ᵥ Ax.dt‖ ≲ 1 at hi
  have hn : Ev (0 < r.n t 0) := by
    filter_upwards [h.reg, h.ξne] with _ g x using ntime g x
  have he : Ev ((r.U t + r.n t 0) • (r.v t - r.n t) = (-μ) • ((r.g (r.x t))⁻¹ *ᵥ Ax.dt)) := by
    filter_upwards [h.reg, h.clock, h.runs] with _ g e m
    rw [← m.mass, ← e]; exact gap g _ _ rfl
  vgrow [h.Upos, hn, he, hi]

theorem n_bound : ‖r.n t‖ ≲ r.U t := by
  vgrow! [h.gap_est, h.small, h.speed]

theorem n_gap : r.U t - r.n t 0 ≲ μ / r.U t := by
  have e : Ev (r.U t - r.n t 0 = (r.v t - r.n t) 0) :=
    h.clock.mono fun e => by rw [← e]; rfl
  vgrow [h.gap_est, e]

theorem n_scale : r.n t 0 ≐ r.U t := by ugrow [h.n_gap, h.small]

lemma normal_gap {k : ℕ} (A C : Hy (V k)) (L : Hy ℝ)
    (ha : ‖A‖ ≲ L) (hd : ‖A - C‖ ≲ μ * L / (r.U t)^2) :
    ‖(r.U t)⁻¹ • A - (r.n t 0)⁻¹ • C‖ ≲ μ * L / (r.U t)^3 := by
  have hn : Ev (r.n t 0 ≠ 0) := by ugrow [h.n_scale, h.Upos]
  have e : Ev ((r.U t)⁻¹ • A - (r.n t 0)⁻¹ • C =
      (r.n t 0)⁻¹ • ((A - C) - ((r.U t - r.n t 0)/r.U t) • A)) := by
    filter_upwards [h.Upos, hn] with _ hp hn
    ext
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  vgrow [e, ha, hd, h.n_gap, h.n_scale]

theorem push_fst : ‖(r.velocity t).1‖ ≲ 1 := by
  change ‖(r.U t)⁻¹ • r.v t‖ ≲ 1
  vgrow [h.speed]

theorem force_bound : ‖mixed r.g (r.x t) (r.v t) (r.v t)‖ ≲ B * (r.U t)^2 := by
  ugrow [h.speed, h.bound, mixed_bound r.g (r.x t) (r.v t) (r.v t)]

theorem push_snd : ‖(r.velocity t).2‖ ≲ B * r.U t := by
  change ‖(r.U t)⁻¹ • mixed r.g (r.x t) (r.v t) (r.v t)‖ ≲ _
  vgrow [h.force_bound]

lemma err_eq : Ev (r.error t = r.velocity t - jet r.g (r.x t) (r.n t) (r.n t 0)) := by
  filter_upwards [h.reg, h.metric, h.ξne] with _ g m x
  rw [Track.error, Track.phase, flow_root g m x]; rfl

theorem err_fst : ‖(r.error t).1‖ ≲ μ / (r.U t)^2 := by
  have e : Ev ((r.error t).1 = (r.U t)⁻¹ • r.v t - (r.n t 0)⁻¹ • r.n t) :=
    h.err_eq.mono fun e => by rw [e]; rfl
  vgrow [e, h.normal_gap (r.v t) (r.n t) _ h.speed (by ugrow [h.gap_est])]

lemma force_gap : ‖mixed r.g (r.x t) (r.v t) (r.v t) - mixed r.g (r.x t) (r.n t) (r.n t)‖ ≲ μ*B := by
  simp only [mixed_sub]
  vgrow [mixed_bound r.g (r.x t) (r.v t - r.n t) (r.v t),
    mixed_bound r.g (r.x t) (r.n t) (r.v t - r.n t),
    h.bound, h.speed, h.gap_est, h.n_bound]

theorem err_snd : ‖(r.error t).2‖ ≲ μ * B / r.U t := by
  have e : Ev ((r.error t).2 = (r.U t)⁻¹ • mixed r.g (r.x t) (r.v t) (r.v t) -
      (r.n t 0)⁻¹ • mixed r.g (r.x t) (r.n t) (r.n t)) :=
    h.err_eq.mono fun e => by rw [e]; rfl
  vgrow [e, h.normal_gap _ (mixed r.g (r.x t) (r.n t) (r.n t)) _ h.force_bound
    (by ugrow [h.force_gap, h.Upos])]

variable {D : Hy ℝ}

theorem kick_bound (hd : D ≐ r.U t) : ‖r.kick t D‖ ≲ B := by
  simp only [Track.kick, trim]
  vgrow [hd, h.Bpos, h.push_fst, h.push_snd]

theorem kick_gap (hp : Ev (0 < D)) (hd : D ≐ r.U t) :
    ‖r.kick t D - flow r.g (r.tip t D)‖ ≲ μ * B / (r.U t)^2 := by
  have e : Ev (r.kick t D - flow r.g (r.tip t D) = ((r.error t).1, D⁻¹ • (r.error t).2)) := by
    filter_upwards [hp, h.reg, h.metric, h.ξne] with _ p g m x
    rw [Track.kick, Track.tip, Track.phase, flow_trim g m x (inv_pos.mpr p),
      Track.error, Prod.snd_sub, smul_sub]
    rfl
  vgrow [e, h.Bpos, h.err_fst, h.err_snd, hd]

theorem phase_deriv [CurvatureAPI] : Ev (HasDerivAt r.phase (r.velocity t) t) := by
  filter_upwards [h.metric, h.runs] with _ g m using m.dx.prodMk (m.d_momentum g)

end Fast

/-! ### Uniform basic ring estimates -/

open Ax hiding polar
open Kerr (bl BLTheory)

lemma mzero : |(0:ℝ)| < 1 := by norm_num

lemma outer {z} (hz : 2 < srad z) : Kerr.rplus 0 < srad z :=
  (Kerr.rplus_zero).trans_lt hz

lemma ring_band : RingSet ⊆ Band :=
  fun _ h => (show |_ - 3| ≤ (0.09:ℝ) from h).trans (by norm_num)

lemma healthy_bl [BLTheory] {z} (hz : 2 < srad z) : Healthy (bl 0 z) := by
  refine ⟨Kerr.sliced_bl mzero (outer hz), ?_⟩
  rw [Kerr.bl_zero hz]
  simp only [Matrix.add_apply, eta_zero, Matrix.smul_apply, Kerr.square,
    Matrix.vecMulVec_apply, smul_eq_mul, dt_eq, Pi.single_eq_same, dr, tx_zero]
  have : 2 / srad z < 1 := (div_lt_one (by linarith)).mpr hz
  rarith [this]

structure Setting (ε s : Hy ℝ) (g : Hy Field4) : Prop where
  eps : Ev (0 < ε)
  tiny : ε ≺ 1
  world : Ev (World ε s g)

namespace Setting
open SmoothBranching.Extensions
variable [BLTheory] {ε s : Hy ℝ} {g : Hy Field4} {x : Hy (V 4)}
    (h : Setting ε s g) (hx : Ev (x ∈ RingSet))
include h hx

theorem limit : ∃ z : V 4, 2 < srad z ∧ Near (𝓝 (sp z)) (sp x) ∧
    Near (𝓝 (bl 0 z)) (g x) := by
  have e : Ev (2.8 ≤ rad (sp x) ∧ rad (sp x) ≤ 4) := hx.mono fun q => by
    change |rad (sp x) - 3| ≤ 0.09 at q
    obtain ⟨_, _⟩ := abs_le.mp q; constructor <;> linarith
  obtain ⟨a, _, ha⟩ := (isCompact_rad_le 4).exists_near (x := sp x) (e.mono fun q => q.2)
  have hz : 2 < srad (tx 0 a) := by
    rw [srad, sp_tx]
    exact lt_of_lt_of_le (by norm_num) ((Near.const 2.8).le
      (ha.map_nhds continuous_rad.continuousAt) (e.mono fun q => q.1))
  refine ⟨_, hz, by rwa [sp_tx], ?_⟩
  have hb := Kerr.metric_bl mzero (outer hz)
  have ht : Near (𝓝 (tx 0 a)) (shiftT (-x 0) x) := by
    simp only [shiftT, add_neg_cancel]
    exact ha.map_nhds (continuousAt_const.tx continuousAt_id)
  apply shadow ((ht.map_nhds hb.contDiffAt.continuousAt).congr
    (.of_forall ((Kerr.toric_bl 0 x).time _)))
  have e : Ev (‖g x - bl 0 x‖ ≤ ε) := by
    filter_upwards [h.world, hx] with _ w q using w.close (ring_band q)
  ugrow [e, h.tiny]

theorem model : ∃ G, Near (𝓝 G) (g x) ∧ Healthy G := by
  obtain ⟨_, hz, _, hz'⟩ := h.limit hx
  exact ⟨_, hz', healthy_bl hz⟩

theorem metric : Ev (IsMetricAt 1 g x) := by
  obtain ⟨G, hg, hG⟩ := h.model hx
  filter_upwards [hg.ev hG.eventually_symm, h.world, hx] with _ gr w q
  have qb := ring_band q
  refine ⟨(w.cd qb).of_le (by decide), ?_, (gr (w.symm qb)).det_ne⟩
  have hct : ContinuousAt (fun z : V 4 => |rad (sp z) - 3|) x :=
    ((continuous_rad.comp continuous_sp).sub continuous_const).abs.continuousAt
  have hlt : |rad (sp x)-3| < 0.1 :=
    (show |_ - 3| ≤ (0.09:ℝ) from q).trans_lt (by norm_num)
  exact (hct.eventually (gt_mem_nhds hlt)).mono fun _ e => w.symm (le_of_lt e)

variable [CurvatureAPI] {v : Hy (V 4)} (hv : Ev (bil (g x) v v ≤ 0))

include hv
omit [CurvatureAPI] in
theorem speed : ‖v‖ ≲ v 0 := by
  obtain ⟨G, hg, hG⟩ := h.model hx
  obtain ⟨C, hC, q⟩ := hG.eventually_speed_abs
  refine ⟨C, hC, ?_⟩
  filter_upwards [hg.ev q, hv] with _ q hv
  rw [abs_of_nonneg (norm_nonneg _)]
  exact q _ hv

theorem acc : christApply g x v v 0 ≲ ‖fderiv ℝ g x‖ * v 0 ^ 2 := by
  obtain ⟨G, hg, hG⟩ := h.model hx
  let w : Hy (V 4) := (g x)⁻¹ *ᵥ dt
  have hi : ‖w‖ ≲ 1 := limited (((Near.const mulVecB).clm_apply (hg.map_nhds
    ((contDiffAt_matrix_inv (k := 0) hG.det_ne).continuousAt))).clm_apply (.const dt))
  have e : Ev (christApply g x v v 0 =
      (2:ℝ)⁻¹ * (dotProductB w (mulVecB (fderiv ℝ g x v) v) +
        dotProductB w (mulVecB (fderiv ℝ g x v) v) -
        dotProductB v (mulVecB (fderiv ℝ g x w) v))) := by
    filter_upwards [h.metric hx] with _ hg
    refine Eq.trans ?_ (hg.bil_christApply w v v)
    rw [bil_comm hg.isSymm, bil]
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_ne),
      Matrix.one_mulVec, dt_eq, dotProduct_single, mul_one]
  vgrow [e, hi, h.speed hx hv]

omit hx hv

theorem clock : Ev (ClockOK g RingSet) := by
  obtain ⟨B, e⟩ := ev_exists.mp (h.world.mono fun w => w.bounded)
  let C : Hy ℝ := (|B|+1)/ε
  have cp : Ev (0 < C) := by unfold C; ugrow [h.eps]
  have big : B ≺ C := by unfold C; ugrow [h.eps, h.tiny]
  have q : Ev (∀ x ∈ RingSet, ∀ v, bil (g x) v v ≤ 0 →
      (v ≠ 0 → v 0 ≠ 0) ∧ -christApply g x v v 0 ≤ C * v 0 ^ 2) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun v =>
      ev_imp.mpr fun hv => ev_and.mpr ⟨ev_imp.mpr fun hn => ?_, ?_⟩
    · vgrow [hn, h.speed hx hv]
    have hd : Ev (‖fderiv ℝ g x‖ ≤ B) := by
      filter_upwards [e, hx] with _ e q using (fderiv_le_jnorm le_rfl).trans (e _ (ring_band q))
    ugrow [hd, big, cp, h.acc hx hv]
  filter_upwards [cp, q] with _ cp q
  exact ⟨fun hx hn hv => (q _ hx _ hv).1 hn, C, cp, fun _ hx _ hv => (q _ hx _ hv).2⟩

end Setting

/-! ### The counterexample experiment -/

namespace Window

variable (w : Window) (t : ℝ)

/-- Cartesian and polar tracks. -/
def c : Track := ⟨w.g, w.x, w.v, w.U⟩
def p : Track := ⟨polar w.g, w.y, polVel w.y w.v, w.U⟩

def P : ℝ := rad (w.c.ξ t)
def Rval : ℝ := R w.s (w.x t)

end Window

structure Experiment (w : Hy Window) : Prop where
  good : Ev w.Good
  tiny : w.ε ≺ 1

namespace Experiment
variable {w : Hy Window} {t : Hy ℝ} (h : Experiment w)
include h

lemma size : Ev (0 < w.s ∧ w.s ≤ w.ε ∧ 0 < w.η ∧ w.η ≤ 1e-7) :=
  h.good.mono fun hw => hw.whirls.size

lemma spin : w.s ≺ 1 := by ugrow [h.size, h.tiny]

lemma setting : Setting w.ε w.s w.g :=
  ⟨by ugrow [h.size], h.tiny, h.good.mono fun hw => hw.whirls.world⟩

lemma B : Ev (1 ≤ w.B) := h.good.mono fun hw => hw.B

lemma big : 1 ≺ w.B := by ugrow [h.setting.eps, h.tiny, h.good.mono fun hw => hw.big]

lemma mass : Ev (0 ≤ w.μ ∧ w.μ ≤ w.B) := h.good.mono fun hw => ⟨hw.μ, hw.mass⟩

lemma K : Ev (w.B^4 ≤ w.K) := h.good.mono fun hw => hw.K

lemma A : Ev (1 ≤ w.A) := h.good.mono fun hw => hw.A

lemma start : Ev (0 < w.ts ∧ w.ts < w.start ∧ w.start ≤ w.K) :=
  h.good.mono fun hw => ⟨hw.tail.start, lt_add_of_pos_right _ hw.T, hw.start⟩

lemma stop : Ev (0 < w.stop) := by unfold Window.stop; ugrow [h.start, h.A]

lemma span : w.start ≺ w.stop := by
  unfold Window.stop; ugrow [h.start, h.A, h.K, h.big]

lemma ends : Ev (w.start < w.stop) := by ugrow [h.span, h.stop]

section
variable (ht : Ev (w.ts ≤ t))
include ht

lemma fast : Ev (w.B ^ 4 ≤ w.U t) := by
  filter_upwards [h.good, ht] with _ hw ht using hw.tail.fast ht

lemma ring : Ev (w.x t ∈ RingSet) := by
  filter_upwards [h.good, ht] with _ hw ht using hw.tail.mem ht

variable [BLTheory]

theorem cart : Fast w.c t w.μ w.B := by
  have hx := h.ring ht
  have hd : Ev (‖fderiv ℝ w.g (w.x t)‖ ≤ w.B) := by
    filter_upwards [h.good, hx] with _ hw hx using
      (fderiv_le_jnorm le_rfl).trans (hw.bound _ (ring_band hx))
  refine ⟨h.B, ?_, (ev_and.mp h.mass).1, ?_, .of_forall rfl, ?_,
    h.setting.metric hx, h.setting.model hx, ?_⟩
  · change Ev (0 < w.U t)
    ugrow [h.fast ht, h.B]
  · change w.μ ≺ (w.U t)^2
    ugrow [h.fast ht, h.big, h.mass]
  · filter_upwards [h.good, ht] with _ hw ht using hw.tail.runs ht
  · change ‖fderiv ℝ w.g (w.x t)‖ ≲ _
    ugrow [hd]

variable [CurvatureAPI]

theorem almost : Ev (Almost w.g w.B⁻¹ w.c.phase t) := by
  have c := h.cart ht
  have hf : Ev (w.B ^ 4 ≤ w.c.U t) := h.fast ht
  have h1 : Ev (‖(w.c.error t).1‖ ≤ w.B⁻¹) := by
    ugrow [c.err_fst, hf, h.big, h.B, h.mass]
  have h2 : Ev (‖(w.c.error t).2‖ ≤ w.B⁻¹ * rad (w.c.ξ t)) := by
    ugrow [c.err_snd, hf, h.big, h.B, h.mass, c.scale, c.ξpos]
  filter_upwards [h.ring ht, c.ξne, c.phase_deriv, c.Upos, h1, h2] with _ hx hn dv hp h1 h2
  exact ⟨ring_band hx, hn, _, dv, inv_mul_cancel₀ hp.ne', h1, h2⟩

end

variable [BLTheory] [CurvatureAPI]

/-- Hypotheses of `Moon` hold throughout, including centered windows. -/
theorem cone (ht : Ev (w.start ≤ t)) : Ev (Cone w.s w.η (w.c.phase t)) := by
  have ev : Ev (∀ s, w.ts ≤ s → Almost w.g w.B⁻¹ w.c.phase s) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hs => h.almost hs
  filter_upwards [ev, h.good, ht] with _ e hw ht
  rw [← add_zero t]
  refine hw.moon (fun s => w.c.phase (t+s)) fun s hs => ?_
  obtain ⟨m, n, v, dv, out⟩ := e (t+s) (by unfold Window.start at ht; rarith [ht, (abs_le.mp hs).1])
  refine ⟨m, n, v, ?_, out⟩
  rw [← one_smul ℝ v]
  exact dv.scomp s ((hasDerivAt_id' s).const_add t)

end Experiment

/-! ### Cone consequences during the window -/

lemma phi_trim (p : Pt) (c : ℝ) : pPhi (trim p c) = c * pPhi p := by
  dsimp [pPhi, trim]
  ring

lemma cone_trim {p s η c} (h : Cone s η p) (hc : 0 < c) : Cone s η (trim p c) := by
  have he : srad p.1 * rad (c • p.2) = c * (srad p.1 * rad p.2) := by
    rw [rad_smul, abs_of_pos hc]; ring
  have hr : radial (trim p c) = radial p := by
    unfold radial trim
    dsimp only
    rw [he, dotProduct_smul, smul_eq_mul, mul_div_mul_left _ _ hc.ne']
  have hp : pitch (trim p c) = pitch p := by
    unfold pitch
    rw [phi_trim]
    dsimp only [trim]
    rw [he, ← mul_neg, mul_div_mul_left _ _ hc.ne']
  exact ⟨smul_ne_zero hc.ne' h.1, by rw [signal, hr, hp]; exact h.2⟩

lemma phi_bound (p : Pt) : |pPhi p| ≤ cylrad p.1 * rad p.2 := by
  have h := abs_dotProduct_le (vec3 (-p.1 2) (p.1 1) 0) p.2
  simpa only [rad, cylrad, dotProduct, Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, pPhi,
    zero_mul, add_zero, mul_neg, neg_neg, neg_mul, sub_eq_add_neg, pow_two, add_comm, zero_add] using h

lemma phi_id {p : Pt} (hr : 0 < srad p.1) (hp : 0 < rad p.2) :
    -pPhi p / rad p.2 = pitch p * srad p.1 := by
  unfold pitch srad at *
  field_simp

lemma pitch_bound {p : Pt} (hr : 0 < srad p.1) (hp : 0 < rad p.2) :
    |pitch p| * srad p.1 ≤ cylrad p.1 ∧ |pitch p| ≤ 1 := by
  have h : |pitch p| * srad p.1 ≤ cylrad p.1 := by
    rw [← abs_of_pos hr, ← abs_mul, ← phi_id hr hp, abs_div, abs_neg, abs_of_pos hp,
      div_le_iff₀ hp]
    exact phi_bound _
  refine ⟨h, le_of_mul_le_mul_right (h.trans ?_) hr⟩
  rw [one_mul]
  unfold cylrad srad rad
  apply Real.sqrt_le_sqrt
  rw [dotProduct, Fin.sum_univ_three]
  change _ ≤ p.1 1 * p.1 1 + p.1 2 * p.1 2 + p.1 3 * p.1 3
  rarith [sq_nonneg (p.1 3)]

structure Located (s : ℝ) (p : Pt) : Prop where
  phi : -pPhi p / rad p.2 = pitch p * srad p.1
  cyl : |pitch p| * srad p.1 ≤ cylrad p.1
  bound : |R s p.1| ≤ 2
  fine : R s p.1 ≤ 0.0004 ∨ 0.099 ≤ R s p.1 → |R s p.1 - pitch p| ≤ 1e-7
  radial_le : |radial p| ≤ s

lemma located {p s η} (h : Cone s η p) (hr : 0 < srad p.1)
    (hs : 0 < s) (he : η ≤ 1e-7) : Located s p := by
  have hp := rad_pos_iff.mpr h.1
  obtain ⟨hc, hp'⟩ := pitch_bound hr hp
  obtain ⟨hm, hn⟩ := max_le_iff.mp ((show signal _ _ ≤ _ from h.2).trans he)
  refine ⟨phi_id hr hp, hc, ?_, ?_, ?_⟩
  · rw [abs_le] at hp' ⊢
    rcases min_le_iff.mp hn with hh|hh
    · obtain ⟨_, _⟩ := abs_le.mp hh; constructor <;> linarith
    · obtain ⟨_, _⟩ := abs_le.mp (max_le_iff.mp hh).1; constructor <;> linarith
  · rcases min_le_iff.mp hn with hh|hh
    · exact fun _ => hh
    · obtain ⟨_, _⟩ := abs_le.mp (max_le_iff.mp hh).1
      rintro (h|h) <;> linarith
  · rw [div_le_iff₀ hs] at hm; linarith only [hs, hm]

structure Spot (w : Hy Window) (t : Hy ℝ) : Prop extends Experiment w where
  mem : Ev (t ∈ w.interval)

namespace Spot
variable {w : Hy Window} {t : Hy ℝ} (h : Spot w t)
include h

lemma begin_ : Ev (w.start ≤ t) := h.mem.mono fun ht => ht.1

lemma ts : Ev (w.ts ≤ t) := by ugrow [h.begin_, h.start]

lemma time : Ev (w.x t 0 = t ∧ |t| ≤ w.stop) := by
  filter_upwards [h.mem, h.start, h.ts, h.good] with _ hm hs ht hw
  exact ⟨hw.tail.clock ht, by rw [abs_of_pos (hs.1.trans_le ht)]; exact hm.2⟩

lemma fastU : Ev (w.B ^ 4 ≤ w.U t) := h.fast h.ts

lemma upos : Ev (0 < w.U t) := by ugrow [h.fastU, h.B]

lemma ring_mem : Ev (w.x t ∈ RingSet) := h.ring h.ts

lemma rpos : Ev (0 < srad (w.x t)) := h.ring_mem.mono fun q => by
  change |srad (w.x t) - 3| ≤ _ at q; linarith only [(abs_le.mp q).1]

variable [BLTheory]

lemma cartesian : Fast w.c t w.μ w.B := h.cart h.ts

lemma Ppos : Ev (0 < w.P t) := h.cartesian.ξpos

lemma Psize : w.P t ≐ w.U t := h.cartesian.scale

variable [CurvatureAPI]

lemma in_cone : Ev (Cone w.s w.η (w.c.phase t)) := h.cone h.begin_

lemma loc : Ev (Located w.s (w.c.phase t)) := by
  filter_upwards [h.in_cone, h.rpos, h.size] with _ hc hr hs using located hc hr hs.1 hs.2.2.2

lemma Rbound : Ev (|w.Rval t| ≤ 2) := h.loc.mono fun q => q.bound

lemma radius : Near (𝓝 3) (srad (w.x t)) := by
  apply shadow (.const 3)
  have e := h.Rbound
  change Ev (|(srad (w.x t) - 3)/w.s| ≤ 2) at e
  simp only [Real.norm_eq_abs]
  ugrow [h.size, h.spin, e]

lemma tangent : Near (𝓝 0) (radial (w.c.phase t)) :=
  near_zero_iff.mpr (by ugrow [h.loc.mono (fun q => q.radial_le), h.spin])

end Spot

/-! ### Stationary energy normalization -/

lemma split_dot (x y : V 4) : x ⬝ᵥ y = x 0 * y 0 + sp x ⬝ᵥ sp y := by
  rw [dotProduct, Fin.sum_univ_succ]; rfl

lemma square_mulVec (u v : V 4) : Kerr.square u *ᵥ v = (u ⬝ᵥ v) • u := by
  rw [Kerr.square, Matrix.vecMulVec_mulVec]
  ext i
  exact mul_comm (u i) _

lemma clock_model [BLTheory] {z v} (hz : srad z = 3) (hv : v 0 = 1)
    (hx : bil (bl 0 z) v v = 0) (hd : sp z ⬝ᵥ sp (bl 0 z *ᵥ v) = 0) :
    (bl 0 z *ᵥ v) 0 = -(1/3) ∧ rad (sp (bl 0 z *ᵥ v)) ^ 2 = 1/3 := by
  have e : bl 0 z *ᵥ v = eta 4 *ᵥ v + (2/3:ℝ) • dt +
      (2/(3-2)*(dr z ⬝ᵥ v)) • dr z := by
    rw [Kerr.bl_zero (by linarith), hz, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, square_mulVec, square_mulVec,
      dt_eq, single_dotProduct, hv, mul_one, one_smul, smul_smul]
  have h0 : (bl 0 z *ᵥ v) 0 = -(1/3) := by
    simp only [e, Pi.add_apply, Pi.smul_apply, dt_eq, Pi.single_eq_same,
      dr, tx_zero, eta_mulVec_apply, ite_true, hv, smul_eq_mul]
    norm_num
  have he : sp (eta 4 *ᵥ v + (2/3:ℝ) • dt) = sp v := by
    ext i
    simp [sp, eta_mulVec_apply, Fin.succ_ne_zero, dt_eq]
  refine ⟨h0, ?_⟩
  rw [bil, split_dot, h0, hv] at hx
  rw [rad_sq]
  nth_rw 1 [e]
  rw [sp_add, he, add_dotProduct, sp_smul]
  simp only [dr, sp_tx, smul_dotProduct, hd, smul_zero, add_zero]
  rarith [hx]

/-- Conserved in the stationary branch. -/
def Window.station (w : Window) (t : ℝ) : ℝ := -0.0013 * lower w.g w.x w.v t 0

theorem Spot.station_value [BLTheory] [CurvatureAPI] {w : Hy Window} {t : Hy ℝ}
    (h : Spot w t) :
    Ev (0.0006 < w.station t / w.P t ∧ w.station t / w.P t < 0.0009) := by
  obtain ⟨z, _, ha, hg⟩ := h.setting.limit h.ring_mem
  have hz : srad z = 3 :=
    (ha.map_nhds continuous_rad.continuousAt).unique h.radius
  obtain ⟨v, hv, h0, hl, hx⟩ := h.cartesian.limit hg
  let ξ := sp (bl 0 z *ᵥ v)
  have hp : Near (𝓝 (rad ξ)) ((w.U t)⁻¹ * w.P t) := by
    refine (hx.map_nhds continuous_rad.continuousAt).congr ?_
    filter_upwards [h.upos] with _ hu
    change 0 < w.c.U t at hu
    rw [rad_smul, abs_of_pos (inv_pos.mpr hu)]
    rfl
  have hd : sp z ⬝ᵥ ξ = 0 := by
    have hh := h.tangent.mul (h.radius.mul hp)
    rw [zero_mul] at hh
    refine (((Near.const dotProductB).clm_apply ha).clm_apply hx).eq_of_eq hh ?_
    filter_upwards [h.rpos, h.Ppos] with _ hr hp
    change sp (w.x t) ⬝ᵥ ((w.U t)⁻¹ • w.c.ξ t) =
      ((sp (w.x t) ⬝ᵥ w.c.ξ t) / (srad (w.x t) * w.P t)) * _
    rw [dotProduct_smul, smul_eq_mul]
    field_simp
  obtain ⟨ht, he⟩ := clock_model hz hv h0 hd
  change rad ξ ^ 2 = _ at he
  have e : 0.5 < rad ξ ∧ rad ξ < 0.7 := by
    constructor <;> nlinarith only [he, rad_nonneg ξ]
  have ep : 0 < rad ξ := (by norm_num : (0:ℝ) < 0.5).trans e.1
  have hq : Near (𝓝 (-0.0013 * (-(1/3))/rad ξ)) (w.station t / w.P t) := by
    rw [← ht]
    refine (((Near.const (-0.0013)).mul (hl.apply 0)).div hp ep.ne').congr ?_
    filter_upwards [h.upos, h.Ppos] with _ hu hp
    change -0.0013 * ((w.U t)⁻¹ * lower w.g w.x w.v t 0)/_ = _
    rw [Window.station]
    field_simp
  exact hq.mem (s := Ioo _ _) (Ioo_mem_nhds ((lt_div_iff₀ ep).mpr (by linarith only [e.2]))
    ((div_lt_iff₀ ep).mpr (by linarith only [e.1])))

end

/-!
## A finite-window growth barrier

On the one compact interval of the counterexample, splice three energies
by min and max. The splice passes a one-sided crossing test for the level
`bar * (1+ℓ)`, where `ℓ` is affine parameter: each simple branch, at a
putative crossing, differentiates strictly below that rate. Yet the
branches bound the speed and some time has speed far above this level.
This avoids bookkeeping of traversals.

Also the stationary and low branches; the high branch is treated separately.
-/

open Ultra Coord Filter Set
open scoped Topology Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise

def Window.level (w : Window) (t : ℝ) : ℝ := w.bar * (1 + w.l t)

structure Fence (w : Window) (t : ℝ) (E : ℝ → ℝ) : Prop where
  cont : ContinuousAt E t
  block : w.level t ≤ E t → ∀ᶠ s in 𝓝[<] t, w.level s ≤ E s
  init : t = w.start → E t < w.level t
  speed : w.stop ≤ 2 * w.U t → w.level t ≤ E t

namespace Fence

variable {w : Window} {t : ℝ} {f g : ℝ → ℝ}

theorem congr (h : Fence w t f) (e : f =ᶠ[𝓝 t] g) : Fence w t g := by
  refine ⟨h.cont.congr e, ?_, ?_, ?_⟩ <;> rw [← e.self_of_nhds]
  · intro p; filter_upwards [h.block p, e.filter_mono nhdsWithin_le_nhds] with _ p e
    exact p.trans_eq e
  · exact h.init
  · exact h.speed

theorem sup (h : Fence w t f) (k : Fence w t g) : Fence w t (fun s => max (f s) (g s)) := by
  refine ⟨h.cont.max k.cont, ?_, fun e => max_lt (h.init e) (k.init e),
    fun p => le_max_of_le_left (h.speed p)⟩
  intro p; rcases le_max_iff.mp p with p|p
  · exact (h.block p).mono fun _ => le_max_of_le_left
  · exact (k.block p).mono fun _ => le_max_of_le_right

theorem inf (h : Fence w t f) (k : Fence w t g) : Fence w t (fun s => min (f s) (g s)) := by
  refine ⟨h.cont.min k.cont, ?_, fun e => (min_le_left _ _).trans_lt (h.init e),
    fun p => le_min (h.speed p) (k.speed p)⟩
  intro p; obtain ⟨p, q⟩ := le_min_iff.mp p
  filter_upwards [h.block p, k.block q] with _ p q using le_min p q

def meld (op : ℝ → ℝ → ℝ) (z : ℝ → ℝ) (a b : ℝ) (f g : ℝ → ℝ) (t : ℝ) :=
  if z t < a then f t else if b < z t then g t else op (f t) (g t)

theorem paste {op : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {a b : ℝ} (hz : ContinuousAt z t)
    (ab : a < b)
    (hf : z t ≤ b → Fence w t f) (hg : a ≤ z t → Fence w t g)
    (hop : Fence w t f → Fence w t g → Fence w t (fun s => op (f s) (g s)))
    (ha : z t = a → ContinuousAt f t → ContinuousAt g t →
      ∀ᶠ s in 𝓝 t, op (f s) (g s) = f s)
    (hb : z t = b → ContinuousAt f t → ContinuousAt g t →
      ∀ᶠ s in 𝓝 t, op (f s) (g s) = g s) :
    Fence w t (meld op z a b f g) := by
  rcases lt_or_ge (z t) a with h|h
  · exact (hf (h.trans ab).le).congr ((hz.eventually (gt_mem_nhds h)).mono fun _ e =>
      (ite_eq_left e).symm)
  rcases lt_or_ge b (z t) with k|k
  · apply (hg h).congr
    filter_upwards [hz.eventually (lt_mem_nhds k)] with _ q
    rw [meld, ite_eq_right (ab.trans q).not_gt, ite_eq_left q]
  have p := hf k
  have q := hg h
  apply (hop p q).congr
  have h1 : ∀ᶠ s in 𝓝 t, z s < a → op (f s) (g s) = f s := by
    rcases h.lt_or_eq with h|h
    · exact (hz.eventually (lt_mem_nhds h)).mono fun _ e hc => (hc.asymm e).elim
    exact (ha h.symm p.cont q.cont).mono fun _ e _ => e
  have h2 : ∀ᶠ s in 𝓝 t, b < z s → op (f s) (g s) = g s := by
    rcases k.lt_or_eq with k|k
    · exact (hz.eventually (gt_mem_nhds k)).mono fun _ e hc => (hc.asymm e).elim
    exact (hb k p.cont q.cont).mono fun _ e _ => e
  filter_upwards [h1, h2] with _ l r
  unfold meld
  split
  · exact l ‹_›
  split
  · exact r ‹_›
  rfl

end Fence

lemma no_fence (w : Window) (h : w.Good) (he : w.start < w.stop)
    (hs : 2 * w.start < w.stop) (E : ℝ → ℝ)
    (hf : ∀ t ∈ w.interval, Fence w t E) : False := by
  have ht {t} (p : t ∈ w.interval) : w.ts ≤ t :=
    (le_add_of_nonneg_right h.T.le).trans p.1
  let S := {t | t ∈ w.interval ∧ w.level t ≤ E t}
  have dh t (p : t ∈ w.interval) : HasDerivAt w.l (w.U t)⁻¹ t := h.tail.affine (ht p)
  have hS : IsCompact S := by
    refine isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le ?_ (fun t p => (hf t p).cont.continuousWithinAt))
      (fun _ p => p.1)
    exact continuousOn_const.mul (continuousOn_const.add (HasDerivAt.continuousOn dh))
  have hn : S.Nonempty := by
    obtain ⟨t, p, q⟩ := exists_hasDerivAt_eq_slope w.l (fun t => (w.U t)⁻¹)
      he (HasDerivAt.continuousOn dh) (fun t p => dh t (Ioo_subset_Icc_self p))
    have m : t ∈ w.interval := Ioo_subset_Icc_self p
    have u : 0 < w.U t :=
      lt_of_lt_of_le (pow_pos (by linarith only [h.B]) _) (h.tail.fast (ht m))
    refine ⟨_, m, (hf _ m).speed ?_⟩
    have hl := (h.tail.length (ht (left_mem_Icc.mpr he.le))).1
    have hr := (h.tail.length (ht (right_mem_Icc.mpr he.le))).2
    field_simp [sub_ne_zero.mpr he.ne'] at q
    rarith [q, hl*u, (sub_pos.mpr hr)*u, hs]
  obtain ⟨t, ⟨p, q⟩, b⟩ := hS.exists_isLeast hn
  have ne : t ≠ w.start := fun ht => ((hf t p).init ht).not_ge q
  obtain ⟨r, k, e⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (p.1.lt_of_ne ne.symm))).and
    ((hf t p).block q)).exists
  exact k.2.not_ge (b ⟨⟨k.1.le, k.2.le.trans p.2⟩, e⟩)

lemma deriv_block {f g : ℝ → ℝ} {a b t} (df : HasDerivAt f a t) (dg : HasDerivAt g b t)
    (he : f t = g t → b < a) (h : f t ≤ g t) : ∀ᶠ s in 𝓝[<] t, f s ≤ g s := by
  rcases h.lt_or_eq with h|h
  · exact ((df.continuousAt.eventually_lt dg.continuousAt h).filter_mono nhdsWithin_le_nhds).mono
      fun _ q => q.le
  have d := (hasDerivAt_iff_tendsto_slope_left_right.mp (df.sub dg)).1
  filter_upwards [d.eventually (eventually_gt_nhds (sub_pos.mpr (he h))), self_mem_nhdsWithin]
    with s p hs
  rw [slope_def_field, Pi.sub_apply, Pi.sub_apply, h, sub_self, sub_zero,
    lt_div_iff_of_neg (sub_neg.mpr hs), zero_mul, sub_neg] at p
  exact p.le

namespace Experiment
variable {w : Hy Window} (h : Experiment w)
include h

lemma bar : Ev (0 < w.bar) := by unfold Window.bar; ugrow [h.start, h.A]

lemma short : w.B * w.bar ≺ w.stop := by
  unfold Window.bar Window.stop; ugrow [h.start, h.A, h.K, h.big]

lemma bar_stop : w.bar ≺ w.stop := by ugrow [h.short, h.big]

lemma initial : w.A * w.U w.start ≺ w.bar := by
  have hp := h.fast (t := w.start) (by ugrow [h.start])
  unfold Window.bar; ugrow [hp, h.start, h.A, h.big, h.B, h.good.mono fun q => q.initial]

end Experiment

theorem Spot.fence {w : Hy Window} {t a : Hy ℝ} {f : Hy (ℝ → ℝ)} (h : Spot w t)
    (pos : Ev (0 < f t))
    (lower : w.U t ≲ w.B * f t)
    (upper : f t ≲ w.A * w.U t)
    (deriv : Ev (HasDerivAt f a t))
    (rate : f t ≐ w.bar → Ev (a < w.bar * (w.U t)⁻¹)) :
    Ev (Fence w t f) := by
  have len : Ev (0 < w.l t ∧ w.l t < 1) := by
    filter_upwards [h.good, h.ts] with _ hw ht using hw.tail.length ht
  have level : Ev (0 < w.level t) ∧ w.level t ≐ w.bar := by
    unfold Window.level; constructor <;> ugrow [h.bar, len]
  have init : Ev (t = w.start → f t < w.level t) := by
    refine ev_imp.mpr fun e => ?_
    have eu : Ev (w.U t = w.U w.start) := e.mono fun e => congrArg _ e
    ugrow [level.1, level.2, eu, upper, h.initial]
  have speed : Ev (w.stop ≤ 2 * w.U t → w.level t ≤ f t) := by
    refine ev_imp.mpr fun hu => ?_
    ugrow [level.2, hu, h.stop, lower, h.short, pos]
  have p : Ev (w.level t = f t → a < w.bar * (w.U t)⁻¹) :=
    ev_imp.mpr fun e => rate (by ugrow [level.2, e])
  filter_upwards [init, speed, p, deriv, h.good, h.ts] with _ hi hs hp df hw ht
  have dt : HasDerivAt w.level (w.bar * (w.U t)⁻¹) t :=
    ((hw.tail.affine ht).const_add 1).const_mul _
  exact ⟨df.continuousAt, deriv_block dt df hp, hi, hs⟩

open Kerr (BLTheory)

theorem Spot.fenceP [BLTheory] {w : Hy Window} {t a : Hy ℝ} {f : Hy (ℝ → ℝ)}
    (h : Spot w t) {l u : ℝ} (hl : 0 < l)
    (size : Ev (l < f t / w.P t ∧ f t / w.P t < u))
    (deriv : Ev (HasDerivAt f a t))
    (rate : w.U t ≐ w.bar → Ev (a < w.bar * (w.U t)⁻¹)) :
    Ev (Fence w t f) := by
  have hs : f t ≐ w.U t := by ugrow [hl, size, h.Psize]
  refine h.fence ?_ ?_ ?_ deriv (fun e => rate (by ugrow [e, hs]))
  · ugrow [size, hl, h.Ppos]
  · ugrow [hs, h.big]
  · ugrow [hs, h.A]

lemma early_zero {g : Field4} {p} (hm : IsMetricAt 1 g p) (hs : Ax.StationaryAt g p) (v) :
    force g p v 0 = 0 := by
  have dh : HasDerivAt (fun t => Ax.shiftT t p) Ax.dt 0 := by
    simp only [Ax.shiftT_eq_add_smul]
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const Ax.dt).const_add p
  have hd := (hm.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
  rw [← Ax.shiftT_zero p] at hd
  have e := hd.comp_hasDerivAt (f := fun t => Ax.shiftT t p) 0 dh
  rw [show g ∘ (fun t => Ax.shiftT t p) = _ from funext hs, Ax.shiftT_zero, Ax.dt_eq] at e
  rw [force, e.unique (hasDerivAt_const ..)]
  simp [bil]

theorem Spot.fence_station [BLTheory] [CurvatureAPI]
    {w : Hy Window} {t : Hy ℝ} (h : Spot w t)
    (e : Ev (w.Rval t ≤ 0.0004)) : Ev (Fence w t w.station) := by
  refine h.fenceP (a := 0) (by norm_num) h.station_value ?_
    (fun _ => by ugrow [h.bar, h.upos])
  filter_upwards [h.setting.metric h.ring_mem, h.ring_mem, h.setting.world, h.cartesian.runs, e]
    with _ hm hr hw hv e
  have eq := early_zero hm (hw.early (ring_band hr) e) (w.v t)
  change Motion w.g _ w.x w.v _ _ at hv
  have d := (hasDerivAt_pi.mp (hv.d_lower hm) 0).const_mul (-0.0013)
  rw [Pi.smul_apply, eq, smul_zero, mul_zero] at d
  exact d

/-! ### Low branch -/

def mag (p : Pt) := rad p.2

lemma mag_trim (p : Pt) (c) (hc : 0 < c) : mag (trim p c) = c * mag p := by
  simp [mag, trim, rad_smul, abs_of_pos hc]

namespace Window
variable (w : Window) (t : ℝ)

def z : Pt := w.c.tip t (w.P t)
def k : Pt := w.c.kick t (w.P t)
def b : ℝ := fderiv ℝ mag (w.z t) (w.k t)
def low : ℝ := |w.P t * w.Y (w.z t)|

def lowEuler : ℝ := fderiv ℝ w.Y (w.z t) (Track.radialVec (w.z t)) - w.Y (w.z t)

def lowRate : ℝ := w.P t * (fderiv ℝ w.Y (w.z t) (w.k t) - w.b t * w.lowEuler t)

lemma low_deriv (hp : 0 < w.P t) (hn : w.Y (w.z t) ≠ 0)
    (dv : HasDerivAt w.c.phase (w.c.velocity t) t)
    (dm : DifferentiableAt ℝ mag (w.z t))
    (dy : DifferentiableAt ℝ w.Y (w.z t)) :
    ∃ a, HasDerivAt w.low a t ∧ |a| = |w.lowRate t| := by
  obtain ⟨dp, dz⟩ := w.c.log_view t dv mag mag_trim hp dm
  change HasDerivAt w.P (w.P t * w.b t) t at dp
  change HasDerivAt w.z (w.k t - w.b t • Track.radialVec (w.z t)) t at dz
  have h : HasDerivAt (fun s => w.P s * w.Y (w.z s)) (w.lowRate t) t := by
    convert dp.mul (dy.hasFDerivAt.comp_hasDerivAt t dz) using 1
      <;> try rfl
    rw [lowRate, lowEuler, Function.comp_apply, map_sub, map_smul, smul_eq_mul]
    ring
  rcases (mul_ne_zero hp.ne' hn).lt_or_gt with h0|h0
  · exact ⟨_, h.neg.congr_of_eventuallyEq
      ((h.continuousAt.eventually (gt_mem_nhds h0)).mono fun _ p => abs_of_neg p), abs_neg _⟩
  · exact ⟨_, h.congr_of_eventuallyEq
      ((h.continuousAt.eventually (lt_mem_nhds h0)).mono fun _ p => abs_of_pos p), rfl⟩

end Window

lemma mag_cd {p : Pt} (e : rad p.2 = 1) : ContDiffAt ℝ 1 mag p :=
  (contDiffAt_rad (rad_eq_zero.not.mp (e ▸ one_ne_zero))).comp p contDiffAt_snd

lemma mag_shift (p : Pt) : fderiv ℝ mag (0, p.2) = fderiv ℝ mag p := by
  have he : (p.1, (0:V 3)) + (0, p.2) = p := by simp
  conv => rhs; rw [← he, ← fderiv_comp_add_left]
  simp only [mag, Prod.snd_add, zero_add]
  rfl

namespace Spot
variable [BLTheory] {w : Hy Window} {t : Hy ℝ} (h : Spot w t)
include h

lemma z_norm : Ev (rad (w.z t).2 = 1) := by
  filter_upwards [h.Ppos] with _ hp
  change rad ((w.P t)⁻¹ • w.c.ξ t) = 1
  rw [rad_smul, abs_of_pos (inv_pos.mpr hp)]
  exact inv_mul_cancel₀ hp.ne'

lemma z_bound : ‖(w.z t).2‖ ≲ 1 ∧ ‖fderiv ℝ mag (w.z t)‖ ≲ 1 := by
  obtain ⟨z, e, hz⟩ := (isCompact_rad_eq 1).exists_near (x := (w.z t).2) h.z_norm
  refine ⟨limited hz, ?_⟩
  have hd := (mag_cd (p := (0, z)) e).continuousAt_fderiv one_ne_zero
  exact limited ((((Near.const 0).prodMk hz).map_nhds hd).congr (.of_forall (mag_shift _)))

lemma b_bound : w.b t ≲ w.B := by
  have hk : ‖w.k t‖ ≲ w.B := h.cartesian.kick_bound h.Psize
  unfold Window.b
  vgrow [h.z_bound.2, hk]

lemma gap_low : ‖w.k t - flow w.g (w.z t)‖ ≲ w.μ * w.B / (w.U t)^2 :=
  h.cartesian.kick_gap h.Ppos h.Psize

variable [CurvatureAPI]

def LowRange (w : Window) (t : ℝ) : Prop :=
  0.0001 ≤ w.Rval t ∧ w.Rval t ≤ 0.102

variable (lo : Ev (LowRange w t))
include lo

lemma low_at : Ev (LowAt w.s w.B w.A (w.K^4) w.g w.Y (w.z t)) := by
  filter_upwards [lo, h.in_cone, h.good, h.Ppos, h.time, h.z_norm] with _ r q hw hp ht n
  refine hw.low _ (cone_trim q (inv_pos.mpr hp)) r.1 r.2 ?_ n
  change |w.x t 0| ≤ _
  rw [ht.1]; exact ht.2

lemma low_lower : Ev (w.B⁻¹ ≤ |w.Y (w.z t)|) := (h.low_at lo).mono fun q => q.lower

lemma low_cost : ‖fderiv ℝ w.Y (w.z t)‖ ≲ w.A := by
  ugrow [(h.low_at lo).mono fun q => q.cost]

lemma low_euler : w.lowEuler t ≲ w.stop⁻¹ := by
  have e : Ev (|w.lowEuler t| ≤ w.stop⁻¹) := (h.low_at lo).mono fun q => q.euler
  ugrow [e]

lemma low_upper : w.Y (w.z t) ≲ w.A := by
  have e := h.low_euler lo
  have s : 1 ≺ w.stop := by unfold Window.stop; ugrow [h.K, h.big, h.A]
  unfold Window.lowEuler Track.radialVec at e
  vgrow [e, h.low_cost lo, h.z_bound.1, s, h.A]

omit [BLTheory] [CurvatureAPI] lo in
lemma low_room : w.μ * w.B * w.A ≺ w.bar ∧
    (w.B * w.bar)^2 * w.B / w.stop ≺ w.bar := by
  unfold Window.bar Window.stop
  ugrow [h.A, h.big, h.K, h.mass]

lemma low_rate (hu : w.U t ≲ w.B * w.bar) :
    w.lowRate t ≺ w.bar * (w.U t)⁻¹ := by
  have room : (w.P t) * w.B * w.stop⁻¹ ≺ w.bar * (w.U t)⁻¹ := by
    ugrow [h.Psize, hu, h.upos, h.low_room.2]
  have de : w.P t * (fderiv ℝ w.Y (w.z t) (w.k t) -
      fderiv ℝ w.Y (w.z t) (flow w.g (w.z t))) ≺ w.bar * (w.U t)⁻¹ := by
    simp only [← map_sub]
    vgrow [h.gap_low, h.low_cost lo, h.low_room.1, h.upos, h.Psize]
  have dr : Ev (|fderiv ℝ w.Y (w.z t) (flow w.g (w.z t))| ≤ w.stop⁻¹) :=
    (h.low_at lo).mono fun q => q.drift
  unfold Window.lowRate
  ugrow [room, h.B, de, dr, h.low_euler lo, h.b_bound]

theorem fence_low : Ev (Fence w t w.low) := by
  have hn : Ev (w.Y (w.z t) ≠ 0) := by ugrow [h.B, h.low_lower lo]
  have e : Ev (∃ a, HasDerivAt w.low a t ∧ |a| = |w.lowRate t|) := by
    filter_upwards [h.Ppos, hn, h.cartesian.phase_deriv, h.z_norm, h.low_at lo] with _ p n d nz l
    exact w.low_deriv t p n d ((mag_cd nz).differentiableAt one_ne_zero) l.diff
  obtain ⟨a, e⟩ := ev_exists.mp e
  have le : w.U t ≲ w.B * w.low t := by
    unfold Window.low
    ugrow [h.B, h.low_lower lo, h.Psize]
  refine h.fence ?_ le ?_ (ev_and.mp e).1 (fun he => ?_)
  · unfold Window.low
    ugrow [h.Ppos, hn]
  · unfold Window.low
    ugrow [h.low_upper lo, h.Psize]
  · ugrow [h.bar, h.upos, (ev_and.mp e).2, h.low_rate lo (by ugrow [he, le])]

lemma low_transition :
    Ev (w.Rval t ≤ 0.0004 ∨ 0.099 ≤ w.Rval t →
      |w.low t / w.P t - 3 * w.Rval t| ≤ 0.0002) := by
  have q : Ev (Ax.srad (w.x t) ∈ Ioo 2.99999 3.00001) :=
    h.radius.mem (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [q, h.low_at lo, h.Ppos, h.loc, lo] with _ q l hp lc lo hp0
  have he : pPhi (w.z t) = -(pitch (w.c.phase t) * Ax.srad (w.x t)) := by
    have e := lc.phi
    change -_ / w.P t = _ * Ax.srad (w.x t) at e
    rw [Window.z, Track.tip, phi_trim, ← e, neg_div, neg_neg, div_eq_inv_mul]
  obtain ⟨lr, ru⟩ := lo
  have hh := abs_le.mp (lc.fine hp0)
  change _ ≤ w.Rval t - _ ∧ w.Rval t - _ ≤ _ at hh
  have pp : 0 < pitch (w.c.phase t) := by linarith only [lr, hh.2]
  have hT := l.transition (by
    change w.Rval t ≤ _ ∨ _ ≤ w.Rval t
    exact hp0.imp (fun h => h.trans (by norm_num)) (fun h => h.trans' (by norm_num)))
  rw [he, abs_neg, abs_of_pos (mul_pos pp (by linarith only [q.1])), abs_le] at hT
  rw [Window.low, abs_mul, abs_of_pos hp, mul_div_cancel_left₀ _ hp.ne', abs_le]
  constructor <;> linarith only [mul_lt_mul_of_pos_left q.1 pp, mul_lt_mul_of_pos_left q.2 pp,
    hh.1, hh.2, ru, hT.1, hT.2]

end Spot

/-! ### Splice -/

namespace Window
open Fence (meld)

def lowerPart (w : Window) : ℝ → ℝ :=
  meld max w.Rval 0.0001 0.0004 w.station w.low

def energy (w : Window) (high : ℝ → ℝ) : ℝ → ℝ :=
  meld min w.Rval 0.099 0.102 w.lowerPart high

def StationOK (w : Window) (t : ℝ) :=
  w.Rval t ≤ 0.0004 → Fence w t w.station ∧
    0.0006 < w.station t / w.P t ∧ w.station t / w.P t < 0.0009

def LowOK (w : Window) (t : ℝ) :=
  Spot.LowRange w t → Fence w t w.low ∧
    (w.Rval t ≤ 0.0004 ∨ 0.099 ≤ w.Rval t →
      |w.low t / w.P t - 3 * w.Rval t| ≤ 0.0002)

def HighOK (w : Window) (t : ℝ) (high : ℝ → ℝ) :=
  Fence w t high ∧ 0.299 < high t / w.P t ∧ high t / w.P t < 0.301

theorem combine {w : Window} {t : ℝ} {high : ℝ → ℝ}
    (hp : 0 < w.P t) (hc : ContinuousAt w.Rval t)
    (a : w.StationOK t) (b : w.LowOK t)
    (c : 0.099 ≤ w.Rval t → w.HighOK t high) :
    Fence w t (w.energy high) := by
  have part (q : w.Rval t ≤ 0.102) : Fence w t w.lowerPart := by
    refine Fence.paste hc (by norm_num) (fun p => (a p).1) (fun p => (b ⟨p, q⟩).1)
      Fence.sup ?_ ?_
    · intro e u v
      refine (v.eventually_lt u ((div_lt_div_iff_of_pos_right hp).mp ?_)).mono fun _ h =>
        max_eq_left h.le
      have p : w.Rval t ≤ 0.0004 := e.trans_le (by norm_num)
      linarith only [e, (a p).2.1, (abs_le.mp ((b ⟨e.ge, q⟩).2 (.inl p))).2]
    · intro e u v
      refine (u.eventually_lt v ((div_lt_div_iff_of_pos_right hp).mp ?_)).mono fun _ h =>
        max_eq_right h.le
      have p : 0.0001 ≤ w.Rval t := e.ge.trans' (by norm_num)
      linarith only [e, (a e.le).2.2, (abs_le.mp ((b ⟨p, q⟩).2 (.inl e.le))).1]
  have pe (p : 0.099 ≤ w.Rval t) (q : w.Rval t ≤ 0.102) :
      |w.lowerPart t / w.P t - 3 * w.Rval t| ≤ 0.0002 := by
    have l : 0.0001 ≤ w.Rval t := p.trans' (by norm_num)
    have r : 0.0004 < w.Rval t := lt_of_lt_of_le (by norm_num) p
    rw [lowerPart, meld, ite_eq_right l.not_gt, ite_eq_left r]
    exact (b ⟨l, q⟩).2 (.inr p)
  refine Fence.paste hc (by norm_num) part (fun p => (c p).1) Fence.inf ?_ ?_
  · intro e u v
    refine (u.eventually_lt v ((div_lt_div_iff_of_pos_right hp).mp ?_)).mono fun _ h =>
      min_eq_left h.le
    linarith only [e, (c e.ge).2.1, (abs_le.mp (pe e.ge (e.trans_le (by norm_num)))).2]
  · intro e u v
    refine (v.eventually_lt u ((div_lt_div_iff_of_pos_right hp).mp ?_)).mono fun _ h =>
      min_eq_right h.le
    have p : 0.099 ≤ w.Rval t := e.ge.trans' (by norm_num)
    linarith only [e, (c p).2.2, (abs_le.mp (pe p e.le)).1]

end Window

theorem Experiment.refute [BLTheory] [CurvatureAPI] {w : Hy Window} (h : Experiment w)
    (high : Hy (ℝ → ℝ)) (top : ∀ t : Hy ℝ, Spot w t → Ev (0.099 ≤ w.Rval t) →
      Ev (w.HighOK t high)) : False := by
  have wall : Ev (∀ t ∈ w.interval, Fence w t (w.energy high)) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    have s : Spot w t := ⟨h, ht⟩
    have a : Ev (w.StationOK t) :=
      ev_imp.mpr fun g => ev_and.mpr ⟨s.fence_station g, s.station_value⟩
    have b : Ev (w.LowOK t) :=
      ev_imp.mpr fun g => ev_and.mpr ⟨s.fence_low g, s.low_transition g⟩
    have c := ev_imp.mpr (top t s)
    filter_upwards [a, b, c, s.Ppos, s.cartesian.runs] with _ a b c p m
    have d : ContinuousAt w.x t := m.dx.continuousAt
    exact Window.combine p ((((continuous_rad.comp continuous_sp).continuousAt.comp d).sub
      continuousAt_const).div_const _) a b c
  have hs : Ev (2 * w.start < w.stop) := by ugrow [h.stop, h.span]
  apply ev_const.mp
  filter_upwards [h.good, h.ends, hs, wall] with _ g he hs hf using no_fence _ g he hs _ hf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Photon
