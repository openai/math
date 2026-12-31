module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNSeatDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.WaveFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorProjection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SO.SO
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigNRoundProof

/-!
# Vertex coordinates and their skies
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Matrix Bichar _root_.Filter
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
sb_fix_matrix

theorem rad_axis : rad axis = 1 := by
  rw [axis, rad_eq_one, dotProduct_single_one, Pi.single_eq_same]

theorem Vertex.Good.seat {g : Met} {v : Vertex} (h : Vertex.Good g v)
    (hs : Sliced (g v.x)) : Seat g v :=
  ⟨h.pos, h.pull, h.future, hs⟩

namespace Seat

variable {g : Met} {v : Vertex} (h : Seat g v)
include h

theorem congr {g' : Met} (e : g v.x = g' v.x) : Seat g' v :=
  ⟨h.pos, by rw [← e, h.pull], h.future, by rw [← e]; exact h.sliced⟩

theorem freeze : Seat (fun _ => g v.x) v := h.congr rfl

theorem good (hx : v.x ∈ Cyl.X) : Vertex.Good g v :=
  ⟨hx, h.pos, h.pull, h.future⟩

theorem det_ne : v.E.det ≠ 0 := det_ne_of_pull_eta h.pull

theorem time : (Cone.ofSlice (g v.x)).time (v.E.col 0) := by
  refine ⟨?_, h.future⟩
  rw [← pull_apply, h.pull, eta_zero]
  exact neg_neg_of_pos zero_lt_one

theorem cone : (Cone.ofSlice (g v.x)).pull v.E = Cone.minkowski 4 :=
  h.sliced.good.pull_minkowski h.pull h.time

theorem transpose_k (n : V 3) :
    v.Eᵀ *ᵥ v.k n = tx 1 (-n) := by
  rw [Vertex.k, mulVec_mulVec, ← transpose_mul, mat_inv_mul h.det_ne, transpose_one, one_mulVec]

end Seat

/-! ## Axial wave coordinates -/

private theorem split_dot {n : ℕ} (x y : V (n + 1)) :
    x ⬝ᵥ y = x 0 * y 0 + sp x ⬝ᵥ sp y := by
  rw [dotProduct, Fin.sum_univ_succ]; rfl

theorem axial_add (z w : V 4) : axial (z + w) = axial z + axial w := by
  rw [axial, axial, axial, Pi.add_apply, Pi.add_apply, sp_add, sp_add, add_sub_add_comm, tx_add]

theorem axial_smul (r : ℝ) (z : V 4) : axial (r • z) = r • axial z := by
  rw [axial, axial, Pi.smul_apply, Pi.smul_apply, sp_smul, sp_smul, ← smul_sub,
    smul_eq_mul, tx_smul]

theorem axial_first (z : V 4) : axial z 0 = tx 1 (-axis) ⬝ᵥ z := by
  rw [axial, split_dot, tx_zero, tx_zero, sp_tx, one_mul,
    neg_dotProduct, axis, single_one_dotProduct, ← sub_eq_add_neg]
  rfl

theorem null_of_axial {z : V 4} (hz : axial z = 0) : bil (eta 4) z z = 0 := by
  have ht : z 0 = sp z 0 :=
    sub_eq_zero.mp (show axial z 0 = 0 by rw [hz]; rfl)
  have hx : sp (sp z) = 0 := by
    change sp (axial z) = 0
    rw [hz, sp_zero]
  rw [bil_eta, split_dot, ht, hx, zero_dotProduct, add_zero, neg_add_cancel]

namespace Vertex

variable (v : Vertex)

theorem into_add (z w : V 4) : v.into (z + w) = v.into z + v.into w := by
  rw [into, into, into, mulVec_add, smul_add]

theorem into_smul (r : ℝ) (z : V 4) : v.into (r • z) = r • v.into z := by
  rw [into, into, mulVec_smul, smul_comm]

theorem into_phase (n : V 3) (z : V 4) :
    tx 1 (-n) ⬝ᵥ v.into z = v.L⁻¹ * (v.k n ⬝ᵥ z) := by
  rw [into, k, dotProduct_smul, transpose_mulVec_dot, smul_eq_mul]

theorem axialMat_mulVec (y : V 3) :
    v.axialMat *ᵥ y = axial (v.into (tx 0 y)) := by
  let A : V 3 →ₗ[ℝ] V 3 :=
    { toFun := fun y => axial (v.into (tx 0 y))
      map_add' := fun _ _ => by rw [← axial_add, ← into_add, ← tx_add, add_zero]
      map_smul' := fun _ _ => by
        rw [RingHom.id_apply, ← axial_smul, ← into_smul, ← tx_smul, mul_zero] }
  exact A.toMatrix'_mulVec y

theorem axialMat_first (y : V 3) :
    (v.axialMat *ᵥ y) 0 = v.L⁻¹ * (sp (v.k axis) ⬝ᵥ y) := by
  rw [axialMat_mulVec, axial_first, into_phase, split_dot, sp_tx, tx_zero, mul_zero, zero_add]

theorem axialMat_row : v.axialMat 0 = v.L⁻¹ • sp (v.k axis) := by
  funext j
  have := v.axialMat_first (Pi.single j 1)
  rw [mulVec_single_one, dotProduct_single_one] at this
  exact this

end Vertex

theorem Seat.axialMat_det_ne {g : Met} {v : Vertex} (h : Seat g v) :
    v.axialMat.det ≠ 0 := by
  rw [← mulVec_injective_iff_det_ne, mulVec_injective_iff]
  intro y hy
  rw [Vertex.axialMat_mulVec] at hy
  by_contra hne
  have hb := h.sliced.sliceIncl_posDef.bil_pos hne
  rw [bil_pull, sliceIncl_mulVec] at hb
  apply (null_of_axial hy).not_gt
  rw [Vertex.into, bil_smul_smul, ← h.pull, bil_pull, mulVec_inv_mulVec₀ h.det_ne]
  exact mul_pos (pow_pos (inv_pos.mpr h.pos) _) hb

/-! ## Turning the spatial frame -/

namespace Vertex

/-- Extend spatial transformation by identity on the time axis. -/
def block (R : Mat 3 3) : Mat 4 4 :=
  prependCol (Pi.single 0 1) (sliceIncl 3 * R)

theorem block_col_zero (R : Mat 3 3) : (block R).col 0 = Pi.single 0 1 :=
  prependCol_col_zero ..

theorem block_mulVec (R : Mat 3 3) (z : V 4) :
    block R *ᵥ z = tx (z 0) (R *ᵥ sp z) := by
  rw [block, prependCol_mulVec, ← tx_single_zero, ← mulVec_mulVec, sliceIncl_mulVec,
    ← tx_smul, ← tx_add, add_zero, mul_one, smul_zero, zero_add]

theorem transpose_block_mulVec (R : Mat 3 3) (z : V 4) :
    (block R)ᵀ *ᵥ z = tx (z 0) (Rᵀ *ᵥ sp z) := by
  rw [block, transpose_prependCol_mulVec, single_one_dotProduct, transpose_mul,
    ← mulVec_mulVec, sliceIncl_transpose_mulVec]

theorem block_one : block 1 = 1 :=
  ext_of_mulVec_single fun _ => by rw [block_mulVec, one_mulVec, tx_sp, one_mulVec]

theorem pull_block {R : Mat 3 3} (hr : Rᵀ * R = 1) :
    pull (eta 4) (block R) = eta 4 := by
  apply bil_ext
  intro x y
  rw [bil_pull, block_mulVec, block_mulVec, bil_eta_tx, bil_eta,
    ← dot_transpose_mulVec, mulVec_mulVec, hr, one_mulVec]

theorem contDiff_block {k : ℕ∞ω} : ContDiff ℝ k block :=
  contDiff_const.prependCol (contDiff_const.matrix_mul contDiff_id)

def turn (v : Vertex) (R : Mat 3 3) : Vertex :=
  { v with E := v.E * block R }

theorem turn_col (v : Vertex) (R : Mat 3 3) :
    (v.turn R).E.col 0 = v.E.col 0 := by
  change (v.E * block R).col 0 = _
  rw [mat_prod_col, block_col_zero, mulVec_single_one]

theorem freq_turn (v : Vertex) (R : Mat 3 3) (G : Mat 4 4) (p : V 3) :
    (v.turn R).freq G p = v.freq G p := by
  simp only [freq, turn, transpose_mul, ← mulVec_mulVec, transpose_block_mulVec, tx_zero]

theorem view_turn (v : Vertex) (R : Mat 3 3) (G : Mat 4 4) (p : V 3) :
    (v.turn R).view G p = Rᵀ *ᵥ v.view G p := by
  rw [view, freq_turn, view]
  dsimp only [turn]
  rw [transpose_mul, ← mulVec_mulVec, transpose_block_mulVec, sp_tx, mulVec_smul]

theorem turn_one (v : Vertex) : v.turn 1 = v := by
  rw [turn, block_one, mul_one]

end Vertex

theorem Seat.turn {g : Met} {v : Vertex} (h : Seat g v)
    {R : Mat 3 3} (hr : Rᵀ * R = 1) : Seat g (v.turn R) := by
  refine ⟨h.pos, ?_, ?_, h.sliced⟩
  · simp only [Vertex.turn, pull_mul, h.pull, Vertex.pull_block hr]
  · change 0 < (v.turn R).E.col 0 0
    rw [Vertex.turn_col]
    exact h.future

open Sphere in
theorem Vertex.exists_rotation {n m : V 3} (hn : rad n = 1) (hm : rad m = 1) :
    ∃ R : Mat 3 3, Rᵀ * R = 1 ∧ R.det = 1 ∧ R *ᵥ n = m := by
  obtain ⟨a, rfl⟩ := SO.exists_ang hn
  obtain ⟨b, rfl⟩ := SO.exists_ang hm
  exact ⟨(b * a⁻¹).1, SO.transpose_mul _, SO.det _, by rw [← SO.ang_mul, inv_mul_cancel_right]⟩

open Sphere in
theorem Vertex.track_rotation {n : V 3} (hn : rad n = 1) :
    ∃ R : V 3 → Mat 3 3, ContDiffAt ℝ ω R n ∧ R n = 1 ∧
      ∀ᶠ m in 𝓝 n, rad m = 1 → (R m)ᵀ * R m = 1 ∧ (R m).det = 1 ∧ R m *ᵥ n = m := by
  obtain ⟨a, rfl⟩ := SO.exists_ang hn
  have hd : 1 + a.ang ⬝ᵥ a.ang ≠ 0 := by rw [a.dot_ang]; norm_num
  refine ⟨fun m => (a * SO.r (a.proj m) * a⁻¹).1, ?_, ?_, ?_⟩
  · exact (contDiffAt_const.matrix_mul
      (SO.contDiff_r.comp_contDiffAt _ (a.contDiffAt_proj hd))).matrix_mul contDiffAt_const
  · dsimp only
    rw [← a.param_zero, SO.proj_param, SO.r_zero, mul_one, mul_inv_cancel]
    rfl
  · filter_upwards [(continuous_const.add (continuous_const.dotProduct
      continuous_id)).continuousAt.eventually_ne hd] with m hd hm
    exact ⟨SO.transpose_mul _, SO.det _, by
      rw [← SO.ang_mul, inv_mul_cancel_right]
      exact a.param_proj hm hd⟩

/-! ## Regularity of the coordinates -/

variable {m : ℕ∞ω}

theorem contDiff_axial : ContDiff ℝ m axial :=
  ((contDiff_apply _ _ 0).sub (contDiff_apply _ _ 1)).tx contDiff_sp.sp

theorem continuous_axial : Continuous axial := (contDiff_axial (m := 0)).continuous

namespace Vertex
section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {v : X → Vertex}

theorem contDiffAt_k {n : X → V 3} (he : ContDiffAt ℝ m (fun t => (v t).E) x)
    (hn : ContDiffAt ℝ m n x) (hd : (v x).E.det ≠ 0) :
    ContDiffAt ℝ m (fun t => (v t).k (n t)) x :=
  (he.matrix_inv hd).matrix_transpose.matrix_mulVec (contDiffAt_const.tx hn.neg)

theorem contDiffAt_into {z : X → V 4} (he : ContDiffAt ℝ m (fun t => (v t).E) x)
    (hl : ContDiffAt ℝ m (fun t => (v t).L) x) (hz : ContDiffAt ℝ m z x)
    (hd : (v x).E.det ≠ 0) (hp : (v x).L ≠ 0) :
    ContDiffAt ℝ m (fun t => (v t).into (z t)) x :=
  (hl.inv hp).smul ((he.matrix_inv hd).matrix_mulVec hz)

theorem contDiffAt_axialMat (he : ContDiffAt ℝ m (fun t => (v t).E) x)
    (hl : ContDiffAt ℝ m (fun t => (v t).L) x)
    (hd : (v x).E.det ≠ 0) (hp : (v x).L ≠ 0) :
    ContDiffAt ℝ m (fun t => (v t).axialMat) x :=
  contDiffAt_matrix.mpr fun i _ => contDiffAt_pi.mp (contDiff_axial.comp_contDiffAt _
    (contDiffAt_into he hl contDiffAt_const hd hp)) i

end Smooth

section Topology

variable {X : Type*} {l : Filter X} {v : Vertex} {w : X → Vertex}

theorem tendsto_x (h : Tendsto w l (𝓝 v)) : Tendsto (fun t => (w t).x) l (𝓝 v.x) :=
  (continuous_x.tendsto _).comp h

theorem tendsto_E (h : Tendsto w l (𝓝 v)) : Tendsto (fun t => (w t).E) l (𝓝 v.E) :=
  (continuous_E.tendsto _).comp h

theorem tendsto_L (h : Tendsto w l (𝓝 v)) : Tendsto (fun t => (w t).L) l (𝓝 v.L) :=
  (continuous_L.tendsto _).comp h

theorem tendsto_mk
    (hx : Tendsto (fun t => (w t).x) l (𝓝 v.x)) (he : Tendsto (fun t => (w t).E) l (𝓝 v.E))
    (hl : Tendsto (fun t => (w t).L) l (𝓝 v.L)) : Tendsto w l (𝓝 v) :=
  (continuous_mk.tendsto _).comp (hx.prodMk_nhds (he.prodMk_nhds hl))

theorem tendsto_k {n : X → V 3} {n₀ : V 3} (h : Tendsto w l (𝓝 v)) (hn : Tendsto n l (𝓝 n₀))
    (hd : v.E.det ≠ 0) :
    Tendsto (fun t => (w t).k (n t)) l (𝓝 (v.k n₀)) :=
  ((tendsto_E h).matrix_inv hd).matrix_transpose.matrix_mulVec
    (((continuous_const.tx continuous_id.neg).tendsto _).comp hn)

theorem tendsto_into {z : X → V 4} {z₀ : V 4} (h : Tendsto w l (𝓝 v)) (hz : Tendsto z l (𝓝 z₀))
    (hd : v.E.det ≠ 0) (hp : v.L ≠ 0) :
    Tendsto (fun t => (w t).into (z t)) l (𝓝 (v.into z₀)) :=
  ((tendsto_L h).inv₀ hp).smul (((tendsto_E h).matrix_inv hd).matrix_mulVec hz)

theorem tendsto_axialMat (h : Tendsto w l (𝓝 v)) (hd : v.E.det ≠ 0) (hp : v.L ≠ 0) :
    Tendsto (fun t => (w t).axialMat) l (𝓝 v.axialMat) :=
  tendsto_matrix.mpr fun i _ => tendsto_pi_nhds.mp
    ((continuous_axial.tendsto _).comp (tendsto_into h tendsto_const_nhds hd hp)) i

end Topology
end Vertex

/-! ## Passing to physical coordinates -/

section Physical

open Cyl

/-- In the inner part of the chamber; we only need this property of the point
(see `inside_frame`). -/
def InFront (u : V 4) : Prop :=
  ∀ z : V 4, frame .i u *ᵥ z = tx (z 0) (sp z - z 0 • sp u)

namespace InFront

variable {u : V 4} (h : InFront u)
include h

theorem first (z : V 4) : (frame .i u *ᵥ z) 0 = z 0 := by rw [h, tx_zero]

theorem vertical (y : V 3) : frame .i u *ᵥ tx 0 y = tx 0 y := by
  rw [h, tx_zero, sp_tx, zero_smul, sub_zero]

theorem incl : frame .i u * sliceIncl 3 = sliceIncl 3 :=
  ext_of_mulVec_single fun _ => by rw [← mulVec_mulVec, sliceIncl_mulVec, h.vertical]

theorem sp_transpose (k : V 4) : sp ((frame .i u)ᵀ *ᵥ k) = sp k := by
  rw [← sliceIncl_transpose_mulVec, mulVec_mulVec, ← transpose_mul, h.incl,
    sliceIncl_transpose_mulVec]

theorem sliced_iff (g : Fabric) : Sliced (gi g u) ↔ Sliced (met g (ofI u)) := by
  rw [sliced_iff_sliceMetric, sliced_iff_sliceMetric, gi, back, lorentz_pull_iff,
    and_iff_left (frame_det _ _), sliceMetric_pull, h.incl, pull_sliceIncl]

end InFront

namespace Vertex

variable (v : Vertex)

theorem phys_mem : v.phys.x ∈ X := place_ne .i v.x

theorem phys_pos_iff : 0 < v.phys.L ↔ 0 < v.L :=
  mul_pos_iff_of_pos_left (Real.exp_pos _)

theorem phys_pull (g : Fabric) :
    pull (met g v.phys.x) v.phys.E = pull (gi g v.x) v.E :=
  pull_mul ..

theorem phys_row (hf : InFront v.x) : v.phys.E 0 = v.E 0 := by
  funext j
  change (frame .i v.x * v.E).col j 0 = v.E.col j 0
  rw [mat_prod_col, hf.first]

theorem phys_k (n : V 3) :
    (frame .i v.x)ᵀ *ᵥ v.phys.k n = v.k n := by
  dsimp only [phys, k]
  rw [mulVec_mulVec, ← transpose_mul, Matrix.mul_inv_rev, Matrix.mul_assoc,
    mat_inv_mul (frame_det _ _), Matrix.mul_one]

theorem sp_phys_k (hf : InFront v.x) (n : V 3) : sp (v.phys.k n) = sp (v.k n) := by
  rw [← v.phys_k, hf.sp_transpose]

theorem phys_into (z : V 4) :
    v.phys.into (frame .i v.x *ᵥ z) = Real.exp (v.x 0) • v.into z := by
  dsimp only [phys, into]
  rw [mulVec_mulVec, Matrix.mul_inv_rev, Matrix.mul_assoc, mat_inv_mul (frame_det _ _),
    Matrix.mul_one, smul_smul, mul_inv, Real.exp_neg, inv_inv]

theorem phys_into_vertical (hf : InFront v.x) (y : V 3) :
    v.phys.into (tx 0 y) = Real.exp (v.x 0) • v.into (tx 0 y) := by
  rw [← v.phys_into, hf.vertical]

theorem continuous_phys : Continuous phys := by
  have h : Continuous (frame .i) :=
    ((continuous_const.mul (continuous_apply 0)).neg.rexp).smul
      (continuous_iff_continuousAt.mpr fun _ =>
        ((contDiff_place .i).contDiffAt.jacmat (r := 0) (by simp)).continuousAt)
  exact continuous_mk.comp ((contDiff_ofI.continuous.comp continuous_x).prodMk
    (((h.comp continuous_x).matrix_mul continuous_E).prodMk
      ((((continuous_apply _).comp continuous_x).neg.rexp).mul continuous_L)))

end Vertex

variable {g : Fabric} {v : Vertex}

theorem Seat.phys (h : Seat (gi g) v) (hf : InFront v.x) : Seat (met g) v.phys :=
  ⟨v.phys_pos_iff.mpr h.pos, by rw [Vertex.phys_pull, h.pull],
    by rw [v.phys_row hf]; exact h.future, (hf.sliced_iff g).mp h.sliced⟩

theorem seat_phys_iff (hf : InFront v.x) :
    Seat (met g) v.phys ↔ Seat (gi g) v :=
  ⟨fun h => ⟨v.phys_pos_iff.mp h.pos, by rw [← v.phys_pull, h.pull],
    by rw [← v.phys_row hf]; exact h.future, (hf.sliced_iff g).mpr h.sliced⟩,
    fun h => h.phys hf⟩

end Physical

/-! ## Sky and frequency -/

namespace Seat

variable {g : Met} {v : Vertex} (h : Seat g v) {p n : V 3}
include h

theorem waveFrame : WaveFrame (eta 4) (g v.x) v.E :=
  WaveFrame.of_eta h.sliced zero_lt_one (by rw [one_smul, h.pull]) h.future

theorem freq_eq (p : V 3) :
    v.freq (g v.x) p = rad (WaveFrame.back (g v.x) v.E p) := by
  rw [Vertex.freq, ← h.waveFrame.wav_back, WaveFrame.wav_eta, tx_zero]

theorem freq_pos (hp : p ≠ 0) : 0 < v.freq (g v.x) p := by
  rw [h.freq_eq]
  exact rad_pos_iff.mpr (h.waveFrame.back_ne hp)

theorem rad_view (hp : p ≠ 0) : rad (v.view (g v.x) p) = 1 := by
  rw [Vertex.view, rad_smul, abs_neg, abs_of_pos (inv_pos.mpr (h.freq_pos hp))]
  change _ * rad (WaveFrame.back _ _ _) = _
  rw [← h.freq_eq, inv_mul_cancel₀ (h.freq_pos hp).ne']

theorem transpose_wav (hp : p ≠ 0) :
    v.Eᵀ *ᵥ wav (g v.x) p = v.freq (g v.x) p • tx 1 (-v.view (g v.x) p) := by
  rw [← tx_smul, mul_one, Vertex.view, neg_smul, neg_neg,
    smul_inv_smul₀ (h.freq_pos hp).ne', Vertex.freq, tx_sp]

theorem k_view (hp : p ≠ 0) :
    v.freq (g v.x) p • v.k (v.view (g v.x) p) = wav (g v.x) p := by
  rw [Vertex.k, ← mulVec_smul, ← h.transpose_wav hp, mulVec_mulVec, ← transpose_mul,
    mat_mul_inv h.det_ne, transpose_one, one_mulVec]

theorem sp_k_view (hp : p ≠ 0) :
    v.freq (g v.x) p • sp (v.k (v.view (g v.x) p)) = p := by
  rw [← sp_smul, h.k_view hp, sp_wav]

theorem k_wav (hn : rad n = 1) : Wav (g v.x) (v.k n) := by
  have hn' : -n ≠ 0 := rad_pos_iff.mp (by rw [rad_neg, hn]; exact zero_lt_one)
  have := h.waveFrame.map (wav_spec h.waveFrame.source hn')
  rwa [WaveFrame.wav_eta, rad_neg, hn] at this

theorem sp_k_ne (hn : rad n = 1) : sp (v.k n) ≠ 0 :=
  (h.k_wav hn).sp_ne h.sliced

theorem wav_k (hn : rad n = 1) : wav (g v.x) (sp (v.k n)) = v.k n :=
  ((h.k_wav hn).eq h.sliced).symm

theorem freq_k (hn : rad n = 1) : v.freq (g v.x) (sp (v.k n)) = 1 := by
  rw [Vertex.freq, h.wav_k hn, h.transpose_k, tx_zero]

theorem view_k (hn : rad n = 1) : v.view (g v.x) (sp (v.k n)) = n := by
  rw [Vertex.view, h.freq_k hn, h.wav_k hn, h.transpose_k, sp_tx, inv_one, neg_smul,
    one_smul, neg_neg]

theorem raise_k (n : V 3) :
    (g v.x)⁻¹ *ᵥ v.k n = -(v.E *ᵥ tx 1 n) := by
  have he : eta 4 *ᵥ tx 1 (-n) = -tx 1 n := by
    funext i
    rw [eta_mulVec_apply, Pi.neg_apply]
    cases i using Fin.cases
    · rw [ite_eq_left rfl, tx_zero, tx_zero]
    · rw [ite_eq_right (Fin.succ_ne_zero _), tx_succ, tx_succ]; rfl
  rw [Vertex.k, h.waveFrame.raise_cov (c := 1) (by rw [one_smul, h.pull]),
    inv_eta, he, inv_one, one_smul, mulVec_neg]

end Seat

namespace Vertex

theorem freq_smul (v : Vertex) (G : Mat 4 4) (p : V 3) {r : ℝ} (hr : 0 ≤ r) :
    v.freq G (r • p) = r * v.freq G p := by
  rw [freq, wav_smul _ _ hr, mulVec_smul]
  rfl

theorem view_smul (v : Vertex) (G : Mat 4 4) (p : V 3) {r : ℝ} (hr : 0 < r) :
    v.view G (r • p) = v.view G p := by
  rw [view, view, freq_smul _ _ _ hr.le, wav_smul _ _ hr.le, mulVec_smul, sp_smul, smul_smul,
    neg_mul, _root_.mul_inv_rev, _root_.mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

end Vertex

theorem Seat.freq_view_iff {g : Met} {v : Vertex} (h : Seat g v)
    {p n : V 3} (hn : rad n = 1) {r : ℝ} (hr : 0 < r) :
    v.freq (g v.x) p = r ∧ v.view (g v.x) p = n ↔ p = r • sp (v.k n) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    have hp : p ≠ 0 := by
      rintro rfl
      rw [Vertex.freq, wav_zero, mulVec_zero] at hr
      exact lt_irrefl _ hr
    exact (h.sp_k_view hp).symm
  · rintro rfl
    rw [Vertex.freq_smul _ _ _ hr.le, Vertex.view_smul _ _ _ hr,
      h.freq_k hn, h.view_k hn, mul_one]
    exact ⟨rfl, rfl⟩

theorem Seat.view_eq_iff {g : Met} {v : Vertex} (h : Seat g v)
    {p n : V 3} (hn : rad n = 1) :
    v.view (g v.x) p = n ↔ ∃ r : ℝ, 0 < r ∧ p = r • sp (v.k n) := by
  constructor
  · rintro rfl
    have hp : p ≠ 0 := by
      rintro rfl
      rw [Vertex.view, wav_zero, mulVec_zero, sp_zero, smul_zero, rad_zero] at hn
      exact zero_ne_one hn
    exact ⟨_, h.freq_pos hp, (h.sp_k_view hp).symm⟩
  · rintro ⟨_, hr, e⟩
    exact ((h.freq_view_iff hn hr).mpr e).2

namespace Vertex

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
  {v : X → Vertex} {g : X → Mat 4 4} {p : X → V 3}

theorem contDiffAt_freq (he : ContDiffAt ℝ m (fun t => (v t).E) x)
    (hg : ContDiffAt ℝ m g x) (hp : ContDiffAt ℝ m p x)
    (hs : Sliced (g x)) (hne : p x ≠ 0) :
    ContDiffAt ℝ m (fun t => (v t).freq (g t) (p t)) x :=
  contDiffAt_pi.mp (he.matrix_transpose.matrix_mulVec (WaveFrame.cd_wave hg hp hs hne)) 0

theorem contDiffAt_view (he : ContDiffAt ℝ m (fun t => (v t).E) x)
    (hg : ContDiffAt ℝ m g x) (hp : ContDiffAt ℝ m p x)
    (hv : Seat (fun _ => g x) (v x)) (hne : p x ≠ 0) :
    ContDiffAt ℝ m (fun t => (v t).view (g t) (p t)) x :=
  ((contDiffAt_freq he hg hp hv.sliced hne).inv (hv.freq_pos hne).ne').neg.smul
    (he.matrix_transpose.matrix_mulVec (WaveFrame.cd_wave hg hp hv.sliced hne)).sp

end Smooth

section Topology

variable {X : Type*} {l : Filter X} {v : Vertex} {G : Mat 4 4} {q : V 3}
  {w : X → Vertex} {g : X → Mat 4 4} {p : X → V 3}

private theorem tendsto_wave (h : Tendsto w l (𝓝 v)) (hg : Tendsto g l (𝓝 G))
    (hp : Tendsto p l (𝓝 q)) (hs : Sliced G) (hq : q ≠ 0) :
    Tendsto (fun t => (w t).Eᵀ *ᵥ wav (g t) (p t)) l (𝓝 (v.Eᵀ *ᵥ wav G q)) := by
  have hw : ContinuousAt (fun x : Mat 4 4 × V 3 => wav x.1 x.2) (G, q) :=
    (cd_wav (n := 0) hs hq).continuousAt
  have := hw.tendsto.comp (hg.prodMk_nhds hp)
  exact (tendsto_E h).matrix_transpose.matrix_mulVec this

theorem tendsto_freq (h : Tendsto w l (𝓝 v)) (hg : Tendsto g l (𝓝 G))
    (hp : Tendsto p l (𝓝 q)) (hs : Sliced G) (hq : q ≠ 0) :
    Tendsto (fun t => (w t).freq (g t) (p t)) l (𝓝 (v.freq G q)) :=
  tendsto_pi_nhds.mp (tendsto_wave h hg hp hs hq) 0

theorem tendsto_view (h : Tendsto w l (𝓝 v)) (hg : Tendsto g l (𝓝 G))
    (hp : Tendsto p l (𝓝 q)) (hv : Seat (fun _ => G) v) (hq : q ≠ 0) :
    Tendsto (fun t => (w t).view (g t) (p t)) l (𝓝 (v.view G q)) :=
  ((tendsto_freq h hg hp hv.sliced hq).inv₀ (hv.freq_pos hq).ne').neg.smul
    ((continuous_sp.tendsto _).comp (tendsto_wave h hg hp hv.sliced hq))

end Topology
end Vertex

/-! ## Choosing vertices -/

theorem exists_seat {g : Met} {x : V 4} (hs : Sliced (g x)) {r : ℝ} (hr : 0 < r) :
    ∃ v : Vertex, Seat g v ∧ v.x = x ∧ v.L = r := by
  obtain ⟨u, hu, he⟩ := hs.good.exists_time_unit
  obtain ⟨E, _, hE, rfl⟩ := hs.good.exists_minkowski_unit hu he
  exact ⟨⟨x, E, r⟩, ⟨hr, congrArg Cone.g hE, hu.2, hs⟩, rfl, rfl⟩

theorem Vertex.view_turn_eq {v : Vertex} {G : Mat 4 4} {p n : V 3} {R : Mat 3 3}
    (hr : Rᵀ * R = 1) (he : R *ᵥ n = v.view G p) :
    (v.turn R).view G p = n := by
  rw [view_turn, ← he, mulVec_mulVec, hr, one_mulVec]

theorem exists_seat_view {g : Met} {x : V 4} (hs : Sliced (g x)) {r : ℝ} (hr : 0 < r)
    {p n : V 3} (hp : p ≠ 0) (hn : rad n = 1) :
    ∃ v : Vertex, Seat g v ∧ v.x = x ∧ v.L = r ∧ v.view (g v.x) p = n := by
  obtain ⟨v, hv, rfl, rfl⟩ := exists_seat hs hr
  obtain ⟨R, hR, _, he⟩ := Vertex.exists_rotation hn (hv.rad_view hp)
  exact ⟨v.turn R, hv.turn hR, rfl, rfl, Vertex.view_turn_eq hR he⟩

theorem Seat.track_any {g : Met} {v : Vertex} (h : Seat g v) :
    ∃ F : Mat 4 4 → Mat 4 4, F (g v.x) = v.E ∧ ContDiffAt ℝ ω F (g v.x) ∧
      ∀ᶠ G in 𝓝 (g v.x), Sliced G → Seat (fun _ => G) { v with E := F G } := by
  let F : Mat 4 4 → Mat 4 4 := fun G => lorOrtho G v.E
  have ht : bil (g v.x) (v.E.col 0) (v.E.col 0) < 0 := h.time.1
  have he : F (g v.x) = v.E := lorOrtho_eq h.pull
  have hd : ContDiffAt ℝ ω F (g v.x) :=
    (contDiffAt_lorOrtho h.sliced.toLorentz h.det_ne ht).comp (f := fun G => (G, v.E)) _
      (contDiffAt_id.prodMk contDiffAt_const)
  have h1 := (continuousAt_id.bil continuousAt_const continuousAt_const).eventually_lt
    continuousAt_const ht
  have h2 : ∀ᶠ G in 𝓝 (g v.x), 0 < F G 0 0 :=
    continuousAt_const.eventually_lt (hd.continuousAt.matrix_elem 0 0) (by rw [he]; exact h.future)
  refine ⟨F, he, hd, ?_⟩
  filter_upwards [h1, h2] with G ht' hf hs
  exact ⟨h.pos, pull_lorOrtho hs.toLorentz h.det_ne ht', hf, hs⟩

/-- Follow a moving wave covector by a local analytic choice of adapted tetrad. -/
theorem Seat.track {g : Met} {v : Vertex} (h : Seat g v) {n p : V 3}
    (hn : rad n = 1) (halign : ∃ r : ℝ, 0 < r ∧ p = r • sp (v.k n)) :
    ∃ F : Mat 4 4 × V 3 → Mat 4 4, F (g v.x, p) = v.E ∧
      ContDiffAt ℝ ω F (g v.x, p) ∧
      ∀ᶠ z in 𝓝 (g v.x, p), Sliced z.1 →
        let w := { v with E := F z }
        Seat (fun _ => z.1) w ∧ ∃ r : ℝ, 0 < r ∧ z.2 = r • sp (w.k n) := by
  have hp : p ≠ 0 := by
    obtain ⟨r, hr, rfl⟩ := halign
    exact smul_ne_zero hr.ne' (h.sp_k_ne hn)
  obtain ⟨A, hA, dA, sA⟩ := h.track_any
  let z₀ := (g v.x, p)
  let u := fun z : Mat 4 4 × V 3 => { v with E := A z.1 }
  have hu : u z₀ = v := by simp only [u, z₀, hA]
  have du : ContDiffAt ℝ ω (fun z => (u z).E) z₀ :=
    dA.comp (f := Prod.fst) z₀ contDiffAt_fst
  let b := fun z => (u z).view z.1 z.2
  have hb : b z₀ = n := by
    dsimp only [b]
    rw [hu]
    exact (h.view_eq_iff hn).mpr halign
  have db : ContDiffAt ℝ ω b z₀ :=
    Vertex.contDiffAt_view du contDiffAt_fst contDiffAt_snd (by rw [hu]; exact h.freeze) hp
  obtain ⟨R, dR, hR, sR⟩ := Vertex.track_rotation hn
  rw [← hb] at dR sR
  refine ⟨fun z => ((u z).turn (R (b z))).E, ?_,
    du.matrix_mul (Vertex.contDiff_block.comp_contDiffAt _ (dR.comp _ db)), ?_⟩
  · change ((u z₀).turn (R (b z₀))).E = _
    rw [hb, hR, Vertex.turn_one, hu]
  · filter_upwards [((continuous_fst.tendsto z₀).eventually sA),
      (db.continuousAt.tendsto.eventually sR), continuousAt_snd.eventually_ne hp]
      with z sA' sR' hne hs
    have s : Seat (fun _ => z.1) (u z) := sA' hs
    obtain ⟨ho, _, he⟩ := sR' (s.rad_view hne)
    rw [hb] at he
    exact ⟨s.turn ho, ((s.turn ho).view_eq_iff hn).mp (Vertex.view_turn_eq ho he)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig
