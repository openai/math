module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathWayData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight.PathFlightSign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.PreAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Way safety

Low geometric conditions around all the packet origins, applicable also
to the rougher (pre-smoothing) geometry. Includes room for the simple
backwards sweeps of PRS III.H: from a collar of the box we can run all
backward rays into the outer shell, staying clear of the core boxes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Stab.Port
open scoped Matrix ContDiff

variable (W : Way)

/-- Collar of a listening box in zoom coordinates. -/
def boxLip : Set (V 4) :=
  {X | X 0 ∈ Icc (-0.91 * L) (-0.39 * L) ∧ ‖sp X‖ ≤ 21 * L} ∪
  {X | |X 0| ≤ 3.1 * L ∧ ‖sp X‖ ∈ Icc (9 * L) (21 * L)}

def boxEdge (i : UnitID) : Set (V 4) := W.blow i '' boxLip

def boxPath (i : UnitID) : Set (V 4) :=
  {x | rad (sp x) < 0.1375 ∧ i.age (x 0) < 0.8 ∧
    ∀ j, W.has j → j.origin = i.origin → 0.37 * L < ‖W.zoom j x‖}

def boxExit : Set (V 4) := {x | 0.133 < rad (sp x)}

/-- Periodicity of the packet data. -/
structure Clockwork : Prop where
  has_echo (i) (z : ℤ) : W.has (i.shift (z * W.ticks)) ↔ W.has i
  node_echo {i} : W.has i → ∀ z : ℤ,
    W.node (i.shift (z * W.ticks)) = (W.node i).shift (Cyl.shift (z * W.ticks))
  w_echo {i} : W.has i → ∀ z : ℤ, W.w (i.shift (z * W.ticks)) = W.w i

/-- Metric, timing, and zoom frame properties. -/
structure Sound : Prop extends W.Clockwork where
  ticks_two : 2 ≤ W.ticks
  finite : {i | W.has i ∧ i.Home W.ticks}.Finite
  course : Course 0 W.ticks W.g
  echo : Cyl.Echo W.ticks W.g
  cart : Cyl.Good W.g
  met_shift (b x) (z : ℤ) :
    W.met b (x + tx (Cyl.shift (z * W.ticks)) 0) = W.met b x
  sliced (b) {x} : rad (sp x) ≤ 0.14 → Sliced (W.met b x)
  basis_ortho {i} : W.has i → pull (W.met i.origin (W.event i)) (W.basis i) = eta 4
  basis_det {i} : W.has i → (W.basis i).det ≠ 0
  basis_pos {i} : W.has i → 0 < W.basis i 0 0
  w_pos {i} : W.has i → 0 < W.w i
  w_small {i} : W.has i → W.w i < tw
  span_small {i} : W.has i → W.span i < 0.001
  time_slot {i} : W.has i → ∀ t, |W.zoomTime i t| ≤ 2 →
    i.age t ∈ Ioo 0.11 (Real.log 2 - 0.11)
  separated {i j} : W.has i → W.has j → i.origin = j.origin →
    ∀ t, |W.zoomTime i t| ≤ 2 → |W.zoomTime j t| ≤ 2 → i = j
  near {i} : W.has i → ∀ x, ‖W.zoom i x‖ ≤ 2 → rad (sp x) < 0.10

structure Safe : Prop extends W.Sound where
  sweep {i} : W.has i →
    Shard.Sweep (W.met i.origin) (W.boxPath i) boxExit (W.boxEdge i)
  boxPath_open {i} : W.has i → IsOpen (W.boxPath i)
  edge_subset {i} : W.has i → W.boxEdge i ⊆ W.boxPath i

/-! ## Elementary lemmas -/

lemma open_boxExit : IsOpen boxExit :=
  isOpen_lt continuous_const (continuous_rad.comp continuous_sp)

lemma event_time (i) : W.event i 0 = W.time i := rfl

@[simp] lemma blow_zero (i) : W.blow i 0 = W.event i := by simp [blow]

@[simp] lemma zoom_event (i) : W.zoom i (W.event i) = 0 := by simp [zoom]

@[simp] lemma zoomTime_time (i) : W.zoomTime i (W.time i) = 0 := by simp [zoomTime]

@[simp] lemma blowTime_zero (i) : W.blowTime i 0 = W.time i := by simp [blowTime]

lemma cd_blow (i) : ContDiff ℝ ∞ (W.blow i) :=
  contDiff_const.add ((mulVecB (W.basis i)).contDiff.const_smul (W.ζ i))

lemma cd_zoom (i) : ContDiff ℝ ∞ (W.zoom i) :=
  ((mulVecB (W.basis i)⁻¹).contDiff.comp (contDiff_id.sub contDiff_const)).const_smul (W.ζ i)⁻¹

lemma jacmat_blow (i) (X) : jacmat (W.blow i) X = W.ζ i • W.basis i := by
  have h : HasFDerivAt (W.blow i) (W.ζ i • mulVecB (W.basis i)) X :=
    ((mulVecB (W.basis i)).hasFDerivAt.const_smul (W.ζ i)).const_add (W.event i)
  apply Matrix.ext_of_mulVec_single
  intro a
  rw [jacmat_mulVec, Matrix.smul_mulVec, h.fderiv]
  rfl

lemma jacmat_zoom (i) (x) : jacmat (W.zoom i) x = (W.ζ i)⁻¹ • (W.basis i)⁻¹ := by
  let S := mulVecB (W.basis i)⁻¹
  have h : HasFDerivAt (W.zoom i) ((W.ζ i)⁻¹ • S) x :=
    (S.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (W.event i))).const_smul (W.ζ i)⁻¹
  apply Matrix.ext_of_mulVec_single
  intro a
  rw [jacmat_mulVec, Matrix.smul_mulVec, h.fderiv]
  rfl

lemma boxLip_compact : IsCompact boxLip := by
  have c := continuous_apply (0 : Fin 4) (A := fun _ => ℝ)
  refine (isCompact_closedBall (0 : V 4) (21 * L)).of_isClosed_subset ?_ ?_
  · exact ((isClosed_Icc.preimage c).inter (isClosed_le continuous_sp.norm continuous_const)).union
      ((isClosed_le c.abs continuous_const).inter (isClosed_Icc.preimage continuous_sp.norm))
  intro X h
  rw [Metric.mem_closedBall, dist_zero_right, ← tx_sp X, norm_tx, Real.norm_eq_abs, max_le_iff]
  rcases h with ⟨⟨l, r⟩, b⟩ | ⟨a, -, b⟩
  · exact ⟨abs_le.mpr ⟨by linarith only [l, L_pos], by linarith only [r, L_pos]⟩, b⟩
  · exact ⟨a.trans (by linarith only [L_pos]), b⟩

lemma boxEdge_compact (i) : IsCompact (W.boxEdge i) :=
  boxLip_compact.image (W.cd_blow i).continuous

namespace Sound

variable {W} (G : W.Sound) {i : UnitID}
include G

lemma ζ_pos (hi : W.has i) : 0 < W.ζ i := pow_pos (G.w_pos hi) _

lemma span_pos (hi : W.has i) : 0 < W.span i := mul_pos (G.ζ_pos hi) (G.basis_pos hi)

lemma zoom_blow (hi : W.has i) (X) : W.zoom i (W.blow i X) = X := by
  rw [zoom, blow, add_sub_cancel_left, Matrix.mulVec_smul, inv_smul_smul₀ (G.ζ_pos hi).ne',
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (G.basis_det hi)),
    Matrix.one_mulVec]

lemma blow_zoom (hi : W.has i) (x) : W.blow i (W.zoom i x) = x := by
  rw [blow, zoom, Matrix.mulVec_smul, smul_inv_smul₀ (G.ζ_pos hi).ne',
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (G.basis_det hi)),
    Matrix.one_mulVec, add_sub_cancel]

lemma zoom_blowTime (hi : W.has i) (t) : W.zoomTime i (W.blowTime i t) = t := by
  rw [zoomTime, blowTime, add_sub_cancel_left, mul_div_cancel_left₀ _ (G.span_pos hi).ne']

lemma blow_zoomTime (hi : W.has i) (t) : W.blowTime i (W.zoomTime i t) = t := by
  rw [blowTime, zoomTime, mul_div_cancel₀ _ (G.span_pos hi).ne', add_sub_cancel]

lemma zoom_time (hi : W.has i) (x) : W.zoom i x 0 = W.zoomTime i (x 0) := by
  rw [← G.blow_zoom hi x, W.blow_time, G.zoom_blow hi, G.zoom_blowTime hi]

lemma zoomTime_mono (hi : W.has i) : StrictMono (W.zoomTime i) :=
  fun _ _ h => div_lt_div_of_pos_right (sub_lt_sub_right h _) (G.span_pos hi)

lemma blowTime_mono (hi : W.has i) : StrictMono (W.blowTime i) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (G.span_pos hi)) _

lemma blow_mem_tile_iff (hi : W.has i) (X) : W.blow i X ∈ W.tile i ↔ ‖X‖ ≤ 1 := by
  show ‖W.zoom i (W.blow i X)‖ ≤ 1 ↔ _
  rw [G.zoom_blow hi]

lemma tile_compact (hi : W.has i) : IsCompact (W.tile i) := by
  have he : W.tile i = W.blow i '' Metric.closedBall 0 1 := by
    ext x
    constructor
    · intro hx
      refine ⟨W.zoom i x, ?_, G.blow_zoom hi x⟩
      rwa [Metric.mem_closedBall, dist_zero_right]
    · rintro ⟨X, hX, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hX
      exact (G.blow_mem_tile_iff hi _).mpr hX
  rw [he]
  exact (isCompact_closedBall ..).image (W.cd_blow i).continuous

lemma tile_time (hi : W.has i) {x} (hx : x ∈ W.tile i) : |W.zoomTime i (x 0)| ≤ 1 := by
  rw [← G.zoom_time hi, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans hx

lemma tile_slot (hi : W.has i) {x} (hx : x ∈ W.tile i) :
    i.age (x 0) ∈ Ioo 0.11 (Real.log 2 - 0.11) :=
  G.time_slot hi _ ((G.tile_time hi hx).trans (by norm_num))

lemma centered : W.Centered 0.10 :=
  fun _ hi _ hx => G.near hi _ (le_trans hx (by norm_num))

lemma tile_field (hi : W.has i) : W.tile i ⊆ field :=
  fun _ hx => (G.centered _ hi _ hx).trans (by norm_num)

lemma tile_unique (hi : W.has i) {j} (hj : W.has j) (he : i.origin = j.origin)
    {x} (hx : x ∈ W.tile i) (hx' : x ∈ W.tile j) : i = j :=
  G.separated hi hj he _ ((G.tile_time hi hx).trans (by norm_num))
    ((G.tile_time hj hx').trans (by norm_num))

end Sound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way
