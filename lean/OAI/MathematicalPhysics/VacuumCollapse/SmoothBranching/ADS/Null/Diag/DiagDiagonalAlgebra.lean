module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.DiagDiagonalLeg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIDiagOptics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.DiagDiagonalPairing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieBeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolPencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIBlocks

/-!
# Algebra of the ray diagonal

This file proves the exact identities of the root-line readings in ADS
Xray for both cubic and tie. We apply them with the pairing rule.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra Micro RM Years Front Action Matrix
open scoped Matrix.Norms.Elementwise ComplexConjugate Topology
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

/-! ## Gram and root-line contractions -/

private theorem root_ne {g : Mat 4 4} {s : Sense} {u : V 3} (hu : u ≠ 0) :
    rootCov g s u ≠ 0 := by
  intro h
  apply hu
  rw [← WGeo.Ray.space_rootCov g s u, h]
  rfl

section Fiber

variable [StagePt] [KitSym] [TieSym]

structure Fiber (y : ESU) : Prop where
  tie : TieFiber (bothSolder pump y)
  reverse {ζ : V 4} (hz : ζ ≠ 0) :
    stageSym symU y (-ζ) = barFiber (stageSym symU y ζ)
  rotate {ζ : V 4} (hz : ζ ≠ 0) :
    let R := Reflection.rot4 y.2
    stageSym symV y ζ * viaWaveMat .wall y.2 =
      viaStateMat .wall y.2 *
        symV (Reflection.wall.space y.2)
          (R * bothSolder pump y * Rᵀ) (R *ᵥ ζ)

variable {y : ESU} {s : Sense} {u : V 3}

theorem Fiber.gram (h : Fiber y) (s : Sense) (hu : u ≠ 0)
    (v w : Arr WaveIx) :
    let ζ := rootCov (solderMetric (bothSolder pump y)) s u
    (stageSym rayGram y ζ *ᵥ (stageSym symU y ζ *ᵥ v)) ⬝ᵥ
      (stageSym symU y (-ζ) *ᵥ w) =
    (rad u / 2) • ((singleTT s u *ᵥ v) ⬝ᵥ opposite w) := by
  intro ζ
  have hz : ζ ≠ 0 := root_ne hu
  rw [h.reverse hz, reverse_mul, mulVec_mulVec, mulVec_mulVec]
  unfold stageSym
  rw [h.tie.gram_root y.2 s hu, smul_mulVec, smul_dotProduct]

end Fiber

theorem ev_fiber [Request] [Design] [Scene] [Stage] [KitSym] [TieSym]
    [KitSymOK] [TieSymOK] (hne : ∀ y : Hy ESU, ‖bothSolder pump y - 1‖ ≺ 1) :
    Ev (∀ y, Fiber y) := by
  apply ev_forall.mpr
  intro y
  have h : Near (𝓝 1) (bothSolder pump y) :=
    near_nhds_iff.mpr (by simp only [dist_eq_norm]; exact hne y)
  filter_upwards [TieSymOK.fiber (hne y), h.ev KitSymOK.u_equiv, h.ev KitSymOK.v_equiv] with
    _ ht hu hv
  exact ⟨ht, fun hz => (hu _ _ hz).1, fun hz => (hv _ _ hz).2 _⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem realize_conn [Period] [RawKit] (x : RawField) (y : ESU) (i : Ix.a) :
    realizePhase x y (.inl i) = toFn (projectConn x) y i := by
  simp only [realizePhase, toFn, Modes.fn_def]
  refine congrArg (fun f => cylWaves.fn₀ f y) ?_
  funext j
  rw [pr_apply, pr_apply, MatOp.ap_eq, MatOp.ap_eq]
  rfl

/-! ## The cubic leg

The leading term of the (three times) cubic has the low slot
in the connection position. We use a matrix multiplier, so the
instructions for reading the field apply this matrix after the
phase projection with band cutoff. On the opposite letters, by
the opposition formula at exact roots, we pick up exactly
the ray current on the low slot.
-/

section Leg

def legCell (q : S3) (e : Mat 4 4) (x : Arr Ix.a) : Matrix Ix.Phase Ix.Phase ℂ :=
  ∑ i, x i • Matrix.of (triCell q e i)

theorem dot_legCell (q : S3) (e : Mat 4 4) (x : Arr Ix.a) (u v : Arr Ix.Phase) :
    v ⬝ᵥ (legCell q e x *ᵥ u) =
      ∑ i, x i * (v ⬝ᵥ (Matrix.of (triCell q e i) *ᵥ u)) := by
  simp only [legCell, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]

variable [StagePt] [KitSym] [TieSym]

theorem Fiber.leg [Pencil.API] {y : ESU} (h : Fiber y) (s : Sense) {u : V 3} (hu : u ≠ 0)
    (x : Arr Ix.a) (v w : Arr WaveIx) :
    let e := bothSolder pump y
    let ζ := rootCov (solderMetric e) s u
    let U := stageSym symU y
    let P := Pencil.main y.2
    let j := jLow e (rootRay (solderMetric e) s u)
    (legCell y.2 e x *ᵥ (P *ᵥ (U ζ *ᵥ v))) ⬝ᵥ (P *ᵥ (U (-ζ) *ᵥ w)) =
      (x ⬝ᵥ j) * ((rad u / 2) • ((singleTT s u *ᵥ v) ⬝ᵥ opposite w)) * 2 := by
  dsimp only [stageSym]
  rw [dotProduct_comm, dot_legCell, triSum_eq_legTest,
    h.tie.opposition y.2 s hu x w v,
    dotProduct_comm (_ *ᵥ w), ← h.gram s hu]
  rfl

variable [Request] [Design] [Moment] [Horizon] [RawKit]

/-- Half factor included as in `cube`. -/
def legOp (e : Event) (x : RawField) (y : ESU) : Matrix Ix.Phase Ix.Phase ℂ :=
  (e.weight y * smoothSign e.k y / 2) •
    legCell y.2 (bothSolder pump y) (toFn (projectConn x) y)

omit [KitSym] [TieSym] in
theorem legOp_eq [RawBasic] (e : Event) (x : RawField) (y : ESU)
    (w v : Arr Ix.Phase) :
    (legOp e x y *ᵥ w) ⬝ᵥ v =
      (e.weight y * trimming true e.k y) • (triAt y (realizePhase x y) w v / 2) := by
  rw [dotProduct_comm, legOp, smul_mulVec, dotProduct_smul, dot_legCell, triAt]
  simp only [mulVec, dotProduct, of_apply, Finset.sum_div, Finset.smul_sum, Finset.mul_sum]

  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [RawBasic.tri_comm, RawBasic.triCoeff_eq, realize_conn]
  rw [show smoothSign e.k y = sideSign y * trimming true e.k y from rfl,
      Complex.real_smul, Complex.real_smul]
  push_cast
  ring

def legCut (p : ℝ) : FSym RawIx Ix.Phase :=
  fun y ζ => emptySym symPhase0 y ζ * cutSym p y ζ

def legSide (p : ℝ) := Instruction.start (legCut p)

def legHead (e : Event) (x : RawField) (p : ℝ) : Instruction Ix.Phase :=
  (legSide p).thenMul (fun y _ => legOp e x y)

variable [Primitive] [KitPencil]

omit [TieSym] [Request] [Design] [Moment] [Horizon] [RawKit] in
private theorem legSide_eq (p : ℝ) (y : ESU) (ζ : V 4) (v : Arr WaveIx) :
    legSide p y ζ v = cutMask p ζ • (Pencil.main y.2 *ᵥ (stageSym symU y ζ *ᵥ v)) := by
  simp only [legSide, Instruction.start, legCut, cutSym, Matrix.mul_smul, Matrix.mul_one,
    Turn.waveSym, Turn.baseSym, ← mulVec_mulVec, smul_mulVec, emptySym, KitPencil.phase0]

theorem leg_reads [KitPt] [Pencil.API] (hf : ∀ y, Fiber y)
    (e : Event) (x : RawField) (p q : ℝ) :
    Reads p q (legHead e x p) (legSide q) (fun y n => e.current .actual y n x) := by
  intro y s u hu ζ _ _ v w
  dsimp only
  rw [legHead, Instruction.thenMul, legSide_eq, legSide_eq, mulVec_smul, legOp, smul_mulVec,
    smul_dotProduct, smul_dotProduct, dotProduct_smul,
    (hf y).leg s hu _ v w,
    rootRay_direction _ _ hu, Event.current, dotProduct_comm,
    cutMask, cutMask, rad_neg, bandWeight]
  have scalar (a b c r : ℝ) (z j : ℂ) :
      a • (c / 2) • b • (j * r • z * 2) =
      (r * a * b) • (z * c • j) := by
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul]
    ring
  exact scalar _ _ _ _ _ _

end Leg

/-! ## Quadratic correction

Here the weight will be a component of the bridge reaching an
arbitrary point. A special feature is the presence, in the
reflected event contributions, of amplitudes and test matrices
in reflected coordinates.
-/

section Turn

def turnMat (e : Event) (y : ESU) : Matrix Ix.State Ix.State ℂ :=
  if e.flip then viaStateMat .wall (ESU.mirror y).2 else 1

def turnFreq (e : Event) (y : ESU) (ζ : V 4) : V 4 :=
  if e.flip then Reflection.rot4 y.2 *ᵥ ζ else ζ

theorem turnFreq_smul (e : Event) (y : ESU) (c : ℝ) (ζ : V 4) :
    turnFreq e y (c • ζ) = c • turnFreq e y ζ := by
  unfold turnFreq
  split
  · exact mulVec_smul ..
  · rfl

theorem turnFreq_rad [ReflectionAPI] (e : Event) (y : ESU) (ζ : V 4) :
    rad (turnFreq e y ζ) = rad ζ := by
  unfold turnFreq
  split
  · rw [rad, rad, WGeo.Ray.rot_dot _ (ReflectionAPI.rot4_orth _)]
  · rfl

/-- Solder and angular geometry at a turn. -/
structure Turns [StagePt] [KitPt] : Prop where
  solder (y : ESU) :
    let R := Reflection.rot4 y.2
    bothSolder pump (ESU.mirror y) = R * bothSolder pump y * Rᵀ
  cov (e : Event) (y : ESU) (n : S2) :
    turnFreq e y (RayBG.actual.cov y n) =
      RayBG.actual.cov (e.turn y) (e.turnAngle y n)

private theorem via_transpose [MirrorOK] (r : Reflection) (q : S3) :
    (viaStateMat r (r.space q))ᵀ = viaStateMat r q := by
  rw [← MirrorOK.state.fiber_adj]
  ext i j
  exact MirrorOK.state.fiber_bar r q i j

variable [StagePt] [KitPt]

theorem Turns.root (ht : Turns) (e : Event) (y : ESU) (s : Sense) (u : V 3) :
    turnFreq e y (rootCov (solderMetric (bothSolder pump y)) s u) =
      (s.val * rad u) • RayBG.actual.cov (e.turn y) (e.turnAngle y (direction s u)) := by
  rw [rootCov_direction, turnFreq_smul, ← ht.cov]
  rfl

theorem Turns.rad (ht : Turns) (e : Event) (y : ESU) (s : Sense) (u : V 3) :
    let ζ := rootCov (solderMetric (bothSolder pump y)) s u
    rad (space (turnFreq e y ζ)) = rad (space ζ) := by
  dsimp only
  have space_smul (c : ℝ) (v : V 4) : space (c • v) = c • space v := by rfl
  rw [ht.root, RayBG.cov, WGeo.Ray.space_rootCov, space_smul, WGeo.Ray.space_rootCov, rad_smul]
  rw [show ∀ x : S2, SmoothBranching.rad x.val = 1 from sph.rad_incl, abs_mul, Sense.abs_val,
    abs_of_nonneg (rad_nonneg _), one_mul, mul_one]

variable [KitSym] [TieSym] [TieSymOK] [MirrorOK]

/-- The Gram form is unaffected by doing the pairing in reflected coordinates. -/
theorem Fiber.turn (ht : Turns) {y : ESU} (h : Fiber y) (e : Event)
    (s : Sense) {u : V 3} (hu : u ≠ 0) :
    let ζ := rootCov (solderMetric (bothSolder pump y)) s u
    let B := turnMat e y
    Bᵀ * stageSym rayGram (e.turn y) (turnFreq e y ζ) * B =
      stageSym rayGram y ζ := by
  intro ζ
  unfold stageSym
  rw [TieSymOK.gram_eq, TieSymOK.gram_eq, ht.rad]
  dsimp only
  rw [Matrix.mul_smul, Matrix.smul_mul]
  apply congrArg
  unfold Event.turn turnFreq turnMat
  split
  · rw [ht.solder]
    let A := viaStateMat .wall y.2
    let W := viaWaveMat .wall y.2
    let R := Reflection.rot4 y.2
    let V := stageSym symV y ζ
    let V' := symV (ESU.mirror y).2 (R * bothSolder pump y * Rᵀ) (R *ᵥ ζ)
    have hv : A * V' = V * W := (h.rotate (root_ne hu)).symm
    have hw : W * Wᴴ = 1 :=
      (congrArg (W * ·) (MirrorOK.wave.fiber_adj .wall y.2)).trans (MirrorOK.wave.fiber_inv .wall y.2)
    rw [show (ESU.mirror y).2 = Reflection.wall.space y.2 from rfl]
    rw [via_transpose .wall y.2, ← MirrorOK.state.fiber_adj .wall y.2]
    change A * (V' * V'ᴴ) * Aᴴ = V * Vᴴ
    rw [← Matrix.mul_assoc, Matrix.mul_assoc, ← conjTranspose_mul, hv, conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc W, hw, Matrix.one_mul]
  · rw [transpose_one, Matrix.one_mul, Matrix.mul_one]

end Turn

/-- The bridge is homogeneous also through reversal, used when
normalizing the angular direction. -/
def Agrees [Period] [TieSym] [StagePt] (e : Event) : Prop :=
  ∀ (x y : ESU) (ζ : V 4), ζ ≠ 0 → ∀ (c : ℝ), c ≠ 0 →
    bridge e.tile e.k (bothSolder pump y) x y (c • ζ) =
      bridge e.tile e.k (bothSolder pump y) x y ζ

theorem ev_agrees [Request] [Design] [Scene] [Stage] [TieSym] [BeamAPI]
    (hne : ∀ y : Hy ESU, ‖bothSolder pump y - 1‖ ≺ 1)
    (e : Hy Event) (ha : Ev (e.tile.aperture e.k ∈ Set.Ioc (0 : ℝ) 1)) :
    Ev (Agrees e) := by
  unfold Agrees
  refine ev_forall.mpr fun x => ev_forall.mpr fun y => ?_
  filter_upwards [ha, BeamAPI.symmetry (hne y)] with _ ha hs
  intro ζ hz c hc
  rw [BeamAPI.bridge_eq, BeamAPI.bridge_eq,
    ((hs y.2 _ _ _ 0 ha _ 0).1 ζ hz).2 c hc]

private theorem temporal [CutAPI] {p : ℝ} (hp : 0 < p) {ζ : V 4}
    (hc : rad ζ ≤ 3 * |ζ 0|) : cutTMask p ζ = cutMask p ζ := by
  rw [cutTMask]
  by_cases h : cutMask p ζ = 0
  · rw [h, zero_mul]
  have hl := (bumpBand_support hp h).1
  rw [abs_of_nonneg (rad_nonneg ζ)] at hl
  suffices 2 ≤ |64 * (-ζ 0) / p| by rw [bumpLow_eq_zero this, sub_zero, mul_one]
  rw [abs_div, abs_mul, abs_neg, abs_of_pos hp, le_div_iff₀ hp]
  norm_num
  linarith only [hl, hc, hp]

section Tie
variable [Request] [Design] [Moment] [Horizon] [StagePt] [KitPt] [KitSym] [TieSym]

/-- Symbol of the operator applying one component of the tie kernel
with output `x` fixed. Expressed in original event coordinates. -/
def page (e : Event) (p : ℝ) (x : ESU) (i : Ix.State) : FSym Ix.State Ix.State :=
  fun y ζ => tieAmp e.tile e.k p x (e.turn y) (turnFreq e y ζ) i

def tieSide (e : Event) (p : ℝ) : Instruction Ix.State :=
  (Instruction.start (cutTSym p)).thenMul (fun y _ => turnMat e y)

def tieHead (e : Event) (p : ℝ) (x : ESU) (i : Ix.State) : Instruction Ix.State :=
  (tieSide e p).thenMul (page e p x i)

def reach (e : Event) (x y : ESU) (n : S2) : Arr Ix.State :=
  e.signed y • RayBG.actual.reach e.tile e.k x (e.turn y) (e.turnAngle y n)

omit [KitSym] [Horizon] in
private theorem bridge_turn (ht : Turns) {e : Event} (ha : Agrees e)
    (x y : ESU) (s : Sense) {u : V 3} (hu : u ≠ 0) :
    let ζ := rootCov (solderMetric (bothSolder pump y)) s u
    bridge e.tile e.k (bothSolder pump (e.turn y)) x (e.turn y) (turnFreq e y ζ) =
      RayBG.actual.reach e.tile e.k x (e.turn y) (e.turnAngle y (direction s u)) := by
  dsimp only
  rw [ht.root, RayBG.reach]
  exact ha _ _ _ (root_ne (sph.incl_ne_zero _)) _
    (mul_ne_zero (by cases s <;> simp [Sense.val]) (rad_pos_iff.mpr hu).ne')

variable [CutAPI]

omit [Request] [Design] [Moment] [Horizon] [KitPt] [TieSym] in
private theorem tieSide_eq {p : ℝ} (hp : 0 < p) {ζ : V 4}
    (hc : rad ζ ≤ 3 * |ζ 0|) (e : Event) (y : ESU) (v : Arr WaveIx) :
    tieSide e p y ζ v =
      cutMask p ζ • (turnMat e y *ᵥ (stageSym symU y ζ *ᵥ v)) := by
  simp only [tieSide, Instruction.thenMul, Instruction.start, Turn.waveSym, Turn.baseSym,
    cutTSym, temporal hp hc, ← mulVec_mulVec, smul_mulVec, one_mulVec, mulVec_smul]

variable [ReflectionAPI] [TieSymOK] [MirrorOK]

private theorem page_turn (hs : ∀ {p : ℝ}, 0 < p → ∀ {ζ : V 4},
      rad ζ ∈ Set.Icc (p / 4) (4 * p) → wideRing (p⁻¹ • ζ) = 1)
    (ht : Turns) {e : Event} (ha : Agrees e) {p : ℝ} (hp : 0 < p)
    (x : ESU) (i : Ix.State) {y : ESU} (hf : Fiber y)
    (s : Sense) {u : V 3} (hu : u ≠ 0) :
    let ζ := rootCov (solderMetric (bothSolder pump y)) s u
    cutMask p ζ ≠ 0 →
    let B := turnMat e y
    Bᵀ * page e p x i y ζ * B =
      reach e x y (direction s u) i • stageSym rayGram y ζ := by
  intro ζ hm B
  have hr : wideRing (p⁻¹ • turnFreq e y ζ) = 1 := by
    apply hs hp
    rw [turnFreq_rad]
    obtain ⟨lo, hi⟩ := bumpBand_support hp hm
    rw [abs_of_nonneg (rad_nonneg _)] at lo hi
    exact ⟨by linarith only [lo, hp], by linarith only [hi, hp]⟩
  simp only [page, tieAmp, hr, mul_one, Matrix.mul_smul, Matrix.smul_mul]
  rw [bridge_turn ht ha x y s hu, reach, Pi.smul_apply, smul_assoc]
  rw [← hf.turn ht e s hu]
  rfl

theorem tie_reads (hs : ∀ {p : ℝ}, 0 < p → ∀ {ζ : V 4},
      rad ζ ∈ Set.Icc (p / 4) (4 * p) → wideRing (p⁻¹ • ζ) = 1)
    (ht : Turns) (hf : ∀ y, Fiber y) {e : Event} (ha : Agrees e)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x : ESU) (i : Ix.State) :
    Reads p q (tieHead e p x i) (tieSide e q) (fun y n => reach e x y n i) := by
  intro y s u hu ζ hr ht' v w
  have hc : rad ζ ≤ 3 * |ζ 0| := by
    have hb := neg_le_abs (s.val * ζ 0)
    rw [abs_mul, Sense.abs_val] at hb
    linarith only [hr, ht', hb, abs_nonneg (ζ 0)]
  have hc' : rad (-ζ) ≤ 3 * |(-ζ) 0| := by rwa [rad_neg, Pi.neg_apply, abs_neg]
  rw [tieHead, Instruction.thenMul, tieSide_eq hp hc, tieSide_eq hq hc',
    show cutMask q (-ζ) = cutMask q ζ from by rw [cutMask, cutMask, rad_neg],
    show bandWeight p q s y.1 y.2 u =
      rad u / 2 * cutMask p ζ * cutMask q ζ from rfl,
    mulVec_smul, smul_dotProduct, dotProduct_smul]
  by_cases hm : cutMask p ζ = 0
  · rw [hm, zero_smul, mul_zero, zero_mul, zero_smul]
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec,
    page_turn hs ht ha hp x i (hf y) s hu hm,
    smul_mulVec, smul_dotProduct, (hf y).gram s hu]
  have scalar (a b c : ℝ) (r z : ℂ) :
      a • b • r • c • z = (c * a * b) • (z * r) := by
    simp only [Complex.real_smul, Complex.ofReal_mul, smul_eq_mul]
    ring
  exact scalar _ _ _ _ _

end Tie

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag
