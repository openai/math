module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing.Ink
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTranslateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsCbar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralJoint

/-!
## Exact quantization

The phase potential for ADS, by finite interpolation as set up in `Ink`.
We have to use the same operator for slice and cylinder arguments; it
should be instantaneous, preserve TT, and respect reflection, while
still acting accurately like a scalar phase. We build these properties
into a sum whose terms still admit individual analysis at packet scales.

Each term has two spectral windows (possibly twisted with TT), with an
intervening move: two small translations and a multiplication, all in
one of two frames related by the wall reflection. The translations
implement Fourier modes of the symbol. Splitting each translation in
half around the multiplication allows the adjunction property; having
both frames gives mirror covariance; having both twists gives TT.

Here we prove exact algebraic and spectral assertions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix Ultra.Auction
open Ultra hiding CIdx
open RM Years Micro
open MeasureTheory
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Sandwiches -/

section
variable {I : Type}

theorem crossed {A B : MatOp I I} {j i} (h : (A ⊚ B).get j i ≠ 0) :
    ∃ k, A.get j k ≠ 0 ∧ B.get k i ≠ 0 := by
  contrapose! h
  rw [MatOp.mul_get]
  apply A.produces
  convert hasSum_zero (α := ℂ) (β := I) using 1
  funext k
  exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (h k))

def sandwich (A B : MatOp I I) := A ⊚ B ⊚ A

namespace sandwich
variable {A A' B B' T : MatOp I I}

theorem add : sandwich A (B+B') = sandwich A B + sandwich A B' := by
  simp only [sandwich, MatOp.add_mul, MatOp.mul_add]

theorem smul (c : ℂ) : sandwich A (c • B) = c • sandwich A B := by
  simp only [sandwich, MatOp.smul_mul, MatOp.mul_smul]

theorem dag (ha : A.ColFin) : (sandwich A B)† = sandwich A† B† := by
  rw [sandwich, MatOp.dag_mul, MatOp.dag_mul, ha.dag.mul_assoc, sandwich]

theorem cross (ht : T.RowFin) (ht' : T.ColFin) (ha : A'.RowFin) (hc : A.ColFin)
    (e : T ⊚ A = A' ⊚ T) (f : T ⊚ B = B' ⊚ T) :
    T ⊚ sandwich A B = sandwich A' B' ⊚ T := by
  rw [sandwich, sandwich, ← ht.mul_assoc, e, ha.mul_assoc, ← ht.mul_assoc, f,
    hc.mul_assoc, e, ha.mul_assoc, ht'.mul_assoc]

theorem swap (ht : T.RowFin) (ht' : T.ColFin)
    (e : T ⊚ A = A') (f : A' ⊚ T = A) :
    T ⊚ sandwich A B = sandwich A' B ⊚ T := by
  rw [sandwich, sandwich, ← ht.mul_assoc, e, ht'.mul_assoc, ht'.mul_assoc, f]

theorem unit : sandwich 1 B = B := by simp [sandwich]

theorem mbd {q} (ha : MBd 1 1 A 1) (hb : MBd 1 1 B q) :
    MBd 1 1 (sandwich A B) q := by
  simpa only [sandwich, mul_one, one_mul] using ha.mul (hb.mul ha)

theorem path {j i} (h : (sandwich A B).get j i ≠ 0) :
    ∃ k l, A.get j k ≠ 0 ∧ B.get k l ≠ 0 ∧ A.get l i ≠ 0 := by
  obtain ⟨k,a,h⟩ := crossed h
  obtain ⟨l,b,c⟩ := crossed h
  exact ⟨k,l,a,b,c⟩

theorem cbar [BaseAPI] [Swap I] {X Y : COp I I} (hx : X.RowFin) (hx' : X.ColFin) :
    cbarMat (sandwich X Y) = sandwich (cbarMat X) (cbarMat Y) := by
  rw [sandwich, sandwich, cbarMat_mul (.of_rowFin hx), cbarMat_mul (.of_colFin hx')]

theorem instant [Period] [TimeAPI] {X Y : COp I I} {S D}
    (hx : LocalTime X S) (hy : LocalTime Y D) :
    LocalTime (sandwich X Y) (fun t => sandwich (S t) (D t)) := hx.mul (hy.mul hx)

end sandwich
end

/-! ## Factors -/

abbrev InkS := SOp WaveIx WaveIx
abbrev InkC := COp WaveIx WaveIx

/-- Choice of frame. -/
def sFlip (o : Bool) : InkS := if o then sreflectWave .wall else 1
def cFlip (o : Bool) : InkC := if o then reflectWave .wall else 1

/-- Translation (on space, just `leftShift`). -/
def drag (g : S3) : InkC := fiberOp (fun _ => leftShift g)

/-- Twist in a spectral window: identity or the TT involution. -/
def tooth (b : Bool) (m k : ℕ) : ℝ :=
  if b then if m+4=k ∨ k+4=m then 1 else -1 else 1

section
variable [Request] [Design]

section
variable [Moment]

def motion (p : ℝ) (i : Tile) : V 3 := (2*p)⁻¹ • i.h

def knob (p : ℝ) (i : Tile) : S3 := S3.exp (motion p i)

/-- Spectral window profile. -/
def slot (χ : ℝ → ℝ) (p : ℝ) (i : Tile) (s : Sense) (m k : ℕ) : ℂ :=
  if s = i.sg then χ (waveFreq m k / p) * (tooth i.twist m k : ℂ) else 0

def sSlot (χ : ℝ → ℝ) (p : ℝ) (i : Tile) : InkS := jointDegree (slot χ p i)

def cSlot (χ : ℝ → ℝ) (p : ℝ) (i : Tile) : InkC := cjoint (fun s _ => slot χ p i s)

structure Allow (p R : ℝ) : Prop where
  pos : 0 < R
  le : R ≤ 1
  high : N ^ (0.9 : ℝ) ≤ p * R

open Classical in
def ratio (p R : ℝ) := if Allow p R then coat / (R:ℂ) else (0:ℂ)

theorem ratio_conj (p R) : conj (ratio p R) = ratio p R := by
  unfold ratio; split <;> simp [coat, map_ofNat]

end

/-- Basic move: translate / multiply / translate, in the chosen frame. -/
def sMove (o : Bool) (g : S3) (f : S3 → ℂ) : InkS :=
  sandwich (sFlip o) (sandwich (leftShift g) (sscalarOp f))

def cMove [Period] (o : Bool) (g : S3) (f : ESU → ℂ) : InkC :=
  sandwich (cFlip o) (sandwich (drag g) (scalarOp f))

/-! ## Quantization -/

section
variable [Moment] [BaseAPI] [LocalGeoAPI]

def sTile (p R : ℝ) (i : Tile) (a : VSym) (t : ℝ) : InkS :=
  sandwich (sSlot shelf p i)
    (sMove i.o (knob p i) (fun x => tint R i a (t,x)))

def cTile (p R : ℝ) (i : Tile) (a : VSym) : InkC :=
  sandwich (cSlot shelf p i)
    (cMove i.o (knob p i) (tint R i a))

def plate (p R : ℝ) : VSym →ₗ[ℂ] InkC where
  toFun a := ratio p R • ∑ i, cTile p R i a
  map_add' _ _ := by
    simp only [cTile, cMove, map_add, sandwich.add, Finset.sum_add_distrib, smul_add]
  map_smul' c _ := by
    simp only [cTile, cMove, map_smul, sandwich.smul, RingHom.id_apply, ← Finset.smul_sum]
    exact smul_comm _ c _

def sheet (p R : ℝ) : VSym →ₗ[ℂ] ℝ → InkS where
  toFun a t := ratio p R • ∑ i, sTile p R i a t
  map_add' _ _ := by
    funext t
    simp only [Pi.add_apply, sTile, sMove, map_add]
    simp only [← Pi.add_def, map_add, sandwich.add, Finset.sum_add_distrib, smul_add]
  map_smul' c _ := by
    funext t
    simp only [Pi.smul_apply, sTile, sMove, map_smul]
    simp only [← Pi.smul_def, map_smul, sandwich.smul, ← Finset.smul_sum]
    exact smul_comm _ c _

theorem plate_apply (p R a) :
    plate p R a = ratio p R • ∑ i, cTile p R i a := rfl

theorem sheet_apply (p R a t) :
    sheet p R a t = ratio p R • ∑ i, sTile p R i a t := rfl

attribute [irreducible] plate sheet
end

@[instance_reducible]
def pressData [Scene] [BaseAPI] [LocalGeoAPI] : Press where
  op := plate
  space := sheet

end

attribute [local instance] pressData

section
variable [Request] [Design] [Scene] [BaseAPI] [LocalGeoAPI] [UIdx]

theorem plate_eq (v : PartVeil) : v.op = plate v.p v.R v.sym := rfl

theorem sheet_eq (v : PartVeil) : v.space = sheet v.p v.R v.sym := rfl
end

/-! ## Frame algebra -/

section
variable [JointAPI]

theorem dag_sFlip (o) : (sFlip o)† = sFlip o := by
  cases o; exact MatOp.dag_one; exact dag_sreflectWave _

theorem dag_cFlip (o) : (cFlip o)† = cFlip o := by
  cases o; exact MatOp.dag_one; exact dag_reflectWave _

theorem sq_sFlip (o) : sFlip o ⊚ sFlip o = 1 := by
  cases o; exact MatOp.one_mul _; exact sreflectWave_sq _

theorem sq_cFlip (o) : cFlip o ⊚ cFlip o = 1 := by
  cases o; exact MatOp.one_mul _; exact reflectWave_sq _

theorem row_cFlip (o) : (cFlip o).RowFin := by
  cases o; exact .one; exact rowFin_reflectWave _

theorem col_cFlip (o) : (cFlip o).ColFin := by
  cases o; exact .one; exact colFin_reflectWave _

theorem row_sFlip (o) : (sFlip o).RowFin := by
  cases o; exact .one; exact rowFin_sreflectWave _

theorem col_sFlip (o) : (sFlip o).ColFin := by
  cases o; exact .one; exact colFin_sreflectWave _

theorem mbd_sFlip (o) : MBd 1 1 (sFlip o) 1 := by
  cases o
  · exact MBd.one
  · exact mbd_sreflectWave _ zero_le_one (by simp)

theorem mbd_cFlip (o) : MBd 1 1 (cFlip o) 1 := by
  cases o
  · exact MBd.one
  · exact mbd_reflectWave _ zero_le_one (by simp)

theorem cbar_cFlip (o) : cbarMat (cFlip o) = cFlip o := by
  cases o; exact cbarMat_one; exact cbarMat_reflectWave _

theorem reflect_cFlip (o) : reflectWave .wall ⊚ cFlip o = cFlip (!o) := by
  cases o; exact MatOp.mul_one _; exact reflectWave_sq _

theorem cFlip_reflect (o) : cFlip (!o) ⊚ reflectWave .wall = cFlip o := by
  cases o; exact reflectWave_sq _; exact MatOp.one_mul _

theorem instant_reflect [Period] [TimeAPI] :
    LocalTime (reflectWave .wall) (fun _ => sreflectWave .wall) :=
  .const (rowFin_sreflectWave _) (colFin_sreflectWave _)

theorem instant_flip [Period] [TimeAPI] (o) : LocalTime (cFlip o) (fun _ => sFlip o) := by
  cases o; exact .one; exact instant_reflect

end

/-! ## Drag -/

private theorem rev {I : Type} [Swap I] (i j : I) :
    unit (Swap.rev i) (Swap.rev j) = unit i j := by
  classical
  have h : Function.Involutive (Swap.rev (I := I)) := Swap.involutive
  simp [unit_apply, h.injective.eq_iff]

section
variable [TranslateAPI]

theorem instant_drag [Period] [TimeAPI] (g) : LocalTime (drag g) (fun _ => leftShift g) :=
  .const (rowFin_leftShift _) (colFin_leftShift _)

theorem dag_drag (g) : (drag g)† = drag g⁻¹ := by
  simp only [drag, dag_fiberOp, dag_leftShift]

variable [BaseAPI]

theorem row_drag (g) : (drag g).RowFin :=
  rowFin_fiberOp.mpr fun _ => rowFin_leftShift _

theorem col_drag (g) : (drag g).ColFin :=
  colFin_fiberOp.mpr fun _ => colFin_leftShift _

theorem mbd_drag (g) : MBd 1 1 (drag g) 1 :=
  mbd_fiberOp_iff.mpr fun _ => mbd_leftShift_one _

theorem cbar_drag (g) : cbarMat (drag g) = drag g := by
  refine MatOp.ext fun j i => ?_
  simp only [cbarMat_get, drag, barMat_fiberOp, sbarMat_leftShift, fiberOp_get,
    leftShift_get, rev]

end

/-! ## Move -/

section
variable [Period]

theorem cbar_scalar [BaseAPI] {I : Type} [Swap I] {f : ESU → ℂ} (hf : Continuous f) :
    cbarMat (scalarOp (I := I) f) = scalarOp (star f) := by
  have hi : Integrable (star f) cylVol := memLp_one_iff_integrable.mp (memLp_cylVol hf.star)
  refine MatOp.ext fun j i => ?_
  rw [cbarMat_get, barMat_scalarOp]
  change (scalarOp (star f)).get _ _ = _
  simp only [scalarOp_get hi, rev]

variable [JointAPI]

theorem reflect_cMove (o g f) :
    reflectWave .wall ⊚ cMove o g f = cMove (!o) g f ⊚ reflectWave .wall :=
  sandwich.swap (rowFin_reflectWave _) (colFin_reflectWave _) (reflect_cFlip _) (cFlip_reflect _)

variable [TranslateAPI] [BaseAPI]

theorem instant_move [TimeAPI] {q f} (hf : Low q f) (o g) :
    LocalTime (cMove o g f) (fun t => sMove o g (fun x => f (t,x))) :=
  sandwich.instant (instant_flip _) (sandwich.instant (instant_drag _) hf.instant)

theorem dag_cMove (o g f) :
    (cMove o g f)† = cMove o g⁻¹ (star f) := by
  rw [cMove, sandwich.dag (col_cFlip _), sandwich.dag (col_drag _),
    dag_cFlip, dag_drag, dag_scalarOp]
  rfl

theorem cbar_cMove {f : ESU → ℂ} (hf : Continuous f) (o g) :
    cbarMat (cMove o g f) = cMove o g (star f) := by
  rw [cMove, sandwich.cbar (row_cFlip _) (col_cFlip _),
    sandwich.cbar (row_drag _) (col_drag _), cbar_cFlip, cbar_drag, cbar_scalar hf]
  rfl

end

/-! ## Spectral window algebra -/

def jaw : InkC := (2:ℂ) • projectTT - 1

theorem jaw_eq [JointAPI] : jaw = cjoint (fun _ _ m k => tooth true m k) := by
  unfold jaw
  joint_norm
  apply cjoint_congr
  intro s t m k _
  by_cases h : m+4=k ∨ k+4=m <;> norm_num [tooth, h]

section
variable [Request] [Design]

section
variable [Moment]

theorem slot_small (p i s m k) : ‖slot shelf p i s m k‖ ≤ 1 := by
  unfold slot
  split
  · rw [norm_mul, Complex.norm_real, Complex.norm_real]
    have e := shelf_small (waveFreq m k / p)
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) _)
    · unfold tooth; split_ifs <;> simp
    · rw [Real.norm_of_nonneg e.1]; exact e.2
  · simp

theorem slot_tooth (χ p) (i : Tile) (s m k) :
    tooth true m k * slot χ p i s m k = slot χ p i.twistMore s m k := by
  have ht : tooth true m k * tooth i.twist m k = tooth (!i.twist) m k := by
    by_cases h : m+4=k ∨ k+4=m <;> cases i.twist <;> simp [tooth,h]
  unfold slot
  rw [show i.twistMore.sg = i.sg from rfl, show i.twistMore.twist = !i.twist from rfl]
  split
  · rw [mul_left_comm, ← Complex.ofReal_mul, ht]
  · exact mul_zero _

variable [JointAPI]

theorem row_sSlot (χ p i) : (sSlot χ p i).RowFin := rowFin_jointDegree _
theorem col_sSlot (χ p i) : (sSlot χ p i).ColFin := colFin_jointDegree _

theorem row_cSlot (χ p i) : (cSlot χ p i).RowFin := rowFin_cjoint _
theorem col_cSlot (χ p i) : (cSlot χ p i).ColFin := colFin_cjoint _

theorem instant_slot [TimeAPI] (χ p i) : LocalTime (cSlot χ p i) (fun _ => sSlot χ p i) := by
  rw [cSlot, cjoint_def]
  exact .const (row_sSlot χ p i) (col_sSlot χ p i)

theorem mbd_cSlot (p i) : MBd 1 1 (cSlot shelf p i) 1 := by
  apply mbd_cjoint _ zero_le_one
  intro _ _ _ _ _ _ _
  simpa using slot_small ..

theorem mbd_sSlot (p i) : MBd 1 1 (sSlot shelf p i) 1 := by
  apply mbd_jointDegree _ zero_le_one
  intro _ _ _ _ _ _
  simpa using slot_small ..

theorem jaw_cSlot (χ p i) : jaw ⊚ cSlot χ p i = cSlot χ p i.twistMore := by
  simp only [jaw_eq, cSlot, cjoint_mul, slot_tooth]

theorem cSlot_jaw (χ p) (i : Tile) : cSlot χ p i.twistMore ⊚ jaw = cSlot χ p i := by
  rw [jaw_eq, cSlot, cSlot, cjoint_mul]
  apply cjoint_congr
  intro _ _ _ _ _
  rw [mul_comm, slot_tooth, Tile.twistMore_inv i]

theorem dag_cSlot (χ p i) : (cSlot χ p i)† = cSlot χ p i := by
  rw [cSlot, dag_cjoint]
  apply cjoint_congr
  intro _ _ _ _ _
  unfold slot; split <;> simp

theorem dag_sSlot (χ p i) : (sSlot χ p i)† = sSlot χ p i := by
  rw [sSlot, dag_jointDegree]
  apply jointDegree_congr
  intro _ _ _ _
  unfold slot; split <;> simp

theorem cbar_cSlot (χ p i) : cbarMat (cSlot χ p i) = cSlot χ p i.cc := by
  rw [cSlot, cbarMat_cjoint, cSlot]
  apply cjoint_congr
  intro s _ _ _ _
  have e : -s = i.sg ↔ s = i.cc.sg := by
    change _ ↔ s = -i.sg
    cases s <;> cases i.sg <;> decide
  unfold slot
  simp only [e, show i.cc.twist = i.twist from rfl]
  split <;> simp

theorem reflect_cSlot (χ p i) :
    reflectWave .wall ⊚ cSlot χ p i = cSlot χ p i ⊚ reflectWave .wall := by
  rw [cSlot, reflectWave_mul_cjoint]
  congr 1
  apply cjoint_congr
  intro _ _ m k _
  unfold slot tooth
  simp only [waveFreq_comm k m, or_comm (a := k+4=m)]

end

/-! ## Tile symmetries -/

section
variable [Moment] [JointAPI] [BaseAPI] [LocalGeoAPI]

theorem jaw_tile (p R i a) : jaw ⊚ cTile p R i a = cTile p R i.twistMore a ⊚ jaw := by
  rw [cTile, cTile, tint_twist]
  exact sandwich.swap (by rw [jaw_eq]; apply rowFin_cjoint)
    (by rw [jaw_eq]; apply colFin_cjoint) (jaw_cSlot _ _ i) (cSlot_jaw _ _ i)

theorem reflect_tile (p R i a) :
    reflectWave .wall ⊚ cTile p R i a = cTile p R i.wall a.mirror ⊚ reflectWave .wall := by
  rw [cTile, cTile, tint_wall]
  exact sandwich.cross (rowFin_reflectWave _) (colFin_reflectWave _)
    (row_cSlot _ _ i) (col_cSlot _ _ i)
    (reflect_cSlot _ _ i) (reflect_cMove ..)

variable [TranslateAPI]

theorem dag_tile {v : PartVeil} (h : v.Symmetric) (i) :
    (cTile v.p v.R i v.sym)† = cTile v.p v.R i.adj v.sym := by
  rw [cTile, cTile, sandwich.dag (col_cSlot _ _ _), dag_cSlot, dag_cMove, tint_adj h,
    knob, knob, motion, motion, Tile.adj_h, smul_neg, S3.exp_neg]
  rfl

variable [TimeAPI]

theorem cbar_tile {v : PartVeil} (h : v.Symmetric) (i) :
    cbarMat (cTile v.p v.R i v.sym) = cTile v.p v.R i.cc v.sym := by
  rw [cTile, cTile, sandwich.cbar (row_cSlot _ _ _) (col_cSlot _ _ _),
    cbar_cSlot, cbar_cMove (low_tint _ _ _).cont, tint_cc h]
  rfl

theorem instant_tile (p R i a) : LocalTime (cTile p R i a) (sTile p R i a) :=
  sandwich.instant (instant_slot shelf p i) (instant_move (low_tint _ _ _) _ _)

end

/-! ## Exact symmetries -/

section
variable [Scene] [UIdx] [JointAPI] [BaseAPI] [LocalGeoAPI]

theorem tt_piece (v : PartVeil) :
    projectTT ⊚ v.op = v.op ⊚ projectTT := by
  have e : jaw ⊚ v.op = v.op ⊚ jaw := by
    rw [plate_eq, plate_apply, MatOp.mul_smul, MatOp.smul_mul, MatOp.mul_sum, MatOp.sum_mul]
    congr 1
    exact Fintype.sum_equiv (Tile.twistMore_inv.toPerm _) _ _ (fun i => jaw_tile _ _ i _)
  rw [jaw, MatOp.sub_mul, MatOp.mul_sub, MatOp.smul_mul, MatOp.mul_smul,
    MatOp.one_mul, MatOp.mul_one] at e
  exact smul_right_injective _ (show (2:ℂ) ≠ 0 from two_ne_zero) (sub_left_inj.mp e)

theorem tt_veil (v : Veil) : projectTT ⊚ v.op = v.op ⊚ projectTT := by
  induction v with
  | nil => rw [Veil.op_nil, MatOp.mul_zero, MatOp.zero_mul]
  | cons x _ ih => rw [Veil.op_cons, MatOp.mul_add, MatOp.add_mul, tt_piece, ih]

theorem mirror_piece (v : PartVeil) :
    reflectWave .wall ⊚ v.op = v.toMirror.op ⊚ reflectWave .wall := by
  rw [plate_eq, plate_eq, plate_apply, plate_apply, MatOp.mul_smul, MatOp.smul_mul,
    MatOp.mul_sum, MatOp.sum_mul]
  congr 1
  exact Fintype.sum_equiv (Tile.wall_inv.toPerm _) _ _ (fun i => reflect_tile _ _ i _)

variable [TranslateAPI]

theorem dag_piece {v : PartVeil} (h : v.Symmetric) : v.op† = v.op := by
  rw [plate_eq, plate_apply, MatOp.dag_smul, MatOp.dag_sum, ratio_conj]
  congr 1
  exact Fintype.sum_equiv (Tile.adj_inv.toPerm _) _ _ (dag_tile h)

variable [TimeAPI]

theorem real_piece {v : PartVeil} (h : v.Symmetric) : cbarMat v.op = v.op := by
  rw [plate_eq, plate_apply, map_smulₛₗ, map_sum, ratio_conj]
  congr 1
  exact Fintype.sum_equiv (Tile.cc_inv.toPerm _) _ _ (cbar_tile h)

theorem instant_piece (v : PartVeil) : LocalTime v.op v.space := by
  rw [plate_eq, sheet_eq, plate_apply, funext (sheet_apply v.p v.R v.sym)]
  exact (LocalTime.sum _ fun _ _ => instant_tile ..).smul _

theorem instant_veil (v : Veil) : LocalTime v.op v.space := by
  induction v with
  | nil => exact .zero
  | cons x _ ih =>
    rw [Veil.op_cons, Veil.space_cons]
    exact (instant_piece x).add ih

theorem scalar_veil (v : Veil) (h : ∀ u ∈ v, u.Symmetric) :
    v.op† = v.op ∧ cbarMat v.op = v.op := by
  induction v with
  | nil => rw [Veil.op_nil, MatOp.dag_zero, map_zero]; exact ⟨rfl,rfl⟩
  | cons x _ ih =>
    have hx := h x (.head _)
    obtain ⟨a,b⟩ := ih fun u hu => h u (.tail _ hu)
    rw [Veil.op_cons, MatOp.dag_add, map_add, dag_piece hx, real_piece hx, a,b]
    exact ⟨rfl,rfl⟩

theorem sheet_continuous (p R : ℝ) (j i : S3.Freq × WaveIx) :
    Continuous (fun z : VSym × ℝ => (sheet p R z.1 z.2).get j i) := by
  let T : VSym →ₗ[ℂ] ℝ → ℂ :=
    { toFun := fun a t => (sheet p R a t).get j i
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  refine joint R T (fun a => ((instant_piece ⟨p,R,0,a⟩).contDiff j i).continuous) ?_
  intro a b e
  funext t
  change (sheet p R a t).get j i = (sheet p R b t).get j i
  simp only [sheet_apply, sTile, e]

end

end

/-! ## Exact spectral motion -/

abbrev Mode := CIdx × WaveIx

section
variable [Period]

def Leap (j i : Mode) (q : ℝ) : Prop :=
  |slam j.1.2 - slam i.1.2| ≤ q ∧ |tau j.1.1 - tau i.1.1| ≤ q

theorem Leap.add {j k i p q} (h : Leap j k p) (g : Leap k i q) :
    Leap j i (p+q) :=
  ⟨(abs_sub_le ..).trans (add_le_add h.1 g.1), (abs_sub_le ..).trans (add_le_add h.2 g.2)⟩

theorem leap_cFlip [JointAPI] {o j i} (h : (cFlip o).get j i ≠ 0) :
    Leap j i 4 := by
  cases o
  · classical
    change (1 : InkC).get _ _ ≠ 0 at h
    rw [MatOp.one_get, unit_apply] at h
    split at h
    · subst i
      norm_num [Leap]
    · contradiction
  · obtain ⟨e,_,a,b,_⟩ := reflectWave_support .wall h
    constructor
    · unfold slam
      have : (S3.deg j.1.2:ℝ) ≤ S3.deg i.1.2 + 4 := by exact_mod_cast a
      have : (S3.deg i.1.2:ℝ) ≤ S3.deg j.1.2 + 4 := by exact_mod_cast b
      apply abs_le.mpr
      constructor <;> linarith
    · rw [e]; norm_num

theorem leap_drag [TranslateAPI] {g j i} (h : (drag g).get j i ≠ 0) :
    Leap j i 0 := by
  rw [drag, fiberOp_get] at h
  split at h
  next e =>
    have d : S3.deg j.1.2 = S3.deg i.1.2 := congrArg Prod.fst (leftShift_support g h)
    simp [Leap, slam, d, e]
  next => contradiction

theorem leap_cMove [JointAPI] [TranslateAPI] [BaseAPI] [TimeAPI] {q f} (hf : Low q f)
    {o g j i} (h : (cMove o g f).get j i ≠ 0) :
    Leap j i (q+8) := by
  obtain ⟨_,_,a,b,c⟩ := sandwich.path h
  obtain ⟨k,l,d,e,r⟩ := sandwich.path b
  have mid : Leap k l q := hf.band e
  rw [show q+8 = 4+(0+q+0)+4 by ring]
  exact ((leap_cFlip a).add (((leap_drag d).add mid).add (leap_drag r))).add (leap_cFlip c)

end

theorem near_deg {l : S3.Freq} {k} (h : degreeOK (S3.deg l) k) :
    |(waveFreq (S3.deg l) k:ℝ) - slam l| ≤ 2 := by
  obtain ⟨_,a,b⟩ := degreeOK_waveFreq h
  have : (waveFreq (S3.deg l) k : ℝ) ≤ S3.deg l + 3 := by exact_mod_cast a
  have : (S3.deg l : ℝ) ≤ waveFreq (S3.deg l) k + 1 := by exact_mod_cast b
  unfold slam
  apply abs_le.mpr
  constructor <;> linarith

variable [Request] [Design] [Scene]

section
variable [UIdx]

theorem support_cSlot [JointAPI] {p : ℝ} (hp : 128 ≤ p) {b j i}
    (h : (cSlot shelf p b).get j i ≠ 0) :
    j.1.1 = i.1.1 ∧ slam j.1.2 = slam i.1.2 ∧
    j.2.1 = b.sg ∧ i.2.1 = b.sg ∧ slam i.1.2 ∈ Set.Icc (p/32) (32*p) := by
  obtain ⟨t,s,d,k,hk,h⟩ := cjoint_support _ h
  unfold slot at h
  split at h
  next e =>
    obtain ⟨hl,hr⟩ := shelf_supp (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul h))
    have ppos : 0 < p := by linarith
    rw [le_div_iff₀ ppos] at hl
    rw [div_le_iff₀ ppos] at hr
    obtain ⟨a,c⟩ := abs_le.mp (near_deg hk)
    exact ⟨t, by rw [slam,slam,d], s.trans e, e, by constructor <;> linarith⟩
  next => contradiction

structure Wide : Prop where
  top : 128 ≤ N ^ (0.9:ℝ)
  amount : N ^ (-0.7:ℝ) ≤ 0.01
  leaps {p R : ℝ} (h : Allow p R) : 20*tintScale R + 8 ≤ p * N^(-0.8:ℝ)
  margin {p : ℝ} (h : N^(0.9:ℝ) ≤ p) :
    3*(p * N^(-0.8:ℝ)) + 8 ≤ N^(-0.7:ℝ) * (p/64)

theorem Allow.p_pos {p R} (h : Allow p R) : 0 < p :=
  pos_of_mul_pos_left ((Real.rpow_pos_of_pos N_pos _).trans_le h.high) h.pos.le

theorem Allow.top {p R} (h : Allow p R) : N^(0.9:ℝ) ≤ p :=
  h.high.trans (mul_le_of_le_one_right h.p_pos.le h.le)

theorem tintScale_eq {R} (hn : 1 < N) (hl : 0 < R) (hr : R ≤ 1) :
    tintScale R = N^(0.02:ℝ)/R :=
  max_eq_left ((one_le_div hl).mpr (hr.trans (Real.one_le_rpow hn.le (by norm_num))))

end

theorem wide : Ev Wide := by
  have L : Ev (∀ p R, Allow p R → 20*tintScale R + 8 ≤ p * N^(-0.8:ℝ)) := by
    apply ev_forall'.mpr; intro p; apply ev_forall'.mpr; intro R
    apply ev_imp.mpr; intro h
    have eq : Ev (tintScale R = N^(0.02:ℝ)/R) := by
      filter_upwards [big,h] with i hn h using tintScale_eq hn h.pos h.le
    aprice [vast, big, h.mono Allow.pos, h.mono Allow.p_pos, h.mono Allow.high,
      h.mono Allow.top, eq]
  have M : Ev (∀ p, N^(0.9:ℝ) ≤ p →
      3*(p * N^(-0.8:ℝ)) + 8 ≤ N^(-0.7:ℝ) * (p/64)) := by
    apply ev_forall'.mpr; intro p
    apply ev_imp.mpr; intro h
    aprice [vast, big, h]

  have a : Ev (128 ≤ N ^ (0.9:ℝ)) := by aprice [vast,big]
  have b : Ev (N ^ (-0.7:ℝ) ≤ 0.01) := by aprice [vast,big]
  filter_upwards [a,b,L,M] with i a b l r using ⟨a,b,l _ _,r _⟩

namespace Wide
section
variable [UIdx] [JointAPI] [TranslateAPI] [BaseAPI] [LocalGeoAPI] [TimeAPI]

theorem piece_op (hw : Wide) (v : PartVeil) {j i} (h : v.op.get j i ≠ 0) :
    Press.CShiftOK v j i := by
  rw [plate_eq, plate_apply, MatOp.smul_get, ratio] at h
  split at h
  next ha =>
    rw [smul_eq_mul, MatOp.sum_get] at h
    obtain ⟨r,_,hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    obtain ⟨k,l,hk,f,hl⟩ := sandwich.path hr
    have hp := hw.top.trans ha.top
    obtain ⟨tk,ek,sk,_,bk⟩ := support_cSlot hp hk
    obtain ⟨tl,el,_,sl,bl⟩ := support_cSlot hp hl
    obtain ⟨d,t⟩ := leap_cMove (low_tint _ _ _) f
    rw [el] at d; rw [tl] at t
    rw [← ek] at d bk; rw [← tk] at t
    exact ⟨⟨ha.top, sk.trans sl.symm, bk, bl, d.trans (hw.leaps ha)⟩, t.trans (hw.leaps ha)⟩
  next =>
    rw [zero_smul] at h
    contradiction

theorem piece_space (hw : Wide) (v : PartVeil) (t : ℝ) {j i} (h : (v.space t).get j i ≠ 0) :
    Press.ShiftOK v j i := by
  obtain ⟨k,hk⟩ := ((instant_piece v).support j i).mp ⟨t,h⟩
  rw [fiberBlock_get] at hk
  exact (hw.piece_op v hk).toShiftOK

theorem veil_op (hw : Wide) (v : Veil) {j i} (h : v.op.get j i ≠ 0) :
    ∃ u ∈ v, Press.CShiftOK u j i := by
  induction v with
  | nil => rw [Veil.op_nil, MatOp.zero_get] at h; contradiction
  | cons x _ ih =>
    rw [Veil.op_cons, MatOp.add_get] at h
    by_cases e : x.op.get j i = 0
    · rw [e,zero_add] at h
      obtain ⟨u,hu,d⟩ := ih h
      exact ⟨u,.tail _ hu,d⟩
    · exact ⟨x,.head _,hw.piece_op x e⟩

theorem veil_space (hw : Wide) (v : Veil) (t : ℝ) {j i} (h : (v.space t).get j i ≠ 0) :
    ∃ u ∈ v, Press.ShiftOK u j i := by
  obtain ⟨k,hk⟩ := ((instant_veil v).support j i).mp ⟨t,h⟩
  rw [fiberBlock_get] at hk
  obtain ⟨u,hu,d⟩ := hw.veil_op v hk
  exact ⟨u,hu,d.toShiftOK⟩

end

/-! ## Cone width -/

variable [UIdx]

theorem cone_transfer (hw : Wide) {v : PartVeil} {j i} (h : Press.CShiftOK v j i)
    {w : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) {n m : ℕ}
    (hn : |(n:ℝ) - slam j.1.2| ≤ 2)
    (hm : |(m:ℝ) - slam i.1.2| ≤ 2)
    (hi : coneOK w i.2.1 i.1.1 m) :
    coneOK (w + N^(-0.7:ℝ)) j.2.1 j.1.1 n := by
  let d := v.p * N^(-0.8:ℝ)
  have nd : |(m:ℝ) - n| ≤ d + 4 := by
    rw [abs_sub_comm]
    calc
      _ ≤ 2 + (d+2) :=
        (abs_sub_le ..).trans (add_le_add hn ((abs_sub_le ..).trans
          (add_le_add h.jump (by rw [abs_sub_comm]; exact hm))))
      _ = _ := by ring
  have wn : w * m ≤ w*n + (d+4) := by
    rw [← sub_le_iff_le_add', ← mul_sub]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hw₀).trans
      ((mul_le_of_le_one_left (abs_nonneg _) hw₁).trans nd)
  have nl : v.p/64 ≤ n := by
    linarith only [(abs_le.mp hn).1, h.band_out.1, hw.top.trans h.high]
  have x : 3*d+8 ≤ N^(-0.7:ℝ)*n :=
    (hw.margin h.high).trans (mul_le_mul_of_nonneg_left nl (Real.rpow_nonneg N_pos.le _))

  unfold coneOK
  have e : j.2.1 = i.2.1 := h.sense
  rw [e]
  calc
    _ ≤ d + (w*n + (d+4) + (d+4)) :=
      (abs_sub_le ..).trans (add_le_add ?_
        ((abs_sub_le ..).trans (add_le_add (LE.le.trans hi wn) nd)))
    _ ≤ _ := by linarith only [x]
  rw [← mul_sub, abs_mul, Sense.abs_val, one_mul]
  exact h.djump

variable [JointAPI] [TranslateAPI] [BaseAPI] [LocalGeoAPI] [TimeAPI]

theorem cone (hw : Wide) {w : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    (v : Veil) {x : Wave} (hx : InCone w x) :
    InCone (w + N^(-0.7:ℝ)) (v.op x) := by
  let U := coneCut (w + N^(-0.7:ℝ)) - 1
  have zr : U ⊚ v.op ⊚ coneCut w = 0 := by
    refine MatOp.ext fun b a => ?_
    rw [MatOp.zero_get]
    by_contra hab
    obtain ⟨j,hj,h⟩ := crossed hab
    obtain ⟨i,h,hi⟩ := crossed h
    obtain ⟨_,_,h⟩ := hw.veil_op v h
    unfold U at hj
    joint_norm at hj hi
    obtain ⟨_,_,_,k,hk,hj⟩ := cjoint_support _ hj
    obtain ⟨t,s,d,l,hl,hi⟩ := cjoint_support _ hi
    rw [← t, ← s, ← d] at hi
    rw [← d] at hl
    split at hi
    next e =>
      rw [ite_eq_left (hw.cone_transfer h hw₀ hw₁ (near_deg hk) (near_deg hl) e), sub_self] at hj
      contradiction
    next => contradiction
  have hr : U.RowFin := by unfold U; joint_norm; apply rowFin_cjoint
  have e := congrArg (fun T : InkC => T x) zr
  unfold InCone at hx
  rw [hr.mul_ap, (instant_veil v).rowFin.mul_ap, hx] at e
  unfold U at e
  rw [MatOp.sub_ap, MatOp.one_ap, MatOp.zero_ap] at e
  exact sub_eq_zero.mp e

theorem rules (hw : Wide) : Press.Rules where
  local_piece := instant_piece
  localTime := instant_veil
  continuous := sheet_continuous
  mirror_op := mirror_piece
  piece_space := hw.piece_space
  piece_op := hw.piece_op
  veil_space := hw.veil_space
  veil_op := hw.veil_op
  cone := hw.cone
  mirror_space v :=
    ((instant_reflect.mul (instant_piece _)).iff_eq ((instant_piece _).mul instant_reflect)).mp
      (mirror_piece v)
  tt_op := tt_veil
  tt_space v := by
    have tt : LocalTime projectTT (fun _ => sprojectTT) :=
      .const (rowFin_jointDegree _) (colFin_jointDegree _)
    exact ((tt.mul (instant_veil _)).iff_eq ((instant_veil _).mul tt)).mp (tt_veil v)
  selfAdjoint_piece := dag_piece
  real_piece := real_piece

end Wide

variable [JointAPI] [TranslateAPI] [BaseAPI] [LocalGeoAPI] [TimeAPI]

theorem scalar {v : Hy Veil} (h : Veil.Scalar v) :
    Ev (v.op† = v.op ∧ cbarMat v.op = v.op ∧ ∀ t, (v.space t)† = v.space t) := by
  have : Ev (∀ u ∈ v, u.Symmetric) := ev_forall'.mpr fun u => ev_imp.mpr (h u)
  filter_upwards [this] with i hv
  obtain ⟨a,b⟩ := scalar_veil v hv
  exact ⟨a,b, ((instant_veil v).dag.iff_eq (instant_veil v)).mp a⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Printing.pressData

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing
