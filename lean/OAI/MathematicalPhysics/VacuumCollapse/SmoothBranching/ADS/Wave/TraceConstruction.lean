module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TraceInput
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TraceCert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveTraceGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.StampReads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBEEZoom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Rendering the comparison and the wall gauge

First render two smooth fields:
* the comparison fill, projected to symmetric tensors;
* the gauge, with the **exact** rigid formula near the wall (hence
  exact matching of marked clocks and angles), and quotient of
  defining functions.

Also impose parity exactly. These changes to smooth realizations
preserve the symbol: all the operations here retain control of
derivatives (at least moderateness), with cutoffs
used only where they don't affect the symbol.

Next read prices of derivatives. The comparison thus works *including*
when skipping many scales, small tolerances which can require measuring
the entire discrepancy (not its pieces separately) and with the same gauge
throughout. Finish by collecting the finite tests and data to diagonalize.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TraceConstruction

set_option autoImplicit false

open Filter
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

noncomputable section

section
open SmoothBranching.Extensions
open Ultra ZoomCalc KCanvas Ext.G WGeo Trace.Future TraceData

local notation:max "χ " x:arg => rad (sp x)
local notation "r" => AxK.srad

section
variable [Request] [Design] [Block]

abbrev width : ℝ := s 390
local notation "B" => band width

/-- Slightly shortened tube, thick through the wall. -/
def zone : Set (KV 4) :=
  {p | p ∈ B ∧ ∃ t : K, |t| ≤ 1 ∧ High 0 (p 0 - t)}

lemma inside {p} (hp : p ∈ zone) : p ∈ TraceData.tube := by
  obtain ⟨hp, t, ht, h⟩ := hp
  have g : |p 0 - t| < |1| := h.abs_lt ExactPrice.one.low
  rw [abs_one] at g
  have := abs_add_le (p 0 - t) t
  rw [sub_add_cancel] at this
  exact ⟨hp, by linarith⟩

lemma ratify {p} (hp : p ∈ B) (ht : |p 0| ≤ 1) : p ∈ zone :=
  ⟨hp, p 0, ht, by rw [sub_self]; exact .zero⟩

lemma shift_zone {p q} (hp : p ∈ zone) (hq : q ∈ B)
    (h : High 0 (q 0 - p 0)) : q ∈ zone :=
  let ⟨_, t, ht, g⟩ := hp
  ⟨hq, t, ht, by simpa only [sub_add_sub_cancel] using h.add g⟩

lemma width_nonneg : 0 ≤ width := Nat.cast_nonneg _

lemma shrink : B ⊆ band 0 := band_anti width_nonneg

lemma disc_zone {p} (hp : p ∈ zone) : disc width p ⊆ zone :=
  fun _ h => shift_zone hp (disc_band hp.1 h)
    ((mem_disc.mp h).mono width_nonneg |>.apply 0)

lemma near_zone {p} (hp : p ∈ zone) : ∀ᶠ q in nhdsZ p, q ∈ zone :=
  mem_nhdsZ.mpr ⟨_, disc_zone hp⟩

variable [TraceData]

lemma b_mem [Stamp] [TraceInput] {p} (hp : p ∈ zone) : b p ∈ zone := by
  refine shift_zone hp ?_ ?_
  · simpa only [band, Set.mem_ofPred_eq, TraceInput.b_radius p (inside hp)] using hp.1
  · refine ⟨0.44 * s 600, ?_, (TraceInput.b_close p (inside hp)).apply 0⟩
    exact mul_pos (by norm_num) (Nat.cast_pos.mpr (s_pos (by decide)))

structure FillRender (g : Hy Rep) : Prop where
  smooth [UIdx] : ContDiff ℝ ∞ g
  symm [UIdx] (x) : (g x).IsSymm
  flip [UIdx] (x) : pull (g (Yard.flip x)) (-eta 4) = g x
  draws : ∀ p ∈ B, DrawsAt fill g p

structure GaugeRender [Puffer] [Outer] (a : Hy Canvas.Gauge) : Prop where
  smooth_map [UIdx] : ContDiff ℝ ∞ a.map
  smooth_scale [UIdx] : ContDiff ℝ ∞ a.scale
  zero [UIdx] : a.map 0 = 0
  flip [UIdx] (x) : a.map (Yard.flip x) = Yard.flip (a.map x) ∧ a.scale (Yard.flip x) = a.scale x
  mark : Ev (Mark (br a))
  exact_eq {p} {x : Hy (V 4)} : p ∈ zone → Reads p x →
    Ev (Canvas.factor 1 x = a.scale x * Canvas.factor 1 (a.map x))
  map : ∀ p ∈ zone, DrawsAt b a.map p
  scale : ∀ p ∈ zone, DrawsAt (fun _ => (1 : K)) a.scale p

end

/-! ## Parity -/

local notation "B" => band width
local notation "σ" => Yard.flip

lemma flip_flip (x) : σ (σ x) = x := by simp [Yard.flip]
lemma flip_zero : σ 0 = 0 := by simp [Yard.flip]
lemma flip_add (x y) : σ (x + y) = σ x + σ y := by
  simp only [Yard.flip, Pi.add_apply, sp_add, neg_add, tx_add]
lemma flip_sub (x y) : σ (x - y) = σ x - σ y :=
  eq_sub_of_add_eq (by rw [← flip_add, sub_add_cancel])
lemma flip_smul (t : ℝ) (x) : σ (t • x) = t • σ x := by
  rw [Yard.flip, sp_smul, ← smul_neg]; exact tx_smul ..

lemma cd_flip : ContDiff ℝ ∞ σ :=
  (contDiff_apply ℝ ℝ 0).tx contDiff_sp.neg

section
open AxK (parity parityM)
variable [Request] [Design] [Block] {p : KV 4}

lemma twice (p : KV 4) : parity (parity p) = p := by simp [parity]

lemma par_band (hp : p ∈ B) : parity p ∈ B := by
  have h : r (parity p) = r p := by simp [AxK.srad, parity]
  simpa only [band, Set.mem_ofPred_eq, h] using hp

lemma par_zone (hp : p ∈ zone) : parity p ∈ zone :=
  ⟨par_band hp.1, hp.2⟩

lemma draw_time : DrawsAt (fun p => p 0) (fun x => x 0) p := DrawsAt.id.apply 0
lemma draw_sp : DrawsAt ksp sp p := .pi (fun i => DrawsAt.id.apply i.succ)

lemma draw_tx {t : KV 4 → K} {v : KV 4 → KV 3} {y : Hy (V 4 → ℝ)} {z : Hy (V 4 → V 3)}
    (ht : DrawsAt t y p) (hv : DrawsAt v z p) :
    DrawsAt (fun q => ktx (t q) (v q)) (fun x => tx (y x) (z x)) p := by
  apply DrawsAt.pi
  intro i
  cases i using Fin.cases with
  | zero => exact ht
  | succ j => simpa only [ktx_succ, tx_succ] using hv.apply j

lemma draw_flip : DrawsAt parity σ p := draw_tx draw_time draw_sp.neg
lemma draw_two : DrawsAt (fun _ => (2 : K)) (fun _ => 2) p := .const (.ofNat 2)
lemma draw_half : DrawsAt (fun _ => (2 : K)⁻¹) (fun _ => 2⁻¹) p :=
  .const ((Reads.ofNat 2).inv two_ne_zero)

lemma near_band (hp : p ∈ B) : ∀ᶠ q in nhdsZ p, q ∈ B :=
  mem_nhdsZ.mpr ⟨_, disc_band hp⟩

/-! ## The fill -/

def sym (g : Rep) : Rep := fun x => (2 : ℝ)⁻¹ • (g x + (g x)ᵀ)

def reflectG (g : Rep) : Rep := fun x => pull (g (σ x)) (-eta 4)

variable [TraceData] [Stamp] [TraceInput]

lemma sym_draw (hp : p ∈ B) {g : Hy Rep} (hg : DrawsAt fill g p) :
    DrawsAt fill (sym g) p := by
  refine (draw_half.smul (hg.add hg.transpose)).congr ?_
  filter_upwards [near_band hp] with q hq
  rw [(TraceInput.symm q hq).eq, ← two_smul K, inv_smul_smul₀ two_ne_zero]

lemma reflect_draw (hp : p ∈ B) {g : Hy Rep} (hg : DrawsAt fill g (parity p)) :
    DrawsAt fill (reflectG g) p := by
  have mtx : DrawsAt (fun _ => parityM) (fun _ => -eta 4) p :=
    .const Geometry.read_eta.neg
  refine ((mtx.transpose.matrix_mul (hg.comp draw_flip)).matrix_mul mtx).congr ?_
  filter_upwards [near_band hp] with q hq
  have e := TraceInput.even _ (par_band hq)
  have t : parityMᵀ = parityM := by simp [parityM, keta]
  simpa only [AxK.EvenAt, twice, t] using e

theorem exists_fill [FilterTheory] : ∃ g, FillRender g := by
  obtain ⟨g, hm, ht, hs⟩ := TraceInput.regular.liftsOn.exists_smooth
    (fun p hp => ⟨disc_band hp, TraceInput.regular.hol p hp⟩)
  let f : Hy Rep := sym g
  have fd (p) (hp : p ∈ B) : DrawsAt fill f p :=
    sym_draw hp (hm.drawsAt ht (mem_nhdsZ.mp (near_band hp)))
  refine ⟨fun x => (2 : ℝ)⁻¹ • (f x + reflectG f x), ?_, ?_, ?_, ?_⟩
  · intro
    have cd : ContDiff ℝ ∞ f :=
      (contDiff_const (c := (2 : ℝ)⁻¹)).smul (hs.1.add hs.1.matrix_transpose)
    exact (contDiff_const (c := (2 : ℝ)⁻¹)).smul (cd.add
      ((contDiff_const.matrix_mul (cd.comp cd_flip)).matrix_mul contDiff_const))
  · intro i x
    have sf (x) : (f x).IsSymm := by
      simp [Matrix.IsSymm, f, sym, add_comm]
    exact ((sf x).add ((sf (σ x)).pull _)).smul _
  · intro i x
    rw [smul_pull, add_pull, reflectG, flip_flip, ← pull_mul, neg_mul_neg,
      eta_mul_eta, pull_one, add_comm]
    rfl
  · intro p hp
    refine (draw_half.smul
      ((fd _ hp).add (reflect_draw hp (fd _ (par_band hp))))).congr ?_
    exact Eventually.of_forall fun q => by
      dsimp only; rw [← two_smul K, inv_smul_smul₀ two_ne_zero]

/-! ## Raw gauge, vanishing at zero -/

structure MapRender (u : Hy (V 4 → V 4)) : Prop where
  smooth [UIdx] : ContDiff ℝ ∞ u
  flip [UIdx] (x) : u (σ x) = σ (u x)
  zero [UIdx] : u 0 = 0
  draws : ∀ p ∈ zone, DrawsAt b u p

lemma exists_raw [FilterTheory] : ∃ u, MapRender u := by
  have reg := TraceInput.b_regular.mono (t := zone) fun _ => inside
  obtain ⟨v, hm, ht, hs⟩ := reg.liftsOn.exists_smooth
    (fun p hp => ⟨disc_zone hp, reg.hol p hp⟩)
  have vd (p) (hp : p ∈ zone) : DrawsAt b v p :=
    hm.drawsAt ht (mem_nhdsZ.mp (near_zone hp))
  let w : Hy (V 4 → V 4) := fun x => (2 : ℝ)⁻¹ • (v x + σ (v (σ x)))
  have wd (p) (hp : p ∈ zone) : DrawsAt b w p := by
    refine (draw_half.smul ((vd p hp).add
      (draw_flip.comp ((vd _ (par_zone hp)).comp draw_flip)))).congr ?_
    filter_upwards [near_zone hp] with q hq
    rw [TraceInput.b_even _ (inside hq), twice, ← two_smul K, inv_smul_smul₀ two_ne_zero]
  refine ⟨fun x => w x - w 0, ?_, ?_, ?_, ?_⟩
  · intro
    exact ((contDiff_const (c := (2 : ℝ)⁻¹)).smul
      (hs.1.add (cd_flip.comp (hs.1.comp cd_flip)))).sub contDiff_const
  · intro i x
    have ww (x) : σ (w x) = w (σ x) := by
      unfold w
      rw [flip_smul, flip_add, flip_flip, flip_flip, add_comm]
    rw [flip_sub, ww, ww, flip_zero]
  · exact sub_self _
  · intro p hp
    have hb : (0 : KV 4) ∈ B := by
      left
      simpa [AxK.srad] using (half_pos K.pi_pos).le
    have h0 := (wd 0 (ratify hb (by simp))).reads Reads.zero
    rw [TraceInput.b_zero] at h0
    refine ((wd p hp).sub (.const h0)).congr ?_
    simp

end

/-! ## The guide -/

def turn (z : V 3) : Mat 3 3 := S3.rotate (S3.exp z)

lemma cd_turn : ContDiff ℝ ∞ turn :=
  cm_flat_iff.mp (S3.cm_rotate.comp S3.cd_exp)

lemma turn_ax (t : ℝ) :
    turn ((t / 2) • arr3 0 0 1) = (Ax.rotM t).submatrix Fin.succ Fin.succ := by
  rw [turn, S3.exp_az, S3.az_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma turn_rad (z v : V 3) : rad (turn z *ᵥ v) = rad v := S3.rotate_rad ..

lemma turn_twice (z v : V 3) : turn z *ᵥ turn (-z) *ᵥ v = v := by
  rw [Matrix.mulVec_mulVec, turn, turn, S3.exp_neg, ← S3.rotate_mul,
    mul_inv_cancel, S3.rotate_one, Matrix.one_mulVec]

section
variable [Request] [Design] [Block]

def kt (z : KV 3) : KMat 3 3 := KS3.rotate (KS3.exp z)

lemma kt_ax (t : K) (p : KV 4) :
    kt ((t / 2) • arr3 0 0 1) *ᵥ ksp p = ksp (AxK.rot t p) := by
  rw [kt, KS3.exp_az, KS3.az_mulVec]
  funext i; fin_cases i <;> rfl

lemma draw_turn {z} (hz : High 0 z) : DrawsAt kt turn z := by
  refine drawsAt_iff.mpr ?_
  filter_upwards [mem_nhdsZ.mpr (.disc 0 z)] with u hu x hx
  refine ⟨?_, AllJetAt.of_compact (isCompact_closedBall 0 1)
    (fun _ _ => cd_turn.contDiffAt) ?_⟩
  · exact hx.ks3_exp.rotate_entry
  · have h := (mem_disc.mp hu).add hz
    rw [sub_add_cancel] at h
    exact (hx.norm_lt_stepR h).mono fun e =>
      mem_closedBall_zero_iff.mpr (by simpa using e.le)

variable [Puffer] [Outer]

section
variable [UIdx]

def clock (x : V 4) : ℝ := Outer.rate * x 0 / (1 + Puffer.d0)

/-- Rigid gauge implementing the wall identification (before reversal). -/
def escort (x : V 4) : V 4 :=
  tx (clock x) (turn ((clock x / 2) • Puffer.ω) *ᵥ
    turn ((Outer.spin * x 0 / 2) • arr3 0 0 1) *ᵥ sp x)

lemma escort_rad (x) : χ (escort x) = χ x := by
  simp only [escort, sp_tx, turn_rad]

lemma escort_flip (x) : escort (σ x) = σ (escort x) := by
  simp only [escort, clock, Yard.flip, sp_tx, tx_zero, Matrix.mulVec_neg]

lemma cd_escort : ContDiff ℝ ∞ escort := by
  have t : ContDiff ℝ ∞ (fun x : V 4 => x 0) := contDiff_apply ℝ ℝ 0
  have k : ContDiff ℝ ∞ clock := (contDiff_const.mul t).div_const _
  exact k.tx ((cd_turn.comp ((k.div_const _).smul contDiff_const)).matrix_mulVec
    ((cd_turn.comp (((contDiff_const.mul t).div_const _).smul contDiff_const)).matrix_mulVec
      contDiff_sp))

end

variable [Stamp] [StampReads]

omit [Outer] in
lemma clock_den : ExactPrice 0 (1 + Stamp.d0) :=
  ExactPrice.one.add StampReads.d0_high

lemma draw_escort [TraceData] [TraceInput] [TraceMarker] {p} (hp : p ∈ zone) :
    DrawsAt guide escort p := by
  let f := fun p : KV 4 => rate * p 0 / (1 + Stamp.d0)
  have pt : Price 0 (p 0) :=
    (Price.ofNat 2).of_abs_le ((inside hp).2.trans (le_abs_self _))
  have pr : Price 0 rate := by simpa using TraceInput.rate_high.price.add Price.one
  have pl : Low 0 (2 : K) := by
    simpa only [map_ofNat] using (ExactPrice.real (by norm_num : (2 : ℝ) ≠ 0)).low
  have pa : Price 0 (arr3 (0 : K) 0 1) := by
    intro i
    fin_cases i
    · exact Price.zero
    · exact Price.zero
    · exact Price.one
  have hz : High 0 ((f p / 2) • Stamp.ω) := by
    simpa only [add_zero, sub_zero] using
      (((pr.mul pt).div clock_den.low).div pl).smul_high StampReads.omega_high
  have ha : High 0 ((spin * p 0 / 2) • arr3 (0 : K) 0 1) := by
    simpa only [add_zero, sub_zero] using
      ((TraceInput.spin_high.mul_price pt).div pl).smul_price pa
  have hd : DrawsAt f clock p :=
    ((DrawsAt.const TraceMarker.reads_rate).mul draw_time).div
      (.const (Reads.one.add StampReads.d0)) clock_den.ne_zero
  have chain {g : KV 4 → KV 3} {u : Hy (V 4 → V 3)}
      (hg : DrawsAt g u p) (hz : High 0 (g p)) :
      DrawsAt (fun q => kt (g q)) (fun x => turn (u x)) p :=
    (draw_turn hz).comp hg
  have z := chain ((hd.div draw_two two_ne_zero).smul (.const StampReads.omega)) hz
  have da : DrawsAt (fun _ => arr3 (0 : K) 0 1) (fun _ => arr3 0 0 1) p :=
    .const (.arr3 .zero .zero .one)
  have a := chain
    ((((DrawsAt.const TraceMarker.reads_spin).mul draw_time).div draw_two two_ne_zero).smul da) ha
  refine (draw_tx hd (z.mulVec (a.mulVec draw_sp))).congr ?_
  simp only [kt_ax]
  exact EventuallyEq.rfl

end

section
open Canvas

lemma wall_sp {x : V 4} (h : χ x = π / 2) :
    (π / 2) • (sph.toSph (sp (Yard.toDisk x))).val = sp x := by
  change (π / 2) • (sph.toSph (sp (polarToDisk x))).val = sp x
  have hp := half_pos Real.pi_pos
  have hx : x ∈ polarToDisk.source := mem_polarToDisk.mpr (by linarith)
  have he : sp (polarToDisk x) ≠ 0 := rad_pos_iff.mp (by
    rw [rad_polarToDisk hx, h, show π / 2 / 2 = π / 4 by ring, Real.tan_pi_div_four]
    exact one_pos)
  rw [sph.toSph, dite_eq_left he]
  dsimp only
  rw [PolarBound.direction hx, dir, h, smul_inv_smul₀ hp.ne']

variable [Request] [Design] [Block] [Puffer] [UIdx]

lemma wall_mark {x : V 4} (h : χ x = π / 2) :
    edge 1 (Yard.labMark (Yard.toDisk x)) =
      tx ((1 + Puffer.d0) * x 0) (turn ((x 0 / 2) • Puffer.ω) *ᵥ sp x) := by
  have tm : Yard.toDisk x 0 = x 0 := by
    change polarToDisk x 0 = _
    rw [polarToDisk_formula, tx_zero]
  simp only [edge, Yard.labMark, tm, div_one]
  simp only [Yard.turn, S2.rotate, ← Matrix.mulVec_smul, wall_sp h, turn]

variable [Outer] [Canvas.API]

lemma escort_mark {x : V 4} (hx : χ x = π / 2) (hd : 1 + Puffer.d0 ≠ 0) :
    Yard.labMark (Yard.toDisk (timeFlip (escort (timeFlip x)))) = Outer.twist.mark x := by
  have hw : χ (timeFlip (escort (timeFlip x))) = π / 2 := by simpa [escort_rad]
  rw [← Canvas.API.mark_edge one_pos (Yard.labMark _), wall_mark hw]
  apply congrArg (mark 1)
  have hc : clock (timeFlip x) = -clock x := by simp [clock, neg_div]
  rw [escort, hc, timeFlip_coord x, sp_timeFlip, timeFlip_tx, tx_zero, sp_tx,
    neg_neg, neg_div, neg_smul, turn_twice, turn_ax, mul_neg, clock,
    mul_div_cancel₀ _ hd]
  rfl

end

/-! ## Splice and scale -/

section

def cut (x : V 4) : ℝ := Real.smoothTransition (4 * χ x ^ 2 - 5)

def extra (x : V 4) : ℝ := Real.smoothTransition (χ x ^ 2 - 2)

local notation "z" => Canvas.factor 1

/-- Reciprocal of the defining function in the region of the splice. -/
def patch (x : V 4) : ℝ := z x / (z x ^ 2 + extra x)

lemma cd_cut : ContDiff ℝ ∞ cut := by
  unfold cut
  simp only [rad_sq]
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_sp.dotProduct contDiff_sp)).sub contDiff_const)

lemma cut_small {x : V 4} (hx : χ x ≤ 1) : cut x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [rad_nonneg (sp x)])

lemma cut_large {x : V 4} (hx : 1.25 ≤ χ x) : cut x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

lemma patch_den (x : V 4) : 0 < z x ^ 2 + extra x := by
  rcases le_or_gt (χ x) 1.5 with h | h
  · exact add_pos_of_pos_of_nonneg
      (pow_pos (Canvas.factor_pos one_pos (by linarith [Real.pi_gt_three])) _)
      (Real.smoothTransition.nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.smoothTransition.pos_of_pos (by nlinarith))

lemma patch_mul {x : V 4} (hx : χ x ≤ 1.4) : patch x * z x = 1 := by
  have e : extra x = 0 :=
    Real.smoothTransition.zero_of_nonpos (by nlinarith [rad_nonneg (sp x)])
  rw [patch, div_mul_eq_mul_div]
  apply (div_eq_iff (patch_den x).ne').mpr
  rw [e]; ring

lemma flip_rad (x : V 4) : χ (σ x) = χ x := by simp [Yard.flip]

lemma cd_z [Canvas.API] : ContDiff ℝ ∞ z :=
  Canvas.API.smooth_factor.comp (contDiff_const.prodMk contDiff_id)

lemma cd_patch [Canvas.API] : ContDiff ℝ ∞ patch := by
  refine cd_z.div ((cd_z.pow 2).add ?_) (fun x => (patch_den x).ne')
  unfold extra
  simp only [rad_sq]
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_sp.dotProduct contDiff_sp).sub contDiff_const)

variable [Request] [Design] [Block] {p : KV 4}

lemma fixed [TransferTheory] (hp : p ∈ zone) {f : V 4 → ℝ} (hf : ContDiff ℝ ∞ f) :
    DrawsAt (shadowZ (KV 4) K f) f p := by
  have h : TameZ f zone := by
    refine tameZ_iff.mpr (fun q hq x hx => AllJetAt.of_compact (isCompact_closedBall 0 3)
      (fun _ _ => hf.contDiffAt) ?_)
    have ht : Ev (|x 0| < 3) :=
      (hx 0).abs.ev_lt (.ofNat 3) ((inside hq).2.trans_lt (by norm_num))
    filter_upwards [ht, Geometry.raw_in (shrink hq.1) hx] with i ht hr
    rw [mem_closedBall_zero_iff, ← tx_sp x, norm_tx, Real.norm_eq_abs]
    exact max_le ht.le ((norm_le_rad _).trans (hr.trans (by norm_num)))
  exact h.models_shadowZ.drawsAt h (mem_nhdsZ.mp (near_zone hp))

variable [Puffer] [Outer] [TraceData] [Stamp] [TraceInput]
  [StampReads] [TraceMarker] [TransferTheory] [FilterTheory]

/-- Splice the rigid formula in on a fixed annulus. -/
lemma exists_rigid :
    ∃ u, MapRender u ∧ ∀ [UIdx] (x), 1.25 ≤ χ x → u x = escort x := by
  obtain ⟨v, hv⟩ := exists_raw
  let u : Hy (V 4 → V 4) := fun x => v x + cut x • (escort x - v x)
  refine ⟨u, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hv.smooth.add (cd_cut.smul (cd_escort.sub hv.smooth))
  · intro i x
    simp only [u, hv.flip, cut, flip_rad, escort_flip, flip_add, flip_smul, flip_sub]
  · intro
    simp [u, cut_small (x := 0) (by simp), hv.zero]
  · intro p hp
    have vd := hv.draws p hp
    refine (vd.add ((fixed hp cd_cut).smul ((draw_escort hp).sub vd))).congr ?_
    filter_upwards [near_zone hp] with q hq
    rcases le_or_gt 1 (r q) with h | h
    · rw [TraceInput.b_guide (inside hq) h, sub_self, smul_zero, add_zero]
    · have hx := Reads.rep q
      have hc : shadowZ (KV 4) K cut q = 0 :=
        ((fixed hq cd_cut).reads hx).eq Reads.zero
          (((Geometry.read_rad hx).ev_lt Reads.one h).mono fun hr => cut_small hr.le)
      rw [hc, zero_smul, add_zero]
  · intro i x hx
    simp [u, cut_large hx]

/-- The gauge. On the collar the radial coordinate matches and we can use scale 1;
further in, use the factor ratio (via the patched reciprocal). -/
theorem exists_gauge [Canvas.API] : ∃ a, GaugeRender a := by
  obtain ⟨u, hu, hr⟩ := exists_rigid
  let f : Hy (V 4 → ℝ) := fun x => 1 + (z x - z (u x)) * patch (u x)
  have rad [UIdx] {x} (hx : 1.25 ≤ χ x) : z (u x) = z x := by
    simp only [hr x hx, Canvas.factor, escort_rad]
  have wall [UIdx] {x} (hx : 1.25 ≤ χ x) : f x = 1 := by
    simp only [f, rad hx, sub_self, zero_mul, add_zero]
  refine ⟨⟨u, f⟩, hu.smooth, ?_, hu.zero, ?_, ?_, ?_, hu.draws, ?_⟩
  · change ∀ [UIdx], ContDiff ℝ ∞ f
    exact contDiff_const.add
      ((cd_z.sub (cd_z.comp hu.smooth)).mul (cd_patch.comp hu.smooth))
  · intro i x
    refine ⟨hu.flip x, ?_⟩
    change f (σ x) = f x
    simp only [f, patch, extra, Canvas.factor, hu.flip, flip_rad]
  · have hd : Ev (0 < |1 + Puffer.d0|) :=
      Reads.zero.ev_lt (Reads.one.add StampReads.d0).abs (abs_pos.mpr clock_den.ne_zero)
    refine hd.mono ?_
    intro i hi x hx _
    have h : 1.25 ≤ χ (Canvas.timeFlip x) := by
      rw [Canvas.sp_timeFlip, hx]; linarith only [Real.pi_gt_three]
    refine ⟨wall h, ?_⟩
    change Yard.labMark (Yard.toDisk (Canvas.timeFlip (u _))) = _
    rw [hr _ h]
    exact escort_mark hx (abs_pos.mp hi)
  · intro p x hp hx
    change Ev (z x = f x * z (u x))
    rcases ev_or.mp (Ev.of_forall (le_total 1.25 (χ x))) with hrx | hrx
    · exact hrx.mono fun e => by rw [wall e, rad e, one_mul]
    · have low := (Geometry.read_rad hx).le (.real 1.25) hrx
      have h : Ev (χ (u x) < 1.4) := by
        refine (Geometry.read_rad ((hu.draws p hp).reads hx)).ev_lt (.real 1.4) ?_
        rw [TraceInput.b_radius _ (inside hp)]
        exact low.trans_lt (K.real_strictMono (by norm_num))
      exact h.mono fun e => by
        unfold f; rw [add_mul, mul_assoc, patch_mul e.le, mul_one, one_mul]; abel
  · intro p hp
    have draw := hu.draws p hp
    have back := b_mem hp
    have d := ((Geometry.draw_factor (shrink hp.1)).sub
      ((Geometry.draw_factor (shrink back.1)).comp draw)).mul ((fixed back cd_patch).comp draw)
    refine (DrawsAt.one.add d).congr ?_
    filter_upwards [near_zone hp] with q hq
    simp only [factor, TraceInput.b_radius _ (inside hq), sub_self, zero_mul, add_zero]

end

/-! ## Budgets for finite tests -/

variable [Request] [Design] [Block]

omit [Block] in
lemma c_gap : (c 180 : ℝ) + 1 ≤ c 181 := by
  exact_mod_cast (Slot.lt_step _).trans_le (c_step (p := 180) (q := 181)
    (by decide) (by decide) (by decide))

lemma stamp_width : (c 156 : ℝ) ≤ width := by
  rw [← s_eq_c (by decide : Slot.Coarse 156)]
  exact Nat.cast_le.mpr ((Slot.lt_step _).le.trans (s_step (by decide) (by decide) (by decide)))

lemma slot_gap : 200 * ((s 210 : ℝ) * width) < s 600 := by
  have h : s 210 ≤ s 390 := (Slot.lt_step _).le.trans
    (s_step (by decide) (by decide) (by decide))
  have h200 : 200 ≤ s 390 := le_trans
    (le_trans ((by decide : 200 ≤ 2 ^ 8).trans (Nat.pow_le_pow_right (by decide) (by decide)))
      (Slot.base_step Request.k).le)
    (s_start (by decide))
  have hw : 3 ≤ s 390 := by omega
  have cube : (s 390)^3 < s 600 :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (Nat.le_add_right_of_le hw))
      ((Slot.pow_step _).trans_le (s_step (by decide) (by decide) (by decide)))
  have hle := Nat.mul_le_mul h200 (Nat.mul_le_mul_right (s 390) h)
  unfold width
  exact_mod_cast lt_of_le_of_lt hle (by simpa [pow_succ, ← mul_assoc] using cube)

lemma wide_b : width < 0.44 * s 600 := by
  have ht : (1 : ℝ) ≤ s 210 := Nat.one_le_cast.mpr (s_pos (by decide))
  linarith only [le_mul_of_one_le_left width_nonneg ht, slot_gap, width_nonneg]

lemma adjust [UIdx] : accuracy = stepR (0.435 * s 600) := by
  rw [accuracy, M, S_eq_s, stepR_eq, Block.zoom_eps, mul_comm, Real.rpow_mul d_pos.le]

lemma adjusted_loss [UIdx] (q : ℚ) :
    m * loss (d ^ (S q : ℝ)) = stepR ((s 800 : ℝ) - c 181 * (s q : ℝ)) := by
  rw [m, loss, S_eq_s, S_eq_s, inv_pow, stepR_eq, Block.zoom_eps, sub_eq_add_neg,
    Real.rpow_add d_pos, Real.rpow_neg d_pos.le, mul_comm (c 181 : ℝ), Real.rpow_mul d_pos.le,
    Real.rpow_natCast _ (c 181)]

section
variable [TransferTheory]
variable {Y S' : Type}
  [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [NormedAddCommGroup S'] [NormedSpace ℝ S'] [Reps Y S'] [RepsCart Y S']
  {p : KV 4} {x : Hy (V 4)} {f : KV 4 → Y} {g : Hy (V 4 → S')}

/-- From symbol prices to actual estimates, assuming a bound on the price of
values throughout the disc, with enough slack (order × width-slot). -/
lemma cap {e v : ℝ} {A : Hy ℝ} (hx : Reads p x)
    (hd : ∀ q ∈ disc width p, DrawsAt f g q)
    (ho : Hol f (disc width p))
    (hp : ∀ q ∈ disc width p, Price e (f q))
    (hs : ∀ [UIdx], A = stepR v)
    (hv : v < e - s 210 * width) : Ev (Cap A g x) := by
  have h := (modelsOn_of_drawsAt hd).rate_of_hol (tameZ_of_drawsAt hd) ho hp mem_disc_self hx
  have hall : Ev (∀ i ∈ Finset.Iic (s 210), ‖iteratedFDeriv ℝ i g x‖ ≤ A) := by
    apply (Finset.Iic (s 210)).eventually_all.mpr
    intro i hi
    have lt := hv.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.mem_Iic.mp hi)) width_nonneg) e)
    exact (thin_lt (h i).2 lt).mono fun h => hs.symm ▸ (le_abs_self _).trans h.le
  refine Ev.and (h _).1 (hall.mono fun ha => jnorm_le_iff.mpr ?_)
  exact fun i hi => ha i (Finset.mem_Iic.mpr hi)

lemma accurate (hp : p ∈ zone) (hx : Reads p x)
    (hd : ∀ q ∈ zone, DrawsAt f g q)
    (ho : Hol f (disc width p))
    (he : ∀ q ∈ zone, Price (0.44 * s 600) (f q)) :
    Ev (Cap accuracy g x) :=
  cap hx (fun _ h => hd _ (disc_zone hp h)) ho (fun _ h => he _ (disc_zone hp h))
    adjust (by linarith only [slot_gap])

end

local notation "T" => Canvas.tube 0.65

lemma raw {x : Hy (V 4)} (hm : Ev (x ∈ T)) : ∃ p ∈ zone, Reads p x := by
  have h : Moderate ‖x‖ := by
    refine .trans (.of_abs_le ?_) (Moderate.const 2)
    refine hm.mono ?_
    intro i h
    rw [abs_norm, ← tx_sp x, norm_tx, Real.norm_eq_abs]
    exact (max_le (h.2.trans (by norm_num))
      ((norm_le_rad _).trans (h.1.trans (by linarith only [Real.pi_lt_four])))).trans
        (le_abs_self 2)
  obtain ⟨p, hx⟩ := h.exists_norm_value (A := KV 4)
  refine ⟨p, ratify ?_ ?_, hx⟩
  · exact .inl ((Geometry.read_rad hx).le
      ((Reads.real π).div (.ofNat 2) two_ne_zero) (hm.mono fun h => h.1))
  · exact (hx 0).abs.le Reads.one (hm.mono fun h => h.2.trans (by norm_num))

variable {p : KV 4} {x : Hy (V 4)} {g : Hy Rep} {a : Hy Canvas.Gauge}

section
variable [TraceData] [Stamp] [TraceInput]

lemma center (hg : FillRender g) {t : Hy ℝ} (ht : Ev (|t| ≤ 0.65)) :
    Ev (‖g (tx t 0) - eta 4‖ ≤ m * loss h) := by
  obtain ⟨p, hp, hx⟩ := raw (x := tx t 0) (ht.mono fun ht => by
    constructor
    · simpa using (half_pos Real.pi_pos).le
    · simpa)
  have hu : Reads (p 0) t := hx 0
  have he : ktx (p 0) 0 = p := (hu.ktx Reads.zero).uniq hx
  have price := TraceInput.center (inside hp).2
  rw [he] at price
  have h := ((hg.draws p hp.1).reads hx).sub Geometry.read_eta
  have hv : (s 800 : ℝ) - c 181 * (s 400 : ℝ) < s 800 - c 180 * (s 400 : ℝ) :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right (by linarith only [c_gap])
      (Nat.cast_pos.mpr (s_pos (by decide)))) _
  exact (h.price_norm_raw_iff.mp price _ hv).mono fun e => e.le.trans (adjusted_loss 400).ge

lemma hol_fill (hp : p ∈ zone) : Hol fill (disc width p) :=
  TraceInput.regular.hol p hp.1

lemma hol_b (hp : p ∈ zone) : Hol b (disc width p) :=
  TraceInput.b_regular.hol p (inside hp)

lemma small [Puffer] [Outer] [Canvas.EmptyAPI] [TransferTheory] [Transit]
    (hg : FillRender g) (ha : GaugeRender a) (hm : Ev (x ∈ T)) :
    Ev (Cap accuracy (g - Canvas.emptyMetric) x ∧ Cap accuracy (a.map - id) x ∧
      Cap accuracy (fun y => a.scale y - 1) x ∧
      Canvas.factor 1 x = a.scale x * Canvas.factor 1 (a.map x)) := by
  obtain ⟨p, hp, hx⟩ := raw hm
  refine Ev.and ?_ (.and ?_ (.and ?_ (ha.exact_eq hp hx)))
  · exact accurate hp hx
      (fun q h => (hg.draws q h.1).sub (Geometry.draw_empty (shrink h.1)))
      ((hol_fill hp).sub
        ((Transit.regular_empty.weaken width_nonneg).hol _ (shrink hp.1)))
      (fun _ h => TraceInput.close _ (inside h))
  · exact accurate hp hx (fun q h => (ha.map q h).sub .id)
      ((hol_b hp).sub .id) (fun _ h => TraceInput.b_close _ (inside h))
  · refine accurate hp hx (fun q h => (ha.scale q h).sub .one) (.const _) ?_
    intro q _
    rw [sub_self]
    exact .zero

lemma b_disc (hp : p ∈ zone) : b p ∈ disc width p :=
  ⟨_, wide_b, TraceInput.b_close _ (inside hp)⟩

lemma b_maps (hp : p ∈ zone) : Set.MapsTo b (disc width p) (disc width (b p)) := by
  intro q h
  rw [disc_eq (b_disc hp), ← disc_eq h]
  exact b_disc (disc_zone hp h)

end

/-! ## Pulling back the lab metric -/

lemma stamp_band (hp : p ∈ B) : toDisk p ∈ Stamp.band := by
  have h := through width_nonneg hp
  simp only [Set.mem_ofPred_eq, srad_eq] at h
  exact h.imp_right fun h => h.mono stamp_width

lemma hol_pull [ArcTheory] {l : KV 4 → KV 4} {k : KV 4 → KMat 4 4}
    (hl : Hol l (disc width p)) (hk : Hol k (disc width (l p)))
    (hm : Set.MapsTo l (disc width p) (disc width (l p))) :
    Hol (pullback l k) (disc width p) := by
  have j : Hol (Cal.Jac l) (disc width p) :=
    fun _ ha hs i j => (hl.apply i).hol_difZ_const (.disc ..) (Pi.single j 1) ha hs
  have t : Hol (fun q => (Cal.Jac l q)ᵀ) (disc width p) :=
    fun _ ha hs i k => j ha hs k i
  exact (t.mul (hk.comp hl hm)).mul j

section
variable [Stamp]

def polar := pullback toDisk Stamp.g

variable [Puffer] [StampReads]

lemma hol_polar [Transit] [ArcTheory] (hp : p ∈ B) : Hol polar (disc width p) :=
  hol_pull ((Transit.regular_toDisk.weaken width_nonneg).hol _ (shrink hp))
    ((StampReads.regular.weaken stamp_width).hol _ (stamp_band hp))
    (Transit.maps_disc width_nonneg (shrink hp))

lemma draw_polar [TransferTheory] (hp : p ∈ B) :
    DrawsAt polar (Yard.polar Puffer.g) p := by
  have j := Geometry.draw_jac (shrink hp)
  have m : DrawsAt (Stamp.g ∘ toDisk) (Puffer.g ∘ Yard.toDisk) p := by
    refine drawsAt_iff.mpr ?_
    filter_upwards [near_band hp] with q h y hy
    have d := Geometry.draw_toDisk (shrink h)
    exact ⟨StampReads.models (stamp_band h) (d.reads hy),
      (d.jet hy).comp_left (StampReads.tame.jet (stamp_band h) (d.reads hy))⟩
  exact (j.transpose.matrix_mul m).matrix_mul j

variable [TraceData] [TraceInput]

lemma hol_body [Transit] [ArcTheory] (hp : p ∈ zone) :
    Hol (pullback b polar) (disc width p) :=
  hol_pull (hol_b hp) (hol_polar (b_mem hp).1) (b_maps hp)

variable [TransferTheory] [Outer]

lemma draw_body (ha : GaugeRender a) (hp : p ∈ zone) :
    DrawsAt (pullback b polar) (a.act (Yard.polar Puffer.g)) p := by
  have u : DrawsAt (pullback b polar)
      (Coord.pullback a.map (Yard.polar Puffer.g)) p :=
    (ha.map _ hp).pull_coord (draw_polar (b_mem hp).1)
  refine (((ha.scale p hp).pow 2).smul u).congr ?_
  simp

/-- Apply the transfer estimate to the discrepancy itself. -/
lemma compare [ArcTheory] [Transit] (ha : GaugeRender a) (hg : FillRender g) (hm : Ev (x ∈ T)) :
    Ev (Cap (m * loss M) (a.act (Yard.polar Puffer.g) - g) x) := by
  obtain ⟨p, hp, hx⟩ := raw hm
  refine cap hx ?_ ((hol_body hp).sub (hol_fill hp))
    (fun _ h => TraceInput.compare _ (inside (disc_zone hp h))) (adjusted_loss 600) ?_
  · intro q h
    have hq := disc_zone hp h
    exact (draw_body ha hq).sub (hg.draws _ hq.1)
  · have hn : (0 : ℝ) ≤ s 600 := Nat.cast_nonneg _
    linarith only [slot_gap, mul_le_mul_of_nonneg_right c_gap hn, hn]

end

/-! ## Interior residual -/

open Ext Ext.EE

lemma interior (hx : Reads p x) (hm : Ev (χ x ≤ 0.225)) {q} (hq : q ∈ disc width p) :
    r q ≤ 0.24 := by
  have hp := (Geometry.read_rad hx).le (.real 0.225) hm
  obtain ⟨_, hv, h⟩ := disc_anti width_nonneg hq
  have h : High 0 (r q - r p) := ⟨_, hv, price_srad_sub h⟩
  have e := h.abs_lt (ExactPrice.real (by norm_num : (0.01 : ℝ) ≠ 0)).low
  norm_num [map_ofNat] at hp e
  linarith only [hp, (abs_lt.mp e).2]

variable [TraceData] [Stamp] [TraceInput] [TransferTheory]

/-- Ricci residual: tighter budget, but vanishes at symbol level throughout
a neighborhood of each point being tested. -/
lemma residual (hg : FillRender g)
    (ht : Ev (|x 0| ≤ 0.65)) (hr : Ev (χ x ≤ 0.225)) :
    Ev (Cap m (res g) x) := by
  obtain ⟨p, hp, hx⟩ := raw ((hr.and ht).mono fun h =>
    ⟨h.1.trans (by linarith only [Real.two_le_pi]), h.2⟩)
  have vac := fun q (hq : q ∈ disc width p) =>
    TraceInput.vacuum (interior hx hr hq) (inside (disc_zone hp hq)).2
  let k := fun q => Spot.ricci (phys fill) q + (3 : K) • phys fill q
  have hk : Set.EqOn k (fun _ => 0) (disc width p) := fun _ h => (vac _ h).2
  refine cap (e := (s 800 : ℝ) + 1 + s 210 * width) (v := s 800) hx ?_
    ((Hol.const _).congr hk.symm) ?_ ?_ (by linarith only)
  · intro q hq
    have qb := (disc_zone hp hq).1
    have hn := (vac q hq).1.ne_zero
    have hz : factor q ≠ 0 := by
      intro hz
      exact hn (by simp [phys, hz])
    have hd := Geometry.draw_factor (shrink qb)
    have d : DrawsAt (phys fill) (Canvas.phys 1 g) q :=
      ((hd.pow 2).inv (pow_ne_zero _ hz)).smul (hg.draws q qb)
    exact (d.ricci_coord hn).add ((DrawsAt.const (.ofNat 3)).smul d)
  · intro q h; rw [hk h]; exact .zero
  · intro; rw [stepR_eq]; rfl

/-! ## Collecting the certificate -/

variable [Puffer] [Outer] [StampReads] [Canvas.EmptyAPI] [ArcTheory] [Transit]

lemma test (hg : FillRender g) (ha : GaugeRender a) : Ev (Test g Puffer.g a) := by
  have box : Ev (∀ x ∈ T,
      (Cap accuracy (g - Canvas.emptyMetric) x ∧ Cap accuracy (a.map - id) x ∧
        Cap accuracy (fun y => a.scale y - 1) x ∧
        Canvas.factor 1 x = a.scale x * Canvas.factor 1 (a.map x)) ∧
      Cap (m * loss M) (a.act (Yard.polar Puffer.g) - g) x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hm =>
      (small hg ha hm).and (compare ha hg hm)
  have res : Ev (∀ x : V 4, |x 0| ≤ 0.65 → χ x ≤ 0.225 → Cap m (res g) x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h => ev_imp.mpr (residual hg h)
  have ct : Ev (∀ t, |t| ≤ 0.65 → ‖g (tx t 0) - eta 4‖ ≤ m * loss h) :=
    ev_forall.mpr fun _ => ev_imp.mpr (center hg)
  filter_upwards [box, res, ct] with i h res ct
  exact {
    smooth := hg.smooth
    symm := hg.symm
    flip := hg.flip
    close x hx := (h x hx).1.1
    center := ct
    residual := res
    zero := ha.zero
    parity := ha.flip
    exact_gauge x hx := ⟨Eventually.of_forall fun _ =>
      ⟨ha.smooth_map.contDiffAt, ha.smooth_scale.contDiffAt⟩, (h x hx).1.2.2.2⟩
    map x hx := (h x hx).1.2.1
    scale x hx := (h x hx).1.2.2.1
    compare x hx := (h x hx).2 }

variable [Canvas.API] [TraceMarker] [FilterTheory]

public theorem existence : ∃ t : Trace, (@TraceReads _ _ _ _ t ∧ @TraceFin _ _ _ _ _ t) := by
  obtain ⟨g, hg⟩ := exists_fill
  obtain ⟨a, ha⟩ := exists_gauge
  let : Trace := ⟨Canvas.rev g, br a⟩
  have e : (fun [UIdx] => Canvas.rev Trace.fill) = (fun [UIdx] => g) :=
    funext (fun _ => Canvas.rev_rev _)
  exact ⟨inferInstance, ⟨e.symm ▸ modelsOn_of_drawsAt hg.draws, e.symm ▸ tameZ_of_drawsAt hg.draws⟩,
    ⟨(test hg ha).mono (fun h => by
      change Test (Canvas.rev (Canvas.rev g)) _ (br (br a))
      rwa [Canvas.rev_rev, br_br]), ha.mark⟩⟩

@[instance_reducible, expose]
public def build : Trace := existence.choose

public theorem read : @TraceReads _ _ _ _ build := existence.choose_spec.1
public theorem cert : @TraceFin _ _ _ _ _ build := existence.choose_spec.2

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.TraceConstruction.build
  SmoothBranching.ADS.Wave.TraceConstruction.read SmoothBranching.ADS.Wave.TraceConstruction.cert

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TraceConstruction
