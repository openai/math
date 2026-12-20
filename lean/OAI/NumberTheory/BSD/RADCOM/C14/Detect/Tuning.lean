module
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Resonance
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Axis
public import OAI.NumberTheory.BSD.RADCOM.Mix.Shear
import OAI.NumberTheory.BSD.RADCOM.HMat.CS
import OAI.NumberTheory.BSD.RADCOM.Mix.Incidence

/-!
# Tuning a shear

Width and energy calculations for resonance.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect
open Mix OAI.NumberTheory.ShaFiniteness
open QMat (unitRow)
open scoped RealInnerProductSpace

structure Device (a : ℕ) where
  o : Optics
  ok : o.Valid
  p : Param
  size : o.Large p
  e : Fin p.d → ℤ
  digit : IsEdge e
  last : Post a
  k : Fin p.d → Post a
  spread : Spread k
  apart : ∀ i, last.Apart (k i)
  dir : ∀ i, (k i).lane.1 = last.lane.1
  t : Fin p.d → ℚ

variable {a : ℕ}

theorem y_ne (k : Post a) : yIx ≠ k.z := by
  unfold yIx Post.z ξ
  omega

theorem y_apart (k : Post a) : yFrame.Apart k.fr := by
  refine Frame.apart_iff.mpr ⟨pureFrame.valid y_color, k.valid, ?_⟩
  rw [yFrame, pureFrame.axes, Finset.disjoint_singleton_left, Frame.axes,
    Finset.mem_union, k.mark, Finset.mem_singleton, Frame.aux, mem_μsupp]
  rintro (h|⟨_,_,_,h⟩)
  · exact y_ne k h
  · unfold yIx μ at h
    omega

namespace Device

variable (d : Device a)

abbrev A : ℚ := d.p.A0
abbrev w : ℚ := 4*d.o.ω
abbrev c := d.o.tune d.e d.t
abbrev depth := ρ*d.o.ω
abbrev z := unitRow d.last.z
abbrev x (i) := unitRow (d.k i).z

abbrev fr := frames d.k
def bed := yFrame ⊔ d.fr
def hall := d.bed ⊔ d.last.fr

/-- Width starting from interference echo + dummy. -/
def initial := d.o.foot + rays d.k d.t d.A + d.w • d.last.ray 0

def pad := Optics.low (d.o.b/2) + rays d.k d.t (d.A/2)

/-- Width delivering the return. -/
def finalQ := d.pad + d.o.ω • d.last.ray d.c

abbrev n (i) := d.o.m * d.e i
def slant := d.o.row + ∑ i, d.n i • d.x i

def shear := d.hall.shear d.last.z d.slant
def wall := d.z + d.slant

/-- Restore from initial to this width; then unshear. -/
def pivot := d.finalQ.pull d.shear

theorem A_pos : 0 < d.A := Nat.cast_pos.mpr d.p.A0_pos
theorem w_pos : 0 < d.w := mul_pos (by norm_num) d.ok.ω_pos
theorem depth_pos : 0 < d.depth := mul_pos ρ_pos d.ok.ω_pos
theorem depth_lt : d.depth < d.o.ω := mul_lt_of_lt_one_left d.ok.ω_pos ρ_lt
theorem w_gt : 1 < d.w := by
  unfold w
  have : d.o.r + 2 < d.o.ω := d.ok.ω_le.trans_lt d.depth_lt
  linarith [d.ok.r_pos]

theorem y_le : yFrame ≤ d.bed := le_sup_left
theorem fr_le : d.fr ≤ d.bed := le_sup_right
theorem bed_le : d.bed ≤ d.hall := le_sup_left
theorem last_le : d.last.fr ≤ d.hall := le_sup_right

theorem k_le (i) : (d.k i).fr ≤ d.fr := fr_le_frames _ _

theorem pair : Set.Pairwise (Finset.univ : Finset (Fin d.p.d))
    (fun i j => (d.k i).fr.Apart (d.k j).fr) :=
  fun _ _ _ _ h => d.spread h

theorem sep : yFrame.Apart d.fr :=
  Frame.apart_finset_sup (pureFrame.valid y_color) (fun _ _ => y_apart _) d.pair

theorem sep' : d.bed.Apart d.last.fr :=
  d.sep.sup_left (y_apart _) (Frame.apart_finset_sup d.last.valid
    (fun i _ => d.apart i) d.pair).symm

theorem outside : d.last.z ∉ d.bed.axes := Finset.disjoint_right.mp d.sep'.disj d.last.z_axes

theorem last_row : d.hall.Row d.z := d.last.row.mono d.last_le.1

theorem wing_ok : d.fr.OK (rays d.k d.t d.A) := d.spread.ok _ d.A_pos

theorem base_ok : d.bed.OK (d.o.foot + rays d.k d.t d.A) :=
  d.ok.foot_ok.add d.wing_ok d.sep

theorem dummy_ok : d.last.OK (d.w • d.last.ray 0) d.w := d.last.ok_ray 0 d.w_pos

theorem initial_ok : d.hall.OK d.initial := d.base_ok.add d.dummy_ok.ok d.sep'

theorem low_ok : (yFrame (a := a)).OK (Optics.low (d.o.b/2)) :=
  pureFrame.ok y_color (half_pos d.ok.b_pos)

theorem half_ok : d.fr.OK (rays d.k d.t (d.A/2)) := d.spread.ok _ (half_pos d.A_pos)

theorem pad_ok : d.bed.OK d.pad := d.low_ok.add d.half_ok d.sep

theorem end_ok : d.last.OK (d.o.ω • d.last.ray d.c) d.o.ω := d.last.ok_ray d.c d.ok.ω_pos

theorem final_fits : d.hall.Fits d.finalQ (d.depth • d.z.sq) :=
  (d.end_ok.fits d.depth_lt).add_left d.pad_ok d.sep'

private theorem cols_sum {ι : Type} {t : Finset ι} {f : ι → QRow ℕ} {s}
    (h : ∀ i, (f i).Cols s) : (∑ i ∈ t, f i).Cols s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem can : d.hall.CanShear d.last.z d.slant := by
  have y := d.o.row_ok (a := a)
  have col : d.slant.Cols d.bed.mark :=
    (y.cols.mono d.y_le.1).add (cols_sum fun i => z_cols _
      ((d.k i).row.cols.mono ((d.k_le i).trans d.fr_le).1))
  exact ⟨d.sep'.valid, d.last_le.1 d.last.z_mem, col.mono d.bed_le.1,
    (col.mono d.bed.mark_sub).eq_zero d.outside (), y.integral.add
    (.sum fun i _ => (d.k i).row.integral.zsmul _)⟩

theorem wall_eq : d.z * d.shear = d.wall := d.can.unitRow

theorem wall_row : d.hall.Row d.wall := d.wall_eq ▸ d.can.row d.last_row

private theorem pull (Q : HMat ℕ) (Z : QMat ℕ ℕ) (q : ℚ) :
    (q • Q).pull Z = q • Q.pull Z := by
  simp only [← Rat.cast_smul_eq_qsmul ℝ, HMat.smul_pull]

theorem pivot_fits : d.hall.Fits d.pivot (d.depth • d.wall.sq) := by
  rw [← d.wall_eq, QMat.sq_mul, ← pull]
  exact d.can.fits d.final_fits

section Drift

/-- Difference of the two first auxiliary axes, for one post. -/
def off (i) := unitRow (d.k i).u - unitRow d.last.u

/-- Difference summed to move all center terms. -/
def drift := ∑ i, ((d.n i : ℚ) * d.t i) • d.off i

/-- Free restoration step. -/
def D := d.w • d.drift.sq

private theorem ray_u (k : Post a) : (unitRow k.u).Ray .E := by
  rw [← k.color_u]
  exact QMat.Graded.unitRow _

theorem D_step : d.D.Step :=
  let ray : d.drift.Ray .E := .sum fun i _ =>
    ((ray_u (d.k i)).sub (ray_u d.last)).rat_smul _
  (HMat.Step.sq ray).rat_smul d.w_pos.le

theorem D_width : d.D.Width d.hall.aux := by
  have cols : d.drift.Cols d.hall.aux := by
    refine cols_sum fun i => ?_
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    have h := Frame.aux_mono (((d.k_le i).trans d.fr_le).trans d.bed_le)
    exact ((QMat.cols_unitRow (h (d.k i).u_mem)).sub
      (QMat.cols_unitRow (Frame.aux_mono d.last_le d.last.u_mem))).smul _
  refine d.D_step.width ?_
  unfold D
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact cols.sq.smul _

private theorem val_u (k : Post a) (h : k.fr ≤ d.hall) :
    unitRow k.u * d.hall.incidence = unitRow (k.lane.1, 0) :=
  d.hall.unitRow_mul_incidence (h.2 (by simp)) 0

private theorem smul_row_mul {ι : Type} (q : ℚ) (v : QRow ℕ) (Z : QMat ℕ ι) :
    (q • v) * Z = q • (v * Z) := by
  simp only [← Rat.cast_smul_eq_qsmul ℝ, QMat.smul_mul]

theorem D_free : ⟪d.D, d.hall.gram⟫ = 0 := by
  have h : d.drift * d.hall.incidence = 0 := by
    rw [drift, QMat.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_row_mul, off, QMat.sub_mul,
      d.val_u _ (((d.k_le i).trans d.fr_le).trans d.bed_le),
      d.val_u _ d.last_le, d.dir, sub_self, smul_zero]
  rw [D, ← Rat.cast_smul_eq_qsmul ℝ, real_inner_smul_left,
    Frame.inner_sq_gram, h]
  simp

end Drift

section Cauchy

def centered (i) := d.x i - d.t i • unitRow (d.k i).u
def chord := ∑ i, (d.n i : ℚ) • d.centered i

theorem c_eq : d.c = ∑ i, (d.n i : ℚ) * d.t i := by
  unfold c Optics.tune n
  simp only [Finset.mul_sum, Int.cast_mul, mul_assoc]

theorem four :
    d.wall - d.c • unitRow d.last.u = d.o.row + d.chord + d.z + d.drift := by
  unfold wall slant chord centered drift off
  rw [c_eq, Finset.sum_smul]
  simp only [smul_sub, smul_smul, Finset.sum_sub_distrib,
    Int.cast_smul_eq_zsmul]
  abel

theorem pivot_eq :
    d.pivot = d.pad + d.o.ω • (d.o.row + d.chord + d.z + d.drift).sq := by
  have hz : d.last.z ∉ d.hall.aux := by simp [Post.z]
  have fixed : unitRow d.last.u * d.shear = unitRow d.last.u :=
    Frame.mul_shear_eq (QMat.cols_unitRow (Frame.aux_mono d.last_le d.last.u_mem))
      d.hall.aux_sub hz _
  have stable : d.pad.pull d.shear = d.pad :=
    Frame.pull_shear_eq d.pad_ok.width.on (Frame.axes_mono d.bed_le) d.outside _
  rw [pivot, finalQ, HMat.add_pull, stable, pull, Post.ray, ← QMat.sq_mul,
    QMat.sub_mul, smul_row_mul, fixed, ← d.four, ← d.wall_eq]

private theorem sq_smul (v : QRow ℕ) (r : ℚ) :
    (r • v).sq = r^2 • v.sq := by
  simp only [← Rat.cast_smul_eq_qsmul ℝ, QMat.sq_smul, Rat.cast_pow]

theorem low_le : d.w • d.o.row.sq ≤ Optics.low (d.o.b/2) := by
  rw [Optics.row, ← Int.cast_smul_eq_zsmul ℚ, sq_smul, smul_smul]
  exact smul_le_smul_of_nonneg_right (by unfold w; linarith [d.ok.margin])
    (unitRow _).sq_nonneg

theorem n_sq_sum :
    ∑ i, (d.n i : ℚ)^2 ≤ (d.o.m : ℚ)^2 * d.p.d := by
  calc
    _ ≤ ∑ _i : Fin d.p.d, (d.o.m : ℚ)^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [n, Int.cast_mul, mul_pow]
      refine mul_le_of_le_one_right (sq_nonneg _) ?_
      have : |(d.e i : ℚ)| ≤ 1 := by exact_mod_cast d.digit.1 i
      nlinarith [abs_le.mp this]
    _ = _ := by simp [mul_comm]

theorem chord_le : d.w • d.chord.sq ≤ rays d.k d.t (d.A/2) := by
  refine (smul_le_smul_of_nonneg_left
    (QMat.sq_sum_rat_le Finset.univ (fun i => (d.n i : ℚ)) d.centered)
    d.w_pos.le).trans ?_
  rw [smul_smul, rays, ← Finset.smul_sum]
  refine smul_le_smul_of_nonneg_right ?_
    (Finset.sum_nonneg (fun i _ => (d.centered i).sq_nonneg))
  refine (mul_le_mul_of_nonneg_left d.n_sq_sum d.w_pos.le).trans ?_
  unfold w A
  linarith [d.size.room]

private theorem cauchy (u v x y : QRow ℕ) :
    (u+v+x+y).sq ≤ (4:ℚ) • (u.sq + v.sq + x.sq + y.sq) := by
  simpa [Fin.sum_univ_four] using QMat.sq_sum_rat_le Finset.univ
    (fun _ => 1) ![u,v,x,y]

theorem pad_twice :
    d.pad + d.pad = d.o.foot + rays d.k d.t d.A := by
  rw [pad, add_add_add_comm]
  simp only [Optics.low, Optics.foot, pureQ, rays, ← Finset.smul_sum,
    ← add_smul, add_halves]

/-- Four-term Cauchy and width margins. -/
theorem dominate : d.pivot - d.D ≤ d.initial := by
  rw [sub_le_iff_le_add, pivot_eq, initial, ← pad_twice, Post.ray_zero,
    add_assoc d.pad, add_assoc d.pad]
  apply add_le_add le_rfl
  refine (smul_le_smul_of_nonneg_left (cauchy _ _ _ _) d.ok.ω_pos.le).trans ?_
  rw [smul_smul, mul_comm d.o.ω]
  simp only [smul_add]
  exact add_le_add (add_le_add (add_le_add d.low_le d.chord_le) le_rfl) le_rfl

end Cauchy

theorem initial_fits : d.hall.Fits d.initial (d.depth • d.wall.sq) :=
  (d.pivot_fits.add_aux d.D_width.neg).of_le d.initial_ok.width
    (by rw [← sub_eq_add_neg]; exact d.dominate)

end Device
end OAI.NumberTheory.BSD.RADCOM.C14.Detect
