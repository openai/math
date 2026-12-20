module
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Axis
import OAI.NumberTheory.BSD.RADCOM.HMat.Cross

/-!
# Interference geometry

The plane (v and y axes). A diffraction grating made of graph walls,
one per arm; two kernel tests certifying the interference.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect.Optics
open Mix
open QMat hiding mul_smul mul_zero zero_mul add_mul mul_add sub_mul mul_sub

variable {a : ℕ} {E : Curve}

abbrev plane : Frame a := vFrame ⊔ yFrame

theorem v_y_apart : (vFrame (a := a)).Apart yFrame :=
  ⟨pureFrame.valid v_color, pureFrame.valid y_color, by simp [v_ne]⟩

theorem plane_slots : (plane (a := a)).slots = ∅ := by simp [plane]

/-- Left factor probe; right factor probe. -/
abbrev vp := unitCol vIx
abbrev yp := unitCol yIx

theorem v_yp : vAxis * yp = 0 := by
  rw [unitRow_mul_unitCol, ite_eq_right v_ne]
theorem y_vp : yAxis * vp = 0 := by
  rw [unitRow_mul_unitCol, ite_eq_right v_ne.symm]

theorem one_cell_ne : (1 : QMat Unit Unit) ≠ 0 := by
  intro h
  have := congrArg (fun A : QMat Unit Unit => A () ()) h
  simp [one_apply] at this

variable (o : Optics)

/-- Frame width with the head and a variable low width. -/
def planeQ (b : ℚ) := o.head + low b

theorem plane_sub_jet (b) (g : E.dyadic) :
    o.planeQ b - (o.jetStep g).dec = o.planeQ (b - o.h) := by
  rw [jet_dec, planeQ, add_sub_assoc, pureFrame.q_sub]
  rfl

theorem plane_sub_final (b) (t : E.dyadic) :
    o.planeQ b - (o.finalStep t).dec = o.planeQ (b - o.g) := by
  rw [final_dec, planeQ, add_sub_assoc, pureFrame.q_sub]
  rfl

namespace Valid

variable {o} (ok : o.Valid) {u t : E.dyadic} {b : ℚ}
include ok

theorem plane_ok (hb : 0 < b) : (plane (a := a)).OK (o.planeQ b) :=
  ok.head_ok.add (pureFrame.ok y_color hb) v_y_apart

theorem head_plane : (o.headStep u).Valid (plane (a := a)).mark :=
  (ok.head_step (a := a)).mono Finset.subset_union_left
theorem jet_plane : (o.jetStep u).Valid (plane (a := a)).mark :=
  (ok.jet_step (a := a)).mono Finset.subset_union_right
theorem final_plane : (o.finalStep t).Valid (plane (a := a)).mark :=
  (ok.final_step (a := a)).mono Finset.subset_union_right

theorem head_plane_fits (hb : 0 < b) :
    (plane (a := a)).Fits (o.planeQ b) (o.headStep u).dec :=
  ok.head_fits.add_right (pureFrame.ok y_color hb) v_y_apart

theorem jet_plane_fits (hb : o.h < b) :
    (plane (a := a)).Fits (o.planeQ b) (o.jetStep u).dec :=
  (ok.jet_fits hb).add_left ok.head_ok v_y_apart

theorem final_plane_fits (hb : o.g < b) :
    (plane (a := a)).Fits (o.planeQ b) (o.finalStep t).dec :=
  (ok.final_fits hb).add_left ok.head_ok v_y_apart

end Valid

/-! ## Graph steps -/

def line (i : o.Arm) := vAxis - o.ray i • yAxis

/-- Direction along the i-th graph. -/
def along (i : o.Arm) := yp + o.ray i • vp

def graph (u t : E.dyadic) (i : o.Arm) : Step E :=
  ⟨o.line i, u + o.ray i • t, o.h⟩

/-- Shallower graph step. -/
def shallow (u t : E.dyadic) (i : o.Arm) (r : ℚ) : Step E :=
  { o.graph u t i with r }

theorem probe_along (i) : Step.Probe (o.along i) :=
  Graded.add (probe_unit y_color) (Graded.zsmul (probe_unit v_color) _)

theorem y_along (i) : yAxis * o.along i = 1 := by
  rw [along, QMat.mul_add, mul_z, y_vp, smul_zero, add_zero,
    unitRow_mul_unitCol_self]

theorem line_vp (i) : o.line i * vp = 1 := by
  rw [line, QMat.sub_mul, z_mul, y_vp, smul_zero, sub_zero, unitRow_mul_unitCol_self]

theorem line_row (i) : (plane (a := a)).Row (o.line i) := by
  have rv : (plane (a := a)).Row vAxis :=
    (v_row (a := a)).mono Finset.subset_union_left
  have ry : (plane (a := a)).Row yAxis :=
    (y_row (a := a)).mono Finset.subset_union_right
  refine ⟨rv.integral.sub (ry.integral.zsmul _), rv.cols.sub (z_cols _ ry.cols), ?_⟩
  intro e
  have h := o.line_vp i
  rw [e, QMat.zero_mul] at h
  exact one_cell_ne h.symm

theorem line_along (i j) : o.line i * o.along j = (o.ray j - o.ray i) • 1 := by
  rw [line, QMat.sub_mul, z_mul, y_along, along, QMat.mul_add,
    v_yp, zero_add, mul_z, unitRow_mul_unitCol_self, sub_smul]

theorem line_null (i) : o.line i * o.along i = 0 := by
  rw [line_along, sub_self, zero_smul]

theorem line_sep {i j} (ne : i ≠ j) : o.line i * o.along j ≠ 0 := by
  rw [line_along]
  exact z_ne (sub_ne_zero.mpr (o.ray_injective.ne ne.symm)) one_cell_ne

theorem Valid.graph_step {o} (ok : Valid o) {u t : E.dyadic} (i) :
    (o.graph u t i).Valid (plane (a := a)).mark :=
  Step.valid (o.line_row i) ok.h_pos

theorem shallow_step {u t : E.dyadic} {i r} (hr : 0 < r) :
    (o.shallow u t i r).Valid (plane (a := a)).mark :=
  Step.valid (o.line_row i) hr

/-! ## Plane degenerates in the v-component after all graphs -/

theorem graph_sum (u t : E.dyadic) :
    (∑ i, (o.graph u t i).dec) = o.head + low o.crowd := by
  have eq (i) :
      (o.graph u t i).dec =
        o.h • vAxis.sq + ((o.ray i : ℚ)^2 * o.h) • yAxis.sq -
          (o.h * (o.ray i : ℚ)) • vAxis.cross yAxis := by
    change o.h • (vAxis - o.ray i • yAxis).sq = _
    rw [← Int.cast_smul_eq_zsmul ℚ, QMat.sq_sub, cross_rat_smul, sq_rat_smul,
      smul_sub, smul_add, smul_smul, smul_smul, mul_comm o.h ((o.ray i : ℚ)^2)]
  simp only [eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_smul]
  rw [← Finset.mul_sum, ← Int.cast_sum, o.sum_ray, Int.cast_zero, mul_zero,
    zero_smul, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, o.card_mul_h]
  rfl

theorem sub_graphs (u t : E.dyadic) (b) :
    o.planeQ b - (∑ i, (o.graph u t i).dec) = low (b-o.crowd) := by
  rw [planeQ, graph_sum, add_sub_add_left_eq_sub, pureFrame.q_sub]

theorem singular {u t : E.dyadic} {b} :
    ¬ (o.planeQ b - (∑ i, (o.graph u t i).dec)).PosDefOn (plane (a := a)).mark := by
  rw [sub_graphs]
  intro pd
  have vr : vp.Rows (plane (a := a)).mark :=
    rows_unitCol (Finset.mem_union_left _ (by simp))
  have vn : vp ≠ 0 := by
    intro h
    unfold vp at h
    apply one_cell_ne
    rw [← unitRow_mul_unitCol_self vIx, h, QMat.mul_zero]
  have hp := pd vr vn
  rw [low, pureQ, ← Rat.cast_smul_eq_qsmul ℝ, HMat.smul_quad,
    sq_quad, y_vp, norm_zero, pow_two, mul_zero, mul_zero] at hp
  exact lt_irrefl _ hp

private theorem pd_line {b d : ℚ} (hb : 0 < b) (hd : 0 < d) (i : o.Arm) :
    (low b + d • (o.line i).sq).PosDefOn (plane (a := a)).mark := by
  intro x xr xn
  rw [HMat.add_quad, low, pureQ, ← Rat.cast_smul_eq_qsmul ℝ,
    ← Rat.cast_smul_eq_qsmul ℝ, HMat.smul_quad, HMat.smul_quad, sq_quad, sq_quad]
  have pb := (Rat.cast_pos (K := ℝ)).mpr hb
  have pd := (Rat.cast_pos (K := ℝ)).mpr hd
  by_cases hy : yAxis * x = 0
  · apply add_pos_of_nonneg_of_pos (mul_nonneg pb.le (sq_nonneg _))
    refine mul_pos pd (pow_pos (norm_pos_iff.mpr ?_) _)
    rw [line, QMat.sub_mul, z_mul, hy, smul_zero, sub_zero]
    intro hv
    apply xn
    apply QMat.ext
    intro j k
    change x j k = 0
    by_contra hn
    rcases Finset.mem_union.mp (xr hn) with hv' | hy'
    · obtain rfl := Finset.mem_singleton.mp hv'
      apply hn
      unfold vAxis at hv
      rw [← unitRow_mul_apply (k := ()), hv]
      rfl
    · obtain rfl := Finset.mem_singleton.mp hy'
      apply hn
      unfold yAxis at hy
      rw [← unitRow_mul_apply (k := ()), hy]
      rfl
  exact add_pos_of_pos_of_nonneg
    (mul_pos pb (pow_pos (norm_pos_iff.mpr hy) _))
    (mul_nonneg pd.le (sq_nonneg _))

theorem pd_shallow {b} (hb : o.crowd < b)
    (u t : E.dyadic) (i) {r} (hr : r < o.h) :
    (o.planeQ b - (o.shallow u t i r).dec -
      ∑ j : {j // j ≠ i}, (o.graph u t j).dec).PosDefOn (plane (a := a)).mark := by
  have e : (o.shallow u t i r).dec =
      (o.graph u t i).dec - (o.h - r) • (o.line i).sq := by
    change _ = o.h • (o.line i).sq - _
    rw [sub_smul, sub_sub_cancel]
    rfl
  rw [e, sub_sub_eq_add_sub, add_sub_right_comm,
    add_sub_right_comm _ ((o.h - r) • _), sub_sub,
    ← Fintype.sum_eq_add_sum_subtype_ne (fun j => (o.graph u t j).dec),
    sub_graphs]
  exact o.pd_line (sub_pos.mpr hb) (sub_pos.mpr hr) _

theorem arm_nontrivial : Nontrivial o.Arm :=
  Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_arm]; have := o.many; omega)

theorem siblings_nonempty (i : o.Arm) : Nonempty {j // j ≠ i} :=
  let := o.arm_nontrivial
  let ⟨_,h⟩ := exists_ne i
  ⟨⟨_,h⟩⟩

private theorem other_sum_ge {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι}
    {R : Type} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    (f : ι → R) (hne : i ≠ j) (hf : ∀ k, 0 ≤ f k) :
    f i ≤ ∑ k : {k // k ≠ j}, f k :=
  Finset.single_le_sum (f := fun k : {k // k ≠ j} => f k)
    (fun k _ => hf k) (Finset.mem_univ ⟨i,hne⟩)

theorem Valid.graph_fits {o} (ok : Valid o) {u t : E.dyadic}
    {b} (hb : o.crowd < b) (i) :
    (plane (a := a)).Fits (o.planeQ b) (o.graph u t i).dec := by
  let := o.arm_nontrivial
  obtain ⟨j,n⟩ := exists_ne i
  have pd := o.pd_shallow (a := a) hb u t j ok.h_pos
  have z : (o.shallow u t j 0).dec = 0 := by
    simp only [Step.dec, shallow, zero_smul]
  rw [z, sub_zero] at pd
  exact (ok.graph_step i).fits (ok.plane_ok (ok.crowd_nonneg.trans_lt hb))
    (pd.of_le (sub_le_sub_left
      (other_sum_ge (fun k => (o.graph u t k).dec) n.symm
        (fun k => (ok.graph_step (a := a) k).nonneg)) _))

/-! ## Kernel test geometry -/

theorem transverse (u t : E.dyadic) (i) (r) :
    (o.shallow u t i r).Transverse
      (fun j : {j // j ≠ i} => o.graph u t j) :=
  ⟨⟨vp, probe_unit v_color, show o.line i * vp ≠ 0 by rw [line_vp]; exact one_cell_ne⟩,
   o.along i, o.probe_along i, o.line_null i, fun j => o.line_sep j.property⟩

theorem Valid.many_hit {o} (ok : Valid o) (u t : E.dyadic) (i) {r} (hr : r < o.h) :
    (o.finalStep t).ManyHit (o.shallow u t i r)
      (fun j : {j // j ≠ i} => o.graph u t j) where
  comb j := by
    obtain ⟨k,hk⟩ := o.dvd_m j.property
    refine ⟨k, -k, ?_, ?_⟩
    · change k • o.line i + (-k) • o.line j = o.m • yAxis
      rw [hk, mul_comm _ k, mul_smul, neg_smul, ← sub_eq_add_neg, ← smul_sub,
        line, line, sub_sub_sub_cancel_left, sub_smul]
    · change k • (u + o.ray i • t) + (-k) • (u + o.ray j • t) = -(o.m • t)
      rw [hk, mul_comm _ k, mul_smul, neg_smul, ← sub_eq_add_neg, ← smul_sub,
        add_sub_add_left_eq_sub, sub_smul, ← smul_neg, neg_sub]
  thick := by
    change (∑ _ : {j // j ≠ i}, (r + o.h)) ≤ o.r
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have n : Fintype.card {j // j ≠ i} ≤ Fintype.card o.Arm :=
      Fintype.card_le_of_injective _ Subtype.val_injective
    calc
      _ ≤ _ * (o.h + o.h) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ Fintype.card o.Arm * (o.h + o.h) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast n) (by linarith [ok.h_pos])
      _ ≤ _ := by rw [mul_add, card_mul_h, Optics.r]; linarith [ok.f_pos]

def pairSteps (u t g : E.dyadic) (i : o.Arm) : Bool → Step E
  | true => o.jetStep g
  | false => o.graph u t i

theorem pair_ind (u t g : E.dyadic) (i) : Step.Independent (o.pairSteps u t g i)
  | true =>
    ⟨o.along i, o.probe_along i,
     show yAxis * o.along i ≠ 0 by rw [y_along]; exact one_cell_ne,
     by rintro (_|_) h; exact o.line_null i; exact (h rfl).elim⟩
  | false =>
    ⟨vp, probe_unit v_color,
     show o.line i * vp ≠ 0 by rw [line_vp]; exact one_cell_ne,
     by rintro (_|_) h; exact (h rfl).elim; exact y_vp⟩

theorem Valid.pair_hit {o} (ok : Valid o) (u t g : E.dyadic) (i) :
    (o.headStep (u + o.ray i • (t+g))).Hit (o.pairSteps u t g i) where
  comb := by
    refine ⟨(fun j => if j then o.ray i else 1), ?_, ?_⟩
    · rw [Fintype.sum_bool]
      change o.ray i • yAxis + (1 : ℤ) • o.line i = vAxis
      rw [one_smul, line, add_sub_cancel]
    · rw [Fintype.sum_bool]
      change o.ray i • g + (1 : ℤ) • (u + o.ray i • t) = u + o.ray i • (t+g)
      rw [one_smul, smul_add, add_comm, add_assoc]
  thick := by
    rw [Fintype.sum_bool]
    change o.h + o.h ≤ 2 * o.h₀
    linarith [ok.h_le]

end OAI.NumberTheory.BSD.RADCOM.C14.Detect.Optics
