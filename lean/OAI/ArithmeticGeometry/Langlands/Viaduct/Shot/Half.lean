module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Shot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.StripTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
import OAI.NumberTheory.Langlands.WindowLeft
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalTensorMin
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The half defect of an output cut

Fix one draw. With normalized rank r, set
*z(U) = 2r(U ∩ first) − r(U)*
where `first` denotes the first half of the window.
Moving U down by half a duration gives a subcut
`fall U` of U ∩ first of rank r(U) − r(U ∩ first); so z ≥ 0.
Furthermore for a map of wires f we get
*z(fU) ≤ z(U) + z(U ∩ ker f)*.
We show how z appears in a halving and how it controls the
rectangle-independence defect. This is the heart of the exactness
argument (P5 bridge_base).
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open ArithmeticIntersections Arith Arith.Place
open scoped Ac

namespace Shot

variable {B : Base} (s : Shot B) {X Y : B.R.N}

/-- The lattice in the window corresponding to a subobject of
the reduction. -/
abbrev lat (u : s.pp.pred X) : s.v.Lat (B.R.ofN X) :=
  s.v.grow (-s.d) 0 (B.R.ofN X) u

theorem min_eq : min (-s.d) 0 = -s.d := min_eq_left (neg_nonpos.mpr s.pos.le)

theorem lower (u : s.pp.pred X) : BT.shift 0 (-s.d) ≤ s.lat u := by
  have h := s.v.grow_lower (-s.d) 0 (B.R.ofN X) u
  rw [s.min_eq] at h
  exact h

theorem upper (u : s.pp.pred X) : s.lat u ≤ 0 :=
  (s.v.grow_upper (-s.d) 0 (B.R.ofN X) u).trans_eq (shift_zero _)

theorem lat_le_lat {u v : s.pp.pred X} : s.lat u ≤ s.lat v ↔ u ≤ v :=
  s.v.grow_le_grow (-s.d) 0 (B.R.ofN X) u v

theorem lat_inf (u v : s.pp.pred X) : s.lat (u ⊓ v) = s.lat u ⊓ s.lat v :=
  s.v.grow_inf (-s.d) 0 (B.R.ofN X) u v

theorem surj_lat (x : s.v.Lat (B.R.ofN X)) (lo : BT.shift 0 (-s.d) ≤ x) (hi : x ≤ 0) :
    ∃ u, s.lat u = x := by
  obtain ⟨u, hu⟩ := (s.v.growEquiv (-s.d) 0 (B.R.ofN X)).surjective ⟨x, by
    simpa only [Set.mem_Icc, s.min_eq, Lat.scalarLat_eq, shift_zero] using And.intro lo hi⟩
  exact ⟨u, congrArg Subtype.val hu⟩

theorem value_lat (u : s.pp.pred X) :
    s.e.value (s.lat u) = (B.R.ofN X).rank * -s.d + s.r u * s.d := by
  erw [lat, Eval.value_grow, s.min_eq]
  change _ + s.raw u = _ + s.raw u / s.d * s.d
  rw [div_mul_cancel₀ _ s.pos.ne']

theorem int_lat (f : Mor X Y) (u : s.pp.pred X) (v : s.pp.pred Y) :
    (s.lat u).form.Integral (s.lat v).form ((B.R.ofN X).map (B.R.ofN Y) f) ↔
    s.pp.map f u ≤ v :=
  s.v.integral_grow_iff (-s.d) 0 _ _ f u v

abbrev h := s.d / 2

theorem neg_h : -s.h ≤ 0 := neg_nonpos.mpr (half_pos s.pos).le

theorem neg_d_le : -s.d ≤ -s.h := neg_le_neg (half_le_self s.pos.le)

theorem first_exists (X) :
    ∃ u : s.pp.pred X, s.lat u = BT.shift 0 (-s.h) :=
  s.surj_lat _ (shift_mono le_rfl s.neg_d_le)
    ((shift_mono le_rfl s.neg_h).trans_eq (shift_zero _))

def first (X) : s.pp.pred X := (s.first_exists X).choose

theorem lat_first (X) : s.lat (s.first X) = BT.shift 0 (-s.h) :=
  (s.first_exists X).choose_spec

theorem fall_exists (u : s.pp.pred X) :
    ∃ v, s.lat v = BT.shift (s.lat u ⊔ s.lat (s.first X)) (-s.h) := by
  apply s.surj_lat
  · rw [lat_first, shift_sup, shift_shift, show -s.h + -s.h = -s.d by unfold h; ring]
    exact le_sup_right
  · exact (shift_mono (sup_le (s.upper _) (s.upper _)) s.neg_h).trans_eq (shift_zero _)

def fall (u : s.pp.pred X) := (s.fall_exists u).choose

theorem lat_fall (u : s.pp.pred X) :
    s.lat (s.fall u) = BT.shift (s.lat u) (-s.h) ⊔ BT.shift 0 (-s.d) := by
  rw [fall, (s.fall_exists u).choose_spec, lat_first, shift_sup, shift_shift]
  rw [show -s.h + -s.h = -s.d by unfold h; ring]

theorem fall_le (u : s.pp.pred X) : s.fall u ≤ u := by
  rw [← s.lat_le_lat, s.lat_fall]
  exact sup_le ((shift_mono le_rfl s.neg_h).trans_eq (shift_zero _)) (s.lower u)

theorem fall_le_first (u : s.pp.pred X) : s.fall u ≤ s.first X := by
  rw [← s.lat_le_lat, s.lat_fall, s.lat_first]
  exact sup_le (shift_mono (s.upper u) le_rfl) (shift_mono le_rfl s.neg_d_le)

private theorem int_mono {x : s.v.Lat (B.R.ofN X)} {y z : s.v.Lat (B.R.ofN Y)}
    {f} (h : x.form.Integral y.form f) (hy : y ≤ z) :
    x.form.Integral z.form f := by
  simpa using h.seq ((y.form.le_iff z.form).mp hy)

theorem map_fall_le (f : Mor X Y) (u : s.pp.pred X) :
    s.pp.map f (s.fall u) ≤ s.fall (s.pp.map f u) := by
  rw [← s.int_lat, s.lat_fall, s.lat_fall]
  refine .of_lub (Lat.isLUB_form ..) (int_mono s ?_ le_sup_left) (int_mono s ?_ le_sup_right)
  · exact ((s.int_lat f u _).mpr le_rfl).shift s.v le_rfl
  · rw [Lat.form_shift, Lat.form_shift, Lat.form_zero, Lat.form_zero]
    exact ((Bundle.integral_form ..).mpr (Bundle.integral_map _ _ _)).shift s.v le_rfl

theorem rank_fall (u : s.pp.pred X) : s.r (s.fall u) = s.r u - s.r (u ⊓ s.first X) := by
  have a := s.e.value_modular (s.lat u) (s.lat (s.first X))
  rw [← lat_inf, value_lat, s.value_lat u, lat_first, Eval.value_shift, Eval.value_zero] at a
  have b := s.value_lat (s.fall u)
  rw [show s.lat (s.fall u) = _ from (s.fall_exists u).choose_spec, Eval.value_shift,
    lat_first] at b
  apply mul_right_cancel₀ s.pos.ne'
  unfold h at a b
  linear_combination a - b

/-- Twice the excess over half of r(U) in the first half. -/
def z (u : s.pp.pred X) : ℝ := 2 * s.r (u ⊓ s.first X) - s.r u

theorem z_nonneg (u : s.pp.pred X) : 0 ≤ s.z u := by
  have k := s.mono (le_inf (s.fall_le u) (s.fall_le_first u))
  rw [rank_fall] at k
  unfold z
  linarith

theorem z_map (f : Mor X Y) (u : s.pp.pred X) :
    s.z (s.pp.map f u) ≤ s.z u + s.z (u ⊓ s.pp.pre f ⊥) := by
  have a := s.mono (s.map_fall_le f u)
  have b : s.r (s.fall u ⊓ s.pp.pre f ⊥) ≤ s.r (u ⊓ s.pp.pre f ⊥ ⊓ s.first X) :=
    s.mono (le_inf (inf_le_inf_right _ (s.fall_le u)) (inf_le_left.trans (s.fall_le_first u)))
  have c := s.r.add f (s.fall u)
  rw [rank_fall] at a c
  unfold z
  linarith [s.r.add f u]

end Shot

end OAI.ArithmeticGeometry.Langlands.Viaduct

/-!
## Dyadic measurement of the half defect
-/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open ArithmeticIntersections Arith Arith.Place

namespace Shot

variable {B : Base} [B.R.NeutralTensor] (s : Shot B) {X : B.R.N}

variable [(B.prime s.p).canSpec.Good]

theorem lat_sp_inf_first (x : B.R.wires.pred X) :
    s.lat (s.sp x) ⊓ s.lat (s.first X) =
      BT.shift (s.half.lat (s.half.sp x)) (-s.h) := by
  rw [lat_first]
  let i := s.v.canSpec
  change i.strip (-s.d) 0 (B.R.ofN X) x ⊓ s.v.scalarLat _ (-s.h) =
    (i.strip (-s.h) 0 (B.R.ofN X) x).move (-s.h)
  rw [i.strip_inf_scalar s.neg_d_le s.neg_h, i.move_strip, zero_add,
    show -s.h + -s.h = -s.d by unfold h; ring]

theorem z_sp_inf (x y : B.R.wires.pred X) :
    s.z (s.sp x ⊓ s.sp y) =
      s.half.r (s.half.sp x ⊓ s.half.sp y) - s.r (s.sp x ⊓ s.sp y) := by
  have a := s.value_lat ((s.sp x ⊓ s.sp y) ⊓ s.first X)
  rw [lat_inf, lat_inf, inf_inf_distrib_right,
    s.lat_sp_inf_first x, s.lat_sp_inf_first y] at a
  have b := s.half.value_lat (s.half.sp x ⊓ s.half.sp y)
  rw [lat_inf, show s.half.d = s.d / 2 from rfl] at b
  rw [← shift_inf, s.e.value_shift] at a
  erw [b] at a
  unfold z
  unfold h at a
  apply mul_right_cancel₀ s.pos.ne'
  linear_combination -2 * a

end Shot

end OAI.ArithmeticGeometry.Langlands.Viaduct

/-!
## The two kinds of cylinders as lattices
-/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open ArithmeticIntersections Arith Arith.Place
open scoped Ac

namespace Shot

variable {B : Base} [B.R.NeutralTensor] (s : Shot B) {X Y : B.R.N}

theorem lcyl_eq (X : B.R.N) (u : s.pp.pred Y) :
    s.ten.lcyl X u =
      (s.v.redTensor (-s.d) 0).lcyl (B.R.nIncl X) (Y := B.R.nIncl Y) u := by
  refine ((s.v.redTensor (-s.d) 0).pull_lcyl B.R.nInclT X u).trans ?_
  exact (s.v.redPP (-s.d) 0).map_aid _

theorem lat_lcyl (X : B.R.N) (u : s.pp.pred Y) :
    s.lat (s.ten.lcyl X u) = (0 : s.v.Lat (B.R.ofN X)).tensor (s.lat u) := by
  erw [s.lcyl_eq, s.v.redTensor_lcyl]
  exact (s.v.zero_tensor_grow (-s.d) 0 (B.R.ofN X) (B.R.ofN Y) u).symm

private theorem reframe_braid (u : s.pp.pred (X ⊗ₒ Y)) :
    (s.lat u).form.reframe (tBraid (B.R.ofN X).gen (B.R.ofN Y).gen) =
      (s.lat (s.pp.map (tBraid X Y).hom u)).form := by
  apply (Form.reframe_eq_iff ..).mpr
  rw [← Bundle.map_tBraid_hom, ← Bundle.map_tBraid_inv]
  refine ⟨(s.int_lat (tBraid X Y).hom _ _).mpr le_rfl, (s.int_lat (tBraid X Y).inv _ _).mpr ?_⟩
  rw [← s.pp.map_seq, IsoA.hom_inv, s.pp.map_aid]

theorem lat_cyl (Y : B.R.N) (u : s.pp.pred X) :
    s.lat (s.ten.cyl Y u) = (s.lat u).tensor (0 : s.v.Lat (B.R.ofN Y)) := by
  apply Lat.form_injective
  rw [← s.ten.braid_lcyl, ← s.reframe_braid, s.lat_lcyl,
    Lat.form_tensor, Lat.form_tensor]
  exact Form.reframe_tBraid ..

theorem shift_rect (u : s.pp.pred X) (v : s.pp.pred Y) (a : ℝ) :
    (BT.shift (0 : s.v.Lat (B.R.ofN X)) a).tensor (s.lat v) ⊓
      (s.lat u).tensor (BT.shift (0 : s.v.Lat (B.R.ofN Y)) a) =
      BT.shift (s.lat (s.ten.rect u v)) a := by
  rw [TensorPP.rect, s.lat_inf, s.lat_lcyl, s.lat_cyl, shift_inf, Lat.shift_tensor,
    Lat.tensor_shift, inf_comm]

end Shot

end OAI.ArithmeticGeometry.Langlands.Viaduct

/-!
## The half defect controls the rectangle defect
-/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open ArithmeticIntersections Arith Arith.Place _root_.MeasureTheory

namespace Shot

open Probability.Langlands

/-! ## Elementary estimate on two measures -/

private theorem defect_abs {d x y : ℝ} (hx : x ∈ Set.Icc 0 d) (hy : y ∈ Set.Icc 0 d) :
    |min x y * d - x * y| ≤ (x - 2 * max (x - d / 2) 0) * d := by
  have hd := hx.1.trans hx.2
  have nonneg : 0 ≤ min x y * d - x * y := by
    rcases le_total x y with h|h
    · rw [min_eq_left h]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hy.2 hx.1)
    · rw [min_eq_right h, mul_comm x]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hx.2 hy.1)
  rw [abs_of_nonneg nonneg]
  rcases le_total (x - d / 2) 0 with h|h
  · rw [max_eq_right h, mul_zero, sub_zero]
    exact (sub_le_self _ (mul_nonneg hx.1 hy.1)).trans
      (mul_le_mul_of_nonneg_right (min_le_left ..) hd)
  · rw [max_eq_left h]
    linarith [mul_le_mul_of_nonneg_right (min_le_right x y) hd,
      mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.mpr hx.2)]

private theorem defect_bound {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : Integrable (fun x => x) μ) (hn : Integrable (fun x => x) ν) {d : ℝ}
    (bm : ∀ᵐ t ∂μ, t ∈ Set.Icc 0 d) (bn : ∀ᵐ t ∂ν, t ∈ Set.Icc 0 d) :
    |(∫ z, min z.1 z.2 ∂μ.prod ν) * d - (∫ x, x ∂μ) * (∫ y, y ∂ν)| ≤
      ν.real Set.univ * (((∫ x, x ∂μ) - 2 * callPayoff μ (d / 2)) * d) := by
  have cm : Integrable (fun x => 2 * max (x - d / 2) 0) μ :=
    ((hm.sub (integrable_const _)).sup (integrable_const _)).const_mul _
  have mm : Integrable (fun z => min z.1 z.2 * d) (μ.prod ν) :=
    ((hm.comp_fst ν).inf (hn.comp_snd μ)).mul_const d
  rw [callPayoff, ← integral_const_mul 2, ← integral_sub hm cm,
    ← integral_mul_const, ← integral_prod_mul (fun x => x) (fun y => y),
    ← integral_sub mm (hm.mul_prod hn), ← integral_mul_const, ← smul_eq_mul (ν.real Set.univ), ← integral_fun_fst]
  refine (abs_integral_le_integral_abs ..).trans ?_
  refine integral_mono_ae (mm.sub (hm.mul_prod hn)).abs (((hm.sub cm).mul_const _).comp_fst ν) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae bm,
    Measure.quasiMeasurePreserving_snd.ae bn] with z hx hy using defect_abs hx hy

/-! ## Application to the laws of displacements, with corresponding
min, mean and call expressions. -/

variable {B : Base} (s : Shot B) {X Y : B.R.N}

private abbrev disp (u : s.pp.pred X) := s.e.disp (BT.shift 0 (-s.d)) (s.lat u)

private theorem disp_bounds (u : s.pp.pred X) :
    ∀ᵐ t ∂s.disp u, t ∈ Set.Icc 0 s.d := by
  refine (s.e.ae_disp_nonneg _ _ (s.lower _)).and (s.e.ae_disp_le _ _ ?_)
  rw [shift_shift, neg_add_cancel, shift_zero]
  exact s.upper u

private theorem disp_mean (u : s.pp.pred X) :
    (∫ x, x ∂s.disp u) = s.r u * s.d := by
  rw [disp, Eval.integral_disp, value_lat, Eval.value_shift, Eval.value_zero]
  ring

private theorem disp_call (u : s.pp.pred X) :
    callPayoff (s.disp u) (s.d / 2) = (s.r u - s.r (u ⊓ s.first X)) * s.d := by
  rw [disp, Eval.call_disp, shift_shift, show -s.d + s.d / 2 = -s.h by unfold h; ring,
    ← s.lat_first, inf_comm, ← lat_inf, value_lat, value_lat]
  ring

variable [B.R.NeutralTensor] [EvalSimplex]

private theorem disp_rect (u : s.pp.pred X) (v : s.pp.pred Y) :
    (∫ z, min z.1 z.2 ∂(s.disp u).prod (s.disp v)) = s.r (s.ten.rect u v) * s.d := by
  rw [disp, disp, ← Eval.tensor_inf_value, s.shift_rect, Lat.shift_tensor,
    Lat.tensor_shift, Lat.zero_tensor_zero]
  rw [s.e.value_shift, s.e.value_shift, s.e.value_shift, value_lat, Eval.value_zero]
  ring!

/-- Rectangle independence up to the half defect of the *first* input. -/
theorem rect_bound (u : s.pp.pred X) (v : s.pp.pred Y) :
    |s.r (s.ten.rect u v) - s.r u * s.r v| ≤ B.R.wires.mass Y * s.z u := by
  have k := defect_bound (s.e.integrable_disp _ _) (s.e.integrable_disp _ _)
    (s.disp_bounds u) (s.disp_bounds v)
  rw [s.disp_rect u v, s.disp_mean u, s.disp_mean v, s.disp_call u, Eval.disp_univ] at k
  have hd := mul_pos s.pos s.pos
  apply le_of_mul_le_mul_right _ hd
  rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, mass_eq_rank, z]
  refine le_trans (le_of_eq (congrArg abs ?_)) (k.trans_eq ?_)
  all_goals ring

end Shot

end OAI.ArithmeticGeometry.Langlands.Viaduct
