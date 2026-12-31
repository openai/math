module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateSystem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberTensor
import OAI.NumberTheory.Langlands.WindowLeft
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide

/-!
# A chamber embeds in the evaluated building
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac

variable {R : Arith} {v : R.Place} [LMS.RevalueAPI.{0}] [RankQuotients.{0}]

variable (e : v.Eval) (a b : ℝ) (A B : Row R.B)

omit [RankQuotients] in
private theorem rank_grow (p : (v.redPP a b).pred A.obj) :
    Ranked.rk (e.pt (A := A) (v.grow a b A.bdl p)) =
      min a b + e.redLen a b p / A.dim := by
  rw [rank_pt, value_grow, add_div]
  change A.dim * _ / A.dim + _ = _
  rw [mul_div_cancel_left₀ _ A.dim_ne_zero]
  rfl

private theorem Q_le_iff (p q : (v.redPP a b).pred A.obj) :
    e.Q a b p ≤ e.Q a b q ↔
      e.pt (A := A) (v.grow a b A.bdl p) ≤ e.pt (A := A) (v.grow a b A.bdl q) := by
  rw [RankQuot.le_iff, ← gap_eq_zero, Langlands.gap, ← pt_inf, ← v.grow_inf,
    rank_grow, rank_grow, add_sub_add_left_eq_sub, ← sub_div]
  rw [div_eq_zero_iff, or_iff_left A.dim_ne_zero]
  rfl

/-- Send a chamber cut to a point of the local system at the same evaluation. -/
def chamberPt (x : (e.chamber a b).pred A.obj) : e.system A :=
  e.pt (v.grow a b A.bdl ((e.Q a b).surj x).choose)

theorem chamberPt_Q (p : (v.redPP a b).pred A.obj) :
    e.chamberPt a b A (e.Q a b p) = e.pt (v.grow a b A.bdl p) := by
  rw [chamberPt, le_antisymm_iff, ← Q_le_iff, ← Q_le_iff, ← le_antisymm_iff]
  exact ((e.Q a b).surj _).choose_spec

variable (x y : (e.chamber a b).pred A.obj)

theorem rank_chamberPt :
    Ranked.rk (e.chamberPt a b A x) = min a b + (e.chamber a b).len x / A.dim := by
  obtain ⟨p,rfl⟩ := (e.Q a b).surj x
  rw [chamberPt_Q, rank_grow, RankQuot.len_app]

theorem chamberPt_le :
    e.chamberPt a b A x ≤ e.chamberPt a b A y ↔ x ≤ y := by
  obtain ⟨p,rfl⟩ := (e.Q a b).surj x
  obtain ⟨q,rfl⟩ := (e.Q a b).surj y
  rw [chamberPt_Q, chamberPt_Q, ← Q_le_iff]

theorem chamberPt_injective : Function.Injective (e.chamberPt a b A) := by
  intro x y
  rw [le_antisymm_iff, chamberPt_le, chamberPt_le, ← le_antisymm_iff]
  exact id

theorem chamberPt_inf :
    e.chamberPt a b A (x ⊓ y) = e.chamberPt a b A x ⊓ e.chamberPt a b A y := by
  obtain ⟨p,rfl⟩ := (e.Q a b).surj x
  obtain ⟨q,rfl⟩ := (e.Q a b).surj y
  rw [← RawPP.Hom.app_inf, chamberPt_Q, chamberPt_Q, chamberPt_Q, grow_inf, pt_inf]

theorem chamberPt_bot :
    e.chamberPt a b A ⊥ = BT.shift 0 (min a b) := by
  rw [← (e.Q a b).toHom.app_bot, chamberPt_Q, grow_bot, pt_scalarLat]

theorem chamberPt_sup :
    e.chamberPt a b A (x ⊔ y) = e.chamberPt a b A x ⊔ e.chamberPt a b A y := by
  obtain ⟨p,rfl⟩ := (e.Q a b).surj x
  obtain ⟨q,rfl⟩ := (e.Q a b).surj y
  rw [← RawPP.Hom.app_sup, chamberPt_Q, chamberPt_Q, chamberPt_Q, grow_sup, pt_sup]

theorem chamberPt_top :
    e.chamberPt a b A ⊤ = BT.shift 0 b := by
  rw [← (e.Q a b).toHom.app_top, chamberPt_Q, grow_top, pt_scalarLat]

theorem gap_chamberPt :
    Langlands.gap (e.chamberPt a b A x) (e.chamberPt a b A y) =
      (e.chamber a b).len.gap x y / A.dim := by
  rw [Langlands.gap, ← chamberPt_inf, rank_chamberPt, rank_chamberPt, add_sub_add_left_eq_sub,
    ← sub_div]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
omit [RankQuotients] [LMS.RevalueAPI] in
private theorem grow_iso (i : A.Iso B) (p : (v.redPP a b).pred A.obj) :
    v.grow a b B.bdl ((v.redPP a b).map i.hom p) =
      Lat.act i.toIsoA (v.grow a b A.bdl p) := by
  apply Lat.ext
  rw [Lat.form_act, eq_comm, Form.reframe_eq_iff]
  rw [show (R.gen.iso i.toIsoA).hom = A.bdl.map B.bdl i.hom from rfl,
    show (R.gen.iso i.toIsoA).inv = B.bdl.map A.bdl i.inv from rfl,
    integral_grow_iff, integral_grow_iff]
  refine ⟨le_rfl, ?_⟩
  change (v.redPP a b).map i.inv ((v.redPP a b).map i.hom p) ≤ _
  rw [← PP.map_seq, i.toIsoA.hom_inv, PP.map_aid]

theorem chamberPt_map_iso (i : A.Iso B) :
    e.chamberPt a b B ((e.chamber a b).map i.hom x) = e.system.act i (e.chamberPt a b A x) := by
  obtain ⟨p,rfl⟩ := (e.Q a b).surj x
  rw [← RawPP.Hom.app_map, chamberPt_Q, chamberPt_Q, act_pt, grow_iso]

theorem chamberPt_lcyl :
    e.chamberPt a b (B * A) ((e.chamberTensor a b).lcyl B.obj x) =
      e.system.mul (A := B) 0 (e.chamberPt a b A x) := by
  obtain ⟨p,rfl⟩ := (e.Q a b).surj x
  rw [← (e.chamberTensor_compat a b).lcyl, chamberPt_Q, chamberPt_Q,
    ← e.pt_zero, e.mul_pt, redTensor_lcyl, zero_tensor_grow]
  rfl

theorem chamberPt_cyl :
    e.chamberPt a b (A * B) ((e.chamberTensor a b).cyl B.obj x) =
      e.system.mul (B := B) (e.chamberPt a b A x) 0 := by
  rw [← TensorPP.braid_lcyl]
  have := e.chamberPt_map_iso a b (B * A) (A * B) ((e.chamberTensor a b).lcyl B.obj x)
    (.mulComm B A)
  rw [chamberPt_lcyl, e.system.act_mulComm] at this
  exact this

theorem chamberPt_mark (t : ℝ) :
    e.chamberPt a b A (e.mark a b t A.obj) =
      BT.shift 0 (max (b - max t 0) (min a b)) := by
  have h : b - max t 0 ≤ b := sub_le_self _ (le_max_right ..)
  rw [← Q_redMark, chamberPt_Q]
  change e.pt (v.grow a b A.bdl (v.slide a (b - max t 0) a b A.bdl.obj).range) = _
  rw [← (v.proj_epic a (b - max t 0) A.bdl.obj).range_seq, v.proj_slide le_rfl h, Mor.range_seq,
    ← Lat.part_scalarLat h, grow_push_part _ _ _ _ _ (Lat.scalar_mono h),
    ← Lat.scalar_mono.map_sup, pt_scalarLat]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
