module

public import OAI.NumberTheory.Langlands.BLTensorGap
public import OAI.NumberTheory.Langlands.BL.BLBT
public import OAI.NumberTheory.Langlands.LMS.CompletionAPI
public import OAI.NumberTheory.Langlands.Row.RowDim
public import OAI.NumberTheory.Langlands.Weight.BTWeight
public import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.CategoryTheory.Langlands.TailTensorLength
import OAI.NumberTheory.Langlands.LMS.Embedding

/-!
# Local metric system on formal bundles

Rows are formal bundles of positive constant evaluated rank. Isomorphisms are
integral isomorphisms; crucially this includes all shears by integral arrows.

See `FB.system`, and `A.point` for the point of a bounded lattice on row `A`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

universe u
open scoped Ac

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C]

open MeasureTheory

namespace FB

/-- Row condition. -/
def Active (X : FB C) : Prop := ∃ d > 0, ∀ e, evlen e (win 1 X) = d

section
omit [SemTensor C] [TailTensor C]

theorem eq_of_evlen {X : C} {d : ℝ} (h : ∀ e, evlen e X = d) : len C X = d := by
  simp [← integral_evlen, h]

theorem Active.pos {X : FB C} (h : Active X) : 0 < len C (win 1 X) := by
  obtain ⟨_, p, q⟩ := h
  exact (eq_of_evlen q).symm ▸ p

theorem Active.eval_eq {X : FB C} (h : Active X) (e) :
    evlen e (win 1 X) = len C (win 1 X) := by
  obtain ⟨_, -, q⟩ := h
  exact (q e).trans (eq_of_evlen q).symm

theorem active_of_pos [Subsingleton (Eval C)] {X : FB C} (h : 0 < len C (win 1 X)) :
    Active X := ⟨_, h, fun e => (eq_of_evlen (fun e' => by rw [Subsingleton.elim e' e])).symm⟩

end

theorem mul_evlen {X Y : FB C} (h : Active X) (k : Active Y) (e : Eval C) :
    evlen e (win 1 (X ⊗ₒ Y)) = len C (win 1 X) * len C (win 1 Y) := by
  rw [win_tensor, evlen_win_tensor e X (killed_win ..), h.eval_eq, k.eval_eq]

instance instRows : Rows (FB C) where
  Grade := PUnit
  Active _ := Active
  active_one := ⟨1, one_pos, TailTensor.evlen_unit⟩
  active_mul h k := ⟨_, mul_pos h.pos k.pos, mul_evlen h k⟩
  active_sum {g X Y} h k := ⟨_, add_pos h.pos k.pos, fun e => by
    change evlen e (bip (win 1 X) (win 1 Y)) = _
    rw [Length.bip, h.eval_eq, k.eval_eq]⟩
  dim _ X := len C (win 1 X)
  dim_pos h := h.pos
  dim_one := eq_of_evlen TailTensor.evlen_unit
  dim_mul h k := eq_of_evlen (mul_evlen h k)
  dim_sum _ _ := Length.bip _ _ _
  dim_iso _ _ e := Length.iso _ ((win 1).iso e)

/-- Make a row. -/
@[instance_reducible] def Active.row {X : FB C} (h : Active X) : Row (FB C) :=
  ⟨X, 1, h⟩

instance : Subsingleton (Rows.Grade (FB C)) := inferInstanceAs (Subsingleton PUnit)

end FB

variable {A B : Row (FB C)}

theorem Row.eval_dim (A : Row (FB C)) (e) : evlen e (win 1 A.obj) = A.dim :=
  FB.Active.eval_eq A.active e

abbrev Row.BLR (A : Row (FB C)) := Weight A.dimPos⁻¹ (BL A.obj)

namespace BF

section
omit [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]

variable {X Y U V : FB C}

theorem bd_iso_bip (e : IsoA X U) (f : IsoA Y V) :
    (bd C).iso (bip.iso e f) = biso ((bd C).iso e) ((bd C).iso f) := by
  apply IsoA.ext
  simp only [AF.iso, bip.iso, bip.map, bip.lift, AF.map_add, AF.map_seq]
  rfl

theorem bd_assoc (X Y Z : FB C) :
    (bd C).iso (bip.assoc X Y Z) = bassoc X Y Z := by
  apply IsoA.ext
  simp only [AF.iso, bip.assoc, bip.lift, AF.map_add, AF.map_seq]
  rfl

theorem bd_swap (X Y : FB C) :
    (bd C).iso (bip.swap X Y) = bswap X Y := by
  apply IsoA.ext
  simp only [AF.iso, bip.swap, bip.lift, AF.map_add, AF.map_seq]
  rfl

theorem bd_shear (f : Mor X Y) :
    (bd C).iso (bip.shear f) = bshear ((bd C).map f) := by
  apply IsoA.ext
  simp only [AF.iso, bip.shear, bip.lift, AF.map_add, AF.map_seq]
  rfl

end

theorem bd_iso_tensor {X Y U V : FB C} (e : IsoA X U) (f : IsoA Y V) :
    (bd C).iso (e.tensor f) = btensorIso ((bd C).iso e) ((bd C).iso f) :=
  IsoA.ext (bd_tensor' ..)

omit [LocalCore C] [SemTensor C] [TailTensor C] in
theorem rk_act_bd {X Y : FB C} (e : IsoA X Y) (x : BL X) :
    rk (act ((bd C).iso e) x) = rk x := by
  change (len C).bRank _ = (len C).bRank _
  unfold Length.bRank
  rw [← act_bd_base e, bGap_act, bGap_act]

end BF

namespace FB
open BF

theorem dim_rk (A : Row (FB C)) (x : A.BLR) :
    A.dim * rk x = rk x.val := mul_inv_cancel_left₀ A.dim_ne_zero _

theorem rk_tensor (x : BL A.obj) (y : BL B.obj) :
    (A*B).dim⁻¹ * rk (x.tensor y) =
    A.dim⁻¹ * rk x + B.dim⁻¹ * rk y := by
  have h : rk (x.tensor y) = rk x * B.dim + A.dim * rk y :=
    bRank_tensor x y _ _ A.eval_dim B.eval_dim
  rw [h, Row.dim_mul]
  field_simp [A.dim_ne_zero, B.dim_ne_zero]

theorem shear_gap (x y : BL A.obj) :
    2 * ((Row.Same.refl A).sum.dim⁻¹ * gap
      (act ((bd C).iso (bip.shear (aid A.obj))) (x.sum y)) (x.sum y)) =
    A.dim⁻¹ * gap x y := by
  rw [Row.dim_sum, ← two_mul, BL.gap_eq_bGap, BL.gap_eq_bGap,
    bd_shear, AF.map_aid, Length.bGap_shear, push_aid, Length.bGap_sup]
  field

section
omit [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]

variable {X Y Z U V : FB C}

theorem act_refl (x : BL X) :
    act ((bd C).iso (.refl X)) x = x := by
  have h : (bd C).iso (.refl X) = .refl _ := IsoA.ext ((bd C).map_aid X)
  rw [h, BF.act_refl]

theorem act_trans (e : IsoA X Y) (f : IsoA Y Z) (x : BL X) :
    act ((bd C).iso (e.trans f)) x = act ((bd C).iso f) (act ((bd C).iso e) x) := by
  have h : (bd C).iso (e.trans f) = ((bd C).iso e).trans ((bd C).iso f) :=
    IsoA.ext ((bd C).map_seq e.hom f.hom)
  rw [h, BF.act_trans]

theorem act_sum (e : IsoA X U) (f : IsoA Y V) (x : BL X) (y : BL Y) :
    act ((bd C).iso (bip.iso e f)) (x.sum y) =
    (act ((bd C).iso e) x).sum (act ((bd C).iso f) y) := by
  rw [bd_iso_bip, BL.sum_act]

theorem act_swap (x : BL X) (y : BL Y) :
    act ((bd C).iso (bip.swap X Y)) (x.sum y) = y.sum x := by
  rw [bd_swap, BL.sum_swap]

theorem act_assoc (x : BL X) (y : BL Y) (z : BL Z) :
    act ((bd C).iso (bip.assoc X Y Z)) ((x.sum y).sum z) = x.sum (y.sum z) := by
  rw [bd_assoc, BL.sum_assoc]

end

theorem act_mul {X Y U V : FB C} (e : IsoA X U) (f : IsoA Y V) (x : BL X) (y : BL Y) :
    act ((bd C).iso (e.tensor f)) (x.tensor y) =
    (act ((bd C).iso e) x).tensor (act ((bd C).iso f) y) := by
  rw [bd_iso_tensor, BL.tensor_act]

variable (C) in
/-- System of bounded lattices in probability units. -/
def raw : LMS (FB C) false where
  Pt := Row.BLR
  zero := ⟨⟨BL.base _⟩⟩
  metric := BT.metricSpace _
  complete h := by cases h
  cat h := by cases h
  mass A := inv_mul_cancel₀ A.dim_ne_zero
  rk_zero A := by
    change A.dim⁻¹ * rk (BL.base A.obj) = 0
    rw [BL.rk_base, mul_zero]
  act e x := ⟨act ((bd C).iso e.toIsoA) x.val⟩
  sum _ x y := ⟨x.val.sum y.val⟩
  mul x y := ⟨x.val.tensor y.val⟩
  act_refl x := Weight.ext (act_refl x.val)
  act_trans e f x := Weight.ext (act_trans e.toIsoA f.toIsoA x.val)
  act_zero e := Weight.ext (act_bd_base e.toIsoA)
  act_sum e f _ x y := Weight.ext (act_sum e.toIsoA f.toIsoA x.val y.val)
  act_sumAssoc _ _ x y z := Weight.ext (act_assoc x.val y.val z.val)
  act_sumComm _ x y := Weight.ext (act_swap x.val y.val)
  sum_zero_zero _ := Weight.ext (BL.sum_base ..)
  act_mul e f x y := Weight.ext (act_mul e.toIsoA f.toIsoA x.val y.val)
  act_mulAssoc x y z := Weight.ext (x.val.tensor_assoc y.val z.val)
  act_mulComm x y := Weight.ext (x.val.tensor_braid y.val)
  act_oneMul x := Weight.ext (x.val.tensor_lunit)
  act_mulOne x := Weight.ext (x.val.tensor_runit)
  act_sumMul _ x y z := Weight.ext (x.val.tensor_sum_left y.val z.val)
  act_mulSum _ x y z := Weight.ext (x.val.tensor_sum_right y.val z.val)
  mul_zero_zero A B := Weight.ext (BL.tensor_base A.obj B.obj)
  rk_act {A B} e x := by
    change B.dim⁻¹ * rk (act ((bd C).iso e.toIsoA) x.val) = A.dim⁻¹ * rk x.val
    rw [rk_act_bd, e.dim_eq]
  act_shift e x t := Weight.ext (act_move _ x.val t)
  act_mono e _ _ h := (act ((bd C).iso e.toIsoA)).monotone h
  rk_sum h x y := by
    rw [dim_rk h.sum, dim_rk, dim_rk]
    exact Length.bRank_sum _ x.val y.val
  sum_shift _ x y t := Weight.ext (x.val.sum_move y.val t)
  sum_sup _ x x' y y' := Weight.ext (x.val.sum_sup x'.val y.val y'.val)
  rk_mul x y := rk_tensor x.val y.val
  shift_mul x y t := Weight.ext (x.val.tensor_move_left y.val t)
  mul_sup_left x x' y := Weight.ext (x.val.tensor_sup_left x'.val y.val)
  sum_interval {A B} _ {x x' y z} h k := by
    change x.val.sum y.val ≤ z.val at h
    change z.val ≤ x'.val.sum y.val at k
    obtain ⟨t, ht⟩ := BL.sum_interval h k
    exact ⟨⟨t⟩, Weight.ext ht⟩
  gap_shear x y := by rw [Weight.gap_eq_mul, Weight.gap_eq_mul]; exact shear_gap x.val y.val

variable (C) [LMS.CompletionTheory.{u}]

def completion : (raw C).Completion :=
  Classical.choice (LMS.CompletionTheory.exists_completion _)

/-- Local metric system of formal bundles on rows of constant evaluated dimension. -/
def system : LMS (FB C) := (completion C).space

def rawEmb : (raw C).Embedding (system C) := (completion C).emb

end FB

namespace Row
open FB
variable [LMS.CompletionTheory.{u}] (A B)

/-- Total-units space. -/
abbrev space := Weight A.dimPos (FB.system C A)

def point (x : BL A.obj) : FB.system C A := rawEmb C ⟨x⟩

theorem dense_point : DenseRange A.point :=
  (FB.completion C).dense A |>.mono (by rintro _ ⟨⟨x⟩, rfl⟩; exact ⟨x, rfl⟩)

@[simp] theorem point_base : A.point (BL.base A.obj) = 0 := (rawEmb C).map_zero A

theorem point_act (e : A.Iso B) (x : BL A.obj) :
    B.point (BF.act ((bd C).iso e.toIsoA) x) = (system C).act e (A.point x) :=
  (rawEmb C).map_act e ⟨x⟩

theorem point_sum (h : A.Same B) (x : BL A.obj) (y : BL B.obj) :
    h.sum.point (x.sum y) = (system C).sum h (A.point x) (B.point y) :=
  (rawEmb C).map_sum h ⟨x⟩ ⟨y⟩

theorem point_tensor (x : BL A.obj) (y : BL B.obj) :
    (A * B).point (x.tensor y) = (system C).mul (A.point x) (B.point y) :=
  (rawEmb C).map_mul (A := A) (B := B) ⟨x⟩ ⟨y⟩

theorem point_shift (x : BL A.obj) (t : ℝ) :
    A.point (shift x t) = shift (A.point x) t :=
  (rawEmb C).map_shift (A := A) ⟨x⟩ t

theorem point_sup (x y : BL A.obj) :
    A.point (x ⊔ y) = A.point x ⊔ A.point y :=
  (rawEmb C).map_sup (A := A) ⟨x⟩ ⟨y⟩

theorem point_inf (x y : BL A.obj) :
    A.point (x ⊓ y) = A.point x ⊓ A.point y :=
  (rawEmb C).map_inf (A := A) ⟨x⟩ ⟨y⟩

@[simp] theorem point_le_point {x y : BL A.obj} :
    A.point x ≤ A.point y ↔ x ≤ y :=
  (rawEmb C).map_le_map (A := A) (x := ⟨x⟩) (y := ⟨y⟩)

theorem rk_point (x : BL A.obj) :
    rk (A.point x) = A.dim⁻¹ * rk x :=
  (rawEmb C).rk_map (A := A) ⟨x⟩

theorem gap_point (x y : BL A.obj) :
    gap (A.point x) (A.point y) = A.dim⁻¹ * gap x y :=
  ((rawEmb C).gap_map (A := A) ⟨x⟩ ⟨y⟩).trans
    (Weight.gap_eq_mul (c := A.dimPos⁻¹) ⟨x⟩ ⟨y⟩)

theorem dist_point (x y : BL A.obj) :
    dist (A.point x) (A.point y) = √(A.dim⁻¹) * d₂ x y :=
  ((rawEmb C).dist_map (A := A) ⟨x⟩ ⟨y⟩).trans
    (Weight.d₂_eq (c := A.dimPos⁻¹) ⟨x⟩ ⟨y⟩)

theorem bound_point (x : BL A.obj) : IsScalarBound 0 (A.point x) := by
  obtain ⟨t,h,k⟩ := BL.isScalarBound (BL.base _) x
  use t
  rw [← A.point_base, ← A.point_shift, ← A.point_shift, point_le_point, point_le_point]
  exact ⟨h,k⟩

theorem exists_point [LengthComplete C] {x : FB.system C A}
    (hx : IsScalarBound 0 x) : ∃ y, A.point y = x := by
  have : RankCC (raw C A) := inferInstanceAs (RankCC A.BLR)
  let : TopologicalLattice (system C A) := BTMetric.topologicalLattice _
  obtain ⟨t,h,k⟩ := hx
  let e := rawEmb C
  let a := shift (0 : raw C A) (-t)
  let b := shift (0 : raw C A) t
  have ha : e a ≤ x := by simpa only [a, e.map_shift, e.map_zero]
  have hb : x ≤ e b := by simpa only [b, e.map_shift, e.map_zero]
  let K := e.toFun '' Set.Icc a b
  have hK : IsClosed K :=
    ((isComplete_image_iff (e.isometry A).isUniformInducing).mpr
      (BTMetric.isComplete_Icc a b)).isClosed
  have hc : e a ⊔ (x ⊓ e b) ∈ K := by
    have cont : Continuous (fun y => e a ⊔ (y ⊓ e b)) := by fun_prop
    refine ((FB.completion C).dense A).induction_on x
      (hK.preimage cont) fun z => ?_
    exact ⟨a ⊔ (z ⊓ b), ⟨le_sup_left, sup_le (e.map_le_map.mp (ha.trans hb)) inf_le_right⟩,
      (by rw [e.map_sup, e.map_inf]; rfl)⟩
  rw [inf_eq_left.mpr hb, sup_eq_right.mpr ha] at hc
  obtain ⟨⟨y⟩, -, hy⟩ := hc
  exact ⟨y, hy⟩

end Row
end OAI.NumberTheory.Langlands
