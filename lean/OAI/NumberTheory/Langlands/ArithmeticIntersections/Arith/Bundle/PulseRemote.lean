module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.PulseOrder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCharge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic

/-!
# Product-window and recorded gap estimates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac
variable {R : Arith}

variable {A B : R.Bundle}
open Place

variable {X : A.Cut}

section

variable {v : R.Place} (s : Specialization v) [s.Good] {d : ℝ} (hd : 0 ≤ d)

include hd in
lemma cross_section (hx : A.Rational X)
    (y : v.Lat B) (lo : 0 ≤ y) (hi : y ≤ v.scalarLat B d) :
    rk (s.strip 0 d (A.tensor B) (X.tensor ⊤) ⊓ (0 : v.Lat A).tensor y) = rk X * rk y := by
  have q (a : ℝ) : (0 : v.Lat A).tensor (v.scalarLat B a) = v.scalarLat (A.tensor B) a := by
    rw [← scalarLat_zero,Lat.scalar_tensor,zero_add]
  have form : ((0 : v.Lat A).tensor y).form = (A.tensor y.form.rep).form := by
    rw [Lat.form_tensor,Lat.form_zero,← tensor_form,Form.form_rep]
  have h := s.d_lat hd (A.tensor B) (X.tensor ⊤) ((0 : v.Lat A).tensor y)
    ((q 0).symm.trans_le (Lat.tensor_mono le_rfl ((v.scalarLat_zero B).trans_le lo)))
    ((Lat.tensor_mono le_rfl hi).trans_eq (q d))
  rw [form,d_form,d_tensor hx y.form.rep.rational_top,d_tensor hx B.rational_top,d_top,d_top,
    ← hx.coe_rd,mul_zero,sub_zero] at h
  simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
  rw [y.rank_eq]
  field_simp [v.weight_pos.ne']
  let c := R.rank (⊤ : B.Cut).obj
  change A.rd X * c + y.form.deg * rk X = A.rd X * c + B.deg * rk X + _ at h
  linarith only [h]

omit [s.Good] in
lemma gap_sp_strip (a b : ℝ) (X Y : A.Cut) :
    gap (s.sp a b A X) (s.sp a b A Y) =
      v.weight * gap (s.strip a b A X) (s.strip a b A Y) := by
  rw [gap,gap,Specialization.strip,Specialization.strip,← grow_inf,rank_grow,rank_grow,
    add_sub_add_left_eq_sub,mul_sub,Place.len,Place.len]
  field_simp [v.weight_pos.ne']
  rfl

include hd in
lemma sp_echo (hx : A.Rational X) {X' : A.Cut} (le : s.sp 0 d A X ≤ s.sp 0 d A X')
    (Y Y' : B.Cut) :
    gap (s.sp 0 d (A.tensor B) (X.tensor Y)) (s.sp 0 d (A.tensor B) (X'.tensor Y')) ≤
      rk X * gap (s.sp 0 d B Y) (s.sp 0 d B Y') := by
  have le' : s.strip 0 d (A.tensor B) (X.tensor ⊤) ≤
      s.strip 0 d (A.tensor B) (X'.tensor ⊤) := by
    rw [← s.strip_tensor_zero, ← s.strip_tensor_zero]
    refine Lat.tensor_mono ?_ le_rfl
    rw [← inf_eq_left,Specialization.strip,Specialization.strip,
      ← grow_inf,inf_eq_left.mpr le]
  rw [gap_sp_strip,gap_sp_strip,mul_left_comm (rk X)]
  apply mul_le_mul_of_nonneg_left _ v.weight_pos.le
  rw [s.strip_rect _ _ _ _ X Y,s.strip_rect _ _ _ _ X' Y',
    ← s.zero_tensor_strip,← s.zero_tensor_strip,gap,
    cross_section s hd hx _ (s.strip_nonneg hd B Y) (s.strip_upper 0 d B Y), gap,mul_sub]
  apply sub_le_sub_left
  rw [← cross_section s hd hx _
    (le_inf (s.strip_nonneg hd B Y) (s.strip_nonneg hd B Y'))
    (inf_le_left.trans (s.strip_upper 0 d B Y))]
  exact rk_mono (le_inf (inf_le_inf le_rfl (Lat.tensor_mono le_rfl inf_le_left))
    (inf_le_inf le' (Lat.tensor_mono le_rfl inf_le_right)))

end

section

variable [Coherent R]

lemma put_mono {Y : A.Cut} (hx : A.Rational X) (hy : A.Rational Y) (h : X ≤ Y) :
    Monotone (A.put X Y) := by
  intro a b le
  exact put_le hx hy h fun Z hz lo hi =>
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right le
      (sub_nonneg.mpr (rk_mono hi)))).trans (le_put hx hy hz lo hi b)

/-- Bound a slot gap using put slope over a short strike interval. -/
lemma trim_gap (hx : A.Rational X) {F : A.Cut → ℝ}
    {t u e : ℝ} (le : t ≤ u)
    (lip : ∀ Z, Z ≤ X → F X ≤ F Z + rk X - rk Z)
    (h : ∀ Z, A.Rational Z → Z ≤ X → (u-t)*F Z ≤ e + A.put ⊥ Z t) :
    (u-t)*F X ≤ e + A.put ⊥ X u - A.put ⊥ X t := by
  rw [le_sub_comm]
  apply put_le A.rational_bot hx bot_le
  intro Y hy _ hi
  have s : A.put ⊥ Y u ≤ A.put ⊥ X u - (A.rd Y - A.rd X + u*(rk X - rk Y)) := by
    apply put_le A.rational_bot hy bot_le
    intro Z hz _ zy
    linarith only [le_put A.rational_bot hx hz bot_le (zy.trans hi) u]
  linarith only [s,put_mono A.rational_bot hy bot_le le,h Y hy hi,
    mul_le_mul_of_nonneg_left (lip Y hi) (sub_nonneg.mpr le)]

end

lemma product_gap [Compatible R] [DeviationAPI]
    (hx : A.Rational X) (pos : 0 < rk X) {Y : B.Cut} (hy : B.Rational Y)
    (U : (A.tensor B).Cut)
    {t u e : ℝ} (le : t ≤ u) (s : ℝ)
    (h : ∀ Z, (A.tensor B).Rational Z → Z ≤ X.tensor Y →
      (u-t)*gap Z U ≤ e + (A.tensor B).put ⊥ Z (s+t)) :
    (u-t)*gap (X.tensor Y) U ≤ e + A.put ⊥ X s * rk Y +
      rk X * (B.put ⊥ Y u - B.put ⊥ Y t) := by
  let F (Z : B.Cut) := gap (X.tensor Z) U / rk X
  suffices (u-t)*F Y ≤ (e + A.put ⊥ X s * rk Y) / rk X + B.put ⊥ Y u - B.put ⊥ Y t by
    unfold F at this
    field_simp at this
    linarith only [this]
  apply trim_gap hy le
  · intro Z zy
    have k := gap_triangle (X.tensor Y) (X.tensor Z) U
    have eq : gap (X.tensor Y) (X.tensor Z) = rk X * rk Y - rk X * rk Z := by
      rw [gap,inf_eq_right.mpr (Sb.tensor_mono le_rfl zy),Sb.rk_tensor,Sb.rk_tensor]
    rw [eq] at k
    unfold F
    field_simp
    linarith only [k]
  · intro Z hz zy
    have p := h _ (hx.tensor hz) (Sb.tensor_mono le_rfl zy)
    have w := put_tensor A.rational_bot hx bot_le hz s t
    rw [Sb.bot_tensor,Sb.rk_bot,sub_zero] at w
    unfold F
    field_simp
    linarith only [p,w,mul_le_mul_of_nonneg_left (rk_mono zy)
      (put_nonneg A.rational_bot hx bot_le s)]

lemma order_invoice [Coherent R] [Excess R] {ι : Type*} {v : ι → Place R}
    (h : Pairwise (fun i j => (v i).Coprime (v j)))
    (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good]
    {Y : A.Cut} (hy : A.Rational Y)
    {C e : ℝ} (p : 0 ≤ C) (W : Finset ι) (d : ι → ℝ)
    (total : C ≤ ∑ i ∈ W, (v i).weight * d i) (pos : ∀ i ∈ W, 0 ≤ d i)
    (echo : ∀ i ∈ W,
      gap ((s i).sp 0 (d i) A X) ((s i).sp 0 (d i) A Y) ≤ (v i).weight * d i * e)
    {t : ℝ} (ht : t ≤ 0) {Z} (hz : A.Rational Z) (zx : Z ≤ X) :
    (C+t) * gap Z Y ≤ A.put ⊥ Z t + A.cc Y ⊤ 0 + C*e := by
  rcases le_total (gap Z Y) e with le|le
  · linarith only [mul_le_mul_of_nonneg_left le p,
      mul_nonpos_of_nonpos_of_nonneg ht (gap_nonneg Z Y),
      put_nonneg A.rational_bot hz bot_le t,A.cc_nonneg Y ⊤ 0]
  have g := order_pay h s W (fun _ => 0) d hz hy A.rational_bot A.rational_top bot_le le_top t 0
  have wd : (∑ i ∈ W, (v i).weight * width 0 (d i)) =
      (∑ i ∈ W, (v i).weight * d i) :=
    Finset.sum_congr rfl fun i hi => by simp [width,pos i hi]
  rw [wd] at g
  have k := Finset.sum_le_sum fun i hi =>
    (gap_mono_left ((s i).sp_mono 0 (d i) A zx) _).trans (echo i hi)
  rw [← Finset.sum_mul] at k
  linarith only [g,k,mul_le_mul_of_nonneg_right total (sub_nonneg.mpr le)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
