module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Pic
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
public import OAI.NumberTheory.BSD.RADCOM.HMat.Cross

/-!
# General width API

`HasWidth` is the additive hull up to isomorphism of theta lines
on arbitrary integral rows with arbitrary shifts. Here we check the
standard lines have their widths in this sense. See `Normal` for
normalization after doubling; `Strict` for a separate predicate
encoding doubling behavior.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG AG.Space CategoryTheory

variable {E : Curve} {A : Type} [CommRing A] [E.Smooth A] {I : OptI A}
  {ι κ : Type} {c : ι → Color} {d : κ → Color}
  {W V : HMat ι} {L M : Line (E.powX A c)}
  {a : Color} {u v : QRow ι}

namespace HasWidth

theorem integral (h : E.HasWidth I c L W) : W.Integral I.isSome c := by
  induction h with
  | zero => exact .zero
  | theta_affine hv => exact hv.sq
  | add _ _ h1 h2 => exact h1.add h2
  | neg _ h => exact h.neg
  | of_pic _ _ h => exact h

theorem sub (h : E.HasWidth I c L W) (k : E.HasWidth I c M V) :
    E.HasWidth I c (L-M) (W-V) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem nsmul (h : E.HasWidth I c L W) (n : ℕ) :
    E.HasWidth I c (n • L) (n • W) := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; exact .zero
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

theorem zsmul (h : E.HasWidth I c L W) (n : ℤ) :
    E.HasWidth I c (n • L) (n • W) := by
  cases n with
  | ofNat n => simpa using h.nsmul n
  | negSucc n => rw [negSucc_zsmul, negSucc_zsmul]; exact (h.nsmul _).neg

theorem sum {α : Type*} {s : Finset α} {f : α → Line (E.powX A c)} {w : α → HMat ι}
    (h : ∀ i ∈ s, E.HasWidth I c (f i) (w i)) :
    E.HasWidth I c (∑ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem theta_row (hv : v.Integral I.isSome (fun _ => a) c) :
    E.HasWidth I c (((a.curve E).theta A).pull (E.row I a c v)) v.sq := by
  simpa using theta_affine hv (0 : pt A ⟶ (a.curve E).X A)

theorem axis (i : ι) : E.HasWidth I c (E.axisLine A c i) (.diagId {i}) := by
  rw [← QMat.sq_unitRow, axisLine, ← E.row_unitRow I]
  exact theta_row (.unitRow i)

theorem poincare_row (hu : u.Integral I.isSome (fun _ => a) c)
    (hv : v.Integral I.isSome (fun _ => a) c) :
    E.HasWidth I c ((a.curve E).poincare (E.row I a c u) (E.row I a c v)) (u.cross v) := by
  rw [poincare, ← E.row_add I hv, QMat.cross, sub_sub]
  exact (theta_row (hu.add hv)).sub ((theta_row hu).add (theta_row hv))

theorem pull (h : E.HasWidth I c L W) {B : QMat ι κ} (hb : B.Integral I.isSome c d) :
    E.HasWidth I d (L.pull (E.lin I c d B)) (W.pull B) := by
  induction h with
  | zero => rw [Line.pull_zero, HMat.zero_pull]; exact .zero
  | theta_affine hv t =>
    rw [← Line.pull_comp, ← Category.assoc, ← E.row_mul I hv hb, ← QMat.sq_mul]
    exact theta_affine (hv.mul hb) t
  | add _ _ h1 h2 => rw [Line.pull_add, HMat.add_pull]; exact h1.add h2
  | neg _ h => rw [Line.pull_neg, HMat.neg_pull]; exact h.neg
  | of_pic _ he h =>
    exact h.of_pic (by rw [Line.pic_pull, Line.pic_pull, he])

theorem translate (h : E.HasWidth I c L W) (x : pt A ⟶ E.powX A c) :
    E.HasWidth I c (L.pull (Space.translate x)) W := by
  induction h with
  | zero => rw [Line.pull_zero]; exact .zero
  | theta_affine hv t =>
    rw [← Line.pull_comp, ← Category.assoc, (E.row_additive ..).translate_comp,
        Category.assoc, ← Space.translate_add]
    exact theta_affine hv _
  | add _ _ h1 h2 => rw [Line.pull_add]; exact h1.add h2
  | neg _ h => rw [Line.pull_neg]; exact h.neg
  | of_pic _ he h =>
    exact h.of_pic (by rw [Line.pic_pull, Line.pic_pull, he])

theorem affine (h : E.HasWidth I c L W) {B : QMat ι κ} (hb : B.Integral I.isSome c d)
    (x : pt A ⟶ E.powX A c) :
    E.HasWidth I d (L.pull (E.lin I c d B ≫ Space.translate x)) (W.pull B) :=
  (h.translate x).pull hb

theorem base (h : E.HasWidth I c L W) {B : Type} [CommRing B] [E.Smooth B] (φ : A →+* B) :
    E.HasWidth (I.map φ) c (L.base φ) W := by
  induction h with
  | zero => rw [Line.base_zero]; exact HasWidth.zero
  | @theta_affine a v hv t =>
    have k := theta_affine (I := I.map φ) (E := E) hv (show pt B ⟶ (a.curve E).X B from t.base φ)
    rw [← E.base_row I a c v φ] at k
    exact k
  | add _ _ h1 h2 => rw [Line.base_add]; exact h1.add h2
  | neg _ h => rw [Line.base_neg]; exact h.neg
  | of_pic _ he h => exact h.of_pic (congrArg ((E.powX A c).extendPic φ) he)

theorem of_none (h : E.HasWidth .none c L W) : E.HasWidth I c L W := by
  induction h with
  | zero => exact .zero
  | theta_affine hv t =>
    rw [E.row_indep .none I hv]
    exact theta_affine (hv.int_mono (by simp)) t
  | add _ _ h1 h2 => exact h1.add h2
  | neg _ h => exact h.neg
  | of_pic _ he h => exact h.of_pic he

end HasWidth

/-! ## Standard widths -/

private theorem sum_cross {s} (h : W.On s) :
    ∑ i ∈ s, (QMat.unitRow i).cross (QMat.unitRow i * W.mat) = (2:ℕ) • W := by
  apply HMat.ext
  rw [HMat.mat_sum, two_smul, HMat.mat_add]
  have hl : ∑ i ∈ s, QMat.unitCol i * (QMat.unitRow i * W.mat) = W.mat := by
    simp only [← QMat.mul_assoc, ← QMat.sum_mul, ← QMat.diagId_eq_sum]
    exact h.rows.diagId_mul
  have hr : ∑ i ∈ s, (W.mat * QMat.unitCol i) * QMat.unitRow i = W.mat := by
    simp only [QMat.mul_assoc, ← QMat.mul_sum, ← QMat.diagId_eq_sum]
    exact h.cols.mul_diagId
  simp [Finset.sum_add_distrib, hl, hr]

variable (E I)

/-- The standard line of a diagonal integral width has that width. -/
theorem hasWidth_diag (h : W.Integral I.isSome c) (hd : W.Diagonal) :
    E.HasWidth I c (E.width I c W) W := by
  obtain ⟨s,hs⟩ := W.exists_on
  rw [E.width_of_diag I c hs hd]
  conv_rhs => rw [hd.eq_sum hs]
  refine HasWidth.sum fun i _ => ?_
  obtain ⟨b,hb⟩ := h.int_diagonal i
  rw [← hb, Int.floor_intCast, Int.cast_smul_eq_zsmul]
  exact (HasWidth.axis i).zsmul _

variable [CubeLaw]

private theorem hasWidth_twice (h : W.Integral I.isSome c) :
    E.HasWidth I c (E.width I c ((2:ℕ) • W)) ((2:ℕ) • W) := by
  obtain ⟨s,hs⟩ := W.exists_on
  let u := E.lin I c c W.mat
  let P i := ((c i).curve E).poincare (E.axis A c i) (u ≫ E.axis A c i)
  have hP : E.HasWidth I c (∑ i ∈ s, P i) ((2:ℕ) • W) := by
    rw [← sum_cross hs]
    refine HasWidth.sum fun i _ => ?_
    simpa only [row_unitRow, ← lin_axis_row] using HasWidth.poincare_row (E := E) (I := I)
      (.unitRow i) ((QMat.Graded.unitRow i).mul h.mat)
  refine hP.of_pic ?_
  rw [map_sum, E.width_twice_pic I h,
      E.pairing_of_support (s := s) _ _ _ (fun i hi => E.lin_axis_of_notMem I c c hs.rows hi)]
  rfl

theorem hasWidth_doubled (h : W.Doubled I.isSome c) :
    E.HasWidth I c (E.width I c W) W := by
  simpa only [two_smul, ← add_smul, show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul]
    using E.hasWidth_twice I h.half

theorem hasWidth (h : W.Standard I.isSome c) :
    E.HasWidth I c (E.width I c W) W := by
  rw [← sub_add_cancel W W.diagPart, E.width_add I h.diagPart]
  exact (E.hasWidth_doubled I h.sub_diagPart).add
    (E.hasWidth_diag I h.diagPart.integral W.diagPart_diagonal)

end OAI.NumberTheory.BSD.RADCOM.Curve
