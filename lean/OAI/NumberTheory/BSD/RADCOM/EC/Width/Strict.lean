module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Normal
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Pull

/-!
# Strict widths

Rigidified lines pulled to the standard line at double level. We do
not need to compare `StrictWidth` with the generated `HasWidth`
predicate in general.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG AG.Space CategoryTheory

variable {E : Curve} {A : Type} [CommRing A] [E.Smooth A] {I : OptI A}
  {ι κ : Type} {c : ι → Color} {d : κ → Color}
  {L M : Line (E.powX A c)} {W V : HMat ι}

namespace StrictWidth

theorem zero : E.StrictWidth I c 0 0 :=
  ⟨.zero, Line.pull_zero _, by simp⟩

theorem add (h : E.StrictWidth I c L W) (k : E.StrictWidth I c M V) :
    E.StrictWidth I c (L+M) (W+V) where
  integral := h.integral.add k.integral
  rigidified := by rw [Line.pull_add, h.rigidified, k.rigidified, add_zero]
  double := by
    rw [Line.pull_add, map_add, h.double, k.double, smul_add,
        E.width_add I k.integral.doubled_four.standard, map_add]

theorem neg (h : E.StrictWidth I c L W) :
    E.StrictWidth I c (-L) (-W) where
  integral := h.integral.neg
  rigidified := by rw [Line.pull_neg, h.rigidified, neg_zero]
  double := by
    rw [Line.pull_neg, map_neg, h.double, smul_neg,
        E.width_neg I h.integral.doubled_four.standard, map_neg]

theorem sub (h : E.StrictWidth I c L W) (k : E.StrictWidth I c M V) :
    E.StrictWidth I c (L-M) (W-V) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem nsmul (h : E.StrictWidth I c L W) (n : ℕ) :
    E.StrictWidth I c (n • L) (n • W) := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; exact .zero
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

theorem zsmul (h : E.StrictWidth I c L W) (n : ℤ) :
    E.StrictWidth I c (n • L) (n • W) := by
  cases n with
  | ofNat n => simpa using h.nsmul n
  | negSucc n => rw [negSucc_zsmul, negSucc_zsmul]; exact (h.nsmul _).neg

theorem sum {α : Type*} {s : Finset α} {f : α → Line (E.powX A c)} {w : α → HMat ι}
    (h : ∀ i ∈ s, E.StrictWidth I c (f i) (w i)) :
    E.StrictWidth I c (∑ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem of_ready (h : E.StrictWidth I c L W) (r : (M-L).Ready 0) :
    E.StrictWidth I c M W where
  integral := h.integral
  rigidified := (Line.ready_sub.mp r).1.symm.trans h.rigidified
  double := by rw [← h.double, Line.pic_pull, Line.pic_pull, (Line.ready_sub.mp r).2]

theorem ready (h : E.StrictWidth I c L W) :
    (E.width I c ((4:ℕ) • W) - L.pull (2 • 𝟙 _)).Ready 0 := by
  rw [Line.ready_sub, ← Line.pull_comp, pull_zero_width, Hom.comp_nsmul, Category.comp_id,
      smul_zero]
  exact ⟨h.rigidified, h.double⟩

theorem base (h : E.StrictWidth I c L W) {B : Type} [CommRing B] [E.Smooth B] (φ : A →+* B) :
    E.StrictWidth (I.map φ) c (L.base φ) W where
  integral := h.integral
  rigidified := congrArg (fun v => Line.base v φ) h.rigidified
  double := by
    rw [← E.base_width I c _ φ]
    exact congrArg ((E.powX A c).extendPic φ) h.double

theorem of_none (h : E.StrictWidth .none c L W) : E.StrictWidth I c L W where
  integral := h.integral.int_mono (by simp)
  rigidified := h.rigidified
  double := by rw [h.double, E.width_indep .none I (h.integral.nsmul _)]

variable [CubeLaw]

theorem theta_row {a : Color} {v : QRow ι} (hv : v.Integral I.isSome (fun _ => a) c) :
    E.StrictWidth I c (((a.curve E).theta A).pull (E.row I a c v)) v.sq :=
  ⟨hv.sq, by rw [← Line.pull_comp, (E.row_additive ..).zero_comp, pull_zero_theta],
    E.double_theta_row I hv⟩

theorem axis (i : ι) : E.StrictWidth I c (E.axisLine A c i) (.diagId {i}) := by
  rw [← QMat.sq_unitRow, axisLine, ← E.row_unitRow I]
  exact theta_row (.unitRow i)

theorem pull (h : E.StrictWidth I c L W) {B : QMat ι κ} (hb : B.Integral I.isSome c d) :
    E.StrictWidth I d (L.pull (E.lin I c d B)) (W.pull B) where
  integral := h.integral.pull hb
  rigidified := by rw [← Line.pull_comp, (E.lin_additive ..).zero_comp, h.rigidified]
  double := by
    have hu := E.pic_width_lin I h.integral.doubled_four hb
    rw [width_nsmul_pull, ← h.double, Line.pic_pull, ← comp_pic, Hom.comp_nsmul,
      Category.comp_id] at hu
    rwa [← Line.pull_comp, (E.lin_additive ..).nsmul_comp, Category.id_comp, Line.pic_pull]

end StrictWidth

theorem strictWidth [CubeLaw] (E : Curve) [E.Smooth A] (I : OptI A)
    (h : W.Standard I.isSome c) :
    E.StrictWidth I c (E.width I c W) W :=
  ⟨h.integral, E.pull_zero_width .., (Line.ready_sub.mp (E.ready_width_nsmul I h 2)).2⟩

end OAI.NumberTheory.BSD.RADCOM.Curve
