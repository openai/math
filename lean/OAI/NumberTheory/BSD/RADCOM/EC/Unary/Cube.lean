module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Defs

/-! Unary divisor arithmetic. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG.Line.HasDiv
open CategoryTheory Space

variable {E : Curve} {F : Type} [Field F] [E.Smooth F]
variable {L M : Line (E.X F)} {d e : ℤ} {a b : E.Point F}

omit [E.Smooth F] in
lemma pic_theta_pt (x : pt F ⟶ E.X F) :
    x.pic (E.theta F).pic = 0 := by
  rw [← pic_pull, Curve.theta_pt, map_zero]

lemma iff_poincare :
    L.HasDiv d a ↔ L.pic = d • (E.theta F).pic +
      (E.poincare (𝟙 _) (toPt _ ≫ (-(E.points F a)))).pic := by
  unfold HasDiv
  rw [translate, E.pic_theta_add, comp_pic, pic_theta_pt, map_zero,
    add_zero, id_pic, ← add_assoc, sub_smul, one_smul, sub_add_cancel]

lemma poincare (a : E.Point F) :
    (E.poincare (𝟙 _) (toPt _ ≫ E.points F a)).HasDiv 0 (-a) := by
  rw [iff_poincare, map_neg, neg_neg, zero_smul, zero_add]

variable [CubeLaw]

lemma iff_sub_poincare :
    L.HasDiv d a ↔ L.pic = d • (E.theta F).pic -
      (E.poincare (𝟙 _) (toPt _ ≫ E.points F a)).pic := by
  rw [iff_poincare, Hom.comp_neg, E.pic_poincare_neg_right, sub_eq_add_neg]

lemma add (h : L.HasDiv d a) (k : M.HasDiv e b) :
    (L+M).HasDiv (d+e) (a+b) := by
  rw [iff_sub_poincare] at *
  rw [map_add, h, k, map_add, Hom.comp_add, E.pic_poincare_add_right,
    add_smul]
  abel

lemma neg (h : L.HasDiv d a) : (-L).HasDiv (-d) (-a) := by
  rw [iff_sub_poincare] at *
  rw [map_neg, h, map_neg, Hom.comp_neg, E.pic_poincare_neg_right, neg_smul]
  abel

lemma sub (h : L.HasDiv d a) (k : M.HasDiv e b) :
    (L-M).HasDiv (d-e) (a-b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

lemma zsmul (h : L.HasDiv d a) (n : ℤ) : (n • L).HasDiv (n*d) (n • a) := by
  rw [iff_sub_poincare] at *
  rw [map_zsmul, h, smul_sub, map_zsmul, Hom.comp_zsmul, E.pic_poincare_zsmul_right,
    mul_smul]

lemma nsmul (h : L.HasDiv d a) (n : ℕ) : (n • L).HasDiv (n*d) (n • a) := by
  simpa only [natCast_zsmul] using zsmul h n

lemma sum {ι : Type*} {L : ι → Line (E.X F)} {d : ι → ℤ} {a : ι → E.Point F}
    {S : Finset ι} (h : ∀ i ∈ S, (L i).HasDiv (d i) (a i)) :
    (∑ i ∈ S, L i).HasDiv (∑ i ∈ S, d i) (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..))
      (ih fun _ hmem => h _ (Finset.mem_insert_of_mem hmem))

omit [E.Smooth F] [CubeLaw] in
private lemma comp_toPt {X Y : Space F} (f : X ⟶ Y) : f ≫ toPt _ = toPt _ := rfl

lemma pull_int (h : L.HasDiv d a) (n : ℤ) :
    (L.pull (n • 𝟙 _)).HasDiv (d*n^2) (n • a) := by
  rw [iff_sub_poincare] at *
  rw [pic_pull, h, map_sub, map_zsmul, E.pic_theta_zsmul, id_pic, ← mul_smul,
    E.pic_pull_poincare, Category.comp_id, ← Category.assoc, comp_toPt, E.pic_poincare_zsmul_left,
    map_zsmul, Hom.comp_zsmul, E.pic_poincare_zsmul_right]

lemma pull_translate (h : L.HasDiv d a) (b : E.Point F) :
    (L.pull (translate (E.points F b))).HasDiv d (a - d • b) := by
  rw [iff_sub_poincare] at *
  rw [pic_pull, h, map_sub, map_zsmul, E.pic_pull_poincare, Category.comp_id,
    ← Category.assoc, comp_toPt, translate, E.pic_theta_add, id_pic,
    comp_pic, pic_theta_pt, map_zero, add_zero, E.pic_poincare_add_left]
  have hp : (E.poincare (E.points F b) (E.points F a)).pic = 0 := by
    simp [E.pic_poincare, pic_theta_pt]
  rw [← E.pic_pull_poincare (E.points F b), hp, map_zero, add_zero,
    map_sub, map_zsmul, Hom.comp_sub, Hom.comp_zsmul, E.pic_poincare_sub_right,
    E.pic_poincare_zsmul_right, smul_add]
  abel

lemma pull_step (h : L.HasDiv d a) (n : ℤ) (b : E.Point F) :
    (L.pull (n • 𝟙 _ + (toPt _ ≫ E.points F b))).HasDiv (d*n^2) (n • (a - d • b)) :=
  (h.pull_translate b).pull_int n

end OAI.NumberTheory.BSD.RADCOM.AG.Line.HasDiv
