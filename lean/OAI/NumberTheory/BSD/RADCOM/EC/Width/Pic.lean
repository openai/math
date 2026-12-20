module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Basic

/-!
# Width calculus in Pic

After one factor of two, we may use only Poincaré lines. Scalar
multiplications [n] work even without doubling.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open CategoryTheory AG AG.Space
open scoped Quaternion

variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A] (I : OptI A)
  {Y : Space A} {ι κ : Type} {c : ι → Color} {d : κ → Color}

/-! ## Pairing -/

/-- Poincaré pairing summed over axes. Use when one entry has finite support. -/
def pairing (c : ι → Color) (x y : Y ⟶ E.powX A c) : Y.Pic :=
  ∑ᶠ i, (((c i).curve E).poincare (x ≫ E.axis A c i) (y ≫ E.axis A c i)).pic

section

variable (c) (x y : Y ⟶ E.powX A c)

theorem pairing_comm : E.pairing c x y = E.pairing c y x :=
  finsum_congr fun i => by rw [poincare_comm]

theorem pairing_of_support {s : Finset ι} (h : ∀ i ∉ s, y ≫ E.axis A c i = 0) :
    E.pairing c x y =
      ∑ i ∈ s, (((c i).curve E).poincare (x ≫ E.axis A c i) (y ≫ E.axis A c i)).pic :=
  finsum_eq_sum_of_support_subset _ fun i hi => by
    by_contra hn
    exact hi (by simp [h i hn])

theorem pairing_fintype [Fintype ι] :
    E.pairing c x y =
      ∑ i, (((c i).curve E).poincare (x ≫ E.axis A c i) (y ≫ E.axis A c i)).pic := by
  simp [pairing, finsum_eq_sum_of_fintype]

@[simp] theorem pairing_zero_right : E.pairing c x 0 = 0 := by
  simp [pairing, (E.axis_additive ..).zero_comp]

@[simp] theorem pairing_zero_left : E.pairing c 0 y = 0 :=
  (E.pairing_comm ..).trans (E.pairing_zero_right ..)

end

variable [CubeLaw]

theorem pic_cross (a b : Color) (x : Y ⟶ (a.curve E).X A) (y : Y ⟶ (b.curve E).X A)
    (q : ℍ) :
    (E.cross I a b x y q).pic =
      ((a.curve E).poincare x (y ≫ E.scalar I a b q)).pic := by
  rw [cross, scalar, map_add, map_zsmul, map_zsmul, Hom.comp_add, Hom.comp_zsmul,
    Hom.comp_zsmul, pic_poincare_add_right, pic_poincare_zsmul_right, pic_poincare_zsmul_right,
    Category.assoc]

private theorem colorI_adjoint (a : Color) (x y : Y ⟶ (a.curve E).X A) :
    ((a.curve E).poincare x (y ≫ E.colorI I a)).pic =
      - ((a.curve E).poincare y (x ≫ E.colorI I a)).pic := by
  rw [← pic_poincare_neg_right, poincare_comm]
  by_cases h : E.colorI I a = 0
  · rw [h, Hom.comp_zero, Hom.comp_zero, neg_zero, poincare_zero_left, poincare_zero_right]
  cases a
  · exact (h rfl).elim
  have hi : I.isSome := by_contra fun hn => h (E.colorI_of_not I hn _)
  rw [colorI_M E I hi]
  have := E.smooth_aux (R := A)
  exact (I.get hi).pic_poincare_adjoint y x

theorem pic_cross_comm (a b : Color) (x : Y ⟶ (a.curve E).X A) (y : Y ⟶ (b.curve E).X A)
    {q : ℍ} (hq : q ∈ qIntI) :
    (E.cross I a b x y q).pic = (E.cross I b a y x (star q)).pic := by
  rcases eq_or_ne a b with rfl|hne
  · simp only [cross, colorId_self, Category.comp_id, map_add, map_zsmul,
      gaussRe_star, gaussIm_star hq]
    rw [colorI_adjoint, smul_neg, neg_smul, poincare_comm]
  · simp [pic_cross, E.scalar_of_ne I hne, E.scalar_of_ne I (Ne.symm hne)]

variable {B : QMat ι κ} {g : Prop}

theorem pairing_lin {s : Finset ι} {t : Finset κ} (hs : B.Rows s) (ht : B.Cols t)
    (x : Y ⟶ E.powX A c) (y : Y ⟶ E.powX A d) :
    E.pairing c x (y ≫ E.lin I c d B) =
      ∑ i ∈ s, ∑ j ∈ t,
        (E.cross I (c i) (d j) (x ≫ E.axis A c i) (y ≫ E.axis A d j) (B i j)).pic := by
  rw [E.pairing_of_support (s := s)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Category.assoc, E.lin_axis_of_cols I c d ht, Hom.comp_sum, pic_poincare_sum_right]
    exact Finset.sum_congr rfl fun j _ => by rw [pic_cross, Category.assoc]
  · intro i hi
    rw [Category.assoc, E.lin_axis_of_notMem I c d hs hi, Hom.comp_zero]

theorem pairing_adjoint (h : B.Integral g c d)
    (x : Y ⟶ E.powX A d) (y : Y ⟶ E.powX A c) :
    E.pairing c (x ≫ E.lin I c d B) y =
      E.pairing d x (y ≫ E.lin I d c B.adj) := by
  obtain ⟨s, hs⟩ := B.exists_rows
  obtain ⟨t, ht⟩ := B.exists_cols
  rw [pairing_comm, E.pairing_lin I hs ht, E.pairing_lin I ht.adj hs.adj, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    E.pic_cross_comm I _ _ _ _ (Color.intCoeff_le _ (h.mem ..))

/-! ## The doubled formula -/

variable {W : HMat ι}

private theorem pic_twice_term (h : W.Integral g c) (i j : ι) :
    (E.widthTerm I c ((2:ℕ) • W) i j).pic =
      (E.cross I (c i) (c j) (E.axis A c i) (E.axis A c j) (W i j)).pic := by
  rw [two_smul]
  rcases eq_or_ne i j with rfl|hne
  · have hq := Color.intCoeff_le _ (h.mem i i)
    have hi := gaussIm_star hq
    rw [HMat.star_apply] at hi
    have him : gaussIm (W i i) = 0 := by omega
    rw [widthTerm_diag, HMat.mat_add, QMat.add_apply, gaussRe_add hq,
        cross, him, zero_smul, add_zero, colorId_self, Category.comp_id,
        map_zsmul, map_zsmul, pic_poincare_self, axisLine, Line.pic_pull,
        add_smul, two_smul, smul_add]
  · rw [widthTerm_off _ _ _ _ hne, HMat.mat_add, QMat.add_apply,
        ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem pic_width_twice (h : W.Integral g c) (x : Y ⟶ E.powX A c) :
    x.pic (E.width I c ((2:ℕ) • W)).pic =
      E.pairing c x (x ≫ E.lin I c c W.mat) := by
  obtain ⟨s,hs⟩ := W.exists_on
  have hs' : ((2:ℕ) • W).On s := by rw [two_smul]; exact hs.add hs
  rw [E.pairing_lin I hs.rows hs.cols, E.width_of_on I c hs']
  simp only [map_sum, E.pic_twice_term I h]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [← Line.pic_pull, pull_cross]

theorem width_twice_pic (h : W.Integral g c) :
    (E.width I c ((2:ℕ) • W)).pic = E.pairing c (𝟙 _) (E.lin I c c W.mat) :=
  E.pic_width_twice I h (𝟙 _)

private theorem pic_width_lin' (h : W.Integral I.isSome c) (hb : B.Integral I.isSome c d) :
    (E.lin I c d B).pic (E.width I c ((2:ℕ) • W)).pic =
      (E.width I d ((2:ℕ) • W.pull B)).pic := by
  rw [E.pic_width_twice I h, E.width_twice_pic I (h.pull hb), HMat.mat_pull,
      E.lin_mul I (hb.adj.mul h.mat) hb, E.lin_mul I hb.adj h.mat, ← Category.assoc,
      ← E.pairing_adjoint I hb, Category.id_comp]

theorem pic_width_lin (h : W.Doubled I.isSome c) (hb : B.Integral I.isSome c d) :
    (E.lin I c d B).pic (E.width I c W).pic =
      (E.width I d (W.pull B)).pic := by
  have he := E.pic_width_lin' I h.half hb
  simpa only [HMat.smul_pull, two_smul ℕ, ← add_smul,
    show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul] using he

theorem ready_lin (h : W.Doubled I.isSome c) (hb : B.Integral I.isSome c d) :
    (E.width I d (W.pull B) - (E.width I c W).pull (E.lin I c d B)).Ready 0 := by
  simp [Line.ready_sub, E.pic_width_lin I h hb, ← Line.pull_comp,
        (E.lin_additive ..).zero_comp]

variable {a : Color} {v : QRow ι}

theorem pic_theta_row_twice (hv : v.Integral I.isSome (fun _ => a) c) :
    (2:ℕ) • (E.row I a c v).pic ((a.curve E).theta A).pic =
      (E.width I c ((2:ℕ) • v.sq)).pic := by
  have ho : (1 : HMat Unit).Standard I.isSome (fun _ => a) := by
    rw [← HMat.diagId_univ]; exact .diagId _
  have h := E.pic_width_lin' I ho.integral hv
  rw [E.width_nsmul I ho, width_one, Fintype.sum_unique, axisLine,
      map_nsmul, map_nsmul, Line.pic_pull, ← comp_pic, HMat.one_pull] at h
  exact h

theorem pic_theta_row (hv : v.Integral I.isSome (fun _ => a) c) {n : ℕ} (hn : Even n) :
    (E.row I a c v).pic (n • (a.curve E).theta A).pic =
      (E.width I c (n • v.sq)).pic := by
  obtain ⟨k,rfl⟩ := hn
  rw [← mul_two, map_nsmul, map_nsmul, mul_smul, E.pic_theta_row_twice I hv,
      mul_smul, E.width_nsmul I hv.sq.doubled.standard, map_nsmul]

theorem ready_row (hv : v.Integral I.isSome (fun _ => a) c) {n : ℕ} (hn : Even n) :
    (E.width I c (n • v.sq) - (n • (a.curve E).theta A).pull (E.row I a c v)).Ready 0 := by
  rw [Line.ready_sub, Line.pic_pull, E.pic_theta_row I hv hn,
      ← Line.pull_comp, (E.row_additive ..).zero_comp]
  simp

/-! ## Scalar multiplication -/

variable (c)

private theorem pic_widthTerm_zsmul (W : HMat ι) (x : Y ⟶ E.powX A c)
    (n : ℤ) (i j : ι) :
    (n • x).pic (E.widthTerm I c W i j).pic =
      (n ^ 2) • x.pic (E.widthTerm I c W i j).pic := by
  rcases eq_or_ne i j with rfl|hne
  · rw [widthTerm_diag, map_zsmul, map_zsmul, map_zsmul, axisLine, Line.pic_pull,
        ← comp_pic, ← comp_pic, (E.axis_additive ..).zsmul_comp, pic_theta_zsmul,
        smul_comm]
  rw [widthTerm_off _ _ _ _ hne, pic_cross, pic_pull_poincare, pic_pull_poincare,
      (E.axis_additive ..).zsmul_comp,
      ((E.axis_additive ..).comp (E.scalar_additive ..)).zsmul_comp,
      pic_poincare_zsmul_left, pic_poincare_zsmul_right, ← mul_smul, pow_two]

theorem pic_width_zsmul (W : HMat ι) (x : Y ⟶ E.powX A c) (n : ℤ) :
    (n • x).pic (E.width I c W).pic = (n ^ 2) • x.pic (E.width I c W).pic := by
  obtain ⟨s,h⟩ := W.exists_on
  rw [E.width_of_on I c h]
  simp only [map_sum, pic_widthTerm_zsmul, Finset.smul_sum]

theorem pic_width_nsmul (W : HMat ι) (x : Y ⟶ E.powX A c) (n : ℕ) :
    (n • x).pic (E.width I c W).pic = (n ^ 2) • x.pic (E.width I c W).pic := by
  simpa only [← Int.natCast_pow, natCast_zsmul] using E.pic_width_zsmul I c W x n

variable {c}

theorem ready_width_nsmul (h : W.Standard g c) (n : ℕ) :
    (E.width I c ((n ^ 2) • W) - (E.width I c W).pull (n • 𝟙 _)).Ready 0 := by
  rw [Line.ready_sub, pull_zero_width, ← Line.pull_comp, Hom.comp_nsmul, Category.comp_id,
      smul_zero, pull_zero_width, E.width_nsmul I h]
  simp [pic_width_nsmul]

end OAI.NumberTheory.BSD.RADCOM.Curve
