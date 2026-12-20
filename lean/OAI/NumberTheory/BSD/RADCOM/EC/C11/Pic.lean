module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Twist
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare

/-!
Picard calculus for auxiliary powers. All identity conclusions here are
in `Space.Pic`; see `Line.pic_eq` to extract a unit section of a difference.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

variable [Fintype I] [Fintype J]

lemma pic_theta_add (x y : X ⟶ M) :
    (theta.pull (x+y)).pic = (theta.pull x).pic + (theta.pull y).pic + (P x y).pic :=
  Curve.aux.pic_theta_add x y

lemma pic_theta_neg (x : X ⟶ M) :
    (theta.pull (-x)).pic = (theta.pull x).pic :=
  Curve.aux.pic_theta_neg x

variable [CubeLaw]

lemma pic_theta_sub (x y : X ⟶ M) :
    (theta.pull (x-y)).pic = (theta.pull x).pic + (theta.pull y).pic - (P x y).pic :=
  Curve.aux.pic_theta_sub x y

lemma pic_theta_nsmul (n : ℕ) (x : X ⟶ M) :
    (theta.pull (n • x)).pic = n^2 • (theta.pull x).pic :=
  Curve.aux.pic_theta_nsmul x n

lemma pic_theta_zsmul (n : ℤ) (x : X ⟶ M) :
    (theta.pull (n • x)).pic = n^2 • (theta.pull x).pic :=
  Curve.aux.pic_theta_zsmul x n

lemma pic_P_self (x : X ⟶ M) :
    (P x x).pic = 2 • (theta.pull x).pic :=
  Curve.aux.pic_poincare_self x

section

lemma pic_P_add_right (x y z : X ⟶ M) :
    (P x (y+z)).pic = (P x y).pic + (P x z).pic :=
  Curve.aux.pic_poincare_add_right x y z

lemma pic_P_add_left (x y z : X ⟶ M) :
    (P (x+y) z).pic = (P x z).pic + (P y z).pic := by
  rw [P_comm, pic_P_add_right, P_comm z x, P_comm z y]

variable (z : X ⟶ M)

private def pic_PHom_right : (X ⟶ M) →+ X.Pic :=
  .mk' (fun x => (P z x).pic) (pic_P_add_right z)

private def pic_PHom_left : (X ⟶ M) →+ X.Pic :=
  .mk' (fun x => (P x z).pic) (fun _ _ => pic_P_add_left _ _ z)

lemma pic_P_neg_right (x : X ⟶ M) :
    (P z (-x)).pic = -(P z x).pic :=
  map_neg (pic_PHom_right z) x

lemma pic_P_sub_right (x y : X ⟶ M) :
    (P z (x-y)).pic = (P z x).pic - (P z y).pic :=
  map_sub (pic_PHom_right z) x y

lemma pic_P_nsmul_right (n : ℕ) (x : X ⟶ M) :
    (P z (n • x)).pic = n • (P z x).pic :=
  map_nsmul (pic_PHom_right z) n x

lemma pic_P_zsmul_right (n : ℤ) (x : X ⟶ M) :
    (P z (n • x)).pic = n • (P z x).pic :=
  map_zsmul (pic_PHom_right z) n x

lemma pic_P_sum_right {ι : Type*} (s : Finset ι) (x : ι → (X ⟶ M)) :
    (P z (∑ i ∈ s, x i)).pic = ∑ i ∈ s, (P z (x i)).pic :=
  map_sum (pic_PHom_right z) x s

lemma pic_P_neg_left (x : X ⟶ M) (z : X ⟶ M) :
    (P (-x) z).pic = -(P x z).pic :=
  map_neg (pic_PHom_left z) x

lemma pic_P_sub_left (x y : X ⟶ M) (z : X ⟶ M) :
    (P (x-y) z).pic = (P x z).pic - (P y z).pic :=
  map_sub (pic_PHom_left z) x y

lemma pic_P_nsmul_left (n : ℕ) (x : X ⟶ M) (z : X ⟶ M) :
    (P (n • x) z).pic = n • (P x z).pic :=
  map_nsmul (pic_PHom_left z) n x

lemma pic_P_zsmul_left (n : ℤ) (x : X ⟶ M) (z : X ⟶ M) :
    (P (n • x) z).pic = n • (P x z).pic :=
  map_zsmul (pic_PHom_left z) n x

lemma pic_P_sum_left {ι : Type*} (s : Finset ι) (x : ι → (X ⟶ M)) (z : X ⟶ M) :
    (P (∑ i ∈ s, x i) z).pic = ∑ i ∈ s, (P (x i) z).pic :=
  map_sum (pic_PHom_left z) x s

end

section

lemma pic_Psum_add_right (x y z : X ⟶ mp I) :
    (Psum x (y+z)).pic = (Psum x y).pic + (Psum x z).pic := by
  simp only [Psum, (additive_axis _).add_comp, map_sum, pic_P_add_right, Finset.sum_add_distrib]

lemma pic_Psum_add_left (x y z : X ⟶ mp I) :
    (Psum (x+y) z).pic = (Psum x z).pic + (Psum y z).pic := by
  rw [Psum_comm, pic_Psum_add_right, Psum_comm z x, Psum_comm z y]

variable (z : X ⟶ mp I)

private def pic_PsumHom_right : (X ⟶ mp I) →+ X.Pic :=
  .mk' (fun x => (Psum z x).pic) (pic_Psum_add_right z)

private def pic_PsumHom_left : (X ⟶ mp I) →+ X.Pic :=
  .mk' (fun x => (Psum x z).pic) (fun _ _ => pic_Psum_add_left _ _ z)

lemma pic_Psum_neg_right (x : X ⟶ mp I) :
    (Psum z (-x)).pic = -(Psum z x).pic :=
  map_neg (pic_PsumHom_right z) x

lemma pic_Psum_sub_right (x y : X ⟶ mp I) :
    (Psum z (x-y)).pic = (Psum z x).pic - (Psum z y).pic :=
  map_sub (pic_PsumHom_right z) x y

lemma pic_Psum_nsmul_right (n : ℕ) (x : X ⟶ mp I) :
    (Psum z (n • x)).pic = n • (Psum z x).pic :=
  map_nsmul (pic_PsumHom_right z) n x

lemma pic_Psum_zsmul_right (n : ℤ) (x : X ⟶ mp I) :
    (Psum z (n • x)).pic = n • (Psum z x).pic :=
  map_zsmul (pic_PsumHom_right z) n x

lemma pic_Psum_sum_right {ι : Type*} (s : Finset ι) (x : ι → (X ⟶ mp I)) :
    (Psum z (∑ i ∈ s, x i)).pic = ∑ i ∈ s, (Psum z (x i)).pic :=
  map_sum (pic_PsumHom_right z) x s

lemma pic_Psum_neg_left (x : X ⟶ mp I) (z : X ⟶ mp I) :
    (Psum (-x) z).pic = -(Psum x z).pic :=
  map_neg (pic_PsumHom_left z) x

lemma pic_Psum_sub_left (x y : X ⟶ mp I) (z : X ⟶ mp I) :
    (Psum (x-y) z).pic = (Psum x z).pic - (Psum y z).pic :=
  map_sub (pic_PsumHom_left z) x y

lemma pic_Psum_nsmul_left (n : ℕ) (x : X ⟶ mp I) (z : X ⟶ mp I) :
    (Psum (n • x) z).pic = n • (Psum x z).pic :=
  map_nsmul (pic_PsumHom_left z) n x

lemma pic_Psum_zsmul_left (n : ℤ) (x : X ⟶ mp I) (z : X ⟶ mp I) :
    (Psum (n • x) z).pic = n • (Psum x z).pic :=
  map_zsmul (pic_PsumHom_left z) n x

lemma pic_Psum_sum_left {ι : Type*} (s : Finset ι) (x : ι → (X ⟶ mp I)) (z : X ⟶ mp I) :
    (Psum (∑ i ∈ s, x i) z).pic = ∑ i ∈ s, (Psum (x i) z).pic :=
  map_sum (pic_PsumHom_left z) x s

end

lemma pic_torLine_add (x y : I → Γ) :
    (torLine (x+y)).pic = (torLine x).pic + (torLine y).pic := by
  simp [torLine, tors_add, pic_Psum_add_left]

private def pic_torLineHom (I : Type) [Fintype I] :
    (I → Γ) →+ (mp I).Pic :=
  .mk' (fun x => (torLine x).pic) pic_torLine_add

lemma pic_torLine_neg (x : I → Γ) :
    (torLine (-x)).pic = -(torLine x).pic :=
  map_neg (pic_torLineHom I) x

lemma pic_torLine_sub (x y : I → Γ) :
    (torLine (x-y)).pic = (torLine x).pic - (torLine y).pic :=
  map_sub (pic_torLineHom I) x y

lemma pic_torLine_nsmul (n : ℕ) (x : I → Γ) :
    (torLine (n • x)).pic = n • (torLine x).pic :=
  map_nsmul (pic_torLineHom I) n x

lemma pic_torLine_zsmul (n : ℤ) (x : I → Γ) :
    (torLine (n • x)).pic = n • (torLine x).pic :=
  map_zsmul (pic_torLineHom I) n x

lemma pic_torLine_sum {ι : Type*} (s : Finset ι) (x : ι → (I → Γ)) :
    (torLine (∑ i ∈ s, x i)).pic = ∑ i ∈ s, (torLine (x i)).pic :=
  map_sum (pic_torLineHom I) x s

lemma exists_nsmul_pic_torLine (a : I → Γ) :
    ∃ n : ℕ, 0 < n ∧ n • (torLine a).pic = 0 := by
  classical
  obtain ⟨n,hn,h⟩ := Γ.exists_grid_finset (Finset.univ.image a)
  have ha : n • a = 0 := funext fun i =>
    Γ.mem_grid.mp (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  exact ⟨n,hn,by rw [← pic_torLine_nsmul, ha, torLine_zero, map_zero]⟩

lemma pic_Psum_path (x : X ⟶ M) (w : I → ℤ) (y : X ⟶ mp I) :
    (Psum (x ≫ path 0 w) y).pic = (P x (y ≫ row 0 w)).pic := by
  simp [Psum, stepM_mul, comp_row, pic_P_sum_right, pic_P_zsmul_left, pic_P_zsmul_right]

open scoped Matrix

lemma pic_Psum_aff (x : X ⟶ mp J) (A : Matrix I J ℤ) (y : X ⟶ mp I) :
    (Psum (x ≫ aff 0 A) y).pic = (Psum x (y ≫ aff 0 Aᵀ)).pic := by
  simp [Psum, comp_row, pic_P_sum_left, pic_P_sum_right, pic_P_zsmul_left, pic_P_zsmul_right]
  rw [Finset.sum_comm]

lemma pic_torLine_path (b : Γ) (w : I → ℤ) :
    (torLine (pathT 0 w b)).pic = (P (tor b) (row 0 w)).pic := by
  rw [torLine, ← tor_path, pic_Psum_path, Category.id_comp]

lemma pic_torLine_aff (a : J → Γ) (A : Matrix I J ℤ) :
    (torLine (affT 0 A a)).pic = ((torLine a).pull (aff 0 Aᵀ)).pic := by
  rw [torLine, ← tors_aff, pic_Psum_aff, Category.id_comp, pull_torLine]

lemma pic_pull_torLine_path (x a : I → Γ) (w : I → ℤ) :
    ((torLine x).pull (path a w)).pic = (P (tor (rowT 0 w x)) (𝟙 M)).pic := by
  rw [pull_torLine, path_eq a, pic_Psum_add_right, Psum_tors, map_zero, zero_add,
    Psum_comm, ← Category.id_comp (path 0 w), pic_Psum_path, tors_row, P_comm]

lemma pic_pull_torLine_aff (x a : I → Γ) (A : Matrix I J ℤ) :
    ((torLine x).pull (aff a A)).pic = (torLine (affT 0 Aᵀ x)).pic := by
  rw [pic_torLine_aff, Matrix.transpose_transpose, pull_torLine, pull_torLine,
    aff_eq a, pic_Psum_add_right, Psum_tors, map_zero, zero_add]

lemma pic_stepM (b : Γ) (n : ℤ) :
    (theta.pull (stepM b n)).pic = n^2 • theta.pic + (P (tor (n • b)) (𝟙 M)).pic := by
  rw [stepM, pic_theta_add, pic_theta_zsmul, Line.pull_id, pull_theta_tor,
    map_zero, zero_add, pic_P_zsmul_right, tor_zsmul, pic_P_zsmul_left]

/-- Classification of twists modulo isomorphism. -/
lemma IsTwist.exists_pic {L : Line M} {d} (h : IsTwist L d) :
    ∃ b : Γ, L.pic = d • theta.pic + (P (tor b) (𝟙 M)).pic := by
  induction h with
  | zero => exact ⟨0, by simp⟩
  | step b n => exact ⟨_,pic_stepM b n⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨b,hb⟩ := h₁
    obtain ⟨c,hc⟩ := h₂
    refine ⟨b+c, ?_⟩
    rw [map_add, hb, hc, add_smul, tor_add, pic_P_add_left, add_add_add_comm]
  | neg _ h₁ =>
    obtain ⟨b,hb⟩ := h₁
    exact ⟨-b, by rw [map_neg, hb, neg_smul, tor_neg, pic_P_neg_left, neg_add]⟩

lemma IsTwist.exists_P {L : Line M} (h : IsTwist L 0) :
    ∃ b : Γ, L.pic = (P (tor b) (𝟙 M)).pic := by
  simpa using h.exists_pic

omit [CubeLaw] [Fintype I] in
lemma aff_neg (a : I → Γ) (A : Matrix I J ℤ) :
    aff (-a) (-A) = -aff a A := by
  apply eq_neg_of_add_eq_zero_left
  rw [← aff_add, neg_add_cancel, neg_add_cancel, aff_zero, tors_zero]

omit [CubeLaw] in
lemma row_path_self (w : I → ℤ) :
    row 0 w ≫ path 0 w = aff 0 (outer w) := by
  rw [row_path, pathT_zero, outer]

private lemma pic_theta_tor_add_add (b : Γ) (x y : X ⟶ M) :
    (theta.pull (tor b + (x+y))).pic =
      (theta.pull (tor b + x)).pic + (theta.pull (tor b + y)).pic + (P x y).pic := by
  simp only [pic_theta_add, pic_P_add_right, pull_theta_tor, map_zero, zero_add]
  abel

lemma IsMat.pic_pull_add {L : Line (mp I)} {T} (h : IsMat L T) (x y : X ⟶ mp I) :
    (L.pull (x+y)).pic =
      (L.pull x).pic + (L.pull y).pic + (Psum (x ≫ aff 0 T) y).pic := by
  induction h with
  | zero => simp [aff_zero]
  | row b v =>
    rw [← row_path_self, ← Category.assoc, pic_Psum_path, ← Line.pull_comp,
      ← Line.pull_comp, ← Line.pull_comp, row_eq b]
    simp only [Hom.comp_add, comp_tor, (additive_row v).add_comp]
    exact pic_theta_tor_add_add ..
  | @add _ _ T S _ _ h₁ h₂ =>
    have e : aff 0 (T+S) = aff 0 T + aff 0 S := by rw [← aff_add, add_zero]
    simp only [Line.pull_add, map_add, h₁, h₂, e, Hom.comp_add, pic_Psum_add_left]
    abel
  | @neg _ T _ h₁ =>
    have e : aff 0 (-T) = -aff 0 T := by rw [← aff_neg, neg_zero]
    simp only [Line.pull_neg, map_neg, h₁, e, Hom.comp_neg, pic_Psum_neg_left, neg_add]

lemma IsMat.pic_pull_add' {L : Line (mp I)} {T} (h : IsMat L T) (x y : X ⟶ mp I) :
    (L.pull (x+y)).pic =
      (L.pull x).pic + (L.pull y).pic + (Psum x (y ≫ aff 0 T)).pic := by
  rw [h.pic_pull_add, pic_Psum_aff, h.symm.eq]

lemma IsMat.pic_pull_add_zero {L : Line (mp I)} (h : IsMat L 0) (x y : X ⟶ mp I) :
    (L.pull (x+y)).pic = (L.pull x).pic + (L.pull y).pic := by
  simp [h.pic_pull_add, aff_zero]

lemma IsMat.pic_pull_sum_zero {L : Line (mp I)} (h : IsMat L 0) {ι : Type*}
    (s : Finset ι) (x : ι → (X ⟶ mp I)) :
    (L.pull (∑ i ∈ s, x i)).pic = ∑ i ∈ s, (L.pull (x i)).pic :=
  map_sum (AddMonoidHom.mk' (fun y => (L.pull y).pic) h.pic_pull_add_zero) x s

omit [CubeLaw] in
lemma sum_axis_path [DecidableEq I] :
    ∑ i : I, (axis i ≫ path 0 (Pi.single i 1)) = 𝟙 _ := by
  refine axes_ext fun j => ?_
  simp only [(additive_axis j).sum_comp, Category.assoc, path_axis, Pi.zero_apply,
    stepM_mul, Hom.comp_zsmul]
  simp [Pi.single_apply, ite_smul]

/-- A width-zero twist is a torsion-tuple line in Pic. -/
lemma IsMat.exists_torLine {L : Line (mp I)} (h : IsMat L 0) :
    ∃ a : I → Γ, L.pic = (torLine a).pic := by
  classical
  have haxis (i : I) : IsTwist (L.pull (path 0 (Pi.single i 1))) 0 := by
    simpa using h.pull_path 0 (Pi.single i 1)
  choose a ha using fun i => (haxis i).exists_P
  refine ⟨a,?_⟩
  rw [← Line.pull_id L, ← sum_axis_path, h.pic_pull_sum_zero, torLine, Psum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Line.pull_comp, Line.pic_pull, ha, ← Line.pic_pull, pull_P,
    comp_tor, Category.comp_id, tors_axis, Category.id_comp]

end OAI.NumberTheory.BSD.RADCOM.C11EC
