module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Scalar
public import OAI.NumberTheory.BSD.RADCOM.QMat.Coords

/-!
# Integral substitutions

Matrices act functorially on powers, for the color grading and
optionally Gaussian integral coefficients. All sums on explicit
finite supports. Supports for line widths will be important, hence
also convenience for the maps selecting or truncating axes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG AG.Space CategoryTheory
open scoped Quaternion

variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A]
  (I : OptI A) {A' : Type} [CommRing A'] [E.Smooth A']
  {ι κ μ : Type} (a : Color) (c : ι → Color) (d : κ → Color) {e : μ → Color}
  {B B' : QMat ι κ} {g : Prop}

/-! ## Axes -/

section
variable (A)

theorem axis_additive (i : ι) : (E.axis A c i).Additive := .proj

theorem axes_additive (f : κ → ι) : (E.axes A c f).Additive := .pi fun _ => .proj

theorem axisAt_additive (i : ι) : (E.axisAt A a c i).Additive :=
  (E.axis_additive A c i).comp (E.colorId_additive ..)

@[simp] theorem axisAt_self (i : ι) : E.axisAt A (c i) c i = E.axis A c i := by
  simp [axisAt]

theorem axisAt_of_ne {a : Color} {i : ι} (h : a ≠ c i) : E.axisAt A a c i = 0 := by
  simp [axisAt, colorId_of_ne _ _ h]

theorem axes_axisAt (f : κ → ι) (a : Color) (j : κ) :
    E.axes A c f ≫ E.axisAt A a (c ∘ f) j = E.axisAt A a c (f j) := rfl

end

theorem base_axisAt (i : ι) (f : A →+* A') :
    (E.axisAt A a c i).base f = E.axisAt A' a c i := by
  rw [axisAt, axisAt, ← E.base_colorId A _ _ f]; rfl

/-! ## Linear maps -/

theorem lin_axis_of_cols {s : Finset κ} (h : B.Cols s) (i : ι) :
    E.lin I c d B ≫ E.axis A c i =
      ∑ j ∈ s, E.axis A d j ≫ E.scalar I (c i) (d j) (B i j) := by
  rw [lin_axis]
  refine finsum_eq_sum_of_support_subset _ fun j hj => h (i := i) fun hz => hj ?_
  simp [hz]

theorem lin_axis_fintype [Fintype κ] (B : QMat ι κ) (i : ι) :
    E.lin I c d B ≫ E.axis A c i =
      ∑ j, E.axis A d j ≫ E.scalar I (c i) (d j) (B i j) :=
  E.lin_axis_of_cols I c d (B.cols_univ) i

theorem lin_apply {s : Finset κ} (h : B.Cols s) {R} (x : E.powX A d R) (i : ι) :
    E.lin I c d B x i =
      ∑ j ∈ s, E.scalar I (c i) (d j) (B i j) (x j) := by
  change (E.lin I c d B ≫ E.axis A c i) x = _
  rw [lin_axis_of_cols _ _ _ _ h, Hom.sum_apply]; rfl

theorem additive_axes_iff {c : ι → Color} {Y : Space A} [Space.Group Y]
    {f : Y ⟶ E.powX A c} :
    f.Additive ↔ ∀ i, (f ≫ E.axis A c i).Additive :=
  ⟨fun h i => h.comp (E.axis_additive A c i), fun h _ x y => funext fun i => h i x y⟩

theorem lin_additive (B : QMat ι κ) : (E.lin I c d B).Additive := by
  obtain ⟨s, hs⟩ := B.exists_cols
  refine (E.additive_axes_iff).2 fun i => ?_
  rw [lin_axis_of_cols _ _ _ _ hs]
  exact .sum fun j _ => (E.axis_additive ..).comp (E.scalar_additive ..)

@[simp] theorem lin_zero : E.lin I c d 0 = 0 := by
  apply axes_ext; intro i
  rw [lin_axis, (E.axis_additive ..).zero_comp]
  simp

theorem lin_axis_of_notMem {s : Finset ι} (h : B.Rows s) {i : ι} (hi : i ∉ s) :
    E.lin I c d B ≫ E.axis A c i = 0 := by
  simp [lin_axis, h.eq_zero hi]

theorem base_lin (B : QMat ι κ) (f : A →+* A') :
    (E.lin I c d B).base f = E.lin (I.map f) c d B := by
  obtain ⟨s, hs⟩ := B.exists_cols
  change (show E.powX A' d ⟶ E.powX A' c from (E.lin I c d B).base f) = _
  apply axes_ext; intro i
  rw [lin_axis_of_cols _ _ _ _ hs]
  change ((E.lin I c d B ≫ E.axis A c i).base f) = _
  rw [lin_axis_of_cols _ _ _ _ hs, Hom.base_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← E.base_scalar I _ _ _ f]; rfl

section
variable {c d}

theorem lin_indep (J : OptI A) (h : B.Integral False c d) :
    E.lin I c d B = E.lin J c d B := by
  apply axes_ext; intro i
  rw [lin_axis, lin_axis]
  refine finsum_congr fun j => ?_
  rw [E.scalar_indep I _ _ J (by simpa using h.mem i j)]

theorem comp_lin_eq {Y : Space A} {x y : Y ⟶ E.powX A d}
    {s} (h : B.Cols s)
    (he : ∀ j ∈ s, x ≫ E.axis A d j = y ≫ E.axis A d j) :
    x ≫ E.lin I c d B = y ≫ E.lin I c d B := by
  apply axes_ext; intro i
  rw [Category.assoc, Category.assoc, lin_axis_of_cols _ _ _ _ h, Hom.comp_sum, Hom.comp_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [← Category.assoc, he _ hj, Category.assoc]

/-- Additivity in the matrix. Even just the second addend integral suffices. -/
theorem lin_add (h : B'.Integral g c d) :
    E.lin I c d (B+B') = E.lin I c d B + E.lin I c d B' := by
  classical
  obtain ⟨s, hs⟩ := B.exists_cols
  obtain ⟨t, ht⟩ := B'.exists_cols
  have hs' := hs.mono (Finset.subset_union_left (s₂ := t))
  have ht' := ht.mono (Finset.subset_union_right (s₁ := s))
  apply axes_ext; intro i
  rw [(E.axis_additive ..).add_comp, lin_axis_of_cols _ _ _ _ (hs'.add ht'),
    lin_axis_of_cols _ _ _ _ hs', lin_axis_of_cols _ _ _ _ ht', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [QMat.add_apply, scalar_add _ _ _ _ (Color.intCoeff_le _ (h.mem i j)), Hom.comp_add]

theorem lin_neg (h : B.Integral g c d) :
    E.lin I c d (-B) = - E.lin I c d B := by
  rw [eq_neg_iff_add_eq_zero, ← E.lin_add I h, neg_add_cancel, lin_zero]

theorem lin_sub (h : B'.Integral g c d) :
    E.lin I c d (B-B') = E.lin I c d B - E.lin I c d B' := by
  rw [sub_eq_add_neg, sub_eq_add_neg, E.lin_add I h.neg, E.lin_neg I h]

theorem lin_nsmul (h : B.Integral g c d) (n : ℕ) :
    E.lin I c d (n • B) = n • E.lin I c d B := by
  induction n with
  | zero => rw [zero_smul, lin_zero, zero_smul]
  | succ n ih => rw [succ_nsmul, succ_nsmul, E.lin_add I h, ih]

theorem lin_zsmul (h : B.Integral g c d) (n : ℤ) :
    E.lin I c d (n • B) = n • E.lin I c d B := by
  cases n with
  | ofNat n => simpa using E.lin_nsmul I h n
  | negSucc n =>
    simp only [negSucc_zsmul, E.lin_neg I (h.nsmul _), E.lin_nsmul I h]

theorem lin_mul {C : QMat κ μ} (h : B.Integral I.isSome c d) (k : C.Integral I.isSome d e) :
    E.lin I c e (B * C) = E.lin I d e C ≫ E.lin I c d B := by
  obtain ⟨s, hs⟩ := B.exists_cols
  obtain ⟨t, ht⟩ := C.exists_cols
  apply axes_ext; intro i
  rw [lin_axis_of_cols _ _ _ _ (ht.mul B), Category.assoc, lin_axis_of_cols _ _ _ _ hs,
    Hom.comp_sum]
  calc
    _ = ∑ l ∈ t, ∑ j ∈ s, (E.axis A e l ≫ E.scalar I (d j) (e l) (C j l)) ≫
            E.scalar I (c i) (d j) (B i j) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have hB j := Color.intCoeff_le _ (h.mem i j)
      have hC j := Color.intCoeff_le _ (k.mem j l)
      rw [QMat.mul_apply_of_cols hs, scalar_sum, Hom.comp_sum]
      · exact Finset.sum_congr rfl fun j _ => by
          rw [scalar_mul _ _ _ _ _ (h.mem i j) (fun nz => h.color nz) (hC j), Category.assoc]
      · exact fun j _ => mul_mem (hB j) (hC j)
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Category.assoc, lin_axis_of_cols _ _ _ _ ht, (E.scalar_additive ..).sum_comp]

end

/-! ## Projections -/

theorem lin_axis_of_zero {i} (hz : ∀ j, B i j = 0) :
    E.lin I c d B ≫ E.axis A c i = 0 := by simp [lin_axis, hz]

theorem lin_axis_of_unique {i} (j : κ) (hz : ∀ k ≠ j, B i k = 0) :
    E.lin I c d B ≫ E.axis A c i =
      E.axis A d j ≫ E.scalar I (c i) (d j) (B i j) := by
  rw [lin_axis, finsum_eq_single _ j]
  intro k hk; simp [hz k hk]

theorem lin_axis_proj {i j} (h : B i j = 1) (hz : ∀ k ≠ j, B i k = 0) :
    E.lin I c d B ≫ E.axis A c i = E.axisAt A (c i) d j := by
  rw [lin_axis_of_unique _ _ _ _ j hz, h, scalar_one, axisAt]

theorem lin_axis_select [Finite ι] (f : ι → κ) (i : ι) :
    E.lin I c d (QMat.select f) ≫ E.axis A c i = E.axisAt A (c i) d (f i) := by
  classical
  apply lin_axis_proj
  · simp [QMat.select_apply]
  · intro j hj; simp [QMat.select_apply, Ne.symm hj]

theorem lin_select [Finite κ] (f : κ → ι) :
    E.lin I (c ∘ f) c (QMat.select f) = E.axes A c f :=
  axes_ext fun j => E.lin_axis_select I _ _ f j |>.trans (E.axisAt_self A c _)

@[simp] theorem lin_one [Finite ι] : E.lin I c c 1 = 𝟙 _ := E.lin_select I c id

theorem lin_axis_diagId [DecidableEq ι] (s : Finset ι) (i : ι) :
    E.lin I c c (QMat.diagId s) ≫ E.axis A c i =
      if i ∈ s then E.axis A c i else 0 := by
  split
  · next hi =>
      rw [E.lin_axis_proj I c c (j := i), axisAt_self]
      · simp [QMat.diagId_apply, hi]
      · intro j hj; simp [QMat.diagId_apply, Ne.symm hj]
  · next hi => exact E.lin_axis_of_zero I _ _ fun j => by simp [QMat.diagId_apply, hi]

/-! ## Rows -/

section
theorem row_of_cols {v : QRow ι} {s : Finset ι} (h : v.Cols s) :
    E.row I a c v = ∑ i ∈ s, E.axis A c i ≫ E.scalar I a (c i) (v () i) :=
  E.lin_axis_of_cols I (fun _ => a) _ h ()

theorem row_additive (v : QRow ι) : (E.row I a c v).Additive :=
  (E.lin_additive ..).comp (E.axis_additive ..)

@[simp] theorem row_zero : E.row I a c 0 = 0 := by simp [row_eq]

theorem base_row (v : QRow ι) (f : A →+* A') :
    (E.row I a c v).base f = E.row (I.map f) a c v := by
  rw [row, row, ← E.base_lin I ..]; rfl

theorem row_unitRow_any (i : ι) :
    E.row I a c (QMat.unitRow i) = E.axisAt A a c i := by
  classical
  unfold row
  apply lin_axis_proj
  · simp [QMat.unitRow_apply]
  · intro j hj; simp [QMat.unitRow_apply, hj]

@[simp] theorem row_unitRow (i : ι) : E.row I (c i) c (QMat.unitRow i) = E.axis A c i := by
  simp [row_unitRow_any]

theorem lin_axis_row (B : QMat ι κ) (i : ι) :
    E.lin I c d B ≫ E.axis A c i = E.row I (c i) d (QMat.unitRow i * B) := by
  simp [row_eq, lin_axis]

variable {a c d} {u v : QRow ι}

theorem row_indep (J : OptI A) (h : v.Integral False (fun _ => a) c) :
    E.row I a c v = E.row J a c v := by
  rw [row, row, E.lin_indep I J h]

theorem row_add (h : v.Integral g (fun _ => a) c) :
    E.row I a c (u+v) = E.row I a c u + E.row I a c v := by
  unfold row
  rw [E.lin_add I h, (E.axis_additive ..).add_comp]

theorem row_neg (h : v.Integral g (fun _ => a) c) :
    E.row I a c (-v) = - E.row I a c v := by
  unfold row
  rw [E.lin_neg I h, (E.axis_additive ..).neg_comp]

theorem row_sub (h : v.Integral g (fun _ => a) c) :
    E.row I a c (u-v) = E.row I a c u - E.row I a c v := by
  unfold row
  rw [E.lin_sub I h, (E.axis_additive ..).sub_comp]

theorem row_nsmul (h : v.Integral g (fun _ => a) c) (n : ℕ) :
    E.row I a c (n • v) = n • E.row I a c v := by
  unfold row
  rw [E.lin_nsmul I h, (E.axis_additive ..).nsmul_comp]

theorem row_zsmul (h : v.Integral g (fun _ => a) c) (n : ℤ) :
    E.row I a c (n • v) = n • E.row I a c v := by
  unfold row
  rw [E.lin_zsmul I h, (E.axis_additive ..).zsmul_comp]

theorem row_mul (hv : v.Integral I.isSome (fun _ => a) c) (h : B.Integral I.isSome c d) :
    E.row I a d (v * B) = E.lin I c d B ≫ E.row I a c v := by
  rw [row, E.lin_mul I hv h, row, Category.assoc]

theorem row_scalar (a b : Color) (q : ℍ) :
    E.row I a (fun _ => b) (QMat.scalar q) =
      E.axis A (fun _ => b) () ≫ E.scalar I a b q := by
  rw [row, lin_axis_fintype, Fintype.sum_unique]; rfl

theorem row_scalar_mul {q : ℍ} (hq : q ∈ a.intCoeff I.isSome)
    (hv : v.Integral I.isSome (fun _ => a) c) :
    E.row I a c (QMat.scalar q * v) = E.row I a c v ≫ E.scalar I a a q := by
  rw [E.row_mul I (.scalar hq) hv, row_scalar, row, Category.assoc]

end

end OAI.NumberTheory.BSD.RADCOM.Curve
