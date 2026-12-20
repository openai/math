module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Lin
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard
public import OAI.NumberTheory.BSD.RADCOM.HMat.Support

/-!
# Standard lines

Strictly additive. This file concerns line equalities themselves,
not just Pic. See `Rename` for support transport and `Pull` for
Picard calculus.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open CategoryTheory AG AG.Space
open scoped Quaternion

variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A] (I : OptI A)
  {B : Type} [CommRing B] [E.Smooth B]
  {Y Z : Space A}

/-! ## Cross terms -/

section
variable (a b : Color) (x : Y ⟶ (a.curve E).X A) (y : Y ⟶ (b.curve E).X A)
  {q r : ℍ}

@[simp] theorem cross_zero : E.cross I a b x y 0 = 0 := by simp [cross]

@[simp] theorem cross_zero_left (q : ℍ) : E.cross I a b 0 y q = 0 := by
  simp [cross]

@[simp] theorem cross_zero_right (q : ℍ) : E.cross I a b x 0 q = 0 := by
  simp [cross, (E.colorId_additive ..).zero_comp, (E.colorI_additive ..).zero_comp]

theorem cross_add (hr : r ∈ qIntI) :
    E.cross I a b x y (q+r) = E.cross I a b x y q + E.cross I a b x y r := by
  simp only [cross, gaussRe_add hr, gaussIm_add hr, add_smul]
  exact add_add_add_comm ..

theorem cross_indep (J : OptI A) (h : q.imI = 0) :
    E.cross I a b x y q = E.cross J a b x y q := by
  simp [cross, gaussIm, h]

theorem pull_cross (q : ℍ) (f : Z ⟶ Y) :
    (E.cross I a b x y q).pull f = E.cross I a b (f ≫ x) (f ≫ y) q := by
  simp only [cross, Line.pull_add, Line.pull_zsmul, pull_poincare, Category.assoc]

theorem base_cross (q : ℍ) (φ : A →+* B) :
    (E.cross I a b x y q).base φ =
      E.cross (I.map φ) a b (x.base φ) (y.base φ) q := by
  unfold cross
  rw [Line.base_add, Line.base_zsmul, Line.base_zsmul, base_poincare, base_poincare,
      ← E.base_colorI I a φ, ← E.base_colorId A a b φ]
  rfl

end

variable {ι : Type} (c : ι → Color)
  {W V : HMat ι} {s : Finset ι} {g : Prop}

/-! ## Finite expansion -/

theorem widthTerm_diag (W : HMat ι) (i : ι) :
    E.widthTerm I c W i i = gaussRe (W i i) • E.axisLine A c i := by simp [widthTerm]

theorem widthTerm_off (W : HMat ι) {i j : ι} (h : i ≠ j) :
    E.widthTerm I c W i j =
      E.cross I (c i) (c j) (E.axis A c i) (E.axis A c j) ((2:ℝ)⁻¹ • W i j) := by
  simp [widthTerm, h]

theorem widthTerm_of_zero {i j} (h : W i j = 0) : E.widthTerm I c W i j = 0 := by
  simp [widthTerm, h]

@[simp] theorem widthTerm_zero (i j : ι) : E.widthTerm I c 0 i j = 0 :=
  E.widthTerm_of_zero I c rfl

@[simp] theorem width_zero : E.width I c 0 = 0 := by simp [width_def]

theorem width_of_on (h : W.On s) :
    E.width I c W = ∑ i ∈ s, ∑ j ∈ s, E.widthTerm I c W i j := by
  rw [width_def, finsum_eq_sum_of_support_subset (s := s)]
  · refine Finset.sum_congr rfl fun i _ =>
      finsum_eq_sum_of_support_subset _ fun j hj => ?_
    exact h.cols (i := i) fun hz => hj (E.widthTerm_of_zero I c hz)
  · intro i hi
    by_contra hn
    apply hi
    simp [fun j => E.widthTerm_of_zero I c (h.rows.eq_zero hn j)]

theorem width_fintype [Fintype ι] (W : HMat ι) :
    E.width I c W = ∑ i, ∑ j, E.widthTerm I c W i j := by
  simp [width_def, finsum_eq_sum_of_fintype]

/-! ## Strict additivity -/

section
variable {c}

theorem widthTerm_add (h : V.Standard g c) (i j : ι) :
    E.widthTerm I c (W+V) i j = E.widthTerm I c W i j + E.widthTerm I c V i j := by
  rcases eq_or_ne i j with rfl|hne
  · rw [widthTerm_diag, widthTerm_diag, widthTerm_diag, HMat.mat_add, QMat.add_apply,
        gaussRe_add (Color.intCoeff_le _ (h.integral.mem i i)), add_smul]
  rw [widthTerm_off _ _ _ _ hne, widthTerm_off _ _ _ _ hne, widthTerm_off _ _ _ _ hne,
      HMat.mat_add, QMat.add_apply, smul_add]
  exact E.cross_add I _ _ _ _ (Color.intCoeff_le _ (h.offdiag hne))

/-- In fact, one standard summand suffices. -/
theorem width_add (h : V.Standard g c) :
    E.width I c (W+V) = E.width I c W + E.width I c V := by
  classical
  obtain ⟨s, hs⟩ := W.exists_on
  obtain ⟨t, ht⟩ := V.exists_on
  have hW : W.On (s ∪ t) := hs.mono Finset.subset_union_left
  have hV : V.On (s ∪ t) := ht.mono Finset.subset_union_right
  rw [E.width_of_on I c (hW.add hV), E.width_of_on I c hW, E.width_of_on I c hV]
  simp only [E.widthTerm_add I h, Finset.sum_add_distrib]

theorem width_neg (h : W.Standard g c) : E.width I c (-W) = - E.width I c W := by
  rw [eq_neg_iff_add_eq_zero, ← E.width_add I h, neg_add_cancel, width_zero]

theorem width_sub (h : V.Standard g c) :
    E.width I c (W - V) = E.width I c W - E.width I c V := by
  rw [sub_eq_add_neg, sub_eq_add_neg, E.width_add I h.neg, E.width_neg I h]

theorem width_nsmul (h : W.Standard g c) (n : ℕ) :
    E.width I c (n • W) = n • E.width I c W := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, E.width_add I h, ih]

theorem width_zsmul (h : W.Standard g c) (n : ℤ) :
    E.width I c (n • W) = n • E.width I c W := by
  cases n with
  | ofNat n => simpa using E.width_nsmul I h n
  | negSucc n =>
    simp only [negSucc_zsmul, E.width_neg I (h.nsmul _), E.width_nsmul I h]

theorem width_sum {α : Type*} {s : Finset α} {U : α → HMat ι}
    (h : ∀ i ∈ s, (U i).Standard g c) :
    E.width I c (∑ i ∈ s, U i) = ∑ i ∈ s, E.width I c (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, (U j).Standard g c := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, E.width_add I (.sum hs), ih hs]

end

/-! ## Origin -/

@[simp] theorem pull_zero_axisLine (i : ι) :
    (E.axisLine A c i).pull (0 : Y ⟶ _) = 0 := by
  rw [axisLine, ← Line.pull_comp, (E.axis_additive ..).zero_comp, pull_zero_theta]

theorem pull_widthTerm_of_zero {c : ι → Color} (W : HMat ι)
    {f : Y ⟶ E.powX A c} {i j : ι}
    (h : f ≫ E.axis A c i = 0 ∨ f ≫ E.axis A c j = 0) :
    (E.widthTerm I c W i j).pull f = 0 := by
  rcases eq_or_ne i j with rfl|hne
  · rw [widthTerm_diag, Line.pull_zsmul, axisLine, ← Line.pull_comp,
      or_self_iff.mp h, pull_zero_theta, smul_zero]
  rw [widthTerm_off _ _ _ _ hne, pull_cross]
  rcases h with h|h <;> simp [h]

@[simp] theorem pull_zero_width (W : HMat ι) :
    (E.width I c W).pull (0 : Y ⟶ _) = 0 := by
  obtain ⟨s,h⟩ := W.exists_on
  rw [E.width_of_on I c h]
  simp only [Line.pull_sum,
    E.pull_widthTerm_of_zero I W (Or.inl (E.axis_additive ..).zero_comp), Finset.sum_const_zero]

/-! ## Transport -/

theorem base_widthTerm (W : HMat ι) (i j : ι) (φ : A →+* B) :
    (E.widthTerm I c W i j).base φ = E.widthTerm (I.map φ) c W i j := by
  rcases eq_or_ne i j with rfl|h
  · rw [widthTerm_diag, widthTerm_diag, Line.base_zsmul]; rfl
  rw [widthTerm_off _ _ _ _ h, widthTerm_off _ _ _ _ h, base_cross]
  rfl

theorem base_width (W : HMat ι) (φ : A →+* B) :
    (E.width I c W).base φ = E.width (I.map φ) c W := by
  obtain ⟨s,h⟩ := W.exists_on
  rw [E.width_of_on I c h, E.width_of_on (I.map φ) c h]
  simp only [Line.base_sum, base_widthTerm]

theorem width_indep {c : ι → Color} (J : OptI A) (h : W.Integral False c) :
    E.width I c W = E.width J c W := by
  rw [width_def, width_def]
  refine finsum_congr fun i => finsum_congr fun j => ?_
  rcases eq_or_ne i j with rfl|hne
  · rw [widthTerm_diag, widthTerm_diag]
  rw [widthTerm_off _ _ _ _ hne, widthTerm_off _ _ _ _ hne]
  apply cross_indep
  obtain ⟨n, hn⟩ := mem_qInt.mp (by simpa using h.mem i j)
  simp [← hn]

/-! ## Diagonal -/

theorem width_of_diag (h : W.On s) (hd : ∀ i j, i ≠ j → W i j = 0) :
    E.width I c W = ∑ i ∈ s, ⌊W.diagonal i⌋ • E.axisLine A c i := by
  rw [E.width_of_on I c h]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem i hi]
  · exact E.widthTerm_diag ..
  · exact fun j _ hji => E.widthTerm_of_zero I c (hd i j (Ne.symm hji))

theorem width_diag [Fintype ι] (v : ι → ℝ) :
    E.width I c (.diag v) = ∑ i, ⌊v i⌋ • E.axisLine A c i := by
  classical
  rw [E.width_of_diag I c (HMat.on_univ _)]
  · simp [HMat.diagonal, QMat.diag_apply]
  · intro i j h; simp [QMat.diag_apply, h]

theorem width_diagId (s : Finset ι) :
    E.width I c (.diagId s) = ∑ i ∈ s, E.axisLine A c i := by
  classical
  rw [E.width_of_diag I c (HMat.on_diagId s)]
  · exact Finset.sum_congr rfl fun i hi => by simp [HMat.diagonal_diagId, hi]
  · intro i j h; simp [QMat.diagId_apply, h]

theorem width_one [Fintype ι] :
    E.width I c 1 = ∑ i, E.axisLine A c i := by
  simpa using E.width_diagId I c Finset.univ

@[simp] theorem width_diagId_singleton (i : ι) :
    E.width I c (.diagId {i}) = E.axisLine A c i := by
  simp [width_diagId]

theorem width_diagId_singleton_smul (i : ι) (r : ℝ) :
    E.width I c (r • HMat.diagId {i}) = ⌊r⌋ • E.axisLine A c i := by
  classical
  rw [E.width_of_diag I c ((HMat.on_diagId {i}).smul _)]
  · simp [HMat.diagonal, QMat.diagId_apply]
  · intro j k h; simp [QMat.diagId_apply, h]

theorem width_scalar (c : Unit → Color) (r : ℝ) :
    E.width I c (.scalar r) = ⌊r⌋ • E.axisLine A c () := by
  rw [width_fintype, Fintype.sum_unique, Fintype.sum_unique, widthTerm_diag]
  simp [gaussRe, QMat.one_apply]

end OAI.NumberTheory.BSD.RADCOM.Curve
