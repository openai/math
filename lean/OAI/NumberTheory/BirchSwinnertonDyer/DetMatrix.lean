module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DetBasic
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Block matrix and unipotent formulas for log determinant

We give formulas for triangular matrices, Gaussian elimination and the
Sylvester identity. In particular we show the log determinant is zero on
unipotents when the subcategory is closed under binary products and kernels.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

variable {C : Type*} [Category* C] [Abelian C] {P : ObjectProperty C}
  {X Y Z X' Y' Z' : C}

namespace CategoryTheory.ObjectProperty.SES
open _root_.CategoryTheory.ObjectProperty

lemma goodIso_middle
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (s : P.SES f g) (t : P.SES f' g')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') [IsIso a] [IsIso c]
    (wa : a ≫ f' = f ≫ b) (wb : b ≫ g' = g ≫ c) :
    P.GoodIso b :=
  ⟨s.mid, t.mid, ShortComplex.isIso₂_of_shortExact_of_isIso₁₃'
    (ShortComplex.homMk a b c wa wb : ShortComplex.mk f g s.zero ⟶
      ShortComplex.mk f' g' t.zero) s.shortExact t.shortExact
    (inferInstanceAs (IsIso a)) (inferInstanceAs (IsIso c))⟩

end CategoryTheory.ObjectProperty.SES

namespace BSD.SharedCat.PreDet

variable (D : PreDet P)

lemma iso_middle
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (s : P.SES f g) (t : P.SES f' g')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') [IsIso a] [IsIso c]
    (wa : a ≫ f' = f ≫ b) (wb : b ≫ g' = g ≫ c) :
    D.iso b = D.iso a + D.iso c + (D.ses f' g' - D.ses f g) := by
  have := (s.goodIso_middle t a b c wa wb).isIso
  linear_combination -(D.naturality s t a b c wa wb)

lemma iso_auto
    {f : X ⟶ Y} {g : Y ⟶ Z}
    (s : P.SES f g)
    (a : X ⟶ X) (b : Y ⟶ Y) (c : Z ⟶ Z) [IsIso a] [IsIso c]
    (wa : a ≫ f = f ≫ b) (wb : b ≫ g = g ≫ c) :
    D.iso b = D.iso a + D.iso c := by
  rw [D.iso_middle s s a b c wa wb, sub_self, add_zero]

lemma iso_conj {f : X ⟶ X} {g : Y ⟶ Y} {p : X ⟶ Y}
    (hf : P.GoodIso f) (hg : P.GoodIso g) [IsIso p] (h : f ≫ p = p ≫ g) :
    D.iso f = D.iso g := by
  have hp : P.GoodIso p := ⟨hf.left, hg.left, by infer_instance⟩
  rw [← add_left_inj (D.iso p), ← D.iso_comp hf hp, h, D.iso_comp hp hg, add_comm]

variable [P.IsClosedUnderBinaryProducts]

lemma iso_triangular {a : X ⟶ X'} {d : Y ⟶ Y'}
    (ha : P.GoodIso a) (hd : P.GoodIso d) (f : X ⊞ Y ⟶ X' ⊞ Y')
    (wa : a ≫ biprod.inl = biprod.inl ≫ f)
    (wd : f ≫ biprod.snd = biprod.snd ≫ d) :
    D.iso f = D.iso a + D.iso d + (D.plus X' Y' - D.plus X Y) := by
  have := ha.isIso
  have := hd.isIso
  exact D.iso_middle (P.ses_inl ha.left hd.left) (P.ses_inl ha.right hd.right) a f d wa wd

lemma iso_map {a : X ⟶ X'} {d : Y ⟶ Y'} (ha : P.GoodIso a) (hd : P.GoodIso d) :
    D.iso (biprod.map a d) = D.iso a + D.iso d + (D.plus X' Y' - D.plus X Y) :=
  D.iso_triangular ha hd _ (by simp) (by simp)

lemma iso_unipotentLower (hX : P X) (hY : P Y) (r : Y ⟶ X) :
    D.iso (Biprod.unipotentLower r).hom = 0 := by
  rw [D.iso_auto (P.ses_inl hX hY) (𝟙 X) _ (𝟙 Y) (by simp) (by simp),
    D.iso_id hX, D.iso_id hY, add_zero]

lemma iso_unipotentUpper (hX : P X) (hY : P Y) (r : X ⟶ Y) :
    D.iso (Biprod.unipotentUpper r).hom = 0 := by
  rw [D.iso_auto (P.ses_inr hX hY) (𝟙 Y) _ (𝟙 X) (by simp) (by simp),
    D.iso_id hX, D.iso_id hY, add_zero]

end BSD.SharedCat.PreDet

namespace BSD.SharedCat

section Gaussian

open Biprod

variable (a : X ⟶ X') (b : X ⟶ Y') (c : Y ⟶ X') (d : Y ⟶ Y')

lemma gaussian₁ [IsIso a] :
    (unipotentLower (-c ≫ inv a)).hom ≫ ofComponents a b c d ≫
      (unipotentUpper (-inv a ≫ b)).hom =
    biprod.map a (d - c ≫ inv a ≫ b) :=
  (gaussian' a b c d).2.2.2

lemma gaussian₂ [IsIso d] :
    (unipotentUpper (-b ≫ inv d)).hom ≫ ofComponents a b c d ≫
      (unipotentLower (-inv d ≫ c)).hom =
    biprod.map (a - b ≫ inv d ≫ c) d := by
  ext <;> simp
  abel

lemma isIso_biprod_map_iff : IsIso (biprod.map a d) ↔ IsIso a ∧ IsIso d := by
  refine ⟨fun h => ⟨isIso_left_of_isIso_biprod_map a d,
    isIso_right_of_isIso_biprod_map a d⟩, ?_⟩
  rintro ⟨_, _⟩
  exact inferInstanceAs (IsIso (biprod.mapIso (asIso a) (asIso d)).hom)

lemma isIso_schur₁ [IsIso a] :
    IsIso (ofComponents a b c d) ↔ IsIso (d - c ≫ inv a ≫ b) := by
  rw [← and_iff_right (a := IsIso a) (b := IsIso (d - _)) inferInstance,
    ← isIso_biprod_map_iff, ← gaussian₁ a b c d, isIso_comp_left_iff, isIso_comp_right_iff]

lemma isIso_schur₂ [IsIso d] :
    IsIso (ofComponents a b c d) ↔ IsIso (a - b ≫ inv d ≫ c) := by
  rw [← and_iff_left (b := IsIso d) (a := IsIso (a - _)) inferInstance,
    ← isIso_biprod_map_iff, ← gaussian₂ a b c d, isIso_comp_left_iff, isIso_comp_right_iff]

namespace PreDet

variable (D : PreDet P) [P.IsClosedUnderBinaryProducts]

private lemma iso_gaussian {a : X ⟶ X'} {d : Y ⟶ Y'} (ha : P.GoodIso a) (hd : P.GoodIso d)
    {f : X ⊞ Y ⟶ X' ⊞ Y'} [IsIso f] {l : X ⊞ Y ⟶ X ⊞ Y} [IsIso l]
    {r : X' ⊞ Y' ⟶ X' ⊞ Y'} [IsIso r]
    (h : l ≫ f ≫ r = biprod.map a d) (hl : D.iso l = 0) (hr : D.iso r = 0) :
    D.iso f = D.iso a + D.iso d + (D.plus X' Y' - D.plus X Y) := by
  have hf : P.GoodIso f := ⟨P.prop_biprod_of_closed ha.left hd.left,
    P.prop_biprod_of_closed ha.right hd.right, by infer_instance⟩
  have al : P.GoodIso l := ⟨hf.left, hf.left, by infer_instance⟩
  have ar : P.GoodIso r := ⟨hf.right, hf.right, by infer_instance⟩
  rw [← D.iso_map ha hd, ← h, D.iso_comp al (hf.comp ar), D.iso_comp hf ar, hl, hr,
    add_zero, zero_add]

lemma iso_schur₁ (hX : P X) (hY : P Y) (hX' : P X') (hY' : P Y')
    [IsIso a] [h : IsIso (ofComponents a b c d)] :
    D.iso (ofComponents a b c d) =
      D.iso a + D.iso (d - c ≫ inv a ≫ b) + (D.plus X' Y' - D.plus X Y) :=
  D.iso_gaussian ⟨hX, hX', by infer_instance⟩ ⟨hY, hY', (isIso_schur₁ ..).mp h⟩
    (gaussian₁ ..) (D.iso_unipotentLower hX hY _) (D.iso_unipotentUpper hX' hY' _)

lemma iso_schur₂ (hX : P X) (hY : P Y) (hX' : P X') (hY' : P Y')
    [IsIso d] [h : IsIso (ofComponents a b c d)] :
    D.iso (ofComponents a b c d) =
      D.iso (a - b ≫ inv d ≫ c) + D.iso d + (D.plus X' Y' - D.plus X Y) :=
  D.iso_gaussian ⟨hX, hX', (isIso_schur₂ ..).mp h⟩ ⟨hY, hY', by infer_instance⟩
    (gaussian₂ ..) (D.iso_unipotentUpper hX hY _) (D.iso_unipotentLower hX' hY' _)

end PreDet

end Gaussian

lemma isIso_sylvester (a : X ⟶ Y) (b : Y ⟶ X) :
    IsIso (𝟙 X + a ≫ b) ↔ IsIso (𝟙 Y + b ≫ a) := by
  simpa using ((isIso_schur₂ (𝟙 X) a (-b) (𝟙 Y)).symm.trans (isIso_schur₁ ..))

namespace PreDet

variable (D : PreDet P) [P.IsClosedUnderBinaryProducts]

lemma iso_sylvester (hX : P X) (hY : P Y) (a : X ⟶ Y) (b : Y ⟶ X)
    (h : IsIso (𝟙 X + a ≫ b)) :
    D.iso (𝟙 X + a ≫ b) = D.iso (𝟙 Y + b ≫ a) := by
  have : IsIso (Biprod.ofComponents (𝟙 X) a (-b) (𝟙 Y)) :=
    (isIso_schur₂ ..).mpr (by simpa)
  simpa [D.iso_id hX, D.iso_id hY] using
    ((D.iso_schur₂ (𝟙 X) a (-b) (𝟙 Y) hX hY hX hY).symm.trans
      (D.iso_schur₁ _ _ _ _ hX hY hX hY))

/-- The determinant of a unipotent. Rotate the nilpotent over a kernel;
we need no assumption about cokernels. -/
lemma iso_unipotent [P.IsClosedUnderKernels] (hX : P X) (x : End X) (hx : IsNilpotent x) :
    D.iso (𝟙 X + (show X ⟶ X from x)) = 0 := by
  obtain ⟨n, hn⟩ := hx
  induction n generalizing X with
  | zero =>
    have hx : x = 0 := by
      simpa using congrArg (x * ·) hn
    subst x
    change D.iso (𝟙 X + 0) = 0
    exact (congrArg D.iso (add_zero (𝟙 X))).trans (D.iso_id hX)
  | succ n ih =>
    let b := kernel.ι (x^n)
    let a := kernel.lift (x^n) x (by rwa [pow_succ] at hn)
    have hab : a ≫ b = x := kernel.lift_ι ..
    let y : End (kernel (x^n)) := b ≫ a
    have eq (m : ℕ) : (y^m) ≫ b = b ≫ (x^m) := by
      induction m with
      | zero => simp
      | succ m ih' =>
        rw [pow_succ', pow_succ']
        change ((y^m) ≫ b ≫ a) ≫ b = _
        rw [Category.assoc, Category.assoc, hab, ← Category.assoc, ih', Category.assoc]
        rfl
    have hy : y^n = 0 := (cancel_mono b).mp (((eq n).trans (kernel.condition _)).trans (zero_comp).symm)
    have hK := P.prop_kernel (x^n) hX hX
    have hi : IsIso (𝟙 X + (show X ⟶ X from x)) := (isUnit_iff_isIso (1 + x)).mp
      (IsNilpotent.isUnit_one_add ⟨_, hn⟩)
    rw [← hab, D.iso_sylvester hX hK a b (by rwa [hab])]
    exact ih hK y hy

end PreDet

namespace PreDet

variable (D : PreDet P) [P.IsClosedUnderBinaryProducts]

lemma iso_split {i : X ⟶ Y} {p : Y ⟶ Z} (s : P.SES i p)
    (b : Y ⟶ X ⊞ Z) (hi : i ≫ b = biprod.inl) (hp : b ≫ biprod.snd = p) :
    D.iso b = D.plus X Z - D.ses i p := by
  rw [D.iso_middle s (P.ses_inl s.left s.right) (𝟙 X) b (𝟙 Z) (by simp [hi]) (by simp [hp]),
    D.iso_id s.left, D.iso_id s.right, add_zero, zero_add]
  rfl

lemma iso_split' {i : X ⟶ Y} {p : Y ⟶ Z} (s : P.SES i p)
    (b : X ⊞ Z ⟶ Y) (hi : biprod.inl ≫ b = i) (hp : b ≫ p = biprod.snd) :
    D.iso b = D.ses i p - D.plus X Z := by
  rw [D.iso_middle (P.ses_inl s.left s.right) s (𝟙 X) b (𝟙 Z) (by simp [hi]) (by simp [hp]),
    D.iso_id s.left, D.iso_id s.right, add_zero, zero_add]
  rfl

lemma iso_associator (hX : P X) (hY : P Y) (hZ : P Z) :
    D.iso (biprod.associator X Y Z).hom =
      D.plus Y Z + D.plus X (Y ⊞ Z) - (D.plus X Y + D.plus (X ⊞ Y) Z) := by
  have s := P.ses_inl hX hY
  have t := P.ses_inl s.mid hZ
  have u := P.ses_inl hY hZ
  have v := P.ses_inl hX u.mid
  let e := biprod.associator X Y Z
  have hi : (biprod.inl ≫ biprod.inl) ≫ e.hom = biprod.inl := by ext <;> simp [e]
  have w : P.SES (biprod.inl ≫ biprod.inl) (e.hom ≫ biprod.snd) := by
    have he : P.GoodIso e.inv := ⟨v.mid, t.mid, by infer_instance⟩
    exact v.of_goodIso (P.goodIso_id hX) he (P.goodIso_id u.mid)
      (by rw [Category.id_comp, Iso.eq_comp_inv, hi]) (by simp)
  rw [D.iso_split w e.hom hi rfl]
  have eq := D.assoc s t w u rfl (by ext <;> simp [e]) (by simp [e])
  unfold plus
  linear_combination eq

end PreDet

namespace Det

variable (D : Det P) [P.IsClosedUnderBinaryProducts]

lemma iso_braiding [P.ContainsZero] (hX : P X) (hY : P Y) :
    D.iso (biprod.braiding X Y).hom = D.plus Y X - D.plus X Y := by
  rw [D.toPreDet.iso_split (P.ses_inr hX hY) _ (by ext <;> simp) (by simp), D.ses_inr hX hY]

variable {C' : Type*} [Category* C'] [Abelian C'] {Q : ObjectProperty C'}
  [Q.IsClosedUnderBinaryProducts]
  {F : C' ⥤ C} {X Y : C'} (h : Q.ExactInto P F)

include h in
omit [P.IsClosedUnderBinaryProducts] in
private lemma map_inl_comp (hX : Q X) (hY : Q Y) :
    F.map biprod.inl ≫ F.biprodComparison X Y = biprod.inl := by
  ext
  · simp [← F.map_comp]
  · rw [Category.assoc, Functor.biprodComparison_snd, biprod.inl_snd]
    exact (h.ses (Q.ses_inl hX hY)).zero

include h in
lemma goodIso_biprodComparison (hX : Q X) (hY : Q Y) :
    P.GoodIso (F.biprodComparison X Y) :=
  (h.ses (Q.ses_inl hX hY)).goodIso_middle (P.ses_inl (h.obj hX) (h.obj hY))
    (𝟙 _) _ (𝟙 _) (by rw [Category.id_comp, map_inl_comp h hX hY]) (by simp)

lemma pullback_plus (hX : Q X) (hY : Q Y) :
    (D.pullback h).plus X Y =
      D.plus (F.obj X) (F.obj Y) - D.iso (F.biprodComparison X Y) := by
  rw [D.toPreDet.iso_split (h.ses (Q.ses_inl hX hY)) _ (map_inl_comp h hX hY) (by simp),
    sub_sub_cancel]
  rfl

end Det

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
