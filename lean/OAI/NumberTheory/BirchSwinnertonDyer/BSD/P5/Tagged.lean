module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Asymptotic

/-!
# A device for using affordability with index-dependent normalization of price

Sometimes prices are scaled proportionally to volume allowing dissection into arbitrarily
many small pieces. Rather than adding an extra parameter to all the affordability rules, we
encode the scaling factor in the object. This also lets us use components of varying volume,
allowing maps from a piece to a larger piece (at the latter piece's price scale).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Real BSD.Bound
namespace BSD.P5

structure Tagged (C : Type*) where
  base : C
  val : ℝ
  pos : 0 ≤ val

namespace Tagged
variable {C : Type*} [Category* C] [Preadditive C]

instance : Category (Tagged C) where
  Hom X Y := X.base ⟶ Y.base
  id X := 𝟙 X.base
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

instance : Preadditive (Tagged C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.base ⟶ Y.base))
  add_comp X Y Z f g h := Preadditive.add_comp X.base Y.base Z.base f g h
  comp_add X Y Z f g h := Preadditive.comp_add X.base Y.base Z.base f g h

variable {X Y Z : Tagged C}

/-- Forget tag. -/
abbrev raw (f : X ⟶ Y) : X.base ⟶ Y.base := f


variable [Price C]

instance : Price (Tagged C) where
  price {X Y} f s b := 0 ≤ b ∧ (X.val ≤ Y.val ∨ f = 0) ∧ price (raw f) s (Y.val * b)
  price_id X := ⟨le_rfl, Or.inl le_rfl, by rw [mul_zero]; exact price_id X.base⟩
  price_zero s := ⟨le_rfl,Or.inr rfl,by rw [mul_zero]; exact price_zero (C := C) s⟩
  price_mono h le le' := ⟨h.1.trans le', h.2.1, price_mono h.2.2 le
    (mul_le_mul_of_nonneg_left le' (pos _))⟩
  price_neg h := ⟨h.1, h.2.1.imp_right (fun e => by rw [e, neg_zero]), price_neg h.2.2⟩
  price_comp {X Y Z f g s b t c} h k := by
    have b' := add_nonneg h.1 k.1
    rcases k.2.1 with le | rfl
    · refine ⟨b', h.2.1.imp (fun a => a.trans le) (by rintro rfl; simp), ?_⟩
      rw [mul_add]
      exact price_comp (price_mono h.2.2 le_rfl (by gcongr; exact h.1)) k.2.2
    · rw [Limits.comp_zero]
      exact ⟨b',Or.inr rfl,price_mono (price_zero (C:=C) _) le_rfl (mul_nonneg Z.pos b')⟩
  price_add h k l := by
    refine ⟨add_nonneg h.1 k.1, ?_, by rw [mul_add]; exact price_add h.2.2 k.2.2 l⟩
    grind

theorem price_iff {f : X ⟶ Y} {s b} :
    price f s b ↔ 0 ≤ b ∧ (X.val ≤ Y.val ∨ f = 0) ∧ price (raw f) s (Y.val * b) := Iff.rfl

theorem price_raw {f : X ⟶ Y} {s b} (h : price f s b) : price (raw f) s (Y.val * b) := h.2.2

theorem canShrink {f : X ⟶ Y} {r} (hr : 0 ≤ r) (h : CanShrink (raw f) (Y.val * r)) :
    CanShrink f r := by
  intro s b p
  refine ⟨add_nonneg p.1 (by positivity), p.2.1, ?_⟩
  rw [mul_add, ←mul_assoc]
  exact h p.2.2

noncomputable def obj (r : ℝ) (X : C) : Tagged C := ⟨X, |r|, abs_nonneg _⟩

end Tagged

variable {ι κ C : Type*} [Category* C] [Preadditive C] [Price C]

abbrev tag {X Y : C} (r : ℝ) (f : X ⟶ Y) :
    Tagged.obj r X ⟶ Tagged.obj r Y := f

theorem price_tag {X Y : C} {f : X ⟶ Y} {s b r} :
    price (tag r f) s b ↔ 0 ≤ b ∧ price f s (|r| * b) :=
  ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1, Or.inl le_rfl, h.2⟩⟩

theorem CanShrink.tag {X Y : C} {f : X ⟶ Y} {r d} (h : CanShrink f (|r| * d)) (hd : 0 ≤ d) :
    CanShrink (P5.tag r f) d :=
  Tagged.canShrink hd h

namespace Affordable

variable {X Y : ι → C} {F : ∀ i, X i ⟶ Y i} {r r' m T : ι → ℝ} {R : Rate}

theorem tag_iff : Affordable R T (fun i => tag (r i) (F i)) ↔
    ∀ M, ∃ s, R.Allows T s ∧ ∀ i, price (F i) (s i) (|r i| * exp (-M * pace (T i))) := by
  simp [Affordable, price_tag, (exp_pos _).le]

theorem tag_one : Affordable R T (fun i => tag 1 (F i)) ↔ Affordable R T F := by
  rw [tag_iff]
  simp [Affordable]

theorem retag (h : Affordable R T (fun i => tag (r i) (F i)))
    (hm : ExpLin T m) (le : ∀ i, |r i| ≤ |r' i| * m i) :
    Affordable R T (fun i => tag (r' i) (F i)) := by
  refine tag_iff.mpr (fun M => ?_)
  obtain ⟨M',hM⟩ := allocation hm M
  obtain ⟨s,hs,p⟩ := tag_iff.mp h M'
  refine ⟨s,hs, fun i => price_mono (p i) le_rfl ?_⟩
  refine (mul_le_mul_of_nonneg_right (le i) (exp_pos _).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM i) (abs_nonneg _)

theorem tag_mono (h : Affordable R T (fun i => tag (r i) (F i))) (le : ∀ i, |r i| ≤ |r' i|) :
    Affordable R T (fun i => tag (r' i) (F i)) :=
  h.retag (.const _ 1) (by simpa)

theorem untag (h : Affordable R T (fun i => tag (r i) (F i))) (hm : ExpLin T r) :
    Affordable R T F := by
  refine tag_one.mp (h.retag hm.abs ?_)
  simp

/-- Assemble arbitrarily many tiny components at unit operator price in each output
coordinate. -/
theorem gather {K : ι → Type*} [∀ i, Fintype (K i)]
    {A B : Sigma K → C} {r : Sigma K → ℝ} {G : ∀ j, A j ⟶ B j}
    (h : Affordable R (fun j : Sigma K => T j.1) (fun j => tag (r j) (G j)))
    (asm : ∀ i s (b : K i → ℝ), (∀ j, price (G ⟨i,j⟩) s (b j)) →
      (∀ j, 0 ≤ b j) → price (F i) s (∑ j, b j)) :
    Affordable R T (fun i => tag (∑ j, |r ⟨i,j⟩|) (F i)) := by
  refine tag_iff.mpr (fun M => ?_)
  obtain ⟨s,hs,_,p⟩ := h.envelope M
  refine ⟨_,hs.comp T,fun i => ?_⟩
  rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)), Finset.sum_mul]
  exact asm _ _ _ (fun j => (price_tag.mp (p ⟨i,j⟩)).2) (by intro; positivity)

end Affordable

end BSD.P5

end OAI.NumberTheory.BirchSwinnertonDyer
