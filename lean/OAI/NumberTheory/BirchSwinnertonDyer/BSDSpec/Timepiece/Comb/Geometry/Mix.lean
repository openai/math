module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Depth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Contact

/-!
Translation and inequality calculus, including convex mixing via contact tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u
open BSD.P3.Radial Filter MeasureTheory

namespace Geometry

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
variable [Fintype I] (D : Geometry I X)
variable {u v : Series I X} {s t : Zone I} {a b d e : ℝ} {f g : Form I} {M N : LM I (End X)}

@[simp] lemma level_zero : D.Level 0 f := fun _ => Commute.zero_left _

@[simp] lemma level_one : D.Level 1 f := fun _ => Commute.one_left _

@[simp] lemma slides_zero : D.Slides 0 f d := by intro t; simp

@[simp] lemma raises_zero : D.Raises 0 f d := D.slides_zero.raises

@[simp] lemma raises_one : D.Raises 1 f 0 := D.level_one.raises

@[simp] lemma slides_one : D.Slides 1 f 0 := D.level_one.slides

@[simp] lemma raises_cut (s : Zone I) (f : Form I) : D.Raises (D.cut s) f 0 :=
  (D.level_cut s f).raises

@[simp] lemma level_form_zero : D.Level M 0 :=
  D.level_contact.mpr (fun _ _ _ => rfl)

lemma raises_total_iff :
    D.Raises M total d ↔ ∀ t u, D.Depth u t → D.Depth (M.act u) (t+d) :=
  D.raises_iff

variable {D}

lemma Raises.mono (h : D.Raises M f d) (he : e ≤ d) : D.Raises M f e :=
  D.raises_contact.mpr (fun _ _ k => (add_le_add le_rfl he).trans (h.contact k))

lemma raises_of_lt (h : ∀ e < d, D.Raises M f e) : D.Raises M f d := by
  apply D.raises_contact.mpr
  intro x y k
  by_contra! hx
  obtain ⟨e, he, hed⟩ := exists_between (show f y - f x < d by linarith)
  linarith [(h e hed).contact k]

lemma Raises.add (h : D.Raises M f d) (k : D.Raises N f d) : D.Raises (M+N) f d := by
  intro t; rw [add_mul, mul_add, h t, k t]

lemma Raises.neg (h : D.Raises M f d) : D.Raises (-M) f d := by
  intro t; rw [neg_mul, mul_neg, h t]

lemma Raises.sub (h : D.Raises M f d) (k : D.Raises N f d) : D.Raises (M-N) f d := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma raises_sum {α : Type*} {s : Finset α} {M : α → LM I (End X)}
    (h : ∀ i ∈ s, D.Raises (M i) f d) : D.Raises (∑ i ∈ s, M i) f d :=
  Finset.sum_induction M (fun m => D.Raises m f d) (fun _ _ => Raises.add) D.raises_zero h

lemma Slides.add (h : D.Slides M f d) (k : D.Slides N f d) : D.Slides (M+N) f d := by
  intro t; rw [add_mul, mul_add, h t, k t]

lemma Slides.neg (h : D.Slides M f d) : D.Slides (-M) f d := by
  intro t; rw [neg_mul, mul_neg, h t]

lemma Slides.sub (h : D.Slides M f d) (k : D.Slides N f d) : D.Slides (M-N) f d := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma slides_sum {α : Type*} {s : Finset α} {M : α → LM I (End X)}
    (h : ∀ i ∈ s, D.Slides (M i) f d) : D.Slides (∑ i ∈ s, M i) f d :=
  Finset.sum_induction M (fun m => D.Slides m f d) (fun _ _ => Slides.add) D.slides_zero h

lemma Level.add (h : D.Level M f) (k : D.Level N f) : D.Level (M+N) f :=
  fun t => (h t).add_left (k t)

lemma Level.neg (h : D.Level M f) : D.Level (-M) f := fun t => (h t).neg_left

lemma Level.sub (h : D.Level M f) (k : D.Level N f) : D.Level (M-N) f := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma level_sum {α : Type*} {s : Finset α} {M : α → LM I (End X)}
    (h : ∀ i ∈ s, D.Level (M i) f) : D.Level (∑ i ∈ s, M i) f :=
  Finset.sum_induction M (fun m => D.Level m f) (fun _ _ => Level.add) D.level_zero h

lemma Level.mul (h : D.Level M f) (k : D.Level N f) : D.Level (M*N) f :=
  fun t => (h t).mul_left (k t)

lemma Level.pow (h : D.Level M f) (n : ℕ) : D.Level (M^n) f :=
  fun t => (h t).pow_left n

lemma Raises.mul (h : D.Raises M f d) (k : D.Raises N f e) :
    D.Raises (M*N) f (d+e) := by
  apply D.raises_iff.mpr
  intro a u hu
  rw [LM.act_mul, add_comm d e, ← add_assoc]
  exact h.high (k.high hu)

lemma Slides.mul (h : D.Slides M f d) (k : D.Slides N f e) :
    D.Slides (M*N) f (d+e) := by
  intro t
  rw [mul_assoc, k t, ← mul_assoc, h, add_assoc, mul_assoc, add_comm d e]

lemma Raises.mul_zero (h : D.Raises M f d) (k : D.Raises N f 0) : D.Raises (M*N) f d := by
  simpa using h.mul k

lemma Raises.zero_mul (h : D.Raises M f 0) (k : D.Raises N f d) : D.Raises (M*N) f d := by
  simpa using h.mul k

lemma Raises.pow (h : D.Raises M f d) (n : ℕ) : D.Raises (M^n) f (n*d) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul h

lemma Raises.zero_pow (h : D.Raises M f 0) (n : ℕ) : D.Raises (M^n) f 0 := by
  simpa using h.pow n

lemma Slides.mul_zero (h : D.Slides M f d) (k : D.Slides N f 0) : D.Slides (M*N) f d := by
  simpa using h.mul k

lemma Slides.zero_mul (h : D.Slides M f 0) (k : D.Slides N f d) : D.Slides (M*N) f d := by
  simpa using h.mul k

lemma Slides.pow (h : D.Slides M f d) (n : ℕ) : D.Slides (M^n) f (n*d) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul h

lemma Slides.zero_pow (h : D.Slides M f 0) (n : ℕ) : D.Slides (M^n) f 0 := by
  simpa using h.pow n

lemma Slides.cut_low (h : D.Slides M f d) (a) :
    M * D.cut (high f a)ᶜ = D.cut (high f (a+d))ᶜ * M := by
  rw [D.cut_compl, D.cut_compl, mul_sub, sub_mul, mul_one, one_mul, h a]

lemma Slides.cut_slab (h : D.Slides M f d) (a b) :
    M * D.cut (slab f a b) = D.cut (slab f (a+d) (b+d)) * M := by
  simp only [slab, sdiff_eq, D.cut_inf]
  rw [← mul_assoc, h, mul_assoc, h.cut_low, mul_assoc]

lemma Slides.act (h : D.Slides M f d) (a u) :
    M.act ((D.cut (high f a)).act u) = (D.cut (high f (a+d))).act (M.act u) := by
  rw [← LM.act_mul, h, LM.act_mul]

lemma Slides.high (h : D.Slides M f d) (hu : ∀ᶠ x in D.supp u, a ≤ f x) :
    ∀ᶠ x in D.supp (M.act u), a + d ≤ f x := h.raises.high hu

lemma Slides.low (h : D.Slides M f d) (hu : ∀ᶠ x in D.supp u, f x < a) :
    ∀ᶠ x in D.supp (M.act u), f x < a + d := by
  rw [D.low_iff, ← h.act, D.low_iff.mp hu, map_zero]

lemma Slides.slab (h : D.Slides M f d) (hu : ∀ᶠ x in D.supp u, f x ∈ Set.Ico a b) :
    ∀ᶠ x in D.supp (M.act u), f x ∈ Set.Ico (a+d) (b+d) :=
  (h.high (hu.mono (fun _ => And.left))).and (h.low (hu.mono (fun _ => And.right)))

lemma Slides.tight (h : D.Slides M f d) (hu : Tight (D.supp u) f) :
    Tight (D.supp (M.act u)) f := let ⟨_, _, k⟩ := hu; ⟨_, _, h.slab k⟩

lemma Slides.bdd (h : D.Slides M total d) (hu : D.Bdd u) : D.Bdd (M.act u) :=
  let ⟨_, k⟩ := D.bdd_iff_low.mp hu; D.bdd_of_low (h.low k)

lemma Level.cut_low (h : D.Level M f) (a) : Commute M (D.cut (high f a)ᶜ) := by
  simpa [Commute, SemiconjBy] using h.slides.cut_low a

lemma Level.cut_slab (h : D.Level M f) (a b) : Commute M (D.cut (slab f a b)) := by
  simpa [Commute, SemiconjBy] using h.slides.cut_slab a b

lemma Level.high (h : D.Level M f) (hu : ∀ᶠ x in D.supp u, a ≤ f x) :
    ∀ᶠ x in D.supp (M.act u), a ≤ f x := by simpa using h.slides.high hu

lemma Level.low (h : D.Level M f) (hu : ∀ᶠ x in D.supp u, f x < a) :
    ∀ᶠ x in D.supp (M.act u), f x < a := by simpa using h.slides.low hu

lemma Level.slab (h : D.Level M f) (hu : ∀ᶠ x in D.supp u, f x ∈ Set.Ico a b) :
    ∀ᶠ x in D.supp (M.act u), f x ∈ Set.Ico a b := by simpa using h.slides.slab hu

lemma Level.tight (h : D.Level M f) (hu : Tight (D.supp u) f) :
    Tight (D.supp (M.act u)) f := h.slides.tight hu

lemma Level.bdd (h : D.Level M total) (hu : D.Bdd u) : D.Bdd (M.act u) := h.slides.bdd hu

lemma slides_of_both (h : D.Raises M f d) (k : D.Raises M (-f) (-d)) :
    D.Slides M f d :=
  D.slides_contact.mpr (fun _ _ c => (h.contact c).antisymm (by
    simpa only [LinearMap.neg_apply, ← neg_add, neg_le_neg_iff] using k.contact c))

lemma level_of_both (h : D.Raises M f 0) (k : D.Raises M (-f) 0) : D.Level M f :=
  D.slides_zero_iff.mp (slides_of_both h (by simpa))

lemma Level.neg_form (h : D.Level M f) : D.Level M (-f) :=
  D.level_contact.mpr (fun _ _ c => congrArg Neg.neg (h.contact c))

lemma Slides.neg_form (h : D.Slides M f d) : D.Slides M (-f) (-d) :=
  D.slides_contact.mpr (fun _ _ c => by rw [LinearMap.neg_apply, ← neg_add, h.contact c]; rfl)

lemma Level.add_form (h : D.Level M f) (k : D.Level M g) : D.Level M (f+g) :=
  D.level_contact.mpr (fun _ _ c => by
    rw [LinearMap.add_apply, LinearMap.add_apply, h.contact c, k.contact c])

lemma Level.sub_form (h : D.Level M f) (k : D.Level M g) : D.Level M (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add_form k.neg_form

lemma Raises.add_form (h : D.Raises M f d) (k : D.Raises M g e) : D.Raises M (f+g) (d+e) :=
  D.raises_contact.mpr (fun _ _ c => by
    rw [LinearMap.add_apply, LinearMap.add_apply]
    linarith [h.contact c, k.contact c])

lemma Raises.sub_form (h : D.Raises M f d) (k : D.Slides M g e) : D.Raises M (f-g) (d-e) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add_form k.neg_form.raises

lemma Raises.add_level (h : D.Raises M f d) (k : D.Level M g) : D.Raises M (f+g) d := by
  simpa using h.add_form k.raises

lemma Raises.sub_level (h : D.Raises M f d) (k : D.Level M g) : D.Raises M (f-g) d := by
  simpa using h.sub_form k.slides

lemma Raises.of_diff (h : D.Raises M f d) (k : D.Level M (g-f)) : D.Raises M g d := by
  simpa using h.add_level k

lemma Level.raises_iff (k : D.Level M (g-f)) : D.Raises M f d ↔ D.Raises M g d :=
  ⟨fun h => h.of_diff k, fun h => h.of_diff (by simpa using k.neg_form)⟩

lemma Slides.add_form (h : D.Slides M f d) (k : D.Slides M g e) : D.Slides M (f+g) (d+e) :=
  D.slides_contact.mpr (fun _ _ c => by
    rw [LinearMap.add_apply, LinearMap.add_apply]
    linarith [h.contact c, k.contact c])

lemma Slides.sub_form (h : D.Slides M f d) (k : D.Slides M g e) : D.Slides M (f-g) (d-e) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add_form k.neg_form

lemma Slides.add_level (h : D.Slides M f d) (k : D.Level M g) : D.Slides M (f+g) d := by
  simpa using h.add_form k.slides

lemma Slides.sub_level (h : D.Slides M f d) (k : D.Level M g) : D.Slides M (f-g) d := by
  simpa using h.sub_form k.slides

lemma Slides.of_diff (h : D.Slides M f d) (k : D.Level M (g-f)) : D.Slides M g d := by
  simpa using h.add_level k

lemma Level.slides_iff (k : D.Level M (g-f)) : D.Slides M f d ↔ D.Slides M g d :=
  ⟨fun h => h.of_diff k, fun h => h.of_diff (by simpa using k.neg_form)⟩

lemma Level.level_iff (k : D.Level M (g-f)) : D.Level M f ↔ D.Level M g := by
  rw [← D.slides_zero_iff, ← D.slides_zero_iff]
  exact k.slides_iff

lemma Level.of_diff (h : D.Level M f) (k : D.Level M (g-f)) : D.Level M g := k.level_iff.mp h

lemma Level.smul (h : D.Level M f) (r : ℝ) : D.Level M (r • f) :=
  D.level_contact.mpr (fun _ _ c => by simp [h.contact c])

lemma Slides.smul (h : D.Slides M f d) (r : ℝ) : D.Slides M (r • f) (r*d) :=
  D.slides_contact.mpr (fun _ _ c => by simp [← h.contact c, mul_add])

lemma Raises.smul (h : D.Raises M f d) {r : ℝ} (hr : 0 ≤ r) : D.Raises M (r • f) (r*d) :=
  D.raises_contact.mpr (fun _ _ c => by
    simpa [mul_add] using mul_le_mul_of_nonneg_left (h.contact c) hr)

lemma level_of_ax (h : ∀ i, coeff f i ≠ 0 → D.Level M (ax i)) : D.Level M f :=
  of_coeff D.level_form_zero (fun _ _ => Level.add_form) (fun i hi => (h i hi).smul _)

lemma level_diff (h : ∀ i, coeff g i ≠ coeff f i → D.Level M (ax i)) :
    D.Level M (g-f) :=
  level_of_ax (fun i hi => h i (by simpa [sub_eq_zero] using hi))

end Geometry
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
