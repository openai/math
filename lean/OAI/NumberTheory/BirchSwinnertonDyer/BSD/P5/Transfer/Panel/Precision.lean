module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Ideal

/-!
# Precision cutoffs

Ignoring matrix entries too far behind the advancing edge.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol CategoryTheory Filter Real

namespace Panel
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {I : Type} {T : Profile I}
variable {X Y : Panel C T}

/-- Twice-budget weakening. -/
def twice (l : Label) : Label :=
  { l with K := 2 * l.K, pos := mul_pos zero_lt_two l.pos }

theorem regular_twice {T : I → ℝ} {l : I → Label} (h : Regular T l) :
    Regular T (fun i => twice (l i)) :=
  ⟨h.a,h.b,((Poly.const T (log 2)).add h.logK).congr
    (fun i => (Real.log_mul (by norm_num) (l i).pos.ne').symm)⟩

def Deep (t w : ℝ) (l : Label) (x y : ℝ) : Prop :=
  2 * (w + exp t) * l.K ≤ x - l.s y

theorem Deep.gain {t w : ℝ} {l : Label} {x y} (h : Deep t w l x y) :
    w + l.phi x y ≤ precision t + (twice l).phi x y := by
  change w + -(max (x - l.s y) 0 / l.K) ≤ -_ + -(max (x - l.s y) 0 / (2*l.K))
  have h' : 2 * (w + exp t) * l.K ≤ max (x - l.s y) 0 := le_max_of_le_left h
  have := l.pos
  field_simp
  linarith


variable {w : I → ℝ}
theorem red_deep {l : I → Label} {f : X ⟶ Y} (hf : PWt T l w f.mat)
    (deep : ∀ i y x, f.mat i y x ≠ 0 →
      Deep (T.t i) (w i) (l i) ((X.seq i).d x) ((Y.seq i).d y)) :
    f.red = 0 := by
  refine red_precision ⟨hf.source,hf.target,regular_twice hf.regular,?_⟩
  let S := {p : MEntry X.seq Y.seq // f.mat p.i p.y p.x ≠ 0}
  refine WSys.Good.of_support (Subtype.val (p := _) : S → _)
    (fun i hi => ⟨⟨i,hi⟩,rfl⟩) ?_
  refine (hf.entries.reindex Subtype.val).of_le (fun p => ?_)
  exact (deep _ _ _ p.property).gain

/-- A cut has safety margin for the given labels and budget. -/
structure Margin (t w j : ℝ) (l : Label) : Prop where
  nonneg : 0 ≤ w
  delay : log 2 ≤ l.a
  size : 4 * (w + exp t) * l.K ≤ j

namespace Margin
variable {t w j x y : ℝ} {l : Label}

theorem pos (h : Margin t w j l) : 0 < j :=
  lt_of_lt_of_le (by have := l.pos; have := h.nonneg; positivity) h.size

theorem mono (h : Margin t w j l) {k} (le : j ≤ k) : Margin t w k l :=
  ⟨h.nonneg,h.delay,h.size.trans le⟩


theorem top (h : Margin t w j l) (hx : j ≤ x) (hy : y ≤ j) : Deep t w l x y := by
  have he : exp (-l.a) ≤ 1/2 := by
    simpa [Real.exp_neg, one_div, Real.exp_log zero_lt_two] using Real.exp_le_exp.mpr (neg_le_neg h.delay)
  have hs : l.s y ≤ j / 2 := calc
    _ ≤ l.s j := by unfold Label.s; gcongr
    _ = exp (-l.a) * j := l.s_of_nonneg h.pos.le
    _ ≤ j/2 := by linarith [mul_le_mul_of_nonneg_right he h.pos.le]
  unfold Deep
  linarith [h.size]

theorem bottom (h : Margin t w j l) {a : ℝ} (ha : j ≤ a)
    (hx : -a ≤ x) (hy : y ≤ -(exp l.b * (2*a))) :
    Deep t w l x y := by
  have hp := h.pos.trans_le ha
  have hs : l.s y ≤ -(2*a) := calc
    _ = exp (-l.b) * y := l.s_of_nonpos (hy.trans (neg_nonpos.mpr (by positivity)))
    _ ≤ exp (-l.b) * (-(exp l.b * (2*a))) := by gcongr
    _ = -(2*a) := by rw [mul_neg, ← mul_assoc, ← exp_add]; simp
  unfold Deep
  linarith [h.size]

end Margin

/-! ### Masks -/

theorem mat_ext {f g : X ⟶ Y} (h : ∀ i y x, f.mat i y x = g.mat i y x) : f = g :=
  ext fun i => MatSystem.hom_ext (Mat.ext (h i))

@[simp] theorem id_mat (X : Panel C T) (i) :
    Hom.mat (𝟙 X) i = Mat.id _ := rfl
@[simp] theorem zero_mat (i) :
    (0 : X ⟶ Y).mat i = 0 := rfl
@[simp] theorem add_mat (f g : X ⟶ Y) (i) :
    (f+g).mat i = f.mat i + g.mat i := rfl

variable (X Y)
open scoped Classical

abbrev IndexPred := ∀ i, (X.seq i).ι → Prop
variable (p : X.IndexPred) (q : Y.IndexPred)

def mask (p : X.IndexPred) : X ⟶ X :=
  mkHom (l := fun _ => Label.basic) (fun i => Mat.diag (fun x => if p i x then 𝟙 _ else 0)) (by
    refine (DWt.id X.format).mask (fun i y x => ?_)
    obtain rfl|h := eq_or_ne y x
    · rw [Mat.diag_self,Mat.id_self]; split <;> simp
    · right; exact Mat.diag_ne _ h)

theorem mask_mat (i) :
    (X.mask p).mat i = Mat.diag (fun x => if p i x then 𝟙 _ else 0) := rfl

variable {X Y}

theorem comp_mat {Z : Panel C T} (f : X ⟶ Y) (g : Y ⟶ Z) (i) :
    (f ≫ g).mat i = (f.mat i).comp (g.mat i) := rfl

@[simp] theorem mask_comp (f : X ⟶ Y) (i y x) :
    (X.mask p ≫ f).mat i y x = if p i x then f.mat i y x else 0 := by
  rw [comp_mat, mask_mat, Mat.diag_comp_apply]
  split <;> simp

@[simp] theorem comp_mask (f : X ⟶ Y) (i y x) :
    (f ≫ Y.mask q).mat i y x = if q i y then f.mat i y x else 0 := by
  rw [comp_mat, mask_mat, Mat.comp_diag_apply]
  split <;> simp

theorem mask_not : X.mask (fun i x => ¬ p i x) = 𝟙 X - X.mask p := by
  rw [eq_sub_iff_add_eq]
  refine mat_ext (fun i y x => ?_)
  rw [add_mat,id_mat,mask_mat,mask_mat, Mat.add_apply]
  obtain rfl|h := eq_or_ne y x
  · by_cases e : p i y <;> simp [e]
  · simp [h]

@[reassoc] theorem mask_mask (p' : X.IndexPred) :
    X.mask p ≫ X.mask p' = X.mask (fun i x => p i x ∧ p' i x) := by
  refine mat_ext (fun i y x => ?_)
  rw [mask_comp, mask_mat, mask_mat]
  obtain rfl|h := eq_or_ne y x
  · by_cases e : p i y <;> simp [e]
  · simp [h]


variable {p q}
theorem mask_ext {p' : X.IndexPred} (h : ∀ i x, p i x ↔ p' i x) :
    X.mask p = X.mask p' :=
  congrArg _ (funext (fun i => funext (fun x => propext (h i x))))

@[reassoc (attr := simp)] theorem mask_idem (p : X.IndexPred) :
    X.mask p ≫ X.mask p = X.mask p := by
  rw [mask_mask]; exact mask_ext (fun _ _ => and_self_iff)

theorem mask_comp_eq {f : X ⟶ Y} :
    X.mask p ≫ f = f ↔ ∀ i y x, f.mat i y x ≠ 0 → p i x := by
  constructor
  · intro h i y x e
    by_contra hn
    exact e (by rw [← h, mask_comp, _root_.ite_eq_right hn])
  · intro h
    refine mat_ext (fun i y x => ?_)
    rw [mask_comp]
    by_cases e : f.mat i y x = 0
    · simp [e]
    · exact _root_.ite_eq_left (h i y x e)

theorem comp_mask_eq {f : X ⟶ Y} :
    f ≫ Y.mask q = f ↔ ∀ i y x, f.mat i y x ≠ 0 → q i y := by
  constructor
  · intro h i y x e
    by_contra hn
    exact e (by rw [← h, comp_mask, _root_.ite_eq_right hn])
  · intro h
    refine mat_ext (fun i y x => ?_)
    rw [comp_mask]
    by_cases e : f.mat i y x = 0
    · simp [e]
    · exact _root_.ite_eq_left (h i y x e)


variable {f : X ⟶ Y} {l : I → Label}

theorem masked_zero (hf : PWt T l w f.mat)
    (deep : ∀ i y x, p i x → f.mat i y x ≠ 0 → q i y →
      Deep (T.t i) (w i) (l i) ((X.seq i).d x) ((Y.seq i).d y)) :
    (X.mask p).red ≫ f.red ≫ (Y.mask q).red = 0 := by
  rw [← red_comp, ← red_comp]
  refine red_deep (hf.mask ?_) ?_
  · intro i y x
    rw [mask_comp, comp_mask]; split_ifs <;> simp
  · intro i y x
    rw [mask_comp, comp_mask]
    split_ifs with hp hq
    · exact fun h => deep i y x hp h hq
    all_goals simp

@[reassoc]
theorem masked_image (hf : PWt T l w f.mat)
    (deep : ∀ i y x, p i x → f.mat i y x ≠ 0 → ¬ q i y →
      Deep (T.t i) (w i) (l i) ((X.seq i).d x) ((Y.seq i).d y)) :
    (X.mask p).red ≫ f.red ≫ (Y.mask q).red = (X.mask p).red ≫ f.red := by
  have h := masked_zero (q := fun i y => ¬ q i y) hf deep
  rw [mask_not, red_sub, red_id, Preadditive.comp_sub, Category.comp_id,
    Preadditive.comp_sub, sub_eq_zero] at h
  exact h.symm

variable (X)
abbrev pref (k : I → ℤ) := X.mask fun i x => (X.seq i).d x < k i
abbrev tail (k : I → ℤ) := X.mask fun i x => k i ≤ (X.seq i).d x


theorem pref_eq (k : I → ℤ) : X.pref k = 𝟙 _ - X.tail k := by
  unfold pref tail
  rw [← mask_not]
  exact mask_ext (fun _ _ => not_le.symm)

theorem tail_eq (k : I → ℤ) : X.tail k = 𝟙 _ - X.pref k := by
  rw [pref_eq]; abel

@[reassoc] theorem pref_idem (k : I → ℤ) :
    X.pref k ≫ X.pref k = X.pref k := mask_idem _

variable {X}

theorem tail_pref {k : I → ℤ} (hf : PWt T l w f.mat)
    (hm : ∀ i, Margin (T.t i) (w i) (k i) (l i)) :
    (X.tail k).red ≫ f.red ≫ (Y.pref k).red = 0 :=
  masked_zero hf fun i _ _ hx _ hy =>
    (hm i).top (by exact_mod_cast hx) (by exact_mod_cast hy.le)

@[reassoc] theorem tail_tail {k : I → ℤ} (hf : PWt T l w f.mat)
    (hm : ∀ i, Margin (T.t i) (w i) (k i) (l i)) :
    (X.tail k).red ≫ f.red ≫ (Y.tail k).red = (X.tail k).red ≫ f.red := by
  rw [Y.tail_eq, red_sub, red_id, Preadditive.comp_sub, Category.comp_id,
    Preadditive.comp_sub, tail_pref hf hm, sub_zero]


@[reassoc] theorem pref_pref {k : I → ℤ} (hf : PWt T l w f.mat)
    (hm : ∀ i, Margin (T.t i) (w i) (k i) (l i)) :
    (X.pref k).red ≫ f.red ≫ (Y.pref k).red = f.red ≫ (Y.pref k).red := by
  rw [X.pref_eq, red_sub, red_id, Preadditive.sub_comp, Category.id_comp,
    tail_pref hf hm, sub_zero]

end Panel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
