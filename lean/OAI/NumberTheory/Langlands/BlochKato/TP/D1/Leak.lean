module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Lite
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Woven.Rim

/-!
# Loss when raising y
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
 [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {q : Floor K} {c : ℕ → ℝ} {x y : ℕ} {d : Paint K}

open DC
open scoped ENNReal

variable {b : Boom K} {E : Point} {A : Fabric E.R (Paint K)}

variable {J N : Set (Paint K)}

lemma weight_off {i} (h : Off A J N d i) :
    weight E A N d i ≤ weight E A J d i :=
  E.length_le_of_surjective _ h.epi

abbrev loss (E : Point) (A : Fabric E.R (Paint K)) (J) {d e : Paint K} (le : d ≤ e) :=
  E.length ((A.up J le).H 1).ker

lemma loss_mark {m} (n : A.Monic J m) {e} (le : d ≤ e) (eq : d + m = e) :
    loss E A J le ≤ weight E A (insert m J) e 0 := by
  obtain rfl := (eq_sub_iff_add_eq.mpr eq)
  have k := (n.short e).exact_δ_H 0 1 rfl
  have l := E.length_range_add_length_ker ((n.short e).δ 0 1 rfl)
  have r : ((n.short e).δ 0 1 rfl).range = ((A.up J le).H 1).ker := by
    ext x; exact (k x).symm
  rw [r] at l
  exact le_self_add.trans l.le

structure Space (b : Boom K) (q : Floor K) (x y : ℕ) (c : ℕ → ℝ)
    (d : Paint K) : Prop where
  rect : d.2 = 0
  legal : b.Legal q x
  out : y ∉ b.axes x
  room (i) : i ≠ y → c i + b.fee x i ≤ q.w d i

namespace Space

variable (h : Space b q x y c d)
include h

lemma lit : Lit q c y d :=
  ⟨h.rect,fun i n => (le_add_of_nonneg_right (show 0 ≤ b.fee x i from h.legal.fee i)).trans (h.room i n)⟩

lemma ne : x ≠ y := by
  rintro rfl
  exact h.out (b.mem x)

lemma slide (Y) : Space b q x y c (d+mark y Y) where
  legal := h.legal
  out := h.out
  rect := (h.lit.slide Y).rect
  room i n := by simpa [n] using h.room i n

lemma addMark {X} (z) (n : 0 ≤ X) : Space b q x y c (d+mark z X) where
  legal := h.legal
  out := h.out
  rect := by simp [h.rect]
  room i m := by
    rw [q.w_mark]
    exact (h.room i m).trans (le_add_of_nonneg_right
      (Finsupp.single_nonneg.mpr (Pole.width_nonneg n) i))

lemma mono {g : ℕ → ℝ} (le : ∀ i ≠ y, g i ≤ c i) : Space b q x y g d where
  legal := h.legal
  out := h.out
  rect := h.rect
  room i m := (add_le_add (le i m) le_rfl).trans (h.room i m)

end Space

lemma Woven.tree_monic (w : Woven q c A)
    {T} (tree : LoomTree (shortRoad K) T J)
    {Y} (p : 0 < Y) : A.Monic J (mark y Y) :=
  (w.reg (tree.forest_insert_mark y p.le)).monic (tree.mark_notMem _ p.ne')

lemma Woven.loss_boom (w : Woven q c A)
    {e} (h : Space b q x y c e) {Y} (p : 0 < Y)
    (le : d ≤ e) (eq : d + mark y Y = e) :
    loss E A (b.cuts x) le ≤ weight E A {mark y Y} e 0 := by
  refine (loss_mark (w.tree_monic h.legal.tree p) le eq).trans (weight_off ?_)
  exact w.marked_boom h.legal p.le p.ne' (.rect q h.rect) (.rect h.rect) (by simpa using h.room)

lemma Woven.loss_beam (w : Woven q c A) {e} (h : Space b q x y c e)
    {F : Seam K} (fp : 0 < F) (short : HasCompactSupport F)
    {u v} (a : q.P.Allows F u v)
    {Y} (p : 0 < Y) (le : d ≤ e) (eq : d + mark y Y = e)
    {X} (nn : 0 ≤ X) (big : u + F.mass ≤ Pole.width X)
    (waive : A.Waive (insert (mark y Y) (insert (seam x y F) (b.cuts x))) (mark x X)) :
    loss E A (insert (seam x y F) (b.cuts x)) le ≤ weight E A {mark y Y} (e+mark x X) 0 := by
  have t := h.legal.beam_tree h.out fp.le short
  refine (loss_mark (w.tree_monic t p) le eq).trans ?_
  rw [← weight_waive waive]
  apply weight_off

  have k := h.addMark x nn
  refine w.marked_beam h.legal h.out p.le p.ne' fp.le short fp.ne' a k.rect k.room ?_
  rw [q.w_mark,Finsupp.single_eq_same]
  linarith [h.room x h.ne]

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
