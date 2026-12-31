module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Leak
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Cork

/-!
# Catalyst geometry
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
 [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {q : Floor K} {c : ℕ → ℝ} {x y : ℕ} {d : Paint K}

variable {R : Type} [Ring R] {A : Fabric R (Paint K)} {b : Boom K}

variable (K) in
structure Clove (r : ℝ) where
  a : Pole K
  b : Pole K
  wa : Pole.width a = r
  wb : Pole.width b = r
  sep : b ⊓ a = 0
  pos : 0 < a

variable {r : ℝ}

lemma clove_exists (pos : 0 < r) : Nonempty (Clove K r) := by
  obtain ⟨u,n,e,-⟩ := fresh (le_refl (0 : Pole K)) (le_refl 0) pos.le
  obtain ⟨v,-,f,g,-⟩ := fresh n n pos.le
  exact ⟨⟨u,v,e,f,g,lt_of_le_of_ne n (by rintro rfl; simp at e; exact pos.ne e)⟩⟩

lemma Space.null (h : Space b q x y c d) (w : Woven q c A)
    (z : c y = 0) (eq : q.w d y = 0) (i) :
    (A.slot (b.cuts x) d).Van i := by
  apply w.boom_null h.legal h.out h.rect (by simp [eq,z])
  intro j
  rcases eq_or_ne j y with rfl|n
  · simp [eq,z,Boom.fee_zero h.out]
  · exact h.room _ n

lemma Space.slide_sub (h : Space b q x y c d) (Y) :
    Space b q x y c (d - mark y Y) := by
  simpa [sub_eq_add_neg] using h.slide (-Y)

namespace Clove

variable (g : Clove K r)

def total (y : ℕ) : Paint K := mark y (g.a + g.b)

@[simp] lemma total_seams (y) : (g.total y).2 = 0 := rfl

lemma total_w :
    q.w (d + g.total y) y = q.w d y + (r+r) := by
  rw [total,q.w_mark,Finsupp.single_eq_same,map_add,g.wa,g.wb]

lemma cork (h : Space b q x y c d) (w : Woven q c A)
    (z : c y = 0) (eq : q.w d y = r) :
    Cork A (b.cuts x) (mark y g.a) (mark y g.b) d (d - g.total y) where
  monic := (w.reg (h.legal.tree.forest_insert_mark y g.pos.le)).monic
    (h.legal.tree.mark_notMem _ g.pos.ne')
  waive := (w.covered y g.sep).waive.restrict
    (A.covers_subset (Set.singleton_subset_iff.mpr (Set.mem_insert ..)))
  eqn := by rw [total,map_add]; abel
  vanA := (h.slide_sub g.a).null w z (by simp [eq,g.wa])
  vanB := (h.slide_sub g.b).null w z (by simp [eq,g.wb])

lemma cork' (h : Space b q x y c d) (w : Woven q c A)
    (z : c y = 0) (eq : q.w d y = -r) :
    Cork A (b.cuts x) (mark y g.a) (mark y g.b) (d + g.total y) d := by
  have t : Space b q x y c (d + g.total y) := h.slide _
  simpa using g.cork t w z (by rw [total_w,eq]; abel)

end Clove

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
