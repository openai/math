module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Warm

/-!
# Baking width and negative slices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
 [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {q : Floor K} {c : ℕ → ℝ} {x y : ℕ} {d : Paint K}

variable {R : Type} [Ring R] {A : Fabric R (Paint K)} {b : Boom K}

open DC

structure Bake (q : Floor K) (c : ℕ → ℝ) (d : Paint K) : Prop where
  ready : ∃ t, q.Tax d t ∧ ∀ i, c i + t i ≤ q.w d i

lemma shift_tax {t} (p : q.Tax d t) {e : Paint K} (h : e.2 = d.2) :
    q.Tax e t := by
  unfold Floor.Tax
  rw [h]
  exact p

namespace Bake

lemma hot (h : Bake q c d) :
    (q.bed c).Hot Set.univ d := by
  obtain ⟨_,p,k⟩ := h.ready
  exact p.hot fun i _ => k i

lemma pure (h : Bake q c d) (w : Woven q c A) : (A.slot ∅ d).Pure 0 :=
  w.wide_pure h.hot

lemma mono (h : Bake q c d) {g : ℕ → ℝ} (le : ∀ i, g i ≤ c i) :
    Bake q g d := by
  obtain ⟨_,p,k⟩ := h.ready
  exact ⟨_,p,fun i => (add_le_add (le i) le_rfl).trans (k i)⟩

lemma seam (ne : x ≠ y) {E : Seam K} {u v} (a : q.P.Allows E u v)
    (rect : d.2 = 0)
    (xw : c x + u ≤ q.w d x + E.mass)
    (yw : c y + v ≤ q.w d y + E.flip.mass)
    (others : ∀ i, i ≠ x → i ≠ y → c i ≤ q.w d i) :
    Bake q c (d + seam x y E) := by
  refine ⟨_,Floor.tax_seam rect ne a, fun i => ?_⟩
  rw [q.w_seam _ ne]
  rcases eq_or_ne i x with rfl | n
  · simpa [ne]
  rcases eq_or_ne i y with rfl | m
  · simpa [n]
  simpa [n,m] using others i n m

structure Slice (q : Floor K) (c : ℕ → ℝ) (x : ℕ) (d : Paint K) : Prop where
  cold : (q.bed c).Cold {x} d
  hot : ∀ I : Set ℕ, x ∉ I → (q.bed c).Hot I d

lemma slice (h : Bake q c d) (x) :
    ∃ M, ∀ X, M ≤ Pole.width X → Slice q c x (d-mark x X) := by
  obtain ⟨t,p,k⟩ := h.ready
  refine ⟨q.w d x + c x + t x, fun X m => ?_⟩
  have z : q.Tax (d-mark x X) t := shift_tax p (by simp)
  constructor
  · apply z.cold
    rintro _ rfl
    rw [q.w_sub_mark,Finsupp.single_eq_same]
    linarith
  · intro I n
    exact z.hot fun i hi => by simpa [show i ≠ x by rintro rfl; contradiction] using k i

lemma Slice.pure (h : Slice q c x d) (w : Woven q c A) :
    (A.slot ∅ d).Pure 1 := by
  refine pure_iff.mpr ⟨?_,?_⟩
  · simpa using w.lower₀ {x} (d:=d) (by simpa using h.cold)
  · simpa using w.upper₀ {x} (d:=d) (h.hot _ (by simp))

lemma Slice.marked (h : Slice q c x d) (w : Woven q c A) (ne : x ≠ y)
    {Y} (nn : 0 ≤ Y) :
    (A.slot {mark y Y} d).Pure 1 := by
  have leg : (Route.cons (.tag y Y) .nil).Legal (shortRoad K) := by simp [nn]
  refine pure_iff.mpr ⟨?_,?_⟩
  · simpa using w.boost.lower leg {x} (by simp [ne]) (d:=d) (by simpa using h.cold)
  · simpa using w.boost.upper leg {x} (by simp) (d:=d) (h.hot _ (by simp))

end Bake

/-- PP slot when base upper ≤ 1, after the seam turn pure zero. -/
lemma pure_pp (w : Woven q c A) {m : Paint K} (n : 0 ≤ m)
    (before : (A.slot ∅ d).AtMost 1)
    (after : Bake q c (d+m)) :
    (A.slot {m} (d+m)).Pure 0 := by
  apply (w.pos.slot _ _).pure
  intro i hi
  rw [show ({m} : Set (Paint K)) = insert m ∅ by simp]
  exact ((A.monic_empty n).short _).van_right _ ((after.pure w) _ (by omega))
    (by simpa using before (i+1) (by omega))

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
