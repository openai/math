module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Beam

/-!
# Bounding a y-marked beam slot by the mark slot
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
 [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {q : Floor K} {c : ℕ → ℝ} {x y : ℕ} {d : Paint K}

variable {R : Type} [Ring R] {A : Fabric R (Paint K)} {b : Boom K}

open DC

namespace Woven

variable (w : Woven q c A) {Y : Pole K}
include w

lemma marked_high (h : (q.bed c).Hot ({y} : Set ℕ)ᶜ d) (nn : 0 ≤ Y) :
    (A.slot {mark y Y} d).AtMost 0 := by
  have leg : (Route.cons (.tag y Y) .nil).Legal (shortRoad K) := by simp [nn]
  simpa using w.boost.upper leg ∅ (by simp) (d:=d) (by simpa using h)

lemma marked_boom (h : b.Legal q x) (nn : 0 ≤ Y) (pos : Y ≠ 0) {t}
    (pay : q.Tax d t) (em : b.Empty x d)
    (room : ∀ i ≠ y, c i + (t i + b.fee x i) ≤ q.w d i) :
    Off A {mark y Y} (insert (mark y Y) (b.cuts x)) d 0 := by
  rw [← Set.union_singleton]
  refine Boom.overlay ?_ (fun e he =>
    w.marked_high (h.hot pay em (fun i h => room i h) he) nn)
  intro a ha
  have forest := h.tree.forest_insert_mark y nn
  apply w.reg forest (Set.mem_insert_of_mem _ ha) (Set.singleton_subset_iff.mpr (Set.mem_insert ..))
  rw [Set.mem_singleton_iff]
  rintro rfl
  exact h.tree.mark_notMem _ pos ha

lemma marked_beam (h : b.Legal q x) (hy : y ∉ b.axes x) (yn : 0 ≤ Y) (yp : Y ≠ 0)
    {F : Seam K} (nn : 0 ≤ F) (short : HasCompactSupport F) (pos : F ≠ 0)
    {u v} (tax : q.P.Allows F u v)
    (r : d.2 = 0)
    (room : ∀ i ≠ y, c i + b.fee x i ≤ q.w d i)
    (more : c x + b.fee x x + u + F.mass ≤ q.w d x) :
    Off A {mark y Y} (insert (mark y Y) (insert (seam x y F) (b.cuts x))) d 0 := by
  have ne : x ≠ y := by rintro rfl; exact hy (b.mem x)
  have pre := w.marked_boom h yn yp (y:=y) (.rect q r) (.rect r) (by simpa)
  rw [Set.insert_comm]
  apply pre.trans
  refine .insert ?_ pre.upper (w.marked_boom h yn yp (Floor.tax_sub_seam r ne tax)
    (.beam r hy F) ?_).upper
  · have tree := h.beam_tree hy nn short
    have forest := tree.forest_insert_mark y yn
    rw [Set.insert_comm] at forest
    refine (w.reg forest).monic ?_
    rw [Set.mem_insert_iff, not_or]
    refine ⟨fun e => tree.mark_notMem y yp ?_,h.notMem_beam hy pos⟩
    exact Set.mem_insert_iff.mpr (.inl e.symm)
  · intro i n
    rw [q.w_sub_seam _ ne]
    rcases eq_or_ne i x with rfl|ix
    · simpa [ne] using (show _ ≤ _ from by linarith)
    · simpa [n,ix] using room i n

end Woven

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
