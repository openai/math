module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Warm

/-!
# Inserting a detector beam
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
 [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {q : Floor K} {c : ℕ → ℝ} {x y : ℕ} {d : Paint K}

variable {R : Type} [Ring R] {A : Fabric R (Paint K)} {b : Boom K}

open DC Function

variable {F : Seam K}

lemma ne_read_tail {x y z : ℕ} (yx : y ≠ x) (yz : y ≠ z) (zx : z ≠ x)
    (B : Seam K) : (seam (P:=Pole K) x z B).read x y = 0 := by
  have hs : Skirts {z} (seam (P:=Pole K) x z B) := .of_seam _ (by simp)
  rcases lt_or_gt_of_ne yx.symm with h|h
  · rw [Twist.read_of_lt _ h, hs]
    exacts [by simpa using zx.symm, by simpa using yz]
  · rw [Twist.read_of_gt _ h, hs,map_zero]
    exacts [by simpa using yz, by simpa using zx.symm]

lemma Boom.Legal.notMem_beam (h : b.Legal q x) (hy : y ∉ b.axes x) (pos : F ≠ 0) :
    seam x y F ∉ b.cuts x := by
  cases h with
  | nil => simp
  | @edge z ne =>
    simp only [axes_edge,Finset.mem_insert,Finset.mem_singleton,not_or] at hy
    rw [cuts_edge,Set.mem_singleton_iff]
    intro bad
    apply pos
    rw [← Twist.read_seam_self (P:=Pole K) (Ne.symm hy.1) F, bad,
        ne_read_tail hy.1 hy.2 ne.symm]

lemma Boom.Legal.beam_tree (h : b.Legal q x) (hy : y ∉ b.axes x)
    (nn : 0 ≤ F) (short : HasCompactSupport F) :
    LoomTree (shortRoad K) (insert y (b.axes x)) (insert (seam x y F) (b.cuts x)) :=
  h.tree.insert_seam (b.mem _) hy nn short (Seam.compact_flip short)

namespace Woven

variable (w : Woven q c A)
include w

lemma monic_beam (h : b.Legal q x) (hy : y ∉ b.axes x)
    (nn : 0 ≤ F) (short : HasCompactSupport F) (pos : F ≠ 0) :
    A.Monic (b.cuts x) (seam x y F) :=
  (w.reg (h.beam_tree hy nn short).forest).monic (h.notMem_beam hy pos)

/-- Concentration and detection by the beam. -/
lemma focus (h : b.Legal q x) (hy : y ∉ b.axes x)
    (nn : 0 ≤ F) (short : HasCompactSupport F) (pos : F ≠ 0)
    (rect : d.2 = 0)
    (cold : q.w d y ≤ - c y)
    (hot : ∀ i ∉ insert y (b.axes x), c i ≤ q.w d i)
    (minus : (A.slot (b.cuts x) (d - seam x y F)).AtLeast 2) :
    (A.slot (insert (seam x y F) (b.cuts x)) d).Pure 1 ∧
      Injective ((A.cut (b.cuts x) (seam x y F) d).H 1) := by
  have s := (w.monic_beam h hy nn short pos).short d
  refine ⟨pure_iff.mpr ⟨?_,?_⟩, mono_short s (minus _ (by decide))⟩
  · exact fun i hi => s.van_right _ (w.boom_chill h hy rect cold _ hi)
      (minus _ (by omega))
  · simpa using (h.beam_tree hy nn short).upper w.boost w.ok (.unary rect)
      {y} (Finset.mem_insert_self ..) (by simp) (fun i _ ht => hot i ht)

end Woven

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
