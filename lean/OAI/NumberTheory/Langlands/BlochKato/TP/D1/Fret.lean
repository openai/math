module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Star
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chord
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Comp

import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Fixed pin relays

Choose costs simultaneously for all Chord fabrics; thus the drop threshold in a
detector Star can be independent of the site, of the scalar comparison, and of the
cutoff rug.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
 [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {q : Floor K} {c : ℕ → ℝ} {x y : ℕ} {d : Paint K}

variable {R : Type} [Ring R] {A : Fabric R (Paint K)} {b : Boom K}

variable {v w : Place ℚ}

lemma fresh_disjoint (ne : v ≠ w) {r s} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    freshPole K v r ⊓ freshPole K w s = 0 := by
  apply le_antisymm _ (le_inf (fresh_nn _ hr) (fresh_nn _ hs))
  refine ⟨fun z => ?_,inf_le_left⟩
  by_cases e : z.rational = v
  · exact le_trans inf_le_right (show s * Pin.base w z ≤ 0 by simp [e,ne])
  · exact le_trans inf_le_left (show r * Pin.base v z ≤ 0 by simp [e])

lemma fresh_pos (v) {r} (hr : 0 < r) : 0 < freshPole K v r := by
  refine lt_of_le_of_ne (fresh_nn _ hr.le) fun e => hr.ne ?_
  simpa using congrArg Pole.width e

variable {E : Seam K}

lemma seamTree (ne : x ≠ y) (p : 0 ≤ E) (s : HasCompactSupport E) :
    LoomTree (P:=Pole K) (shortRoad K) {x,y} {seam x y E} :=
  .edge ne p s (Seam.compact_flip s)

lemma guard_fresh (ne : x ≠ y) (p : 0 ≤ E) (s : HasCompactSupport E)
    (v) {t} (n : 0 ≤ t) :
    ∃ r, 0 ≤ r ∧ ∀ {R : Type} [Ring R] {A : Fabric R (Paint K)}, A.Chord →
      A.Guard {mark y (freshPole K v t), seam x y E} (mark x (freshPole K v r)) := by
  obtain ⟨T,b⟩ := Seam.exists_box s
  obtain ⟨H,h⟩ := (s.isCompact_range E.continuous).bddAbove
  let L := max 0 (2*T)

  let η : ℝ := 1/2
  let f := (L + 3*(v.period+1)) / η^2 * H
  let g := Real.exp (- -T) * t / (1-η)^2
  refine ⟨max (max f g) 0, le_max_right .., ?_⟩
  intro R _ A c
  rw [Set.pair_comm]
  have l : 2*T ≤ L := le_max_right ..
  exact c ne p (L:=L) (lo:=-T) (η:=η) (le_max_left ..) (fun z pos =>
      let z' := abs_le.mp (b z pos.ne'); ⟨z'.1,z'.2.trans (by linarith)⟩)
    (fun z => h (Set.mem_range_self z)) v (by unfold η; norm_num) (by unfold η; norm_num)
    n (le_max_of_le_left (le_max_left ..)) (le_max_of_le_left (le_max_right ..))

lemma seam_mark (W : Woven q c A) (ne : x ≠ y) (p : 0 ≤ E) (s : HasCompactSupport E)
    {Y} (n : 0 < Y) :
    A.Monic {seam x y E} (mark y Y) :=
  (W.reg ((seamTree ne p s).forest_insert_mark y n.le)).monic
    ((seamTree ne p s).mark_notMem _ n.ne')

/-- Cost of driving the extra paid axis negative, uniformly. -/
lemma Boom.Legal.drop (h : b.Legal q x) (D : ℕ → ℝ) :
    ∃ G, ∀ {R : Type} [Ring R] {A : Fabric R (Paint K)} {c}, Woven q c A → A.Chord →
      b.Drop q c A x D G := by
  cases h with
  | nil => exact ⟨0, fun _ _ => .nil le_rfl⟩
  | @edge z ne E p s =>
    obtain ⟨v,w,n⟩ : ∃ v w : Place ℚ, v ≠ w :=
      ⟨.finite (Classical.ofNonempty), .infinite (Classical.ofNonempty), by simp⟩
    obtain ⟨t,l⟩ := exists_gt (max 0 (D z))
    obtain ⟨pos,lt⟩ := max_lt_iff.mp l
    obtain ⟨r,nr,rv⟩ := guard_fresh ne p s v pos.le
    obtain ⟨u,nu,uw⟩ := guard_fresh ne p s w pos.le
    refine ⟨r+u, fun W ch => .edge ne p s ?_⟩
    simpa using Fabric.Debit.step W.covered W.ok
      ⟨seam_mark W ne p s (fresh_pos v pos),rv ch⟩
      ⟨seam_mark W ne p s (fresh_pos w pos),uw ch⟩
      (fresh_disjoint n nr nu) (b:=D z) (by simpa using lt.le) (by simpa using lt.le)

/-- If an x-pin can be waived, the y-pin at that same place is waived along the seam. -/
lemma waive_follower (W : Woven q c A) (ch : A.Chord)
    (ne : x ≠ y) (p : 0 ≤ E) (s : HasCompactSupport E)
    {J} (mem : seam x y E ∈ J)
    (v) (w : ∀ z : ℝ, 0 ≤ z → A.Waive J (mark x (freshPole K v z)))
    {t} (n : 0 < t) :
    A.Waive J (mark y (freshPole K v t)) := by
  obtain ⟨r,l,g⟩ := guard_fresh ne p s v n.le
  exact waive_via (seam_mark W ne p s (fresh_pos v n)) (g ch)
    (A.covers_subset (Set.singleton_subset_iff.mpr mem)) (w r l)

/-- Fee along x disjoint from a Y-mark at y can be waived along the seam. -/
lemma waive_leader (W : Woven q c A) (ch : A.Chord)
    (ne : x ≠ y) (p : 0 ≤ E) (s : HasCompactSupport E)
    {J} (mem : seam x y E ∈ J)
    {Y} (memY : mark y Y ∈ J)
    (v) (d : ∀ z : ℝ, 0 ≤ z → freshPole K v z ⊓ Y = 0)
    {t} (n : 0 < t) :
    A.Waive J (mark x (freshPole K v t)) :=
  waive_follower W ch ne.symm (Seam.flip_nonneg.mpr p) (Seam.compact_flip s)
    (show seam y x (turn E) ∈ J by rwa [seam_turn]) v
    (fun z l => (W.covered y (d z l)).waive.restrict
      (A.covers_subset (Set.singleton_subset_iff.mpr memY))) n

/-- On two end marks at different places the seam is waived. -/
lemma waive_seam (W : Woven q c A) (ch : A.Chord)
    (ne : x ≠ y) (p : 0 ≤ E) (s : HasCompactSupport E)
    (sep : v ≠ w) {t u} (n : 0 ≤ t) (l : 0 < u) :
    A.Waive {mark x (freshPole K v t), mark y (freshPole K w u)} (seam x y E) := by
  have tree := seamTree ne p s
  let Y := mark (S:=Seam K) y (freshPole K w u)
  have neq : seam x y E ≠ Y :=
    fun e => tree.mark_notMem _ (fresh_pos _ l).ne' (Set.mem_singleton_iff.mpr e.symm)
  have reg := W.reg (tree.forest_insert_mark y (fresh_nn w l.le))
  rw [Set.pair_comm] at reg
  have m : A.Monic {Y} (seam x y E) :=
    reg.monic (by simpa)
  obtain ⟨r,a,g⟩ := guard_fresh ne p s w l.le
  have guard := g ch
  rw [Set.pair_comm] at guard
  exact waive_via m guard (A.covers_subset (Set.subset_insert ..))
    ((W.covered x (fresh_disjoint sep.symm a n)).waive.restrict
      (A.covers_subset (Set.singleton_subset_iff.mpr (Set.mem_insert ..))))

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
