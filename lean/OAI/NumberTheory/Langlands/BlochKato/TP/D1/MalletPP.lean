module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Mallet.Valid.Mallet
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Mallet.MalletEpi
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Fret

import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Principal-part surjectivity on scalar inputs

The scalar comparison Mallet is assumed surjective only on nonnegative
rectangular sections. We want surjectivity also on H⁰ of PP slots. The LES
reduces this to the base H¹ (a rectangle with y negative) and sections on the
twist by the seam. For the latter, detect at two big marks; the LES and scalar
comparison injectivity on the intermediate pure H¹ give descent. On both marks
the seam can be waived because we choose the marks at distinct places.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Function Filter
open scoped ENNReal

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
 {κ : I → Cardinal.{0}} (T : Point.Transfer src u s κ)

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {q : Floor K}
variable {T} {L : Fabric T.target.R (Paint K)}
    {P : ∀ i, Fabric (src i).R (Paint K)} {m : Mallet T L P}

abbrev Floor.Deck (q : Floor K) {R : Type} [Ring R] (A : Fabric R (Paint K)) :=
  q.P.Deck q.b A

lemma Floor.Deck.woven {R : Type} [Ring R] {A : Fabric R (Paint K)}
    (w : q.Deck A) : Woven q 0 A :=
  ⟨w.loom,w.boost⟩

namespace Mallet

/-- Scalar linkage with scalar endpoint geometry. -/
structure Ready (m : Mallet T L P) (q : Floor K) : Prop extends m.Valid q.P q.b where
  right (i) : q.Deck (P i)
  chord (i) : (P i).Chord

namespace Ready

variable (h : m.Ready q)
include h

lemma left : q.Deck L := h.deck

variable {x y : ℕ} {X Y : Pole K} {d : Paint K}

lemma waive_cost {J : Set (Paint K)} (bit : Bits J)
    (mem : mark y Y ∈ J) {V} (disj : V ⊓ Y = 0)
    (yes : m.Epi J (d+mark y V) 0) :
    m.Epi J d 0 := by
  have sub := Set.singleton_subset_iff.mpr mem
  exact h.toAligned.cheaper bit
    ((h.left.loom.covered y disj).waive.restrict (L.covers_subset sub))
    (fun i => ((h.right i).loom.covered y disj).waive.restrict ((P i).covers_subset sub)) yes

lemma one_mark (nn : 0 ≤ Y) (r : Lit q 0 y d) :
    m.Epi {mark y Y} d 0 := by
  obtain ⟨V,_,fee,disj,_⟩ := fresh nn nn
    (le_max_left 0 (Pole.width Y - q.w d y))
  have enough : Pole.width Y ≤ q.w (d+mark y V) y := by
    rw [q.w_mark, Finsupp.single_eq_same, fee]
    exact sub_le_iff_le_add'.mp (le_max_right ..)
  rw [show ({mark y Y} : Set (Paint K)) = insert (mark y Y) ∅ by simp]
  have n := mark_nonneg (i:=y) (S:=Seam K) |>.mpr nn
  have bit := Bits.empty.insert n
  apply h.waive_cost bit (Set.mem_insert ..) disj
  have ready := r.slide V
  apply h.toAligned.crop bit (fun i => (P i).monic_empty n)
  · intro i
    have a := (ready.sub Y).bake (by simpa using enough)
    exact a.pure (h.right i).woven _ (by decide)
  · refine h.epi _ ready.rect ?_
    intro i
    rcases eq_or_ne i y with rfl | n
    · exact (Pole.width_nonneg nn).trans enough
    · exact ready.hot _ n

lemma two_marks (ne : x ≠ y) (nx : 0 ≤ X) (ny : 0 ≤ Y) (r : Lit q 0 y d) :
    m.Epi {mark x X, mark y Y} d 0 := by
  obtain ⟨U,n,fee,disj,_⟩ := fresh nx nx (Pole.width_nonneg nx)
  have bit : Bits {mark x X, mark y Y} :=
    (show Bits ({mark y Y} : Set (Paint K)) by simp [Bits,ny]).insert (mark_nonneg.mpr nx)
  apply h.waive_cost bit (Set.mem_insert ..) disj
  apply h.toAligned.crop bit (fun i => (h.right i).monic (.marks ne nx ny))
  · intro i
    apply (h.right i).woven.marked_high _ ny _ (by decide)
    apply (Floor.Tax.rect q (by simp [r.rect])).hot
    intro j hj
    simpa [fee] using (r.hot j hj)
  · apply h.one_mark ny
    refine ⟨by simp [r.rect],fun j hj => ?_⟩
    rw [q.w_mark]
    exact (r.hot _ hj).trans (le_add_of_nonneg_right
      (Finsupp.single_nonneg.mpr (Pole.width_nonneg n) _))

omit h [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma hit_one {a} (f : Forest (shortRoad K) {a}) :
    Hits ∅ a :=
  .forest (by simpa) (Set.notMem_empty _)

omit h [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma forest_mark (ny : 0 ≤ Y) :
    Forest (shortRoad K) {mark y Y} := by
  simpa using (LoomTree.nil y).forest_insert_mark y ny

omit h [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma hit_two (ne : x ≠ y) (nx : 0 < X) (ny : 0 ≤ Y) :
    Hits {mark y Y} (mark x X) := by
  refine .forest ⟨.cons (.tag x X) (.cons (.tag y Y) .nil), by simp [ne,nx.le,ny], by simp⟩ ?_
  rw [Set.mem_singleton_iff]
  intro e
  exact nx.ne' (by simpa [ne] using congrArg (fun d => d.1 x) e)

lemma rectangle (r : Lit q 0 y d) :
    m.Epi ∅ d 1 := by
  obtain ⟨Y,n,w,-⟩ := fresh (le_refl (0 : Pole K)) (le_refl 0)
    (le_max_left 0 (-q.w d y))
  have good := r.slide Y
  have b := good.bake (by simp [w,← neg_le_iff_add_nonneg'])
  have nn : 0 ≤ mark (S:=Seam K) y Y := mark_nonneg.mpr n
  have pair := h.one_mark n good
  rw [show ({mark y Y} : Set (Paint K)) = insert (mark y Y) ∅ by simp] at pair
  simpa using h.toAligned.chill (hit_one (forest_mark n))
    (L.monic_empty nn) (fun i => (P i).monic_empty nn)
    (fun i => b.pure (h.right i).woven _ (by decide)) pair

lemma recoverY (ny : 0 ≤ Y) (c : Bake.Slice q 0 y (d - mark y Y))
    (yes : m.Epi {mark y Y} d 0) : m.Epi ∅ d 0 := by
  rw [show ({mark y Y} : Set (Paint K)) = insert (mark y Y) ∅ by simp] at yes
  have n : 0 ≤ mark (S:=Seam K) y Y := mark_nonneg.mpr ny
  apply h.toAligned.recover (Bits.empty.insert n) (hit_one (forest_mark ny))
    (L.monic_empty n) (fun i => (P i).monic_empty n)
    (fun i => c.pure (h.right i).woven _ (by decide)) _ yes
  exact h.inj ⟨.nil,trivial,rfl⟩ fun g => c.pure (Floor.Deck.woven g)

lemma recoverX (ne : x ≠ y) (nx : 0 < X) (ny : 0 ≤ Y)
    (c : Bake.Slice q 0 x (d - mark x X))
    (yes : m.Epi {mark x X, mark y Y} d 0) : m.Epi {mark y Y} d 0 := by
  have t := forest_mark (y:=y) ny
  have s : Secure (mark x X) (mark y Y) := .marks ne nx.le ny
  exact h.toAligned.recover ((Bits.forest t).insert s.left) (hit_two ne nx ny)
    (h.left.monic s) (fun i => (h.right i).monic s)
    (fun i => c.marked (h.right i).woven ne ny _ (by decide))
    (h.inj t (fun g => c.marked (Floor.Deck.woven g) ne ny)) yes

lemma pp (ne : x ≠ y) {E : Seam K} (p : 0 ≤ E) (s : HasCompactSupport E)
    (r : Lit q 0 y d) (b : Bake q 0 (d+seam x y E)) :
    m.Epi {seam x y E} (d+seam x y E) 0 := by
  have f := (seamTree ne p s).forest
  have n := seam_nonneg (P:=Pole K) (i:=x) (j:=y) p
  rw [show ({seam x y E} : Set (Paint K)) = insert (seam x y E) ∅ by simp]
  apply h.toAligned.pp (Bits.empty.insert n) (hit_one f)
    (L.monic_empty n) (fun i => (P i).monic_empty n)
    (b.pure h.left.woven _ (by decide)) (by simpa using h.rectangle r)
  obtain ⟨cx,cutX⟩ := b.slice x
  obtain ⟨cy,cutY⟩ := b.slice y
  obtain ⟨t,gt⟩ := exists_gt (max 0 (max cx cy))
  simp only [max_lt_iff] at gt
  obtain ⟨v,w,sep⟩ : ∃ v w : Place ℚ, v ≠ w := exists_pair_ne _
  have nx : (0 : Pole K) < _ := fresh_pos v gt.1
  have ny : (0 : Pole K) < _ := fresh_pos w gt.1
  apply h.recoverY ny.le (cutY _ (by simpa using gt.2.2.le))
  apply h.recoverX ne nx ny.le (cutX _ (by simpa using gt.2.1.le))

  apply h.toAligned.raised
  · exact (Bits.forest (forest_mark ny.le)).insert (mark_nonneg.mpr nx.le)
  · exact fun i => waive_seam (h.right i).woven (h.chord i) ne p s sep gt.1.le gt.1
  · exact h.two_marks ne nx.le ny.le r

end Ready
end Mallet

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
