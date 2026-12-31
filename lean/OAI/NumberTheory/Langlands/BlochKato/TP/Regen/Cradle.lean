module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomLeaf
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Short
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Quiver

/-!
# Geometry of slots for regeneration

We work at a steady Steer tree with fresh terminal `y`.
We can append a Broad edge at `y` (with ending twist).
Even with deficits on this tree, after adding our stock Q pin
we are hot: positive cohomology vanishes.

After *cutting* at a (nonnegative) root mark, we are
hot by a much simpler criterion, independent of widths
on the tree. This second criterion is also what we transport
to finite stages for division.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen

open Filter Scale Studio
open scoped Studio.Slices Studio.RowGrowth

variable {R : Type} [Ring R]

section

variable {P S B : Type}
  [AddCommGroup P] [Lattice P]
  [AddCommGroup S] [PartialOrder S] [Turn S]
  [AddCommGroup B] [Lattice B]

/-- A hot seat: a fully paid forest with hot spectators. -/
structure Seat (t : Bed P S B) (a : Roads S) (T : Finset ℕ)
    (K : Set (Twist P S)) (d : Twist P S) : Prop where
  spindle : Spindle a T T K
  hot : t.Hot (T : Set ℕ)ᶜ d

namespace Seat

variable {F : Fabric R (Twist P S)} {t : Bed P S B} {a : Roads S} {T : Finset ℕ}
  {K : Set (Twist P S)} {d : Twist P S}

lemma atMost (h : Seat t a T K d) (hb : F.Boost t a) :
    (F.slot K d).AtMost 0 := by
  obtain ⟨l, hl, rfl, hu, he⟩ := h.spindle
  simpa using hb.upper hl (d:=d) ∅ (by simpa [he]) (by simpa [he] using h.hot)

lemma add_mark {x : ℕ} (h : Seat t a T K d) (hx : x ∈ T) (c : P) :
    Seat t a T K (d + mark x c) := by
  refine ⟨h.spindle, h.hot.of_le (by simp) ?_⟩
  intro i hi
  have ne : i ≠ x := by rintro rfl; exact hi hx
  simp [Bed.w_add, ne]

end Seat
end

variable {G : Type} [Group G] [TopologicalSpace G]
variable {I : Batch}

section

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Our width budget on the tree with leaves `T`, root `x`, terminal `y`. -/
structure Cradle (p : Panel G) (x y : ℕ) (T : Finset ℕ) (d : HD I G) : Prop where
  rect : d.2 = 0
  deficit (i) : -(p.bed I).w d i ≪ₙ HB.wide
  spectators {i} : i ≠ x → i ≠ y → i ∉ T → 0 ≤ (p.bed I).w d i

namespace Cradle

variable {p : Panel G} {x y : ℕ} {T : Finset ℕ} {K : Set (HD I G)}
  {d : HD I G}

lemma sub_mark (h : Cradle p x y T d) {a : HP I G} (ha : a.width ≪ₙ HB.wide) :
    Cradle p x y T (d - mark x a) where
  rect := by simp [h.rect]
  deficit i := by
    rw [Bed.w_sub, Bed.shift_mark]
    by_cases hi : i = x
    · subst i
      rw [Finsupp.single_eq_same, neg_sub, sub_eq_add_neg]
      exact ha.add_left (h.deficit x)
    · simpa [hi] using h.deficit i
  spectators hi hj ht := by simpa [Bed.w_sub, hi] using h.spectators hi hj ht

/-- A marked tree after the seam PP ending. -/
lemma seat (h : Cradle p x y T d) (ok : (p.bed I).OK) (ne : x ≠ y)
    (hK : LoomTree (hRoad I G) (insert y (insert x T)) K)
    (C : HS I G) {a : HP I G} (ha : 0 ≤ a) :
    Seat (p.bed I) (hRoad I G) (insert y (insert x T)) (insert (mark x a) K)
      (d + seam x y C) := by
  have hs : Skirts (insert y (insert x T)) (d + seam x y C) :=
    (Skirts.unary h.rect).add (.of_seam C (by simp))
  refine ⟨hK.mark_at (by simp) ha, 0, ⟨le_rfl,?_⟩, ?_⟩
  · intro r hr
    rw [hs r hr.1 hr.2]
    exact ok.free
  · intro i hi
    simp at hi
    rw [Bed.due_zero, Bed.w_add, Bed.shift_seam _ ne]
    simpa [Panel.bed, hi] using h.spectators hi.2.1 hi.1 hi.2.2

open Fabric (headroom)

private lemma wealth (h : Cradle p x y T d) :
    HB.wide ≪ₚ headroom (p.bed I) true (d + mark x (spool G I)) x := by
  change HB.wide ≪ₚ (p.bed I).w (d + mark x (spool G I)) x - 0
  rw [sub_zero, Bed.w_add, Bed.shift_mark, Finsupp.single_eq_same, add_comm,
    ← sub_neg_eq_add]
  exact spool_wealth.trans_nano
    ((h.deficit x).trans_pico spool_wealth).substantial

private lemma rest (d : HD I G) {i : ℕ} (hi : i ≠ x) :
    headroom (p.bed I) true (d + mark x (spool G I)) i = (p.bed I).w d i := by
  change (p.bed I).w _ _ - 0 = _
  simp [Bed.w_add, hi]

private lemma after_Q_aux [Fabric.ForestTheorem] {F : Fabric R (HD I G)}
    (h : Cradle p x y T d) (loom : F.Loom (p.bed I) (hRoad I G))
    {e : HD I G} {k : HB I} (hk : k ≪ₙ 1)
    (hs : F.Steer (p.bed I) (hRoad I G) true x K e (insert y T) k) :
    (F.slot K (d + e + mark x (spool G I))).AtMost 0 := by
  rw [add_right_comm]
  have hw : (1 : HB I) ≪ₙ HB.wide := .of_le (by row_growth []) HB.wide_nonneg
  have leaf : ∀ i ∈ insert y T,
      -headroom (p.bed I) true (d + mark x (spool G I)) i ≪ₙ HB.wide := by
    intro i hi
    rw [rest d (show i ≠ x from fun he => hs.fresh (he ▸ hi))]
    exact h.deficit i

  have stock := hs.fund hk (hw.trans_pico h.wealth)
    (credit := headroom (p.bed I) true (d + mark x (spool G I)))
    (fun i hi => (leaf i hi).trans_pico h.wealth)
  have upper := stock.at_most loom.bounds (by simp [h.rect]) ∅
    (by
      intro i _ hi hj
      simp at hj
      rw [rest d hi]
      exact h.spectators hi hj.1 hj.2)
  simpa using upper

end Cradle
end

variable [GalCompact G] [Stabilizers G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [HasContact G]
variable [PaletteAPI G] [Fabric.ForestTheorem]
variable {p : Panel G} {x y : ℕ} {T : Finset ℕ} {K : Set (HD I G)}
  {d : HD I G}

lemma Cradle.after_Q {F : Fabric R (HD I G)}
    (h : Cradle p x y T d) (use : p.Use F)
    {k : HB I} (hk : k ≪ₙ 1)
    (hs : F.Steer (p.bed I) (hRoad I G) true x K 0 T k)
    {B : HS I G} {c : HT I} (hB : Broad p.P B c) (ne : x ≠ y) (hy : y ∉ T) :
    (F.slot (insert (seam x y B) K)
      (d + seam x y B + mark x (spool G I))).AtMost 0 := by
  obtain ⟨k',hk',hg⟩ := hB.guided (p := p) ne
  exact h.after_Q_aux use.loom (hk.add_left hk')
    (by simpa using hs.add_leaf (hg.ending use) hy)

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
