module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lower

/-!
# Tail quotient at a place

`v.cutTail d X` is the quotient map from X to its tail
`v.tail d X`, universal for arrows to objects killed by d.
For d nonpositive it is the zero object.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R) {X Y : R.C} {d e : ℝ}

abbrev tail (d : ℝ) : AF R.C R.C := v.reduce (-d) 0

def cutTail (d : ℝ) (X : R.C) : Mor X (v.tail d X) :=
  (v.shiftUnit X).inv ≫ₐ v.proj (-d) 0 X

@[simp] theorem cutTail_epic (d : ℝ) (X : R.C) : (v.cutTail d X).Epic :=
  (v.shiftUnit X).inv_epic.seq (v.proj_epic _ _ _)

theorem cutTail_nat (d : ℝ) (f : Mor X Y) :
    f ≫ₐ v.cutTail d Y = v.cutTail d X ≫ₐ (v.tail d).map f := by
  apply (v.shiftUnit X).hom_epic.cancel.mp
  rw [cutTail, cutTail, Mor.seq_assoc, IsoA.hom_inv_seq,
    ← Mor.seq_assoc, ← v.shiftUnit_nat, Mor.seq_assoc, IsoA.hom_inv_seq, v.proj_nat]

theorem tail_isZero (hd : d ≤ 0) (X : R.C) : IsZeroA (v.tail d X) :=
  v.reduce_isZero (by simpa) X

theorem killed_tail_max (d : ℝ) (X : R.C) : v.Killed (max d 0) (v.tail d X) := by
  simpa [width] using v.killed_reduce (-d) 0 X

theorem killed_tail (hd : 0 ≤ d) (X : R.C) : v.Killed d (v.tail d X) := by
  simpa [max_eq_left hd] using v.killed_tail_max d X

theorem cutTail_exact (hd : 0 ≤ d) (X : R.C) :
    ExactA (v.lower (-d) X) (v.cutTail d X) := by
  intro x
  obtain ⟨x,rfl⟩ := (v.shiftUnit X).hom_epic x
  rw [← Mor.seq_apply, cutTail, IsoA.hom_inv_seq, v.proj_exact (by simpa) X x]
  exact exists_congr fun y => by
    rw [lower, Mor.seq_apply]
    exact (v.shiftUnit X).hom_monic.eq_iff.symm

theorem cutTail_exact_max (d : ℝ) (X : R.C) :
    ExactA (v.lower (-max d 0) X) (v.cutTail d X) := by
  rcases le_total 0 d with hd | hd
  · rw [max_eq_left hd]; exact v.cutTail_exact hd _
  · rw [max_eq_right hd, neg_zero, v.lower_zero]
    exact fun x => ⟨fun _ => (v.shiftUnit X).hom_epic x,
      fun _ => (v.tail_isZero hd X).all_eq_zero _⟩

theorem cutTail_short (hd : 0 ≤ d) (X : R.C) [IsBundle X] :
    ShortExactA (v.lower (-d) X) (v.cutTail d X) :=
  ⟨(v.trans_monic (by simpa) X).seq (v.shiftUnit X).hom_monic,
    v.cutTail_exact hd X, v.cutTail_epic _ _⟩

/-- Factor a morphism through the tail quotient. -/
def tailDesc (hy : v.Killed (max d 0) Y) (f : Mor X Y) : Mor (v.tail d X) Y :=
  (v.cutTail_exact_max d X).desc (v.cutTail_epic _ _) f
    (by rw [← v.lower_nat, (v.lower_eq_zero hy.1).mpr hy, Mor.seq_zero])

@[simp] theorem cut_tailDesc (hy : v.Killed (max d 0) Y) (f : Mor X Y) :
    v.cutTail d X ≫ₐ v.tailDesc hy f = f := ExactA.seq_desc ..

def tailDrop (h : d ≤ e) (X : R.C) : Mor (v.tail e X) (v.tail d X) :=
  v.tailDesc ((v.killed_tail_max d X).mono (max_le_max h le_rfl)) (v.cutTail d X)

@[simp] theorem cut_tailDrop (h : d ≤ e) (X : R.C) :
    v.cutTail e X ≫ₐ v.tailDrop h X = v.cutTail d X := cut_tailDesc ..

theorem tailDrop_trans {c : ℝ} (h : c ≤ d) (k : d ≤ e) (X : R.C) :
    v.tailDrop k X ≫ₐ v.tailDrop h X = v.tailDrop (h.trans k) X :=
  (v.cutTail_epic e X).cancel.mp (by simp [← Mor.seq_assoc])

theorem tailDrop_nat (h : d ≤ e) (f : Mor X Y) :
    v.tailDrop h X ≫ₐ (v.tail d).map f = (v.tail e).map f ≫ₐ v.tailDrop h Y := by
  apply (v.cutTail_epic e X).cancel.mp
  rw [← Mor.seq_assoc, v.cut_tailDrop, ← Mor.seq_assoc, ← v.cutTail_nat, ← v.cutTail_nat,
    Mor.seq_assoc, v.cut_tailDrop]

theorem tailDrop_epic (h : d ≤ e) (X : R.C) : (v.tailDrop h X).Epic := by
  intro x
  obtain ⟨y,rfl⟩ := v.cutTail_epic d X x
  exact ⟨_, by rw [← v.cut_tailDrop h, Mor.seq_apply]⟩

theorem tailDrop_exact (h : d ≤ e) (X : R.C) :
    ExactA (v.lower (-max d 0) (v.tail e X)) (v.tailDrop h X) := by
  intro x
  constructor
  · obtain ⟨x,rfl⟩ := v.cutTail_epic e X x
    rw [← Mor.seq_apply, v.cut_tailDrop, v.cutTail_exact_max d X x]
    rintro ⟨y,rfl⟩
    rw [← Mor.seq_apply, ← v.lower_nat, Mor.seq_apply]
    exact ⟨_, rfl⟩
  · rintro ⟨y,rfl⟩
    rw [← Mor.seq_apply, ← v.lower_nat, (v.lower_eq_zero (le_max_right ..)).mpr
      (v.killed_tail_max d X)]
    simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
