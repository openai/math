module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Twist
public import OAI.NumberTheory.Langlands.AbelShear

/-!
# Axes of literal matrices

The diagram carries each two-block pair to a biproduct diagram.
The corner rule for calculating in these coordinates specializes
to the behavior of paired and shear twists. The explicit projection
and inclusion matrices are also used to assemble larger stencils.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open scoped Ac

variable {p : ℕ} [Fact p.Prime] {X Y Z W : Block}

namespace Ink

variable (i : ∀ l, X.idx l → Y.idx l)

/-- Projection (or any selector). -/
def sel : Ink Y X (QpBar p) :=
  (Ink.id Y).submatrix i (fun _ j => j)

/-- Inclusion counterpart to a selector. -/
def put : Ink X Y (QpBar p) :=
  (Ink.id Y).submatrix (fun _ j => j) i

lemma Bound.sel : (Ink.sel (p := p) i).Bound 0 := .submatrix .id _ _
lemma Bound.put : (Ink.put (p := p) i).Bound 0 := .submatrix .id _ _

lemma Small.sel : (Ink.sel (p := p) i).Small := .submatrix .id _ _
lemma Small.put : (Ink.put (p := p) i).Small := .submatrix .id _ _

lemma seq_sel (M : Ink Z Y (QpBar p)) (l x z) :
    (M.seq (sel i)) l x z = M l (i l x) z := by
  change ((1 : Matrix (Y.idx l) (Y.idx l) (QpBar p)) * M l) (i l x) z = _
  rw [Matrix.one_mul]

lemma put_seq (M : Ink Y Z (QpBar p)) (l z x) :
    ((put i).seq M) l z x = M l z (i l x) := by
  change (M l * (1 : Matrix (Y.idx l) (Y.idx l) (QpBar p))) z (i l x) = _
  rw [Matrix.mul_one]

lemma corner (j : ∀ l, Z.idx l → W.idx l) (M : Ink Y W (QpBar p)) :
    (put i).seq (M.seq (sel j)) = M.submatrix j i := by
  ext l z x
  rw [put_seq, seq_sel]
  rfl

variable (X Y)

abbrev fst : Ink (X.pair Y) X (QpBar p) := sel fun _ => Sum.inl
abbrev snd : Ink (X.pair Y) Y (QpBar p) := sel fun _ => Sum.inr
abbrev inl : Ink X (X.pair Y) (QpBar p) := put fun _ => Sum.inl
abbrev inr : Ink Y (X.pair Y) (QpBar p) := put fun _ => Sum.inr

variable {X Y}

lemma Bound.fst : (Ink.fst (p := p) X Y).Bound 0 := .sel _
lemma Bound.snd : (Ink.snd (p := p) X Y).Bound 0 := .sel _
lemma Bound.inl : (Ink.inl (p := p) X Y).Bound 0 := .put _
lemma Bound.inr : (Ink.inr (p := p) X Y).Bound 0 := .put _
lemma Small.fst : (Ink.fst (p := p) X Y).Small := .sel _
lemma Small.snd : (Ink.snd (p := p) X Y).Small := .sel _
lemma Small.inl : (Ink.inl (p := p) X Y).Small := .put _
lemma Small.inr : (Ink.inr (p := p) X Y).Small := .put _

variable (X Y)

lemma inl_fst : (inl (p := p) X Y).seq (fst X Y) = .id X := by
  ext
  rw [inl, put_seq]
  simp [fst, sel, Ink.submatrix, Ink.id, Matrix.one_apply]

lemma inl_snd : (inl (p := p) X Y).seq (snd X Y) = 0 := by
  ext
  rw [inl, put_seq]
  simp [snd, sel, Ink.submatrix, Ink.id]

lemma inr_fst : (inr (p := p) X Y).seq (fst X Y) = 0 := by
  ext
  rw [inr, put_seq]
  simp [fst, sel, Ink.submatrix, Ink.id]

lemma inr_snd : (inr (p := p) X Y).seq (snd X Y) = .id Y := by
  ext
  rw [inr, put_seq]
  simp [snd, sel, Ink.submatrix, Ink.id, Matrix.one_apply]

lemma total :
    (fst (p := p) X Y).seq (inl X Y) + (snd X Y).seq (inr X Y) = Ink.id (X.pair Y) := by
  ext l i j
  let A : Matrix (X.idx l ⊕ Y.idx l) (X.idx l ⊕ Y.idx l) (QpBar p) := 1
  change (∑ k, A i (.inl k) * A (.inl k) j) + (∑ k, A i (.inr k) * A (.inr k) j) = A i j
  have e : (A * A) i j = A i j := by rw [show A * A = A from mul_one _]
  rwa [Matrix.mul_apply, Fintype.sum_sum_type] at e

end Ink

namespace Diagram.Law

open bip

variable {C : Ac.{0}} {d : Diagram p C} (h : d.Law)
include h

lemma zero (X Y : Block) : d.map (0 : Ink X Y (QpBar p)) = 0 := by
  simpa using h.add (Ink.Small.zero (X := X) (Y := Y)) .zero

lemma sub {M N : Ink X Y (QpBar p)} (m : M.Small) (n : N.Small) :
    d.map (M - N) = d.map M - d.map N :=
  eq_sub_of_add_eq <| by rw [← h.add (m.sub n) n, sub_add_cancel]

/-- Identify the carrier of a pair with the biproduct. -/
def axis (X Y : Block) : IsoA (d.obj (X.pair Y)) (bip (d.obj X) (d.obj Y)) where
  hom := lift (d.map (.fst X Y)) (d.map (.snd X Y))
  inv := desc (d.map (.inl X Y)) (d.map (.inr X Y))
  hom_inv := by
    rw [lift_desc, ← h.seq .fst .inl, ← h.seq .snd .inr,
      ← h.add (.seq .fst .inl) (.seq .snd .inr), Ink.total, h.id]
  inv_hom := by
    apply ext_out <;> apply ext_in <;> simp
    · rw [← h.seq .inl .fst, Ink.inl_fst, h.id]
    · rw [← h.seq .inl .snd, Ink.inl_snd, h.zero]
    · rw [← h.seq .inr .fst, Ink.inr_fst, h.zero]
    · rw [← h.seq .inr .snd, Ink.inr_snd, h.id]

lemma corner {M : Ink Y W (QpBar p)}
    (i : ∀ l, X.idx l → Y.idx l) (j : ∀ l, Z.idx l → W.idx l) (m : M.Small) :
    d.map (.put i) ≫ₐ d.map M ≫ₐ d.map (.sel j) = d.map (M.submatrix j i) := by
  rw [← h.seq m (.sel _), ← h.seq (.put _) (m.seq (.sel _)), Ink.corner]

lemma axis_blocks {A : Ink X Z (QpBar p)} {B : Ink Y Z (QpBar p)}
    {E : Ink X W (QpBar p)} {F : Ink Y W (QpBar p)} (m : (A.blocks B E F).Small) :
    (h.axis X Y).inv ≫ₐ d.map (A.blocks B E F) ≫ₐ (h.axis Z W).hom =
      lift (desc (d.map A) (d.map B)) (desc (d.map E) (d.map F)) := by
  apply ext_out <;> apply ext_in <;> simp [axis] <;> exact h.corner _ _ m

lemma axis_pair {S : Twist p X Z} {T : Twist p Y W} (s : S.Good) (t : T.Good) :
    (h.axis X Y).inv ≫ₐ d.map (S.pair T).hom ≫ₐ (h.axis Z W).hom =
      bip.map (d.map S.hom) (d.map T.hom) := by
  rw [Twist.pair, h.axis_blocks (s.pair t).small, h.zero, h.zero]
  apply ext_out <;> apply ext_in <;> simp

lemma axis_shear {M : Ink X Y (QpBar p)} (m : M.Small) :
    (h.axis X Y).inv ≫ₐ d.map (Twist.shear M).hom ≫ₐ (h.axis X Y).hom =
      (shear (d.map M)).hom := by
  rw [Twist.shear, h.axis_blocks (Twist.good_shear m).small, h.zero, h.id, h.id]
  apply ext_out <;> apply ext_in <;> simp [shear, Mor.seq_add]

lemma axis_frame {M : Ink X Y (QpBar p)} (m : M.Small) (r s : ℝ) :
    (h.axis X Y).inv ≫ₐ d.map (Twist.frame r s M).hom ≫ₐ (h.axis X Y).hom =
      bip.map (d.map (Twist.shift p X r).hom) (d.map (Twist.shift p Y s).hom) ≫ₐ
        (shear (d.map M)).hom := by
  rw [Twist.frame, Twist.seq, ← h.axis_pair Twist.good_shift Twist.good_shift,
    ← h.axis_shear m]
  rw [h.seq (Twist.good_shift.pair Twist.good_shift).small (Twist.good_shear m).small]
  simp

end Diagram.Law

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
