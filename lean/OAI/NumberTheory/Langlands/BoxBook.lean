module

public import OAI.NumberTheory.Langlands.PageMatrix.Box
public import OAI.NumberTheory.Langlands.SplitSum
public import OAI.NumberTheory.Langlands.SplitBook.Precomp
public import OAI.NumberTheory.Langlands.ColumnFold

/-!
# Split books for matrix blocks

Reading a diagonal as a sum. Normalization (rank one on each axis)
implies every split multi-column has expected rank, provided the
source dimensions fit on the page. Reindexing/shearing.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open PageMatrix

variable {R I A B S : Type*} [Ring R] [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma orth_single (x : I → R) (h : ∀ i, IsIdempotentElem (x i)) :
    OrthogonalIdempotents (fun i => Matrix.single i i (x i)) := by
  constructor
  · intro i
    rw [IsIdempotentElem, Matrix.single_mul_single_same, (h i).eq]
  · intro i j hij
    exact Matrix.single_mul_single_of_ne _ _ _ _ hij _

namespace PageMatrix

omit [DecidableEq A] [DecidableEq B] in
lemma Apart.orth {a : A ↪ I} {b : B ↪ I} (h : Apart a b) :
    OrthIdem (zone a) (zone b : Matrix I I R) :=
  ⟨zone_idem _, zone_idem _, h.zone_mul, h.symm.zone_mul⟩

lemma box_sub (a : A ↪ I) {x : Matrix A A R} (hx : IsIdempotentElem x) :
    SubIdem (box a x) (zone a) := by
  rw [zone_eq]
  exact (SubIdem.one hx).map _

omit [Fintype A] in
lemma split_inc (a : A ↪ I) : CSplit (inc a : Matrix I A R) := ⟨_, prj_inc a⟩

end PageMatrix

namespace SplitBook

open Langlands

variable [MetricSpace S] [Zero S]
  (P : SplitBook (Matrix I I R) S)

/-- Unit rank per axis. -/
def Normalized : Prop :=
  ∀ i, P.rk (Matrix.single i i 1) = 1

lemma rk_diagonal (x : I → R) (h : ∀ i, IsIdempotentElem (x i)) :
    P.rk (Matrix.diagonal x) = ∑ i, P.rk (Matrix.single i i (x i)) := by
  rw [← Matrix.sum_single_eq_diagonal]
  exact P.rk_orth_sum (orth_single x h) _

/-- Restrict along an embedding of axes. -/
def onBox (a : A ↪ I) : SplitBook (Matrix A A R) S := P.precomp (box a)

lemma Normalized.onBox {P : SplitBook (Matrix I I R) S} (h : P.Normalized) (a : A ↪ I) :
    (P.onBox a).Normalized := by
  intro i
  change P.rk (box a _) = _
  rw [box_single, h]

lemma rk_box_diagonal (a : A ↪ I) (x : A → R) (h : ∀ i, IsIdempotentElem (x i)) :
    P.rk (box a (Matrix.diagonal x)) = ∑ i, P.rk (Matrix.single (a i) (a i) (x i)) := by
  simpa only [onBox, precomp_rk, box_single] using (P.onBox a).rk_diagonal x h

lemma rk_one_of_normalized (hn : P.Normalized) : P.rk 1 = Fintype.card I := by
  simpa [show ∀ i, P.rk (Matrix.single i i 1) = 1 from hn]
    using P.rk_diagonal 1 (fun _ => .one)

lemma rk_zone (hn : P.Normalized) (a : A ↪ I) : P.rk (zone a) = Fintype.card A := by
  rw [zone_eq]
  exact (P.onBox a).rk_one_of_normalized (hn.onBox a)

omit [DecidableEq A] in
lemma rk_box_shift (a : A ↪ I) {x : Matrix I A R} {y : Matrix A I R}
    (h : x * y * x = x) : P.rk (x * y) = P.rk (box a (y * x)) := by
  have h₁ : (x * prj a) * (inc a * y) = x * y := by rw [Matrix.mul_assoc, prj_inc_assoc]
  have h₂ : (inc a * y) * (x * prj a) = box a (y * x) := by
    simp only [box_eq, Matrix.mul_assoc]
  rw [← h₂, ← h₁]
  exact P.rk_shift (by rw [h₁, ← Matrix.mul_assoc, h])

lemma rk_split (hn : P.Normalized) (a : A ↪ I)
    {x : Matrix I A R} {y : Matrix A I R} (h : y * x = 1) :
    P.rk (x * y) = Fintype.card A := by
  rw [P.rk_box_shift a (by rw [Matrix.mul_assoc, h, Matrix.mul_one]), h, ← zone_eq, P.rk_zone hn]

lemma cpos_size (hn : P.Normalized) (a : A ↪ I) {x : Matrix I A R} (h : CSplit x) :
    dist (P.cpos x) 0 ^ 2 = Fintype.card A := by
  obtain ⟨y, hy⟩ := h
  rw [P.cpos_split hy, P.pos_norm (idem_of_split hy).vreg, P.rk_split hn a hy]

omit [DecidableEq I] in
lemma cpos_le_pair {x : Matrix I A R} {y : Matrix I B R}
    (hx : CSplit x) (hy : CSplit y) (h : ∃ u : Matrix A B R, x * u = y) :
    dist (P.cpos y) 0 ^ 2 ≤ pairing (P.cpos x) (P.cpos y) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨f, hf⟩ := hx
  obtain ⟨g, hg⟩ := hy
  have ix := idem_of_split hf
  have iy := idem_of_split hg
  rw [P.cpos_split hf, P.cpos_split hg, P.pos_norm iy.vreg]
  refine P.pos_le_pair ix.vreg iy.vreg iy.vreg ⟨y * g, ?_⟩ ⟨_, iy.eq⟩
  rw [← hu, Matrix.mul_assoc x u, Matrix.mul_assoc, ← Matrix.mul_assoc f, hf, Matrix.one_mul]

lemma cpos_inc (a : A ↪ I) : P.cpos (inc a) = P.pos (zone a) :=
  P.cpos_split (prj_inc _)

lemma cneg_prj (a : A ↪ I) : P.cneg (prj a) = P.neg (zone a) :=
  P.cneg_split (prj_inc _)

/-- Lower bounds against individual columns combine. -/
lemma sum_pairing_cpos [CAT0Cone S] (z : S) {x : Matrix I A R} (h : CSplit x) :
    ∑ i : A, pairing z (P.cpos (x * inc (cell i))) ≤ pairing z (P.cpos x) := by
  obtain ⟨f, hf⟩ := h
  let e i := (x * inc (R := R) (cell i)) * (prj (R := R) (cell i) * f)
  have cross (i j : A) : (prj (R := R) (cell i) * f) * (x * inc (R := R) (cell j)) =
      (prj (R := R) (cell i) * inc (R := R) (cell j) : Matrix Unit Unit R) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc f, hf, Matrix.one_mul]
  have hh (i : A) : (prj (R := R) (cell i) * f) * (x * inc (R := R) (cell i)) = 1 := by rw [cross, prj_inc]
  have he : OrthogonalIdempotents e := by
    constructor
    · exact fun i => idem_of_split (hh i)
    · intro i j hij
      dsimp [e]
      have ha : Apart (cell i) (cell j) := fun _ _ => hij
      rw [Matrix.mul_assoc (x * _), ← Matrix.mul_assoc (prj (R := R) (cell i) * f), cross, ha.prj_inc,
        Matrix.zero_mul, Matrix.mul_zero]
  have hs : ∑ i, e i = x * f := by
    have heq (i) : e i = x * zone (R := R) (cell i) * f := by
      simp only [e, zone, Matrix.mul_assoc]
    simp only [heq, zone_cell, ← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.sum_single_one,
      Matrix.mul_one]
  have hh' (i) : pairing z (P.cpos (x * inc (R := R) (cell i))) = pairing (P.pos (e i)) z := by
    rw [P.cpos_split (hh i), pairing_comm]
  simp only [hh']
  rw [P.cpos_split hf, ← hs, pairing_comm z]
  exact P.pairing_orth_sum he z _

end SplitBook

end OAI.NumberTheory.Langlands
