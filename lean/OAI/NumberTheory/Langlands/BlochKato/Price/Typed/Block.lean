module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Typed.Defs
public import OAI.NumberTheory.Langlands.BlochKato.Price.Room

/-!
# Frame blocks on typed coupons

Single primitive for reading any array with additional legs allocated
at positions. In particular, each term in a pencil evaluation or a tag
of a sum is the stable coupon of the corresponding typed block.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Typed
open Filter
open scoped Classical

variable {O I K : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}

section

variable {D : Draft O} (F : Frame D)

private def matrix (N : ℕ) := ∑ j ∈ Finset.range N, F.c j * F.r j

private lemma matrix_mul (N j : ℕ) :
    matrix F N * F.c j = if j < N then F.c j else 0 := by
  simp [matrix, Finset.sum_mul, mul_assoc, F.rc, F.ce]

private lemma mul_matrix (N j : ℕ) :
    F.r j * matrix F N = if j < N then F.r j else 0 := by
  simp [matrix, Finset.mul_sum, ← mul_assoc, F.rc, F.er]

private lemma matrix_obj (N : ℕ) : D.Obj (matrix F N) := by
  induction N with
  | zero => simpa [matrix] using D.obj_zero
  | succ N ih =>
    rw [matrix, Finset.sum_range_succ]
    change D.Obj (matrix F N + _)
    refine D.obj_add ih (F.cr N) ?_ ?_
    · simp [← mul_assoc, matrix_mul]
    · simp [mul_assoc, mul_matrix]

end

/-- Blocks in array leg conventions.

Choose a format `B` of sums of units of the prescribed sizes, displayed
with the frame's inclusions and projections. The first clauses give the
support identities; together with `Frame.ce, er, rc` these are exactly
corner biproduct diagrams.

For a tuple of block indices `m`, the corresponding format arrow from the
unit sends the unit coupon to the mark. Tensored up, it sends a coupon (on
`1 * X`, by multiplying the given coupon by unit) into the corresponding
block; the final equality computes this as a label.
-/
theorem Fits.blocks (C : Pre O K s) {T : Panel K C.S}
    (F : Fits C.toBase T) (N : s → ℕ) (one : ∀ᶠ i in cofinite, N i = 1) :
    ∃ B : Fmt C.S,
      (∀ i, B i = ∑ j ∈ Finset.range (N i), (C.frame i).c j * (C.frame i).r j) ∧
      (∀ i, ∀ j < N i,
        B i * (C.frame i).c j = (C.frame i).c j ∧
        (C.frame i).r j * B i = (C.frame i).r j) ∧
      ∀ m : Mark I, (∀ i : s, m i < N i) →
      ∃ c : Mor 1 B,
        (∀ i, c i = (C.frame i).c (m i)) ∧
        F.ink (T.map c T.u) = C.mark m ∧
        ∀ X (x : T.T X),
          F.ink (T.map (c.tensor (.id X)) (T.t T.u x)) = C.label m (F.ink x) := by
  let B : Fmt C.S := {
    val i := matrix (C.frame i) (N i)
    obj i := matrix_obj _ _
    fin := by
      filter_upwards [one] with i hi
      simpa [hi, matrix, (C.frame i).c0, (C.frame i).r0]
        using (C.S i).idem (C.S i).obj_e }
  refine ⟨B, fun _ => rfl, fun i j lt => ?_, ?_⟩
  · simp [B, matrix_mul, mul_matrix, lt]
  intro m ok
  let c : Mor 1 B := {
    val i := (C.frame i).c (m i)
    l i := by simp [B, matrix_mul, ok i]
    r i := (C.frame i).ce _
    fin := by
      filter_upwards [one] with i hi
      have z : m i = 0 := by simpa [hi] using ok i
      rw [z, (C.frame i).c0] }
  have u : F.ink (T.map c T.u) = C.mark m := by
    rw [Pre.mark, F.action c (m.support.subtype (· ∈ s)), F.u]
    intro i hi
    have z : m i = 0 := by simpa using hi
    simp [c, z, (C.frame i).c0]
  refine ⟨c, fun _ => rfl, u, fun X x => ?_⟩
  rw [T.nat, T.map_id, F.t, u]
  rfl

end Typed
end OAI.NumberTheory.Langlands.BlochKato.Price
