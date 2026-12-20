module
public import OAI.NumberTheory.BSD.C10.Pair.Attach
public import OAI.NumberTheory.BSD.C10.Pair.Design
public import OAI.NumberTheory.BSD.C10.Query.Matrix
import OAI.NumberTheory.BSD.C09.Quaternion.Schur

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Pair
open QHerm Function C09
open scoped Quaternion Matrix

namespace Attach

variable (g h : OrdGroup) {C : Cfg}

def remainder (Y : QHerm g.supp) : QHerm g.I :=
  diagonal g.diag - Y.cong (ask g)ᴴ

def coupling (Y : Matrix g.supp h.supp ℍ) : Matrix g.I h.I ℍ :=
  -((ask g)ᴴ * Y * ask h)

/-- Reindexing ordinary residual entries. -/
def index {u : Pack palette} {α : Type} (e : α ≃ u.Vert) : α ↪ u.Row :=
  e.toEmbedding.trans .inl

@[implicit_reducible] def both := (pack g).add (pack h)

@[implicit_reducible] def joint (i : g.supp ↪ C.A) (j : h.supp ↪ C.A) :
    Face C (add h (add g C i) j) (both g h) := (via g i).trans (via h (C := add g C i) j)

def bothVert : (g.I ⊕ h.I) ≃ (both g h).Vert where
  toFun
    | .inl i => ⟨.inl (), i⟩
    | .inr j => ⟨.inr (), j⟩
  invFun
    | ⟨.inl (), i⟩ => .inl i
    | ⟨.inr (), j⟩ => .inr j
  left_inv v := by cases v <;> rfl
  right_inv := by rintro ⟨(_|_), _⟩ <;> rfl

theorem bothVert_inl (i) : bothVert g h (.inl i) =
    ((pack g).inl (pack h)).vert (vert g i) := rfl

theorem bothVert_inr (j) : bothVert g h (.inr j) =
    ((pack g).inr (pack h)).vert (vert h j) := rfl

theorem bothBg : (both g h).bg.sub (bothVert g h) = g.bg.join h.bg := by
  ext (i|i) (j|j)
  · exact (both g h).bg_same (.inl ()) i j
  · exact (both g h).bg_diff (by intro H; cases H)
  · exact (both g h).bg_diff (by intro H; cases H)
  · exact (both g h).bg_same (.inr ()) i j

variable (i : g.supp ↪ C.A) (j : h.supp ↪ C.A)

theorem joint_queries :
    (joint g h i j).queries.submatrix id (index (bothVert g h)) =
      Matrix.fromCols (qpush i * ask g) (qpush j * ask h) := by
  rw [← queries, ← queries (C := add g C i)]
  have c := (via g i).composite_trans (via h (C := add g C i) j)
  ext s (v|v) : 1
  · exact congrArg (fun M => M s (.inl (vert g v))) c.queries_left
  · exact congrArg (fun M => M s (.inl (vert h v))) c.queries_right

private theorem block_val {I A B K L : Type} [Fintype I] [Fintype A] [Fintype B]
    (Y : QHerm I) (i : A → I) (j : B → I) (U : Matrix A K ℍ) (V : Matrix B L ℍ) :
    (qpush i * U)ᴴ * Y.m * (qpush j * V) = Uᴴ * Y.off i j * V := by
  rw [Matrix.conjTranspose_mul, off, submatrix_eq_qpush]
  simp only [Matrix.mul_assoc]

private theorem block_cost (Y : QHerm C.A) :
    Y.cong (Matrix.fromCols (qpush i * ask g) (qpush j * ask h))ᴴ =
      block ((Y.submatrix i).cong (ask g)ᴴ) ((ask g)ᴴ * Y.off i j * ask h)
        ((Y.submatrix j).cong (ask h)ᴴ) := by
  apply QHerm.ext
  simp only [cong_m, Matrix.conjTranspose_conjTranspose, block_m]
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul,
    Matrix.fromRows_mul_fromCols]
  simp only [block_val]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    off_conjTranspose, Matrix.mul_assoc]
  rfl

theorem joint_res (Y : QHerm C.A) :
    ((joint g h i j).res Y).submatrix (index (bothVert g h)) =
      block (remainder g (Y.submatrix i)) (coupling g h (Y.off i j))
        (remainder h (Y.submatrix j)) := by
  rw [Face.res_submatrix, joint_queries, block_cost, show
    (both g h).diag ∘ index (bothVert g h) = Sum.elim g.diag h.diag by
      funext v; cases v <;> rfl, ← block_diagonal, ← block_sub, zero_sub]
  rfl

theorem via_res (Y : QHerm C.A) :
    ((via g i).res Y).submatrix (index (vert g)) =
      remainder g (Y.submatrix i) := by
  rw [Face.res_submatrix,
    show (via g i).queries.submatrix id (index (vert g)) = _ from queries g i]
  unfold remainder
  refine congrArg (_ - ·) ?_
  apply QHerm.ext
  simp only [cong_m, Matrix.conjTranspose_conjTranspose, block_val]
  rfl

end Attach

open Attach

abbrev query := Shot.unit.ord

theorem ask_query (d : ℝ) : ask (query d) = (1 : Matrix Unit Unit ℍ) := rfl

theorem remainder_query {d : ℝ} (hd : 0 < d) (Y : QHerm Unit) :
    remainder (query d) Y = scalar d - Y := by
  have h : (query d).diag = fun _ => d := funext (Shot.unit.ord_diag hd)
  rw [remainder, ask_query, Matrix.conjTranspose_one, cong_one, h, scalar_eq_diagonal]
  rfl

variable (N : Numerics) (n : ℕ)

theorem ask_merged : ask (merged N n) = (asks N)ᴴ := rfl

theorem remainder_merged (U : QHerm Bool) :
    remainder (merged N n) U = diagram N U := by
  rw [remainder, ask_merged, Matrix.conjTranspose_conjTranspose]
  rfl

theorem coupling_merged {J : Type} (Y : QHerm J) (l : Bool → J) (q : Unit → J) (d : ℝ) :
    coupling (query d) (merged N n) (Y.off q l) = -(asks N * Y.off l q)ᴴ := by
  rw [coupling, ask_query, ask_merged, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.conjTranspose_mul, off_conjTranspose]

end OAI.NumberTheory.BSD.C10.Pair
