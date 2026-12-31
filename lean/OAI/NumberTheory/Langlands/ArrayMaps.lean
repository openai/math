module

public import OAI.NumberTheory.Langlands.ArrayBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.CutsModel

/-!
# Array maps

A predicate here is a priori only a subgroup in a rational vector space. In
a ranked PP it is automatically a rational subspace, by finite length applied
to multiplication by a denominator. We deduce how Kronecker maps act on
cylinders and rectangles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open ArithmeticIntersections.Packet Mat
open scoped Ac

variable {a b c d : Mat}

namespace ArithmeticIntersections.Packet.Mat

def scalarIso (a : Mat) (q : ℚ) (hq : q ≠ 0) : IsoA a a where
  hom := scalar a q
  inv := scalar a q⁻¹
  hom_inv := by rw [← scalar_mul, inv_mul_cancel₀ hq, scalar_one]
  inv_hom := by rw [← scalar_mul, mul_inv_cancel₀ hq, scalar_one]

end ArithmeticIntersections.Packet.Mat

namespace RankPP

variable {G : Type} [AddCommGroup G] [PartialOrder G] (S : RankPP Mat G)

private theorem fixed (p : S.pred a) (q : ℚ) (hq : q ≠ 0)
    (h : S.map (scalar a q) p ≤ p) : S.map (scalar a q) p = p := by
  by_contra ne
  have l := S.len.add (scalarIso a q hq).hom p
  simp at l
  exact (S.strict (lt_of_le_of_ne h ne)).ne l.symm


theorem map_scalar_le (q : ℚ) (p : S.pred a) : S.map (scalar a q) p ≤ p := by
  have hn (n : ℕ) : S.map (scalar a n) p ≤ p := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, scalar_add, scalar_one]
      exact (S.map_add_le ..).trans (sup_le ih (by simp))
  have hi (n : ℤ) : S.map (scalar a n) p ≤ p := by
    cases n with
    | ofNat n => simpa using hn n
    | negSucc n =>
      have neg (r : ℚ) : scalar a (-r) = -(scalar a r) :=
        eq_neg_of_add_eq_zero_left (by rw [← scalar_add]; simp)
      rw [Int.cast_negSucc, neg, S.map_neg]
      simpa using hn (n+1)
  have h := hi q.num
  rw [← Rat.mul_den_eq_num q, scalar_mul, S.map_seq, fixed _ p _ _ (hn q.den)] at h
  · exact h
  · exact_mod_cast q.den_ne_zero

theorem map_scalar (q : ℚ) (hq : q ≠ 0) (p : S.pred a) : S.map (scalar a q) p = p :=
  fixed _ p q hq (S.map_scalar_le q p)

theorem pre_scalar (q : ℚ) (hq : q ≠ 0) (p : S.pred a) : S.pre (scalar a q) p = p :=
  (S.map_inv (scalarIso a q hq) p).symm.trans (S.map_scalar q⁻¹ (inv_ne_zero hq) p)


theorem _root_.OAI.NumberTheory.Langlands.RawPP.Model.mem_smul_rat {S : RankPP Mat G} (M : S.Model)
    (q : ℚ) {p : S.pred a} {x} (hx : M.mem p x) : M.mem p (q • x) :=
  M.mono (S.map_scalar_le q p) ((M.mem_map ..).mpr ⟨x,hx,rfl⟩)

variable (f : Mor a c) (g : Mor b d) (p : S.pred a) (q : S.pred b)

theorem map_cols_le :
    S.map (kron f g) (S.cols b p) ≤ S.cols d (S.map f p) := by
  rw [S.le_cols]; intro j
  rw [← S.map_seq, kron_col]
  apply S.map_finset_sum_le
  intro k _
  rw [S.map_seq, S.map_seq, S.map_col_cols]
  exact S.map_scalar_le ..

theorem map_rows_le :
    S.map (kron f g) (S.rows a q) ≤ S.rows c (S.map g q) := by
  rw [S.le_rows]; intro i
  rw [← S.map_seq, kron_row]
  apply S.map_finset_sum_le
  intro k _
  rw [S.map_seq, S.map_seq, S.map_row_rows]
  exact S.map_scalar_le ..

theorem map_rect_le :
    S.map (kron f g) (S.rect p q) ≤ S.rect (S.map f p) (S.map g q) := by
  unfold RawPP.rect
  exact le_inf ((S.map_mono _ inf_le_left).trans (S.map_cols_le ..))
    ((S.map_mono _ inf_le_right).trans (S.map_rows_le ..))


theorem map_corect_le :
    S.map (kron f g) (S.corect p q) ≤ S.corect (S.map f p) (S.map g q) := by
  rw [RawPP.corect, S.map_sup, RawPP.corect]
  exact sup_le_sup (S.map_cols_le ..) (S.map_rows_le ..)

theorem le_pre_rect (r : S.pred c) (s : S.pred d) :
    S.rect (S.pre f r) (S.pre g s) ≤ S.pre (kron f g) (S.rect r s) :=
  S.map_le_iff.mp ((S.map_rect_le ..).trans (S.rect_mono (S.map_le_iff.mpr le_rfl)
    (S.map_le_iff.mpr le_rfl)))

theorem le_pre_corect (r : S.pred c) (s : S.pred d) :
    S.corect (S.pre f r) (S.pre g s) ≤ S.pre (kron f g) (S.corect r s) :=
  S.map_le_iff.mp ((S.map_corect_le ..).trans (S.corect_mono (S.map_le_iff.mpr le_rfl)
    (S.map_le_iff.mpr le_rfl)))


theorem rect_pre_left (r : S.pred c) :
    S.rect (S.pre f r) q = S.pre (kron f (aid b)) (S.rect r q) ⊓ S.rows a q := by
  apply le_antisymm
  · have e := S.le_pre_rect f (aid b) r q
    rw [S.pre_aid] at e
    exact le_inf e inf_le_right
  · unfold RawPP.rect; rw [← S.pre_cols]
    exact inf_le_inf (S.pre_mono _ inf_le_left) le_rfl

theorem rect_pre_right (s : S.pred d) :
    S.rect p (S.pre g s) = S.cols b p ⊓ S.pre (kron (aid a) g) (S.rect p s) := by
  apply le_antisymm
  · have e := S.le_pre_rect (aid a) g p s
    rw [S.pre_aid] at e
    exact le_inf inf_le_left e
  · unfold RawPP.rect; rw [← S.pre_rows]
    exact inf_le_inf le_rfl (S.pre_mono _ inf_le_right)


theorem corect_map_left :
    S.corect (S.map f p) q = S.map (kron f (aid b)) (S.corect p q) ⊔ S.rows c q := by
  apply le_antisymm
  · unfold RawPP.corect; rw [← S.map_cols]
    exact sup_le_sup (S.map_mono _ le_sup_left) le_rfl
  · have e := S.map_corect_le f (aid b) p q
    rw [S.map_aid] at e
    exact sup_le e le_sup_right

theorem corect_map_right :
    S.corect p (S.map g q) = S.cols d p ⊔ S.map (kron (aid a) g) (S.corect p q) := by
  apply le_antisymm
  · unfold RawPP.corect; rw [← S.map_rows]
    exact sup_le_sup le_rfl (S.map_mono _ le_sup_right)
  · have e := S.map_corect_le (aid a) g p q
    rw [S.map_aid] at e
    exact sup_le le_sup_left e

end RankPP
end OAI.NumberTheory.Langlands
