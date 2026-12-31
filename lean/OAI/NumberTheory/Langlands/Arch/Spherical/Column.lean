module

public import OAI.NumberTheory.Langlands.Arch.Spherical.Iwasawa
public import OAI.NumberTheory.Langlands.MGL.Binary
import OAI.NumberTheory.Langlands.BlockSize

/-!
# Spherical weight bound for a column

Use an initial-rows minor determinant (including the last column
or not) to lower-bound each initial product of diagonal moduli.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Arch.Spherical

open MGL Blocks

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {n : ℕ}

def cut (i : Fin n) : Fin (i.val+1) → Fin (n+1) :=
  Fin.castLE (by omega)

/-- Partial diagonal product. -/
def initial (a : Fin (n+1) → Kˣ) (i : Fin n) :=
  ∏ j, uvol (a (cut i j))

lemma initial_pos (a : Fin (n+1) → Kˣ) (i : Fin n) : 0 < initial a i :=
  Finset.prod_pos fun _ _ => uvol_pos _

lemma prod_initial (a : Fin (n+1) → Kˣ) :
    (∏ i, initial a i)^2 = borelDelta a * (∏ j, uvol (a j))^n := by
  induction n with
  | zero => simp [borelDelta_succ, borelDelta_apply]
  | succ n ih =>
    let b i := a (Fin.castSucc i)
    rw [Fin.prod_univ_castSucc]
    change ((∏ i, initial b i) * (∏ i, uvol (b i))) ^ 2 = _
    rw [mul_pow, ih, borelDelta_succ a, Finset.prod_div_distrib,
        Fin.prod_univ_castSucc (fun j => uvol (a j))]
    simp only [b, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    have := uvol_pos (a (Fin.last _))
    field_simp
    ring

lemma minor (b : (ones (n+1)).lower K) (k : maxK (n+1) K)
    (i : Fin n) {f : Fin (i.val+1) → Fin (n+1)} (hf : Function.Injective f) :
    (modulus K ((b.val * k.val).val.submatrix (cut i) f).det : ℝ)
    ≤ initial (entries b) i := by
  have hc : Function.Injective (cut i) := Fin.castLE_injective _
  have lo := lower_iff.mp b.property
  have fact : (b.val * k.val).val.submatrix (cut i) f =
      b.val.val.submatrix (cut i) (cut i) * k.val.val.submatrix (cut i) f := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Units.val_mul]
    refine (Fintype.sum_of_injective _ hc _ _ ?_ (fun _ => rfl)).symm
    intro j hj
    rw [lo, zero_mul]
    by_contra! e
    exact hj ⟨⟨j.val,lt_of_le_of_lt e x.isLt⟩,Fin.ext rfl⟩
  have op : opSize (k.val.val.submatrix (cut i) f) ≤ 1 :=
    (opSize_submatrix_le _ hc hf).trans
      ((opSize_le_groupSize _).trans (groupSize_of_mem_maxK k.property).le)
  rw [fact, Matrix.det_mul, map_mul, NNReal.coe_mul]
  refine le_trans (mul_le_of_le_one_right (by positivity) ?_) ?_
  · rw [coe_modulus]
    apply pow_le_one₀ (norm_nonneg _)
    exact (det_le_opSize _).trans (pow_le_one₀ (opSize_nonneg _) op)
  · rw [Matrix.det_of_isLowerTriangular (b.val.val.submatrix (cut i) (cut i))
      (by intro x y h; exact lo h)]
    simp only [map_prod, Matrix.submatrix_apply, NNReal.coe_prod, initial, uvol_eq_modulus, entries_val]
    exact le_rfl

lemma column_initial (z : Fin n → K) (b : (ones (n+1)).lower K) (k : maxK (n+1) K)
    (h : column z = b.val * k.val) (i : Fin n) :
    max 1 (modulus K (z i) : ℝ) ≤ initial (entries b) i := by
  have c (x y) : (column z).val (cut i x) (cut i y) = if x = y then 1 else 0 := by
    let l : Fin (i.val+1) → Fin n := Fin.castLE i.isLt
    have inj : Function.Injective l := Fin.castLE_injective _
    change (column z).val (l x).castSucc (l y).castSucc = _
    simp only [column_apply_castSucc z (l x) (l y), Matrix.one_apply, inj.eq_iff]
  have aux (j : Fin (n+1)) (hj : i.castSucc ≤ j) :
      (modulus K ((column z).val i.castSucc j) : ℝ) ≤ initial (entries b) i := by
    let f (x) := if x = Fin.last _ then j else cut i x
    have hf : StrictMono f := by
      intro x y hxy
      have hx := hxy.trans_le (Fin.le_last _)
      dsimp [f]
      rw [ite_eq_right hx.ne]
      split
      · exact lt_of_lt_of_le hx hj
      · exact hxy
    have m := minor b k i hf.injective
    rw [← h, Matrix.det_of_isUpperTriangular] at m
    · rw [Fin.prod_univ_castSucc] at m
      simp [Matrix.submatrix_apply, f, c] at m
      exact m
    · intro x y hy
      change y < x at hy
      rw [Matrix.submatrix_apply, show f y = cut i y from ite_eq_right (hy.trans_le (Fin.le_last _)).ne,
        c, ite_eq_right hy.ne']
  exact max_le (by simpa using aux _ le_rfl) (by simpa using aux _ (Fin.le_last _))

lemma det_cost (b : MGL n K) (k : maxK n K) (h : b * k.val ∈ unip n K) :
    detNorm b = 1 := by
  have : detNorm (b * k.val) = 1 := by
    change uvol (det (b * k.val)) = 1
    rw [det_of_mem_unip h, map_one]
  rwa [map_mul, detNorm_of_mem_maxK k.property, mul_one] at this

lemma P_column (z : Fin n → K) :
    P (column z) ≤ ∏ i, (max 1 (modulus K (z i) : ℝ))⁻¹ := by
  obtain ⟨b,k,h⟩ := (ones (n+1)).iwasawa_lower (column z)
  have d : (∏ j, uvol (entries b j)) = 1 := by
    rw [← map_prod, ← det_entries]
    exact det_cost _ k (by rw [← h]; exact column_mem_unip _)
  have p := prod_initial (entries b)
  rw [d, one_pow, mul_one] at p
  rw [h, P_right, P_entries, ← p,
    Real.sqrt_sq (Finset.prod_pos (fun _ _ => initial_pos ..)).le,
    ← Finset.prod_inv_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ => (inv_pos.mpr (initial_pos ..)).le)
  exact fun i _ => inv_anti₀ (by positivity) (column_initial z b k h i)

lemma P_column_le (z : Fin n → K) : P (column z) ≤ 1 := by
  refine (P_column z).trans (Finset.prod_le_one₀ (fun _ _ => by positivity) ?_)
  exact fun _ _ => inv_le_one_of_one_le₀ (le_max_left _ _)

end OAI.NumberTheory.Langlands.Arch.Spherical
