module

public import OAI.NumberTheory.Langlands.FiniteRS.Pivot
public import OAI.NumberTheory.Langlands.MGL.Swap
import OAI.NumberTheory.Langlands.MGL.BinaryLemmas
import OAI.NumberTheory.Langlands.MGL.BinaryTop

/-!
# Pivot matrix identities
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open MGL
open Matrix hiding mul_inv_rev
variable {K : Type} [CommRing K] {m d : ℕ}

/-- Standard upper-left embedding. -/
abbrev ul (d : ℕ) : MGL m K →* MGL (m+d) K :=
  embedUL (Nat.le_add_right m d)

/-- Change for writing dual integral as primal. -/
def flip (g : MGL m K) := long _ K * contragredient g

lemma flip_flip (g : MGL m K) : flip (flip g) = g := by
  rw [flip, flip, map_mul, contragredient_long, contragredient_contragredient,
    ← mul_assoc, long_mul_long, one_mul]

variable (g : MGL m K) (A : Matrix (Fin m) (Fin d) K)

lemma ul_eq : ul d g = block₂ m d rfl (g,1) := embedUL_eq_block₂ _ _ rfl


lemma pivot_eq : pivot g A = swap₂ m d rfl * ul d g * rad₂ m d rfl A := rfl

lemma pivot_mv (x : Fin m → K) (y : Fin d → K) :
    (pivot g A).val *ᵥ cat rfl x y =
      cat (Nat.add_comm d m) y (g.val *ᵥ (x + A *ᵥ y)) := by
  rw [pivot_eq, ul_eq]
  simp only [Units.val_mul, ← mulVec_mulVec, rad₂_mulVec_cat, block₂_mulVec_cat, Units.val_one,
    one_mulVec, swap₂_mulVec_cat]

lemma pivot_add (B : Matrix (Fin m) (Fin d) K) :
    pivot g (A+B) = pivot g A * rad₂ m d rfl B := by
  rw [pivot_eq, pivot_eq, rad₂_add, ← mul_assoc]

lemma pivot_left (h : MGL m K) :
    pivot (h*g) A = block₂ d m (Nat.add_comm d m) (1,h) * pivot g A := by
  rw [pivot_eq, map_mul, ← mul_assoc, ul_eq, swap₂_mul_block₂, mul_assoc, mul_assoc,
    ← mul_assoc (swap₂ ..)]; rfl

lemma pivot_ul (t : MGL m K) :
    pivot (g*t) A = pivot g (t.val * A) * ul d t := by
  apply ext_mulVec_cat (rfl (a := m+d))
  intro x y
  rw [ul_eq]
  simp only [Units.val_mul, ← mulVec_mulVec, block₂_mulVec_cat, Units.val_one, one_mulVec,
    pivot_mv, mulVec_add]


lemma pivot_tail (u : MGL d K) :
    pivot g A * block₂ m d rfl (1,u) =
      block₂ d m (Nat.add_comm d m) (u,1) * pivot g (A * u.val) := by
  apply ext_mulVec_cat (rfl (a := m+d))
  intro x y
  simp only [Units.val_mul, ← mulVec_mulVec, block₂_mulVec_cat, Units.val_one, one_mulVec,
    pivot_mv]

lemma pivot_flip :
    pivot (flip g) A =
      flip (ul d g) * (block₂ m d rfl (1, long d K) * rad₂ m d rfl A) := by
  rw [pivot_eq, swap₂, flip, ul_eq, flip, ul_eq, contragredient_block₂, ← mul_assoc,
    mul_assoc (long (m+d) K), ← map_mul, mul_assoc (long (m+d) K) _ ((block₂ ..) _),
    ← map_mul]
  simp only [Prod.mk_mul_mk, map_one, one_mul, mul_one, ← mul_assoc, long_mul_long]

lemma columnTest_d (hd : 0 < d) :
    columnTest g A = -(A *ᵥ fstVec d K) := ite_eq_right hd.ne'

lemma columnTest_add (B : Matrix (Fin m) (Fin d) K) :
    columnTest g (A+B) = columnTest g A - B *ᵥ fstVec d K := by
  cases d with
  | zero => rw [show B = 0 from Subsingleton.elim .., add_zero, zero_mulVec, sub_zero]
  | succ _ => rw [columnTest_d, columnTest_d, add_mulVec, neg_add, sub_eq_add_neg] <;> omega


lemma columnTest_ul (t : MGL m K) :
    columnTest g (t.val * A) = t.val *ᵥ columnTest (g*t) A := by
  unfold columnTest
  split
  · rw [mulVec_mulVec, ← Units.val_mul, mul_inv_rev, mul_inv_cancel_left]
  · rw [mulVec_neg, mulVec_mulVec]

variable (K) in
lemma fstVec_single (i : Fin m) (h : i.val = 0) : fstVec m K = Pi.single i 1 := by
  funext j
  simp only [fstVec, ← h, ← Fin.ext_iff, Pi.single_apply]

variable (K) in
lemma mulVec_fstVec {ι : Type} (A : Matrix ι (Fin m) K) (i : Fin m) (h : i.val = 0) (j : ι) :
    (A *ᵥ fstVec m K) j = A j i := by
  rw [fstVec_single K i h, mulVec_single_one]; rfl

lemma unip_fstVec {u : MGL m K} (hu : u ∈ unip m K) :
    u.val *ᵥ fstVec m K = fstVec m K := by
  funext i
  let j : Fin m := ⟨0, i.pos⟩
  rw [mulVec_fstVec K _ j rfl, mem_unip.mp hu (show j ≤ i from Nat.zero_le _),
    Matrix.one_apply, fstVec_single K j rfl, Pi.single_apply]

lemma columnTest_tail {u : MGL d K} (hu : u ∈ unip d K) :
    columnTest g (A * u.val) = columnTest g A := by
  unfold columnTest
  rw [← mulVec_mulVec, unip_fstVec hu]

lemma columnTest_left {u : MGL m K} (hu : u ∈ unip m K) :
    columnTest (u*g) A = columnTest g A := by
  unfold columnTest
  rw [mul_inv_rev, Units.val_mul, ← mulVec_mulVec, unip_fstVec ((unip m K).inv_mem hu)]


variable (K) in
lemma long_fstVec : (long m K).val *ᵥ fstVec m K = eLast m K := by
  funext i
  let j : Fin m := ⟨0, i.pos⟩
  have : i = j.rev ↔ i.val+1 = m := by rw [Fin.ext_iff, Fin.val_rev]; simp [j]; omega
  simp only [mulVec_fstVec K _ j rfl, long_apply, this, eLast]

lemma columnTest_flip (A : Matrix (Fin m) (Fin 0) K) :
    columnTest (flip g) A = lastRow g := by
  rw [columnTest, ite_eq_left rfl, flip, mul_inv_rev, inv_long, Units.val_mul, ← mulVec_mulVec,
    long_fstVec, ← map_inv, contragredient_apply, inv_inv, val_transpose, mulVec_transpose]
  rfl

lemma pivot_fstVec (hd : 0 < d) :
    ((pivot g A)⁻¹).val *ᵥ fstVec (m+d) K = cat rfl (columnTest g A) (fstVec d K) := by
  have h := pivot_mv g A (columnTest g A) (fstVec d K)
  rw [columnTest_d _ _ hd, neg_add_cancel, mulVec_zero] at h
  have : fstVec (m+d) K = cat (Nat.add_comm d m) (fstVec d K) 0 := by
    apply cat_ext (Nat.add_comm d m)
    · intro i; rw [cat_left]; rfl
    · intro i; rw [cat_right, fstVec, ite_eq_right]; exacts [rfl, by rw [val_catR]; omega]
  rw [this, ← h, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec,
    columnTest_d _ _ hd]


variable [TopologicalSpace K] [IsTopologicalRing K]

lemma continuous_flip : Continuous (flip (m := m) (K := K)) :=
  continuous_const.mul continuous_contragredient

lemma continuous_ul : Continuous (ul d (m := m) (K := K)) :=
  continuous_embedUL _

lemma continuous_pivot :
    Continuous (fun z : MGL m K × Matrix (Fin m) (Fin d) K => pivot z.1 z.2) :=
  (continuous_const.mul (continuous_ul.comp continuous_fst)).mul
    ((continuous_rad₂ _).comp continuous_snd)

lemma continuous_columnTest :
    Continuous (fun z : MGL m K × Matrix (Fin m) (Fin d) K => columnTest z.1 z.2) := by
  by_cases h : d = 0
  · simp only [columnTest, ite_eq_left h]; fun_prop
  · simp only [columnTest, ite_eq_right h]; fun_prop

end OAI.NumberTheory.Langlands.FiniteRS
