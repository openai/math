module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Linarith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import Mathlib.CategoryTheory.Linear.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter BSD.SharedCat
open scoped Topology

/-!
# Boolean lattice rank calculation

Stanley's up/down operator proof. We grow
the lattice one bit at a time. In the rank estimate
we'll use injectivity on the bottom half of the layers,
surjectivity on the top half.
-/

namespace BSD.P2.Ops.Curtain

open Matrix
open scoped Classical

structure Cube (k : ℕ) where
  I : Type
  [finite : Fintype I]
  wt : I → ℕ
  card : Fintype.card I = 2 ^ k
  layer (a) : (∑ i, if wt i = a then 1 else 0) = k.choose a
  U : Matrix I I ℚ
  step i j : U i j ≠ 0 → wt i = wt j + 1
  comm : Uᵀ * U - U * Uᵀ = diagonal (fun i => k - 2 * (wt i : ℚ))

attribute [instance] Cube.finite

namespace Cube

def start : Cube 0 where
  I := Unit
  wt _ := 0
  card := by simp
  layer := by intro a; cases a <;> simp
  U := 0
  step := by simp
  comm := by simp

variable {k : ℕ} (c : Cube k)

/-- Add one bit. The raising matrix becomes block triangular
with one new identity block. -/
def double : Cube (k + 1) where
  I := c.I ⊕ c.I
  wt := Sum.elim c.wt (fun i => c.wt i + 1)
  card := by simp [c.card, pow_succ, mul_two]
  layer := by
    intro a
    rw [Fintype.sum_sum_type]
    change ((∑ i, if c.wt i = a then 1 else 0) + ∑ i, if c.wt i + 1 = a then 1 else 0 : ℕ) = _
    rw [c.layer]
    cases a
    · simp
    · rw [Nat.choose_succ_succ]
      simp only [Nat.succ.injEq, c.layer]
      exact add_comm ..
  U := fromBlocks c.U 0 1 c.U
  step := by
    rintro (i|i) (j|j)
    · simpa using c.step i j
    · simp
    · simp [Matrix.one_apply]; rintro rfl; rfl
    · simpa using c.step i j
  comm := by
    rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    rw [sub_eq_iff_eq_add.mp c.comm]
    ext (i|i) (j|j)
      <;> simp [diagonal_apply, Matrix.one_apply]
      <;> split <;> ring
/-- Positivity from the commutator. -/
private lemma inject {I : Type} [Fintype I] (M : Matrix I I ℚ) (d : I → ℚ)
    (h : Mᵀ * M - M * Mᵀ = diagonal d) (v : I → ℚ)
    (supp : ∀ i, v i ≠ 0 → 0 < d i) (hv : M *ᵥ v = 0) : v = 0 := by
  have hl : v ⬝ᵥ (diagonal d *ᵥ v) ≤ 0 := by
    rw [← h, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, hv, mulVec_zero,
      dotProduct_zero, sub_nonpos, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have pos i (hi : v i ≠ 0) : 0 < v i * (diagonal d *ᵥ v) i := by
    rw [mulVec_diagonal, mul_left_comm]
    exact mul_pos (supp i hi) (mul_self_pos.mpr hi)
  funext i
  by_contra hi
  exact hl.not_gt (Finset.sum_pos' (fun j _ => by
    by_cases hj : v j = 0
    · rw [hj, zero_mul]
    · exact (pos j hj).le) ⟨i, Finset.mem_univ _, pos i hi⟩)

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

private lemma inject_on (M : Matrix c.I c.I ℚ) (d : c.I → ℚ)
    (h : Mᵀ * M - M * Mᵀ = diagonal d) (x : c.I → V)
    (supp : ∀ i, x i ≠ 0 → 0 < d i) (hx : ∀ i, ∑ j, M i j • x j = 0) (i : c.I) :
    x i = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro f
  refine congrFun (inject M d h (fun j => f (x j))
    (fun j hj => supp j (fun hj' => hj (by rw [hj', map_zero]))) ?_) i
  funext j
  simpa [mulVec, dotProduct] using congrArg f (hx j)

lemma low (x : c.I → V) (supp : ∀ i, x i ≠ 0 → 2 * c.wt i < k)
    (hx : ∀ i, ∑ j, c.U i j • x j = 0) (i : c.I) : x i = 0 :=
  c.inject_on _ _ c.comm x (fun j h => sub_pos.mpr (by exact_mod_cast supp j h)) hx i

lemma high (x : c.I → V) (supp : ∀ i, x i ≠ 0 → k < 2 * c.wt i)
    (hx : ∀ i, ∑ j, c.U j i • x j = 0) (i : c.I) : x i = 0 := by
  refine c.inject_on c.Uᵀ (fun i => -(k - 2 * (c.wt i : ℚ))) ?_ x (fun j h => neg_pos.mpr (sub_neg.mpr
    (by exact_mod_cast supp j h))) hx i
  rw [transpose_transpose, ← neg_sub, c.comm, ← diagonal_neg]

end Cube
end BSD.P2.Ops.Curtain

/-!
# The Boolean matrix acting on a sum

In a rational length category, the same full-rank results for the blocks
of the incidence matrix hold. Calculate kernel length by cutting at the
middle.
-/

namespace BSD.P2.Ops.Curtain

universe u

variable {C : Type u} [SmallCategory C] [Abelian C] [Length C]

open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {Y : C}

lemma orth_rank {I : Type} (a r : I → (Y ⟶ Y))
    (ha : ∀ i, a i ≫ r i = a i) (ha' : ∀ i, r i ≫ a i = a i)
    (ho : ∀ i j, i ≠ j → r i ≫ r j = 0)
    (s : Finset I) : rk (∑ i ∈ s, a i) = ∑ i ∈ s, rk (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]
    refine le_antisymm (rk_add_le ..) ?_
    let b := ∑ j ∈ s, a j
    have z : b ≫ r i = 0 := by
      unfold b
      rw [Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun j hj => by
        rw [← ha j, Category.assoc, ho _ _ (by rintro rfl; contradiction), comp_zero]
    have z' : r i ≫ b = 0 := by
      unfold b
      rw [Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun j hj => by
        rw [← ha' j, ← Category.assoc, ho _ _ (by rintro rfl; contradiction), zero_comp]
    have hb : (𝟙 Y - r i) ≫ (a i + b) = b := by
      simp [ha', z']
    rw [← size_inf_add_rk_comp (a i + b) (r i), Preadditive.add_comp, ha, z, add_zero,
      add_comm]
    refine add_le_add ?_ le_rfl
    rw [← size_imageSubobject]
    refine size_mono (le_inf ?_ (Subobject.image_le_kernel_iff.mpr z))
    simpa only [hb] using imageSubobject_comp_le (𝟙 Y - r i) (a i + b)

variable [Linear ℚ C] {k : ℕ} {c : Cube k}

/-- Coordinates in which an endomorphism is a given Boolean up operator. -/
structure Frame (c : Cube k) (u : Y ⟶ Y) where
  X : C
  ι : c.I → (X ⟶ Y)
  π : c.I → (Y ⟶ X)
  dual i j : ι i ≫ π j = if i = j then 𝟙 X else 0
  total : ∑ i, π i ≫ ι i = 𝟙 Y
  entry i j : ι j ≫ u ≫ π i = c.U i j • 𝟙 X

namespace Frame

variable {u : Y ⟶ Y} (f : Frame c u)

private def proj (s : Finset c.I) := ∑ i ∈ s, f.π i ≫ f.ι i

omit [Length C] in section

private lemma proj_π (s : Finset c.I) (i) :
    f.proj s ≫ f.π i = if i ∈ s then f.π i else 0 := by
  simp only [proj, Preadditive.sum_comp, Category.assoc, f.dual, CategoryTheory.comp_ite]
  simp

private lemma ι_proj (s : Finset c.I) (i) :
    f.ι i ≫ f.proj s = if i ∈ s then f.ι i else 0 := by
  simp only [proj, Preadditive.comp_sum, ← Category.assoc, f.dual, CategoryTheory.ite_comp]
  simp

include f

private lemma ext_left {Z : C} {a b : Y ⟶ Z} (h : ∀ i, f.ι i ≫ a = f.ι i ≫ b) :
    a = b := by
  rw [← Category.id_comp a, ← Category.id_comp b, ← f.total]
  simp_rw [Preadditive.sum_comp, Category.assoc, h]

private lemma ext_right {Z : C} {a b : Z ⟶ Y} (h : ∀ i, a ≫ f.π i = b ≫ f.π i) :
    a = b := by
  rw [← Category.comp_id a, ← Category.comp_id b, ← f.total]
  simp_rw [Preadditive.comp_sum, ← Category.assoc, h]

end

private lemma proj_rank (s : Finset c.I) :
    rk (f.proj s) = s.card * len f.X := by
  have dual (i) : f.ι i ≫ f.π i = 𝟙 _ := by simp [f.dual]
  have idem (i) : (f.π i ≫ f.ι i) ≫ f.π i ≫ f.ι i = f.π i ≫ f.ι i := by
    rw [Category.assoc, ← Category.assoc (f.ι i), dual, Category.id_comp]
  rw [proj, orth_rank _ _ idem idem]
  · have r (i) : rk (f.π i ≫ f.ι i) = len f.X := by
      rw [← rk_id]
      apply le_antisymm
      · rw [rk_id]
        exact (rk_comp_le_left ..).trans (rk_le_len_target _)
      · have h := rk_comp_le_left (f.ι i ≫ f.π i ≫ f.ι i) (f.π i)
        refine le_trans ?_ (h.trans (rk_comp_le_right ..))
        rw [← Category.assoc (f.ι i), dual, Category.id_comp, dual]
    simp [r]
  · intro i j h
    rw [Category.assoc, ← Category.assoc (f.ι i), f.dual, _root_.ite_eq_right h, zero_comp, comp_zero]

private def lo (c : Cube k) := Finset.univ.filter (c.wt · < k / 2)
private def hi (c : Cube k) := Finset.univ.filter (k / 2 < c.wt ·)

local notation "p" => f.proj (lo c)
local notation "q" => f.proj (hi c)

private lemma rank_low : rk (p ≫ u) = rk p := by
  refine le_antisymm (rk_comp_le_left ..) ?_
  let K := kernelSubobject (p ≫ u)
  have hK : K ≤ kernelSubobject p := by
    let g := K.arrow ≫ p
    have h : g ≫ u = 0 := by
      rw [Category.assoc]
      exact Subobject.le_kernel_iff.mp (le_refl K)
    refine Subobject.le_kernel_iff.mpr (f.ext_right fun i => ?_)
    rw [zero_comp]
    refine c.low (fun j => g ≫ f.π j) ?_ ?_ i
    · intro j hj
      unfold g at hj
      rw [Category.assoc, f.proj_π] at hj
      by_cases hj' : j ∈ lo c
      · have := (Finset.mem_filter.mp hj').2
        omega
      · rw [_root_.ite_eq_right hj', comp_zero] at hj
        contradiction
    · intro j
      have : g ≫ 𝟙 Y ≫ u ≫ f.π j = 0 := by
        rw [Category.id_comp, ← Category.assoc, h, zero_comp]
      rw [← f.total, Preadditive.sum_comp, Preadditive.comp_sum] at this
      simpa only [Category.assoc, f.entry, Linear.comp_smul, Category.comp_id] using this
  have hs := size_mono hK
  unfold K at hs
  rw [size_kernelSubobject, size_kernelSubobject] at hs
  linarith [len_kernel_add_rk p, len_kernel_add_rk (p ≫ u)]

private lemma rank_high : rk (u ≫ q) = rk q := by
  refine le_antisymm (rk_comp_le_right ..) ?_
  rw [← size_imageSubobject, ← size_imageSubobject]
  apply size_mono
  let I := imageSubobject (u ≫ q)
  let g := q ≫ I.proj
  have h : u ≫ g = 0 := by
    rw [← Category.assoc, ← Subobject.image_le_kernel_iff, Subobject.kernel_proj]
  change _ ≤ I
  rw [← I.kernel_proj, Subobject.image_le_kernel_iff]
  refine f.ext_left fun i => ?_
  rw [comp_zero]
  refine c.high (fun j => f.ι j ≫ g) ?_ ?_ i
  · intro j hj
    unfold g at hj
    rw [← Category.assoc, f.ι_proj] at hj
    by_cases hj' : j ∈ hi c
    · have := (Finset.mem_filter.mp hj').2
      omega
    · rw [_root_.ite_eq_right hj', zero_comp] at hj
      contradiction
  · intro j
    have : ((f.ι j ≫ u) ≫ 𝟙 Y) ≫ g = 0 := by
      rw [Category.comp_id, Category.assoc, h, comp_zero]
    rw [← f.total, Preadditive.comp_sum, Preadditive.sum_comp] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [← Category.assoc _ (f.π _), Category.assoc (f.ι j), f.entry]
    rw [Linear.smul_comp, Category.id_comp, Linear.smul_comp]

private lemma rank_split : rk u = rk p + rk q := by
  have split : u = p ≫ u + u ≫ q := by
    refine f.ext_right fun i => f.ext_left fun j => ?_
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, Preadditive.comp_add,
      ← Category.assoc _ p, f.ι_proj, f.proj_π]
    by_cases h : c.U i j = 0
    · split_ifs <;> simp [f.entry, h]
    · have e : j ∈ lo c ↔ i ∉ hi c := by
        simp [lo, hi, c.step i j h]
      by_cases hi' : i ∈ hi c <;> simp [e, hi']
  have z : (p ≫ u) ≫ q = 0 := by
    have idem : q ≫ q = q :=
      f.ext_right fun i => by
        rw [Category.assoc, f.proj_π]
        split
        · rw [f.proj_π, _root_.ite_eq_left (by assumption)]
        · rw [comp_zero]
    have h : u ≫ q = (p ≫ u + u ≫ q) ≫ q := congrArg (· ≫ q) split
    rw [Preadditive.add_comp, Category.assoc u, idem] at h
    exact add_right_cancel (h.symm.trans (zero_add _).symm)
  rw [← f.rank_low, ← f.rank_high]
  apply le_antisymm
  · exact le_trans (congrArg rk split).le (rk_add_le ..)
  · rw [← size_inf_add_rk_comp u q]
    gcongr
    rw [← size_imageSubobject]
    exact size_mono (le_inf (imageSubobject_comp_le ..) (Subobject.image_le_kernel_iff.mpr z))

include f

/-- Kernel length as a multiple of total length: the central layer fraction. -/
theorem nullity :
    len (kernel u) = len Y * (k.choose (k / 2) / 2 ^ k) := by
  have cards : (lo c).card + (hi c).card + k.choose (k / 2) = 2 ^ k := by
    rw [lo, hi, ← c.layer, ← c.card,
      Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl (g := fun _ => 1) (fun i _ => by
      split_ifs <;> omega)) (by simp)
  have total := f.proj_rank Finset.univ
  rw [proj, f.total, rk_id, Finset.card_univ, c.card, Nat.cast_pow, Nat.cast_ofNat] at total
  rw [eq_sub_iff_add_eq.mpr (len_kernel_add_rk u), total, f.rank_split,
    f.proj_rank, f.proj_rank, mul_comm (2 ^ k), mul_assoc, mul_div_cancel₀ _ (by positivity)]
  have h := congrArg (Nat.cast (R := ℝ)) cards
  push_cast at h
  rw [← h]
  ring

end Frame
end BSD.P2.Ops.Curtain

end OAI.NumberTheory.BirchSwinnertonDyer
