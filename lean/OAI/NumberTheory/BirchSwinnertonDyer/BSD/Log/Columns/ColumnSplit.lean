module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnQuot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns

open _root_.CategoryTheory CategoryTheory Module Limits P4.Bead

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {C : Type*} [Category* C] [Preadditive C] [Linear K C] {S F D J : C}

/-- Conditions identifying a split summand with the subspace columns. -/
structure Split (B : Columns K V S D) (U : Submodule K V)
    (i : F ⟶ D) (j : J ⟶ D) (r : D ⟶ F) (p : D ⟶ J) : Prop extends Bipro i j r p where
  col (v : U) : B.col v ≫ p = 0
  row (u : Dual K V) (hu : ∀ v : U, u v = 0) : i ≫ B.row u = 0

namespace Split

attribute [reassoc] col row

variable {B : Columns K V S D} {U : Submodule K V}
  {i : F ⟶ D} {j : J ⟶ D} {r : D ⟶ F} {p : D ⟶ J}
  (h : B.Split U i j r p)

include h

@[reassoc] lemma col_r_i (v : U) : B.col v ≫ r ≫ i = B.col v := by
  conv_rhs => rw [← Category.comp_id (B.col _), ← h.sum]
  rw [Preadditive.comp_add, h.col_assoc, zero_comp, add_zero]

@[reassoc] lemma p_j_row (u : Dual K V) (hu : ∀ v : U, u v = 0) :
    p ≫ j ≫ B.row u = B.row u := by
  conv_rhs => rw [← Category.id_comp (B.row _), ← h.sum]
  rw [Preadditive.add_comp, Category.assoc, h.row u hu, comp_zero,
      zero_add, Category.assoc]


/-- Coordinates on the summand. -/
lemma exists_left [Module.Finite K U] :
    ∃ f : Columns K U S F, ∀ v : U, f.col v ≫ i = B.col v := by
  obtain ⟨s,hs⟩ := U.subtype.exists_leftInverse_of_injective (by simp)
  have hs' (v : U) : s v = v := LinearMap.congr_fun hs v
  refine ⟨⟨fun v => B.col v ≫ r, fun u => i ≫ B.row (u.comp s), ?_, ?_⟩,
    fun v => (Category.assoc ..).trans (h.col_r_i v)⟩
  · intro v u
    rw [Category.assoc, h.col_r_i_assoc, col_row, LinearMap.comp_apply, hs']
  · let b := finBasis K U
    refine ⟨_, inferInstance, b, ?_⟩
    have : Mono i := mono_of_mono_fac h.ir
    rw [← cancel_mono i, Preadditive.sum_comp, Category.id_comp]
    simp_rw [Category.assoc, h.col_r_i]
    apply B.row_ext
    intro u
    rw [Preadditive.sum_comp]
    simp only [Category.assoc, col_row, Linear.comp_smul, Category.comp_id]
    simp_rw [← Linear.comp_smul, ← row_smul, ← Preadditive.comp_sum, ← row_sum]
    rw [← sub_eq_zero, ← Preadditive.comp_sub]

    rw [← B.rowLinear_apply, ← B.rowLinear_apply u, ← map_sub]
    apply h.row
    intro v
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, hs', Basis.coord_apply, sub_eq_zero]
    conv_rhs => rw [← b.sum_repr v]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul, smul_eq_mul, mul_comm]

variable {T : Type*} [AddCommGroup T] [Module K T]

/-- Coordinates on the quotient. -/
lemma exists_right
    (q : V →ₗ[K] T) (hq : Function.Surjective q) (hk : q.ker = U) :
    ∃ g : Columns K T S J, ∀ v : V, B.col v ≫ p = g.col (q v) := by
  refine B.exists_quot q hq p j h.jp (fun v hv => ?_) (fun u => ?_)
  · have hv' : v ∈ U := by rwa [← hk, LinearMap.mem_ker]
    exact h.col ⟨_,hv'⟩
  · refine h.p_j_row _ (fun v => ?_)
    have hv : q v = 0 := LinearMap.mem_ker.mp (hk.symm ▸ v.property)
    simp [hv]

end Split
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
