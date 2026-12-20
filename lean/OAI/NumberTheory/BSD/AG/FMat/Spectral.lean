module

public import OAI.NumberTheory.BSD.AG.FMat.Order
public import OAI.NumberTheory.BSD.AG.FMat.Scope
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Rat.Star
import Mathlib.Analysis.Matrix.Order

/-!
# Consequences of finite-dimensional spectral theory for FMat
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.FMat

open scoped Classical ComplexOrder

variable {m n K : Type*} [RCLike K]
  {A B : FMat m m K} {s : Finset m}

open scoped MatrixOrder in
theorem order_antisymm (h : A ≤ B) (k : B ≤ A) : A = B :=
  mat_injective (le_antisymm (a := A.mat) (b := B.mat) h k)

@[implicit_reducible] def instPartialOrder : PartialOrder (FMat m m K) where
  le_antisymm _ _ := order_antisymm

scoped[ComplexOrder] attribute [instance] OAI.NumberTheory.BSD.FMat.instPartialOrder
open scoped ComplexOrder

/-! ## Gram decomposition -/

open scoped MatrixOrder in
theorem PSD.exists_sq (h : A.PSD) (hs : A.In s) :
    ∃ B : FMat m m K, B.In s ∧ B.PSD ∧ B * B = A := by
  let B := FMat.pad (CFC.sqrt (A.slice s s))
  refine ⟨B, .pad, .pad (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)), ?_⟩
  apply (In.pad.mul In.pad).ext_slice hs
  rw [In.pad.2.slice_mul, slice_pad]
  exact CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr h.slice)

theorem PSD.exists_gram (h : A.PSD) (hs : A.In s) :
    ∃ B : FMat m m K, B.In s ∧ B.adj * B = A := by
  obtain ⟨B, hb, hp, rfl⟩ := h.exists_sq hs
  exact ⟨B, hb, by rw [hp.adj_eq]⟩

theorem PSD.sum_outer (h : A.PSD) (hs : A.In s) :
    ∃ v : m → (m →₀ K), (∀ i, (v i).support ⊆ s) ∧
      A = ∑ i ∈ s, FMat.outer (v i) := by
  obtain ⟨B, hb, rfl⟩ := h.exists_gram hs
  exact ⟨B.rf, hb.2.support_rf, hb.1.adj_mul_self⟩

theorem instStarOrdered : StarOrderedRing (FMat m m K) := by
  refine StarOrderedRing.of_nonneg_iff' (fun h z => by gcongr) (fun A => ?_)
  constructor
  · intro h
    obtain ⟨B, _, e⟩ := (nonneg_iff.mp h).exists_gram A.in_scope
    exact ⟨B, e.symm⟩
  · rintro ⟨B, rfl⟩
    exact adj_mul_self_nonneg B

scoped[ComplexOrder] attribute [instance] OAI.NumberTheory.BSD.FMat.instStarOrdered
open scoped ComplexOrder

/-! ## Kernels and scopes -/

theorem quad_eq_zero_of_mulVec_eq_zero {x : m →₀ K} (hx : A.mulVec x = 0) :
    A.quad x = 0 := by
  rw [quad, FMat.mul_assoc, ← col_mulVec, hx]
  simp

theorem PSD.quad_eq_zero_iff (h : A.PSD) (x : m →₀ K) :
    A.quad x = 0 ↔ A.mulVec x = 0 := by
  refine ⟨fun he => ?_, quad_eq_zero_of_mulVec_eq_zero⟩
  obtain ⟨t, ht⟩ := A.exists_in
  let y : t → K := fun i => x i
  rw [ht.quad_eq_slice] at he
  have hz : (A.slice t t).mulVec y = 0 :=
    h.slice.dotProduct_mulVec_zero_iff.mp he
  ext i
  rw [Finsupp.zero_apply]
  by_cases hi : i ∈ t
  · rw [ht.2.mulVec_apply, ← Finset.sum_attach]
    exact congrFun hz ⟨i,hi⟩
  · exact Finsupp.notMem_support_iff.mp (fun e => hi (ht.1.support_mulVec x e))

theorem PSD.mulVec_eq_zero_of_le (h : A.PSD) (hle : A ≤ B)
    {x : m →₀ K} (hx : B.mulVec x = 0) : A.mulVec x = 0 :=
  (h.quad_eq_zero_iff x).mp <| le_antisymm
    ((quad_le_quad hle x).trans (quad_eq_zero_of_mulVec_eq_zero hx).le)
    (h.quad_nonneg x)

theorem PSD.col_zero (h : A.PSD) {i : m} (hi : A i i = 0) (j : m) : A j i = 0 := by
  have hx := (h.quad_eq_zero_iff (Finsupp.single i 1)).mp (by simp [hi])
  simpa using DFunLike.congr_fun hx j

theorem PSD.row_zero (h : A.PSD) {i : m} (hi : A i i = 0) (j : m) : A i j = 0 := by
  rw [← h.adj_eq, adj_apply, h.col_zero hi, star_zero]

theorem PSD.mem_scope_iff (h : A.PSD) (i : m) :
    i ∈ A.scope ↔ 0 < A i i := by
  rw [mem_scope, mem_rscope, mem_cscope]
  constructor
  · intro hi
    refine lt_of_le_of_ne (h.diag_nonneg i) (fun hz => ?_)
    rcases hi with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact hj (h.row_zero hz.symm j)
    · exact hj (h.col_zero hz.symm j)
  · exact fun hi => .inl ⟨i, hi.ne'⟩

theorem PSD.scope_subset (h : A.PSD) (hle : A ≤ B) :
    A.scope ⊆ B.scope := by
  have k := nonneg_iff.mp (h.nonneg.trans hle)
  exact fun i hi => (k.mem_scope_iff i).mpr
    (lt_of_lt_of_le ((h.mem_scope_iff i).mp hi) (diag_le_diag hle i))

theorem PSD.in_of_le (h : A.PSD) (hle : A ≤ B) (k : B.In s) : A.In s :=
  A.in_scope.mono ((h.scope_subset hle).trans k.scope_subset)

theorem PD.scope_eq (h : A.PD s) : A.scope = s :=
  h.supp.scope_subset.antisymm fun i hi => (h.psd.mem_scope_iff i).mpr (h.diag_pos hi)

/-! ## Trace and determinant -/

theorem PSD.trace_eq_zero_iff (h : A.PSD) : A.trace = 0 ↔ A = 0 := by
  obtain ⟨s, hs⟩ := A.exists_in
  rw [hs.trace_eq, h.slice.trace_eq_zero_iff]
  exact ⟨hs.ext_slice .zero, fun e => e ▸ rfl⟩

theorem PSD.trace_pos (h : A.PSD) (hne : A ≠ 0) : 0 < A.trace :=
  lt_of_le_of_ne h.trace_nonneg (Ne.symm (mt h.trace_eq_zero_iff.mp hne))

theorem PSD.det_nonneg (h : A.PSD) (s : Finset m) : 0 ≤ A.det s :=
  h.slice.det_nonneg

theorem PD.det_pos (h : A.PD s) : 0 < A.det s :=
  h.slice.det_pos

theorem PD.det_ne_zero (h : A.PD s) : A.det s ≠ 0 :=
  h.det_pos.ne'

theorem PSD.pd_iff (h : A.PSD) (hs : A.In s) :
    A.PD s ↔ A.det s ≠ 0 :=
  ⟨PD.det_ne_zero, fun hn => ⟨hs, h.slice.posDef_iff_det_ne_zero.mpr hn⟩⟩

theorem PD.inv (h : A.PD s) : (A.inv s).PD s :=
  PD.pad h.slice.inv

theorem PSD.inv (h : A.PSD) (s : Finset m) : (A.inv s).PSD :=
  PSD.pad h.slice.inv

end OAI.NumberTheory.BSD.FMat
