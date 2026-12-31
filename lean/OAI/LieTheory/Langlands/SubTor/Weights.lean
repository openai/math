module

public import OAI.LieTheory.Langlands.SubTor.WeightSpace
public import OAI.LieTheory.Langlands.SubTor.Evaluation
public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.URep.URepBasic
import Mathlib.Algebra.DirectSum.LinearMap

/-!
# Weight multisets, character expansion and operations
-/

@[expose] public section

noncomputable section

open Function Module
open scoped RealInnerProductSpace
open Complex (I)
open Classical

namespace OAI.LieTheory.Langlands.SubTor

open NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] (T : SubTor G)

variable [IsCompactLie G] [TorusTheory.For G]
  (x y : URep.Class G)

lemma finite_weightSpace {X : FRep ℂ G} (h : X.UNITARY) :
    {m | T.weightSpace X m ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep (T.independent_weightSpace h)

lemma count_weights (m : T.h) :
    (T.weights x).count m = finrank ℂ (T.weightSpace x.rep m) := by
  let f := fun n ↦ finrank ℂ (T.weightSpace x.rep n)
  have hf : (support f).Finite := by
    refine (T.finite_weightSpace x.urep.rep_UNITARY).subset ?_
    exact fun n hn ↦ mt Submodule.finrank_eq_zero.mpr hn
  have hex : ∃ s : Multiset T.h, ∀ n, s.count n = f n :=
    ⟨Finsupp.toMultiset (.ofSupportFinite f hf), fun n ↦ Finsupp.count_toMultiset _ _⟩
  exact Classical.epsilon_spec hex m

lemma mem_weights {m : T.h} :
    m ∈ T.weights x ↔ T.weightSpace x.rep m ≠ ⊥ := by
  rw [← Multiset.count_pos, T.count_weights, Nat.pos_iff_ne_zero,
    Ne, Submodule.finrank_eq_zero]

lemma mem_X_of_mem_weights {m : T.h} (hm : m ∈ T.weights x) : m ∈ T.X :=
  T.mem_X_of_weightSpace_ne_bot _ ((T.mem_weights x).mp hm)

lemma count_weights_ucl {X : FRep ℂ G} (h : X.UNITARY) (m : T.h) :
    (T.weights (X.ucl h)).count m = finrank ℂ (T.weightSpace X m) := by
  rw [T.count_weights, T.finrank_weightSpace_eq (X.ucl_iso h)]

lemma count_weights_cl (X : URep G) (m : T.h) :
    (T.weights X.cl).count m = finrank ℂ (T.weightSpace X.rep m) :=
  T.count_weights_ucl X.rep_UNITARY m

lemma mem_weights_ucl {X : FRep ℂ G} (h : X.UNITARY) {m : T.h} :
    m ∈ T.weights (X.ucl h) ↔ T.weightSpace X m ≠ ⊥ := by
  rw [← Multiset.count_pos, T.count_weights_ucl, Nat.pos_iff_ne_zero,
    Ne, Submodule.finrank_eq_zero]

lemma mem_weights_cl (X : URep G) {m : T.h} :
    m ∈ T.weights X.cl ↔ T.weightSpace X.rep m ≠ ⊥ :=
  T.mem_weights_ucl X.rep_UNITARY

lemma char_weights (t : T.S) :
    x.char t.val = ((T.weights x).map fun m ↦ T.char m t).sum := by
  have hi : DirectSum.IsInternal (T.weightSpace x.rep) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (T.independent_weightSpace_urep x.urep) (T.iSup_weightSpace_urep x.urep)
  have hf := T.finite_weightSpace x.urep.rep_UNITARY
  have ht : (T.weights x).toFinset = hf.toFinset := by
    ext m; rw [Multiset.mem_toFinset, T.mem_weights, Set.Finite.mem_toFinset]; rfl
  have hchar : x.char = x.rep.char := x.urep.char_rep.symm
  rw [hchar, FRep.char, Finset.sum_multiset_map_count, ht]
  refine (LinearMap.trace_eq_sum_trace_restrict' hi hf (T.mapsTo_weightSpace x.rep · t)).trans ?_
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have he : (x.rep.ρ t.val).restrict (T.mapsTo_weightSpace x.rep m t) =
      T.char m t • LinearMap.id :=
    LinearMap.ext fun v ↦ Subtype.ext (T.ρ_of_mem_weightSpace x.rep v.property t)
  rw [he, map_smul, LinearMap.trace_id, T.count_weights,
    smul_eq_mul, nsmul_eq_mul, mul_comm]

@[simp]
lemma card_weights : (T.weights x).card = x.dim := by
  have h := T.char_weights x 1
  rw [Subgroup.coe_one, x.char_one_group] at h
  simpa using h.symm

lemma char_exp_weights (z : T.h) :
    x.char (T.exp z).val = ((T.weights x).map fun m ↦ Complex.exp (⟪m, z⟫ * I)).sum := by
  rw [T.char_weights]
  congr 1
  exact Multiset.map_congr rfl fun m hm ↦ T.char_exp (T.mem_X_of_mem_weights x hm) z

@[simp]
lemma eval_formalChar (z : T.h) : T.eval z (T.formalChar x) = x.char (T.exp z).val := by
  simp [formalChar, map_multiset_sum, char_exp_weights]

lemma weights_eq_of_char_exp (s : Multiset T.h)
    (h : ∀ z, x.char (T.exp z).val = (s.map fun m ↦ Complex.exp (⟪m, z⟫ * I)).sum) :
    T.weights x = s :=
  T.multiset_ext fun z ↦ (T.char_exp_weights x z).symm.trans (h z)

lemma weights_eq_iff : T.weights x = T.weights y ↔
    ∀ t : T.S, x.char t.val = y.char t.val :=
  ⟨fun h t ↦ by rw [T.char_weights, h, ← T.char_weights],
   fun h ↦ T.weights_eq_of_char_exp _ _ fun z ↦ (h _).trans (T.char_exp_weights y z)⟩

lemma formalChar_eq_iff :
    T.formalChar x = T.formalChar y ↔ T.weights x = T.weights y := by
  constructor
  · intro h
    rw [T.weights_eq_iff]
    intro t
    obtain ⟨z, rfl⟩ := T.exp_surjective t
    rw [← T.eval_formalChar, h, T.eval_formalChar]
  · intro h; rw [formalChar, h]; rfl

@[simp]
lemma weights_zero : T.weights 0 = 0 :=
  T.weights_eq_of_char_exp _ _ fun _ ↦ by simp

@[simp]
lemma weights_one : T.weights 1 = {0} :=
  T.weights_eq_of_char_exp _ _ fun _ ↦ by simp

@[simp]
lemma weights_add : T.weights (x + y) = T.weights x + T.weights y :=
  T.weights_eq_of_char_exp _ _ fun _ ↦ by rw [x.char_add, Pi.add_apply]; simp [T.char_exp_weights]

lemma weights_dual : T.weights x.dual = (T.weights x).map (-·) := by
  apply T.weights_eq_of_char_exp
  intro z
  rw [x.char_dual, ← Subgroup.coe_inv, ← T.exp_neg, T.char_exp_weights]
  simp

lemma weights_mul :
    T.weights (x * y) = (T.weights x).bind fun m ↦ (T.weights y).map (m + ·) := by
  apply T.weights_eq_of_char_exp
  intro z
  rw [x.char_mul, Pi.mul_apply, T.char_exp_weights, T.char_exp_weights,
    Multiset.map_bind, Multiset.sum_bind]
  simp_rw [Multiset.map_map, Function.comp_def, inner_add_left, Complex.ofReal_add,
    add_mul, Complex.exp_add, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

lemma mem_weights_mul {p : T.h} : p ∈ T.weights (x * y) ↔
    ∃ m ∈ T.weights x, ∃ n ∈ T.weights y, m + n = p := by
  simp [T.weights_mul]

open scoped AddMonoidAlgebra

@[simp]
lemma formalChar_zero : T.formalChar 0 = 0 :=
  T.eval_ext fun _ ↦ by simp

@[simp]
lemma formalChar_one : T.formalChar 1 = 1 :=
  T.eval_ext fun _ ↦ by simp

@[simp]
lemma formalChar_add : T.formalChar (x + y) = T.formalChar x + T.formalChar y :=
  T.eval_ext fun _ ↦ by simp

@[simp]
lemma formalChar_mul : T.formalChar (x * y) = T.formalChar x * T.formalChar y :=
  T.eval_ext fun _ ↦ by simp

/-- Formal character as a ring hom. -/
def formalCharHom : URep.Class G →+* ℤ[T.h] where
  toFun := T.formalChar
  map_zero' := T.formalChar_zero
  map_one' := T.formalChar_one
  map_add' := T.formalChar_add
  map_mul' := T.formalChar_mul

@[simp]
lemma formalCharHom_apply : T.formalCharHom x = T.formalChar x := rfl

lemma char_onS_invariant (w : T.W) (t : T.S) :
    x.char (T.onS w t).val = x.char t.val := by
  obtain ⟨g, hg⟩ := T.exists_represents w
  rw [T.coe_onS w hg, x.char_conj]

lemma weights_w (w : T.W) : (T.weights x).map w.val = T.weights x := by
  symm
  apply T.weights_eq_of_char_exp
  intro z
  obtain ⟨z, rfl⟩ := w.val.surjective z
  rw [← T.onS_exp, T.char_onS_invariant, T.char_exp_weights, Multiset.map_map]
  simp_rw [Function.comp_def, w.val.inner_map_map]

lemma count_weights_w (w : T.W) (m : T.h) :
    (T.weights x).count (w.val m) = (T.weights x).count m := by
  nth_rw 1 [← T.weights_w x w]
  exact Multiset.count_map_eq_count' _ _ w.val.injective _

lemma w_mem_weights (w : T.W) {m : T.h} :
    w.val m ∈ T.weights x ↔ m ∈ T.weights x := by
  rw [← Multiset.count_pos, T.count_weights_w, Multiset.count_pos]

end OAI.LieTheory.Langlands.SubTor
