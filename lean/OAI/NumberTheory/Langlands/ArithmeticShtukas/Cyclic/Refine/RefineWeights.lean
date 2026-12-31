module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Refine.RefinePaths
public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Pivot
import OAI.NumberTheory.Langlands.LatticeModifications.Step.Idxs.Depth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Refine.RefineShape
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.RefineReal
public import OAI.NumberTheory.Langlands.MosaicEuler

/-!
# Refinement fixed flags and Euler factors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
namespace Refine
open LatticeModifications Step Finset

variable {n : ℕ} {E K : Type} [Field K] (s : Step n E)

private lemma prod_row (u : Key s) (f : Fin n → K) :
    ∏ i ∈ u.1.val, f i = ∏ i, f (row s u i) :=
  (Finset.prod_bij (fun i _ => row s u i)
    (by intro i _; rw [← mem_coe, ← range_row]; exact ⟨_,rfl⟩)
    (fun _ _ _ _ h => row_inj s u h)
    (by intro i h; rw [← mem_coe, ← range_row] at h; exact ⟨_,mem_univ _,h.choose_spec⟩)
    (by intros; rfl)).symm

private def order (u : Key s) (i : Fin n) : Fin (s.rank+1) :=
  (readout s).symm (read s u i)

private lemma cross (u : Key s) (f : Fin n → Fin n → K) :
    (∏ i, ∏ j, if order s u i < order s u j then f i j else 1) =
      (∏ i ∈ u.1.val, ∏ j ∈ u.1.valᶜ, f i j) *
        ∏ i, ∏ j, if i < j then f (row s u i) (row s u j) else 1 := by
  have hi (i) : order s u (row s u i) = i.castSucc := by
    simp [order,read_row,edge]
  have ho (j) (hj : j ∉ u.1.val) : order s u j = Fin.last _ := by
    simp [order,(read_rest s u j).mpr hj,rest]

  rw [←prod_subset (subset_univ u.1.val), prod_row, prod_row, ←prod_mul_distrib]
  · refine prod_congr rfl fun i _ => ?_
    rw [←prod_mul_prod_compl u.1.val, prod_row,mul_comm]
    simp only [hi,Fin.castSucc_lt_castSucc_iff]
    refine congrArg (· * _) (prod_congr rfl fun j hj => ?_)
    rw [ho j (mem_compl.mp hj),ite_eq_left (Fin.castSucc_lt_last _)]
  · exact fun i _ h => prod_eq_one fun _ _ => by rw [ho i h,ite_eq_right (Fin.le_last _).not_gt]

lemma euler (z : E → Fin n → K) (u : Key s) :
    (grades s u).euler (z s.factor) = Fix.factor z s u.1 * refineEuler z s (row s u) := by
  change (∏ i, ∏ j, if read s u i < read s u j then z s.factor i - z s.factor j else 1) = _
  rw [refineEuler]
  split
  next h =>
    rw [Fix.factor_down _ _ _ h]
    have e : Equiv.symm (1 : Equiv.Perm (Fin (s.rank+1))) = 1 := rfl
    simpa [e,order,readout,h,Fix.eg,vand,sub_eq_add_neg,add_comm] using
      cross s u (fun i j => z s.factor i - z s.factor j)
  next h =>
    rw [prod_comm,Fix.factor_up_compl _ _ _ h, Fix.eg, compl_compl]
    conv_rhs => lhs; rw [prod_comm]
    simpa [order,readout,h,vand] using
      cross s u (fun i j => z s.factor j - z s.factor i)

variable [NeZero n]
def inputIdx (s : Step n E) (u : Key s) : Idxs [s] :=
  Idxs.singleton s u.1
def outputIdx (s : Step n E) (u : Key s) : Idxs (finer s) :=
  (finerChart s).index (row s u)

lemma sum_keys (z : E → Fin n → K) (x : Fin s.rank → Fin n) (I : s.Idx) :
    (∑ u : Key s, if inputIdx s u = Idxs.singleton s I ∧
        outputIdx s u = (finerChart s).index x then
          ((grades s u).euler (z s.factor))⁻¹ else 0) =
      ∑ σ : Equiv.Perm (Fin s.rank), if x = inc I ∘ σ then
        1 / (Fix.factor z s I * refineEuler z s (inc I ∘ σ))
      else 0 := by
  simp only [inputIdx,outputIdx,EmbeddingLike.apply_eq_iff_eq,euler]
  rw [Fintype.sum_prod_type,Fintype.sum_eq_single I]
  · simp [row, eq_comm]
  · intro j hj; simp [hj]

open AG Fix

variable (u : Key s)

open Classical in
lemma output_depth (i : Fin (s.rank+1)) (e : E) (j) :
    (outputIdx s u).depth i.val e j =
      if s.factor = e then exponent s u i j else 0 := by
  induction i using Fin.induction with
  | zero => simp [exponent_zero]
  | succ i ih =>
    have hi : i.val < (finer s).length := by simp [finer]
    have h : ((outputIdx s u) ⟨i.val,hi⟩).val = {row s u i} :=
      (finerChart s).index_pos_val (row s u) i
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ, Idxs.depth_succ _ _ hi, Pi.add_apply, Pi.add_apply, ih,h,exponent_succ]
    have hv : (finer s)[i.val] = thin n s.factor s.down := by simp [finer]
    rw [hv]
    by_cases he : s.factor = e <;> simp [delta,he]

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {R : CommAlgCat.{0} k} [PerfectRing R p]
  [Finite E] (L : Lines p n E R)

open Classical in
omit [NeZero n] in
lemma spot_split (i : Fin (s.rank+1)) (D : E → Fin n → ℤ)
    (h : ∀ e j, D e j = if s.factor = e then exponent s u i j else 0) :
    spot s _ (splitFlag L s.factor (grades s u)) i = Fix.split D L := by
  funext e
  by_cases he : e = s.factor
  · subst e; rw [spot_active]
    apply shrink_modify_splitFlag
    intro j; rw [h,ite_eq_left rfl]; rfl
  · rw [spot_other _ _ _ _ he,split_zero]
    simp [Fix.split,twistLines,h,Ne.symm he]

lemma fine_split :
    fine s _ (splitFlag L s.factor (grades s u)) = splitChain L (outputIdx s u) := by
  refine Path.ext_of_le fun i hi => ?_
  simp only [finer,List.length_replicate] at hi
  exact (fine_v s _ _ (i := ⟨i,by omega⟩)).trans (spot_split _ _ _ _ _ (output_depth s u ⟨i,by omega⟩))

omit [NeZero n] in
lemma coarse_split :
    coarse s _ (splitFlag L s.factor (grades s u)) = splitChain L (inputIdx s u) := by
  refine Path.ext fun i => ?_
  cases i with
  | zero => rw [Path.v_zero, Path.v_zero]; rfl
  | succ i =>
    rw [Path.v_last _ _ (by simp), Path.v_last _ _ (by simp)]
    exact spot_split s u L (Fin.last _) (inputIdx s u).wt fun e j => by
      rw [inputIdx,Idxs.wt_singleton,exponent_last]
      simp [delta,ite_and]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Refine
