module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import OAI.ArithmeticGeometry.Langlands.NA.Ultra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Density in valued extensions by final relative approximation -/

@[expose] public section

noncomputable section
open Set IntermediateField

namespace OAI.AlgebraicGeometry.Langlands.Berk

open ArithmeticGeometry.Langlands

variable {K L : Type} [NormedField K] [NormedField L] [IsUltrametricDist L]
  [NormedAlgebra K L] (J : IntermediateField K L)

def Half (x : L) : Prop := ∃ y ∈ J, ‖x - y‖ ≤ ‖x‖ / 2

variable {J} {x y : L}

omit [IsUltrametricDist L] in
theorem half_of_mem (hx : x ∈ J) : Half J x := ⟨x,hx,by rw [sub_self,norm_zero]; positivity⟩

private theorem half_norm (h : ‖x-y‖ ≤ ‖x‖ / 2) : ‖y‖ = ‖x‖ := by
  by_cases hx : x = 0
  · subst x; simpa using h
  apply NA.norm_eq
  rw [norm_sub_rev]
  exact h.trans_lt (half_lt_self (norm_pos_iff.mpr hx))

theorem Half.mul (hx : Half J x) (hy : Half J y) : Half J (x*y) := by
  obtain ⟨x',hx',hx⟩ := hx
  obtain ⟨y',hy',hy⟩ := hy
  refine ⟨_,J.mul_mem hx' hy',NA.sub_trans_le (y := x'*y) ?_ ?_⟩
  · rw [← sub_mul,norm_mul,norm_mul, mul_div_right_comm]
    gcongr
  · rw [← mul_sub,norm_mul,norm_mul, half_norm hx, mul_div_assoc]
    gcongr

theorem Half.inv (hx : Half J x) : Half J x⁻¹ := by
  by_cases h : x = 0
  · simpa [h] using hx
  obtain ⟨y,hy,hx⟩ := hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr h
  have hy' : y ≠ 0 := norm_pos_iff.mp ((half_norm hx).symm ▸ hpos)
  refine ⟨_,J.inv_mem hy, ?_⟩
  rw [inv_sub_inv h hy',norm_div,norm_mul,half_norm hx,norm_sub_rev,norm_inv]
  field_simp
  linarith

theorem Half.div (hx : Half J x) (hy : Half J y) : Half J (x/y) := by
  rw [div_eq_mul_inv]; exact hx.mul hy.inv

theorem Half.add (hx : Half J x) (hy : Half J y)
    (h : x+y ≠ 0 → max ‖x‖ ‖y‖ ≤ ‖x+y‖) : Half J (x+y) := by
  by_cases he : x+y = 0
  · rw [he]
    exact half_of_mem J.zero_mem
  obtain ⟨a,ha,hx⟩ := hx
  obtain ⟨b,hb,hy⟩ := hy
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (h he)
  refine ⟨_,J.add_mem ha hb, ?_⟩
  rw [add_sub_add_comm]
  exact NA.add_le (hx.trans (by gcongr)) (hy.trans (by gcongr))

theorem all_mem_of_half (hc : IsClosed (J : Set L)) (hd : Dense {x | Half J x})
    (x : L) : x ∈ J := by
  refine hc.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  obtain ⟨n, hn⟩ := exists_nat_pow_near (show (1:ℝ) ≤ ‖x‖/ε+1 by
    have : 0 ≤ ‖x‖/ε := by positivity
    linarith) (show (1:ℝ) < 2 by norm_num)
  have h : ‖x‖ < ε*2^(n+1) := by rw [mul_comm,← div_lt_iff₀ hε]; linarith [hn.2]
  clear hn
  generalize n+1 = m at h
  induction m generalizing x with
  | zero => exact ⟨0,J.zero_mem,by simpa using h⟩
  | succ m ih =>
    obtain ⟨t,⟨a,ha,ht⟩,hxt⟩ := Metric.mem_closure_iff.mp (hd x)
      (ε*2^m) (by positivity)
    rw [dist_eq_norm] at hxt
    rw [pow_succ,← mul_assoc] at h
    have ht' : ‖t‖ < ε*2^m*2 := by
      simpa using NA.sub_lt h (hxt.trans_le (by linarith [show 0 ≤ ε*2^m by positivity]))
    obtain ⟨b,hb,he⟩ := ih (x-a) (NA.sub_trans_lt hxt (ht.trans_lt (by linarith)))
    exact ⟨_,J.add_mem ha hb,by rwa [dist_eq_norm,← sub_sub,← dist_eq_norm]⟩

open Polynomial

theorem simple_stable [IsAlgClosed K] [CompleteSpace K]
    (hx : Dense (K⟮x⟯ : Set L)) :
    ∃ ε > 0, ∀ J : IntermediateField K L, IsClosed (J : Set L) →
      ∀ y ∈ J, dist y x < ε → ∀ z : L, z ∈ J := by
  by_cases h : x ∈ range (algebraMap K L)
  · obtain ⟨a,rfl⟩ := h
    exact ⟨1,zero_lt_one,fun J hc _ _ _ z => closure_minimal
      (adjoin_simple_le_iff.mpr (J.algebraMap_mem a)) hc (hx z)⟩
  have hi : Isometry (algebraMap K L) := AddMonoidHomClass.isometry_of_norm _ (norm_algebraMap' L)
  obtain ⟨ε,hε,h⟩ := Metric.isOpen_iff.mp hi.isClosedEmbedding.isClosed_range.isOpen_compl x h
  refine ⟨ε/2,half_pos hε, fun J hc y hy he => all_mem_of_half hc (Dense.mono ?_ hx)⟩
  intro z hz
  obtain ⟨r,s,rfl⟩ := (mem_adjoin_simple_iff K z).mp hz
  suffices ∀ p : K[X], Half J (aeval x p) from (this r).div (this s)
  intro p
  have hp := IsAlgClosed.splits p
  unfold Splits at hp
  induction hp using Submonoid.closure_induction with
  | one => rw [map_one]; exact half_of_mem J.one_mem
  | mul _ _ _ _ i j => rw [map_mul]; exact i.mul j
  | mem z hz =>
    rcases hz with (⟨a,rfl⟩|⟨a,rfl⟩)
    · rw [aeval_C]; exact half_of_mem (J.algebraMap_mem a)
    rw [map_add,aeval_X,aeval_C]
    refine ⟨_,J.add_mem hy (J.algebraMap_mem a), ?_⟩
    rw [add_sub_add_right_eq_sub,← dist_eq_norm,dist_comm]
    apply he.le.trans
    have hle : ε ≤ dist x (algebraMap K L (-a)) :=
      le_of_not_gt fun h' => h (Metric.mem_ball'.mpr h') (mem_range_self _)
    gcongr
    simpa [dist_eq_norm] using hle

end OAI.AlgebraicGeometry.Langlands.Berk
