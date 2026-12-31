module

public import OAI.Combinatorics.Langlands.Orthant.Sum
public import OAI.NumberTheory.Langlands.MerRegular
public import Mathlib.FieldTheory.IntermediateField.Basic

/-! # Meromorphic continuation of orthant sums. -/

@[expose] public section
noncomputable section
namespace OAI.Combinatorics.Langlands.Orthant

open NumberTheory.Langlands

variable {ι : Type*} {f : (ι → ℤ) → ℂ}

theorem hasSum_step {w : (ι → ℤ) → ℂ} {r a H : ℂ} {i : ι}
    (hw : ∀ x, w (x + step i) = r * w x)
    (hs : Summable fun x => f x * w x)
    (hd : HasSum (fun x => diff i a f x * w x) H) (hn : a * r ≠ 1) :
    HasSum (fun x => f x * w x) (r * H / (1 - a * r)) := by
  obtain ⟨s, hs⟩ := hs
  suffices s = r * H / (1 - a * r) from this ▸ hs
  apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm hn))).mpr
  rw [mul_comm s, sub_mul, one_mul]
  have h := ((Equiv.addRight (step i)).hasSum_iff.mpr hs).sub (hs.mul_left (a * r))
  refine h.unique ((hd.mul_left r).congr_fun fun x => ?_)
  simp only [Function.comp, Equiv.coe_addRight, hw, diff]
  ring

/-- The sum continues meromorphically, regular wherever no characteristic root times the
weight is one; it is rational in the weights. -/
theorem sum_mer [Finite ι] (R : ι → Set ℂ) (hl : Lower f)
    (hr : ∀ i, Rec i (R i) f)
    (K : IntermediateField ℂ Mer) (w : (ι → ℤ) → Mer) (r : ι → Mer)
    (wK : ∀ x, w x ∈ K) (rK : ∀ i, r i ∈ K)
    (wR : ∀ x z, w x ∈ Mer.Reg z) (rR : ∀ i z, r i ∈ Mer.Reg z)
    (hw : ∀ i z x, w (x + step i) z = r i z * w x z) :
    ∃ m ∈ K, ∀ z : ℂ, (∀ i, ∀ a ∈ R i, a * r i z ≠ 1) →
      m ∈ Mer.Reg z ∧
      ((∀ i, ∀ a ∈ R i, ‖a * r i z‖ < 1) → HasSum (fun x => f x * w x z) (m z)) := by
  revert hl hr
  refine induction R (fun f => ∃ m ∈ K, ∀ z : ℂ, (∀ i, ∀ a ∈ R i, a * r i z ≠ 1) →
      m ∈ Mer.Reg z ∧
      ((∀ i, ∀ a ∈ R i, ‖a * r i z‖ < 1) → HasSum (fun x => f x * w x z) (m z))) ?_ ?_
  · intro g hg
    refine ⟨∑ x ∈ hg.toFinset, Mer.const (g x) * w x,
      sum_mem fun x _ => K.mul_mem (K.algebraMap_mem _) (wK x), ?_⟩
    intro z _
    have h (x) : Mer.const (g x) * w x ∈ Mer.Reg z :=
      mul_mem (Mer.const_mem_Reg _ _) (wR x z)
    refine ⟨sum_mem fun x _ => h x, fun _ => ?_⟩
    rw [Mer.sum_apply (fun x _ => h x)]
    simp only [Mer.const_mul_apply]
    apply hasSum_sum_of_ne_finset_zero
    intro x hx
    have : g x = 0 := by simpa using hx
    rw [this, zero_mul]

  · rintro i a ha g hl hr ⟨m, hm, ih⟩
    let D := 1 - Mer.const a * r i
    have hD : D ∈ K :=
      K.sub_mem K.one_mem (K.mul_mem (K.algebraMap_mem _) (rK i))
    refine ⟨r i * m / D, K.div_mem (K.mul_mem (rK i) hm) hD, ?_⟩
    intro z hz
    obtain ⟨hm, hs⟩ := ih z hz
    have hDz : D z = 1 - a * r i z := by
      unfold D
      rw [Mer.sub_apply (Mer.Reg z).one_mem (mul_mem (Mer.const_mem_Reg _ _) (rR i z)),
        Mer.one_apply, Mer.const_mul_apply]
    have hne : D z ≠ 0 := hDz.symm ▸ sub_ne_zero.mpr (Ne.symm (hz i a ha))
    refine ⟨Mer.div_mem_Reg (mul_mem (rR i z) hm) hne, fun hn => ?_⟩
    rw [Mer.div_apply _ hne, hDz, Mer.mul_apply_reg (rR i z) hm]
    exact hasSum_step (hw i z)
      (summable_weight R hl hr _ _ (fun j => hw j z) hn) (hs hn) (hz i a ha)

end OAI.Combinatorics.Langlands.Orthant
