module
public import OAI.NumberTheory.RankCircuits.Grid.Permute

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.NF
open NSA Classical
set_option synthInstance.maxSize 4096

variable (k : NF) {I : Obj.{0}}

@[internal] def panelMask (p : IPred I) : k.mat I I :=
  ★(Matrix.diagonal fun i => if p i then 1 else 0)

theorem ok_panelMask (p : IPred I) : OK (k.panelMask p) := by
  standardize
  intro i j; by_cases h : i = j
  · subst j; rw [Matrix.diagonal_apply_eq]; split
    · exact isIntegral_one
    · exact isIntegral_zero
  · rw [Matrix.diagonal_apply_ne _ h]; exact isIntegral_zero

variable [hf : HFinite I]

theorem ht_panelMask (p : IPred I) : ht (k.panelMask p) = 0 := by
  standardize with hf
  let := Fintype.ofFinite I
  refine le_antisymm (rowHt_le.mpr ⟨le_rfl, fun φ i => ?_⟩) (rowHt_nonneg _)
  by_cases h : p i <;> simp [Matrix.diagonal_apply,apply_ite,h]

theorem price_panelMask (p : IPred I) : price (k.panelMask p) = 0 := by
  have ok := k.ok_panelMask p
  have clr : Clears (k.panelMask p) 1 (ht (k.panelMask p)) := by
    standardize with hf ok; exact ok.clear
  exact le_antisymm (clr.price.trans_eq (k.ht_panelMask p))
    (by standardize with hf; exact rowPrice_nonneg _)

end OAI.NumberTheory.RankCircuits.Square.NF
