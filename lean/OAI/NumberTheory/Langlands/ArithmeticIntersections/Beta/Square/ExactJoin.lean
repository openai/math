module

public import OAI.NumberTheory.Langlands.CTensor

/-!
# Exact restriction on some finite joins

In the local blade upgrade we will want to restrict a (finite)
primitive family, retaining not just the dual order test but the
join order test. This file has the core observation enabling it.
Restricting y⊗z with excess of y already in a given subbundle,
the quotient point looks completely passive. Even on joins over y,z
for this fixed subbundle, this leads to exact preservation of joins
under restriction by modularity.

We work with Cells (hence also families having possibly variable
local rank).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Square

open CategoryTheory.Langlands

open scoped Ac
open LForm

variable [GenericKit.{0}] {C : Ac} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {P Q R S : FG C} {L : LForm P} {M : LForm Q} {N : LForm R} {D : LForm S}

section
omit [LocalCore C] [SemTensor C] [TailTensor C]

lemma proj_sup {p : Mor P Q} (hp : p.Epic) (x y : Cell L) :
    Cell.project hp (x ⊔ y) = Cell.project hp x ⊔ Cell.project hp y :=
  EBT.Cell.ext (CForm.project_sup hp)

lemma exact_join {i : Mor Q P} {p : Mor P R} (h : ShortExactA i p) (x y : Cell L)
    (eqm : Cell.project h.epic (x ⊓ y) = Cell.project h.epic x ⊓ Cell.project h.epic y) :
    Cell.restrict h.monic (x ⊔ y) = Cell.restrict h.monic x ⊔ Cell.restrict h.monic y := by
  have inf : Cell.restrict h.monic (x ⊓ y) =
      Cell.restrict h.monic x ⊓ Cell.restrict h.monic y :=
    EBT.Cell.ext (CForm.restrict_inf _)
  have m := Cell.mono_restrict (M := L) h.monic
  by_contra ne
  have lt := rk_strictMono (lt_of_le_of_ne
    (sup_le (m le_sup_left) (m le_sup_right)) (Ne.symm ne))
  have eq := rk_sup_add_rk_inf x y
  rw [Cell.rk_restrict_project h, proj_sup, Cell.rk_restrict_project h (x ⊓ y),
    inf, eqm, Cell.rk_restrict_project h x, Cell.rk_restrict_project h y] at eq
  linarith [rk_sup_add_rk_inf (Cell.project h.epic x) (Cell.project h.epic y),
    rk_sup_add_rk_inf (Cell.restrict h.monic x) (Cell.restrict h.monic y)]

end

variable {p : Mor P R} (hp : p.Epic)

local notation "π" => Cell.project (AF.Exact.map_epic (tRight_exact S) hp)

def Low (y : Cell (LForm.tensor L D)) : Prop :=
  ∃ z, Cell.tensor 0 z ≤ y ∧ π y = π (Cell.tensor 0 z)

private lemma proj_tensor (x : Cell L) (z : Cell D) :
    (π (Cell.tensor x z)).val = (Cell.tensor (Cell.project hp x) z).val :=
  (CForm.project_tensor _ _ hp).symm

lemma low_tensor (x : Cell L) (hx : 0 ≤ x) (hx' : Cell.project hp x = 0)
    (z : Cell D) : Low hp (Cell.tensor x z) := by
  refine ⟨z, sup_eq_right.mp ?_, EBT.Cell.ext ?_⟩
  · have e : Cell.tensor (0 ⊔ x) z = Cell.tensor 0 z ⊔ Cell.tensor x z :=
      EBT.Cell.ext (CForm.sup_tensor ..)
    rw [← e, sup_eq_right.mpr hx]
  · rw [proj_tensor, proj_tensor, hx', Cell.project_zero]

variable {hp}

lemma Low.sup {x y : Cell (LForm.tensor L D)} (hx : Low hp x) (hy : Low hp y) :
    Low hp (x ⊔ y) := by
  obtain ⟨z,hz,ez⟩ := hx
  obtain ⟨w,hw,ew⟩ := hy
  have e : Cell.tensor (0 : Cell L) (z ⊔ w) = Cell.tensor 0 z ⊔ Cell.tensor 0 w :=
    EBT.Cell.ext (CForm.tensor_sup ..)
  exact ⟨z ⊔ w, e.symm ▸ sup_le_sup hz hw, by rw [e, proj_sup, proj_sup, ez, ew]⟩

lemma Low.proj_inf {x y : Cell (LForm.tensor L D)} (hx : Low hp x) (hy : Low hp y) :
    π (x ⊓ y) = π x ⊓ π y := by
  have m := Cell.mono_project (L := LForm.tensor L D) ((tRight_exact S).map_epic hp)
  refine le_antisymm (le_inf (m inf_le_left) (m inf_le_right)) ?_
  obtain ⟨z,hz,ez⟩ := hx
  obtain ⟨w,hw,ew⟩ := hy
  have e : Cell.tensor (0 : Cell L) (z ⊓ w) = Cell.tensor 0 z ⊓ Cell.tensor 0 w :=
    EBT.Cell.ext (CForm.tensor_inf ..)
  refine Eq.trans_le ?_ (m (inf_le_inf hz hw))
  rw [ez, ew, ← e]
  apply EBT.Cell.ext
  rw [EBT.Cell.val_inf, proj_tensor hp, proj_tensor hp, proj_tensor hp]
  exact (CForm.tensor_inf ..).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Square
