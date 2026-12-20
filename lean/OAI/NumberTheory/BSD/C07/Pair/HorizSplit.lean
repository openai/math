module

public import OAI.NumberTheory.BSD.C07.Pair.Horiz
public import OAI.NumberTheory.BSD.C03.Nary
public import OAI.NumberTheory.BSD.C03.MapsMore
public import OAI.NumberTheory.BSD.Cat.Grid.Cyl
public import OAI.NumberTheory.BSD.C14.Dual.Tensor

/-!
# Splitting horizontal variables

Bundle isomorphisms implementing grouping of axes, with horizontal
packet-cylinder formulas and naturality.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C07
open AC Bundle

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) {η α β : Type}
  [Finite η] [Finite α] [Finite β] (c : η → ℚ)

def horizOne [Unique η] :
    horizObj C c ≅ᵦ Horiz.Z C (c default) :=
  tensorOne (fun i => Horiz.Z C (c i))

def horizSplit (e : α ⊕ β ≃ η) :
    horizObj C c ≅ᵦ horizObj C (fun i => c (e (.inl i))) ⊗ᵦ horizObj C (fun i => c (e (.inr i))) :=
  (tensorEquiv e (fun i => Horiz.Z C (c i))).symm.trans (tensorSum _)

def horizFocus (i : η) :
    horizObj C c ≅ᵦ Horiz.Z C (c i) ⊗ᵦ horizObj C (fun j : {j // j ≠ i} => c j.val) :=
  tensorSplit i (fun j => Horiz.Z C (c j))

section
variable {c} {C' : A.Coord ⊤} {c' : η → ℚ}

theorem horizOne_nat [Unique η] (f : ∀ i, Horiz.Z C (c i) ⟶ᵦ Horiz.Z C' (c' i)) :
    (horizOne C' c').hom ∘ᵦ Hom.tensor f = f default ∘ᵦ (horizOne C c).hom :=
  tensorOne_nat f

theorem horizFocus_nat (i : η) (f : ∀ j, Horiz.Z C (c j) ⟶ᵦ Horiz.Z C' (c' j)) :
    (horizFocus C' c' i).hom ∘ᵦ Hom.tensor f =
      f i ⊗ₕᵦ Hom.tensor (fun j : {j // j ≠ i} => f j.val) ∘ᵦ (horizFocus C c i).hom :=
  tensorSplit_nat i f

theorem horizSplit_nat (e : α ⊕ β ≃ η) (f : ∀ i, Horiz.Z C (c i) ⟶ᵦ Horiz.Z C' (c' i)) :
    (horizSplit C' c' e).hom ∘ᵦ Hom.tensor f =
      Hom.tensor (fun i => f (e (.inl i))) ⊗ₕᵦ Hom.tensor (fun j => f (e (.inr j))) ∘ᵦ
        (horizSplit C c e).hom := by
  unfold horizSplit horizObj
  rw [Iso.trans_hom, Iso.trans_hom, ← (tensorEquiv e (fun i => Horiz.Z C (c i))).cancel_right]
  simp only [Hom.comp_assoc, ← tensorEquiv_nat, Iso.symm_hom_hom_assoc, Iso.symm_hom_hom, Hom.comp_id]
  exact tensorSum_nat (fun k => f (e k))

end

open OrderDual

private theorem dmap_of_map {D : Stage} {X Y : D.Obj} (e : X ≅ₒ Y)
    {U : X.DCut} {V : Y.DCut} (h : e.hom.map (ofDual U) = ofDual V) :
    e.hom.dmap V = U := by
  rw [← show e.hom.dcomap U = V from congrArg toDual h, Obj.Iso.dmap_dcomap]

variable (E : Geo) (e : α ⊕ β ≃ η)

theorem dmap_horizOne [Unique η] (g : Pt) (r : ℝ) :
    (horizOne C c).fiber.hom.dmap (Horiz.pkt C E (c default) g r) =
      horizPkt C E c default g r := by
  apply dmap_of_map
  simp [horizOne, horizPkt]

theorem dmap_horizFocus (i : η) (g : Pt) (r : ℝ) :
    (horizFocus C c i).fiber.hom.dmap
      (Horiz.pkt C E (c i) g r ⊗ᵈ (⊤ : (horizObj C (fun j : {j // j ≠ i} => c j.val)).fiber.DCut)) =
        horizPkt C E c i g r := by
  apply dmap_of_map
  simp [horizObj, tensor_fiber, tens_fiber, horizFocus, horizPkt, Obj.DCut.ofDual_tens]

theorem dmap_horizSplit_inl (i : α) (g : Pt) (r : ℝ) :
    (horizSplit C c e).fiber.hom.dmap
        (horizPkt C E (fun i => c (e (.inl i))) i g r ⊗ᵈ
          (⊤ : (horizObj C (fun i => c (e (.inr i)))).fiber.DCut)) =
      horizPkt C E c (e (.inl i)) g r := by
  apply dmap_of_map
  simp [horizObj, tensor_fiber, tens_fiber, horizSplit, horizPkt,
    Obj.Iso.trans_hom, Obj.Hom.comp_map]

theorem dmap_horizSplit_inr (j : β) (g : Pt) (r : ℝ) :
    (horizSplit C c e).fiber.hom.dmap
        ((⊤ : (horizObj C (fun i => c (e (.inl i)))).fiber.DCut) ⊗ᵈ
          horizPkt C E (fun i => c (e (.inr i))) j g r) =
      horizPkt C E c (e (.inr j)) g r := by
  apply dmap_of_map
  simp [horizObj, tensor_fiber, tens_fiber, horizSplit, horizPkt,
    Obj.Iso.trans_hom, Obj.Hom.comp_map]

end OAI.NumberTheory.BSD.C07
