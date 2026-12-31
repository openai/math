module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Cohomology
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Hodge

/-!
# Trace on Hodge-graded algebraic de Rham

Signature/fully specified data used by final theorems. The space and
filtration are `DR.H full` and `DR.Fil`. We use separate proofs of
finite dimensionality for the applications.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

set_option autoImplicit false

namespace DR

variable {K L : Type} [Field K] [Field L] (X : Over (spec K)) (i : ℕ)

def layers : Layers K where
  V := ModuleCat.of K (H full X i)
  fil a := Fil X i a.toNat
  anti := by
    rintro a b h _ ⟨x,rfl⟩
    have k := Int.toNat_le_toNat h
    exact ⟨_,lower_comp (tail_le k) (full_tail _) x⟩
  zero := top_unique fun x _ => ⟨x,lower_id x⟩

variable {X} {Y : Over (spec L)}

def layersArrow (σ : K →+* L) (f : Y.left ⟶ X.left) (w : f ≫ X.hom = Y.hom ≫ sp σ) :
    (layers X i).Arrow σ (layers Y i) where
  fn := map full σ f w i
  mem := by
    rintro a _ ⟨x,rfl⟩
    exact ⟨_,(map_lower σ f w (full_tail _) x).symm⟩

def operation (g : End X) : (layers X i).Op :=
  layersArrow i (RingHom.id K) g.left (Over.w g)

end DR

abbrev deRhamHodgeTrace : HodgeTrace where
  grTrace _ i a g := (DR.operation i g).tr a

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
