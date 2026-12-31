module

public import OAI.NumberTheory.Langlands.FRep.Fixed
import OAI.NumberTheory.Langlands.FRep.FRepOp
import Mathlib.RepresentationTheory.Invariants

/-!
# Fixed spaces and Hom dimensions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G : Type*} [Group G] (X Y : FRep k G)

theorem homDim_eq_fixedDim_linHom :
    X.homDim Y = (X.linHom Y).fixedDim ⊤ := by
  have e : (X.linHom Y).fixedSubmodule ⊤ = (X.linHom Y).ρ.invariants := by
    ext
    simp
  rw [fixedDim, e]
  exact (Representation.invariantsEquivIntertwiningMap X.ρ Y.ρ).finrank_eq.symm

theorem homDim_eq_fixedDim_tensor :
    X.homDim Y = (X.dual.tensor Y).fixedDim ⊤ := by
  rw [homDim_eq_fixedDim_linHom, (X.dual_tensor_hom Y).fixedDim]

theorem homDim_one_left :
    (1 : FRep k G).homDim X = X.fixedDim ⊤ := by
  rw [homDim_eq_fixedDim_tensor]
  exact ((dual_one.tensor (.refl X)).trans X.one_tensor).fixedDim _

theorem fixedDim_eq_homDim (S : Subgroup G) :
    X.fixedDim S = (1 : FRep k S).homDim (X.comp S.subtype) := by
  rw [homDim_one_left, fixedDim_comp, ← MonoidHom.range_eq_map, S.range_subtype]

end OAI.NumberTheory.Langlands.FRep
