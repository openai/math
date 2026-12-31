module

public import OAI.NumberTheory.Langlands.FRep.K
public import OAI.NumberTheory.Langlands.FRep.FRepInductionDefs
public import OAI.GroupTheory.Langlands.InductionIndex
import OAI.NumberTheory.Langlands.FRep.InductionExact
import OAI.NumberTheory.Langlands.FRep.Operations
import OAI.NumberTheory.Langlands.FRep.InductionRestriction

/-!
# Induction in the Grothendieck group
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep
open scoped _root_.OAI.GroupTheory.Langlands

open Function

variable {k : Type} [Field k] {G H B : Type*} [Group G] [Group H] [Group B]
  (f : H →* G) [f.range.FiniteIndex]

/-- Induction on virtual representations. We will generally assume `f` injective; otherwise
this first semisimplifies. -/
def K.ind : K k H →+ K k G :=
  K.lift (fun X => (X.ind f).Kcl)

namespace K

variable {f} (hf : Injective f) (X : FRep k H) (x : K k H)
include hf

theorem ind_Kcl : X.Kcl.ind f = (X.ind f).Kcl :=
  lift_Kcl _ _ (fun e => (e.ind hf).Kcl)

theorem ind_trans {g : G →* B} [g.range.FiniteIndex] (hg : Injective g) :
    (x.ind f).ind g = x.ind (g.comp f) := by
  induction x using induction_Kcl with
  | sub _ _ h h' => rw [map_sub, map_sub, h, h', map_sub]
  | Kcl X =>
    rw [ind_Kcl hf, ind_Kcl hg, ind_Kcl (f := g.comp f) (hg.comp hf)]
    exact (X.ind_trans ..).Kcl

theorem dim_ind : (x.ind f).dim = f.range.index * x.dim := by
  obtain ⟨X, Y, rfl⟩ := x.exists_sub
  rw [map_sub, map_sub, map_sub, mul_sub, ind_Kcl hf, ind_Kcl hf]
  simp [FRep.dim_ind _ hf]

theorem mul_ind (y : K k G) : y * x.ind f = ((y.comp f) * x).ind f := by
  induction x using induction_Kcl with
  | sub _ _ h h' => rw [map_sub, mul_sub, mul_sub, map_sub, h, h']
  | Kcl X =>
    induction y using induction_Kcl with
    | sub _ _ h h' => rw [sub_mul, map_sub, sub_mul, map_sub, h, h']
    | Kcl Y =>
      rw [ind_Kcl hf, comp_Kcl, ← Kcl_tensor, ← Kcl_tensor, ind_Kcl hf]
      exact (tensor_ind ..).Kcl

theorem ind_mul (y : K k G) : x.ind f * y = (x * y.comp f).ind f := by
  rw [mul_comm, mul_ind hf, mul_comm]

theorem ind_comp_of_bijective (hs : Surjective f) (y : K k G) :
    (y.comp f).ind f = y := by
  induction y using induction_Kcl with
  | sub _ _ h h' => rw [map_sub, map_sub, h, h']
  | Kcl Y =>
    rw [comp_Kcl, ind_Kcl hf]
    exact (Y.comp_ind_surjective hs).Kcl

omit hf

@[simp] theorem ind_id : x.ind (.id H) = x := by
  rw [← comp_id x]
  rw [ind_comp_of_bijective (f := .id H) injective_id surjective_id, comp_id]

@[simp] theorem ind_equiv (e : H ≃* G) : x.ind (e : H →* G) = x.comp (e.symm : G →* H) := by
  induction x using induction_Kcl with
  | sub _ _ h h' => rw [map_sub, map_sub, h, h']
  | Kcl X =>
    rw [ind_Kcl e.injective, comp_Kcl]
    exact (X.ind_of_equiv e).Kcl

variable (U : Subgroup G) [U.FiniteIndex]

@[simp] theorem ind_subtype_Kcl (S : FRep k U) :
    S.Kcl.ind U.subtype = (S.ind U.subtype).Kcl :=
  ind_Kcl U.subtype_injective S

@[simp] theorem dim_ind_subtype (y : K k U) :
    (y.ind U.subtype).dim = U.index * y.dim := by
  rw [dim_ind U.subtype_injective, Subgroup.range_subtype]

theorem ind_subtype_trans (J : Subgroup U) [J.FiniteIndex]
    [(J.map U.subtype).FiniteIndex] (y : K k J) :
    (y.ind J.subtype).ind U.subtype =
      (y.comp (J.equivMapOfInjective U.subtype U.subtype_injective).symm).ind
        (J.map U.subtype).subtype := by
  rw [ind_trans J.subtype_injective _ U.subtype_injective, ← ind_equiv,
    ind_trans (MulEquiv.injective _) _ (Subgroup.subtype_injective _)]
  rfl

end K

variable {g : B →* G} (hg : Surjective g)
  (U : Subgroup G) [U.FiniteIndex] [(U.comap g).FiniteIndex]

include hg

theorem iso_comp_ind_subtype (S : FRep k U) :
    ((S.ind U.subtype).comp g).Iso
      ((S.comp (g.subgroupComap U)).ind (U.comap g).subtype) := by
  apply ind_restrict _ 1
  · intro x
    rw [mul_one, one_mul]; rfl
  · intro z
    obtain ⟨t, rfl⟩ := hg z
    exact ⟨t, 1, by rw [map_one]⟩
  · intro t h e
    rw [mul_one, one_mul] at e
    exact ⟨⟨t, show g t ∈ U from e.symm ▸ h.prop⟩, rfl, Subtype.ext e⟩

theorem K.comp_ind_subtype (x : K k U) :
    (x.ind U.subtype).comp g = (x.comp (g.subgroupComap U)).ind (U.comap g).subtype := by
  induction x using K.induction_Kcl with
  | sub _ _ h h' => simp only [map_sub, h, h']
  | Kcl S =>
    rw [ind_subtype_Kcl, comp_Kcl, comp_Kcl, ind_subtype_Kcl]
    exact (iso_comp_ind_subtype hg U S).Kcl

end OAI.NumberTheory.Langlands.FRep
