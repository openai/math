module

public import OAI.NumberTheory.Langlands.CopyArrays
public import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Wiring arrays

We name a few common reindexing/association patterns and their action on
column vectors; this lets us reason about cuts by tuple membership.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open bipro

variable {C : Ac} {I J K : Type*} [Finite I] [Finite J] [Finite K]
  {A : I → Type*} [∀ i, Finite (A i)]

namespace copies

variable (E : C)

def reindex (e : I ≃ J) : IsoA (copies I E) (copies J E) :=
  bipro.reindex (fun _ => E) e

/-- Flatten with a specified decomposition of the target as a product. -/
def packProd (e : K ≃ I × J) : IsoA (copies I (copies J E)) (copies K E) :=
  (flattenProd (fun _ => E)).trans (reindex E e.symm)

/-- Flatten with a specified decomposition of the target as a disjoint union. -/
def pack (e : K ≃ (Σ i, A i)) :
    IsoA (bipro fun i => copies (A i) E) (copies K E) :=
  (flatten (fun _ => E)).trans (reindex E e.symm)

/-- Commute external and internal biproducts. -/
def mix (I : Type*) [Finite I] (X : J → C) :
    IsoA (bipro fun j => copies I (X j)) (copies I (bipro X)) :=
  (flattenProd (fun p : J × I => X p.1)).trans
    ((bipro.reindex (fun p : I × J => X p.2) (Equiv.prodComm J I)).trans
     (flattenProd (fun p : I × J => X p.2)).symm)

variable [Abel C]

@[simp] theorem reindex_inv_tuple (e : I ≃ J) (x : J → El E) :
    (reindex E e).inv (tuple x) = tuple (fun i => x (e i)) := by
  unfold reindex
  exact el_ext fun i => by
    rw [proj_reindex_inv (fun _ => E) e, proj_tuple, proj_tuple]

@[simp] theorem reindex_hom_tuple (e : I ≃ J) (x : I → El E) :
    (reindex E e).hom (tuple x) = tuple (fun j => x (e.symm j)) := by
  apply (reindex E e).inv_monic
  simp

@[simp] theorem packProd_inv_tuple (e : K ≃ I × J) (x : K → El E) :
    (packProd E e).inv (tuple x) = tuple (fun i => tuple (fun j => x (e.symm (i,j)))) := by
  unfold packProd
  exact el_ext fun i => el_ext fun j => by
    simp
    rw [proj_flattenProd_inv (fun _ : I × J => E), proj_tuple]

@[simp] theorem packProd_hom_tuple (e : K ≃ I × J) (x : I → J → El E) :
    (packProd E e).hom (tuple fun i => tuple (x i)) =
      tuple (fun k => x (e k).1 (e k).2) := by
  apply (packProd E e).inv_monic
  simp

@[simp] theorem pack_inv_tuple (e : K ≃ (Σ i, A i)) (x : K → El E) :
    (pack E e).inv (tuple x) = tuple (fun i => tuple (fun j => x (e.symm ⟨i,j⟩))) := by
  unfold pack
  exact el_ext fun i => el_ext fun j => by
    simp
    rw [proj_flatten_inv (fun _ : (Σ i, A i) => E), proj_tuple]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem mix_inv_tuple {X : J → C} (x : I → ∀ j, El (X j)) :
    (mix I X).inv (tuple fun i => tuple (x i)) = tuple (fun j => tuple (fun i => x i j)) := by
  unfold mix
  exact el_ext fun j => el_ext fun i => by
    simp
    rw [proj_flattenProd_inv (fun p : J × I => X p.1)]
    erw [proj_reindex_inv (fun p : I × J => X p.2) (Equiv.prodComm J I)]
    erw [proj_flattenProd_hom (fun p : I × J => X p.2) _ i j, proj_tuple, proj_tuple]

@[simp] theorem pack_hom_tuple (e : K ≃ (Σ i, A i)) (x : ∀ i, A i → El E) :
    (pack E e).hom (tuple fun i => tuple (x i)) =
      tuple (fun k => x (e k).1 (e k).2) := by
  apply (pack E e).inv_monic
  rw [IsoA.hom_inv_apply, pack_inv_tuple, tuple_inj]
  funext i
  rw [tuple_inj]
  funext j
  rw [Equiv.apply_symm_apply]

@[simp] theorem mix_hom_tuple {X : J → C} (x : ∀ j, I → El (X j)) :
    (mix I X).hom (tuple fun j => tuple (x j)) = tuple (fun i => tuple (fun j => x j i)) := by
  apply (mix I X).inv_monic
  rw [IsoA.hom_inv_apply, mix_inv_tuple]

end OAI.NumberTheory.Langlands.copies
