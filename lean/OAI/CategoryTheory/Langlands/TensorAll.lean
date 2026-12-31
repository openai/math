module

public import OAI.NumberTheory.Langlands.TensorCoherence
public import OAI.NumberTheory.Langlands.Shape.Row
public import OAI.NumberTheory.Langlands.ShapeBatch
public import Mathlib.SetTheory.Cardinal.NatCard

/-! Tensor over arbitrary finite types. -/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

namespace tAll

def shape (I : Type*) := Shape.row (Nat.card I)

def index (I : Type*) [Finite I] : (shape I).pos ≃ I :=
  (Shape.rowEquiv _).trans (Finite.equivFin I).symm

def ctx (I : Type*) [Finite I] : Ctx I := ⟨shape I, index I⟩

end tAll

variable {C : Ac} [Tensor C]
variable {I J : Type*} [Finite I] [Finite J]

/-- Big tensor. -/
def tAll (X : I → C) : C :=
  (tAll.ctx I).eval X

def tAllMap {X Y : I → C} (f : ∀ i, Mor (X i) (Y i)) : Mor (tAll X) (tAll Y) :=
  (tAll.shape I).map (fun i => f (tAll.index I i))

def tAllIso {X Y : I → C} (f : ∀ i, IsoA (X i) (Y i)) : IsoA (tAll X) (tAll Y) :=
  (tAll.shape I).iso (fun i => f (tAll.index I i))

def tAllMul (X Y : I → C) :
    IsoA (tAll X ⊗ₒ tAll Y) (tAll fun i => X i ⊗ₒ Y i) :=
  (tAll.shape I).mul (X ∘ tAll.index I) (Y ∘ tAll.index I)

def tAll.perm (e : J ≃ I) : Ctx.Iso (ctx I) ((ctx J).relabel e) :=
  ⟨(index I).trans (e.symm.trans (index J).symm), by
    intro i
    change e (index J ((index J).symm (e.symm (index I i)))) = index I i
    simp⟩

/-- Reorder the tensorands. Position j in the output reads position e(j) in
the input. -/
def tAllPerm (X : I → C) (e : J ≃ I) : IsoA (tAll X) (tAll fun j => X (e j)) :=
  (tAll.perm e).coh X

def tAll.rest (i : I) : Ctx I :=
  (ctx {j // j ≠ i}).relabel Subtype.val

def tAll.peel (i : I) : Ctx.Iso (ctx I) ((Ctx.leaf i).pair (rest i)) :=
  .symm <| by
    let f : Unit ⊕ (shape {j // j ≠ i}).pos → I :=
      Sum.elim (fun _ => i) (fun h => (index {j // j ≠ i} h).1)
    have hf : Function.Bijective f := by
      constructor
      · rintro (_|a) (_|b) h
        · rfl
        · exact ((index {j // j ≠ i} b).2 h.symm).elim
        · exact ((index {j // j ≠ i} a).2 h).elim
        · exact congrArg _ ((index {j // j ≠ i}).injective (Subtype.ext h))
      · intro j
        by_cases h : j = i
        · exact ⟨.inl (), h.symm⟩
        · refine ⟨.inr ((index {j // j ≠ i}).symm ⟨j, h⟩), ?_⟩
          simp [f]
    exact ⟨(Equiv.ofBijective f hf).trans (index I).symm, fun k => (index I).apply_symm_apply (f k)⟩

def tAllPeel (X : I → C) (i : I) :
    IsoA (tAll X) (X i ⊗ₒ tAll fun j : {j // j ≠ i} => X j) :=
  (tAll.peel i).coh X

variable {X Y Z : I → C}

@[simp] lemma tAllMap_aid (X : I → C) : tAllMap (fun i => aid (X i)) = aid (tAll X) :=
  (tAll.shape I).map_aid _

lemma tAllMap_seq (f : ∀ i, Mor (X i) (Y i)) (g : ∀ i, Mor (Y i) (Z i)) :
    tAllMap (fun i => f i ≫ₐ g i) = tAllMap f ≫ₐ tAllMap g :=
  (tAll.shape I).map_seq _ _

@[simp] lemma tAllIso_hom (f : ∀ i, IsoA (X i) (Y i)) :
    (tAllIso f).hom = tAllMap fun i => (f i).hom := rfl
@[simp] lemma tAllIso_inv (f : ∀ i, IsoA (X i) (Y i)) :
    (tAllIso f).inv = tAllMap fun i => (f i).inv := rfl

end OAI.CategoryTheory.Langlands
