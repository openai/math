module

public import OAI.NumberTheory.BSD.C06.LexCut.Width
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
public import OAI.NumberTheory.BSD.FParts
public import OAI.NumberTheory.BSD.AG.Marks.Defs

import OAI.NumberTheory.BSD.Cat.IsoCut
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Comparing two modules on a diagonal width frame

The **negative** hypothesis of Exposure includes comparison isomorphisms
over a grid of widths, natural for pure marks on each of two parts,
and with a spectator. To compare H entries, one uses such a family
both on ambient modules and on submodules. We record the restriction
to submodules here; `H` consequences separate.

Notations:
* `Reel J`: split an index set J of marker axes into two parts Y,Z,
  and an indexed family of width pairs probing J.
* `c.Compare F G K`: for F on a larger scope (the total axes),
  compare its restriction at the probes of c with G tensor K.
-/

-- For performance of `Module Kalg` synthesis.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C13.Casting

open ShaFiniteness ShaFiniteness.Stage AG
open RankCircuits.EC (Geo)

/-- A split grid of probes. -/
structure Reel (J : Scope) where
  ι : Type
  Y : Scope
  Z : Scope
  parts : FParts₂ Y Z J
  v : ι → Width
  h : ι → Width
  left (i : ι) : GoodWidthIn Y (v i)
  right (i : ι) : GoodWidthIn Z (h i)
  grid : IsGrid J (Set.range fun i => v i + h i)

namespace Reel

variable {E : Geo} {J T : Scope} {C : Stage} [C.Tensor]

section
variable (c : Reel J)

def w (i : c.ι) : Width := c.v i + c.h i

theorem valid (i : c.ι) : GoodWidthIn J (c.w i) :=
  c.grid.valid ⟨i, rfl⟩

/-- Pure-natural comparison, with spectator. -/
structure Compare (F : LexMod (widthChart E T) C) (G : LexMod (widthChart E J) C)
    (K : C.Obj) where
  iso (i : c.ι) : F.eval (c.w i) ≅ₒ G.eval (c.w i) ⊗ₒ K
  nat (i j : c.ι) (s t : MarkVal)
    (hs : s ∈ marks E (c.v j - c.v i)) (ht : t ∈ marks E (c.h j - c.h i)) :
    (iso j).hom ∘ₒ F.act _ _ (s*t) =
      (G.act _ _ (s*t) ⊗ₕ K.id) ∘ₒ (iso i).hom

end

namespace Compare

variable [C.TensorFlat]

open Obj

private theorem split_cut {F G K : C.Obj} (e : F ≅ₒ G ⊗ₒ K)
    {X : F.Cut} {Y : G.Cut} (he : e.hom.comap (Y ⊗ₛ ⊤) = X) :
    ∃ e' : X.sub ≅ₒ Y.sub ⊗ₒ K, (Y.incl ⊗ₕ K.id) ∘ₒ e'.hom = e.hom ∘ₒ X.incl := by
  let f := e.symm.hom ∘ₒ (Y.incl ⊗ₕ K.id)
  have hf : Function.Injective f :=
    e.symm.injective.comp (Hom.tens_id_injective Y.incl_injective K.flat)
  have hr : f.range = X := by
    unfold f
    rw [Hom.range_comp, Hom.range_tens, Cut.range_incl, Hom.range_id,
      ← Iso.hom_comap_eq, he]
  let e' := f.subIso hf hr
  refine ⟨e'.symm, ?_⟩
  ext x
  change (Y.incl ⊗ₕ K.id) (e'.symm x) = e (X.incl x)
  apply e.symm.injective
  rw [e.symm_apply_apply]
  exact (congrArg X.incl (e'.apply_symm_apply x))

variable {c : Reel J} {F : LexMod (widthChart E T) C}
    {G : LexMod (widthChart E J) C} {K : C.Obj}

/-- Restrict comparisons to any pair of corresponding cuts. -/
theorem sub (e : c.Compare F G K) {X : F.Cut} {Y : G.Cut}
    (he : ∀ i, (e.iso i).hom.comap (Y.eval (c.w i) ⊗ₛ ⊤) = X.eval (c.w i)) :
    Nonempty (c.Compare X.sub Y.sub K) := by
  have hex (i : c.ι) :
      ∃ p : X.sub.eval (c.w i) ≅ₒ Y.sub.eval (c.w i) ⊗ₒ K,
        (Y.incl.eval _ ⊗ₕ K.id) ∘ₒ p.hom = (e.iso i).hom ∘ₒ X.incl.eval _ :=
    split_cut _ (he i)
  choose p hp using hex
  refine ⟨⟨p, ?_⟩⟩
  intro i j s t hs ht
  have hinj : Function.Injective (Y.incl.eval (c.w j) ⊗ₕ K.id) :=
    Hom.tens_id_injective (Y.eval _).incl_injective K.flat
  rw [← Hom.cancel_left hinj, ← Hom.assoc, hp,
    Hom.assoc, X.incl.naturality_act, ← Hom.assoc, e.nat i j s t hs ht,
    Hom.assoc, ← hp,
    ← Hom.assoc, ← Hom.assoc (Y.incl.eval _ ⊗ₕ K.id),
    ← Hom.tens_comp, ← Hom.tens_comp, Y.incl.naturality_act]

end Compare
end Reel
end OAI.NumberTheory.BSD.C13.Casting
