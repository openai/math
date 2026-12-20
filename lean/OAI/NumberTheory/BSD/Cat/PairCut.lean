module

public import OAI.NumberTheory.BSD.Cat.Pairing
public import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Mixed tensor product compatibility and cuts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Pairing

open Obj

variable {C D : Stage} [C.Tensor] [D.Tensor]

/-- Amplifying slot objects by a right spectator commutes with appending on
the right (the spectator moves back to its place-by-slot). -/
def tensRight (N : C.Obj) : Pairing N.tensRight N.tensRight (.id C) where
  iso X Y :=
    ((braid (X ⊗ₒ Y) N).trans (assoc N X Y).symm).trans
      ((N.braid X).tens (.refl Y))
  nat {X X' Y Y'} f g := by
    exact ((Sq.mk (braid_nat (f ⊗ₕ g) N.id)).vert
      (Sq.vinv ⟨assoc_nat N.id f g⟩)).vert
      ((Sq.mk (braid_nat N.id f)).tens (Sq.mk rfl))

variable {F G H : AddFun C D} [F.RExact] (P : Pairing F G H)
variable {X Y : C.Obj} {x y : D.Obj} {l : G.Link X x} {m : H.Link Y y}
variable {U : X.Cut} {V : Y.Cut} {u : x.Cut} {v : y.Cut}

-- As in `Grid.CutBasic`.
theorem rel_tens (hu : l.relCut U u) (hv : m.relCut V v) :
    (P.link l m).relCut (U ⊗ₛ V) (u ⊗ₛ v) := by
  let k := G.root U.sub
  let k' := H.root V.sub
  rw [← hu.eq, ← hv.eq, l.cut_eq_map_incl k, m.cut_eq_map_incl k', ← Hom.range_tens]
  exact (P.relHom (k.rel_map l _) (k'.rel_map m _)).range

theorem rel_cross (hu : l.relCut U u) (hv : m.relCut V v) :
    (P.link l m).relCut (U.cross V) (u.cross v) :=
  (P.rel_tens hu m.rel_top).sup (P.rel_tens l.rel_top hv)

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Pairing
