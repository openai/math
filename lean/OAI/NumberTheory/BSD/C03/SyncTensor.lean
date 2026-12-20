module

public import OAI.NumberTheory.BSD.C03.SyncChartOps
public import OAI.NumberTheory.BSD.C03.Tensor
public import OAI.NumberTheory.BSD.Cat.TensPi
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Tensoring arrows compatible with specialization

If specialization commutes with cylinders, we can specialize
a tensor of two compatible arrows. We give the argument with
the cylinder rule stated at the canonical links but allow all links
in the conclusion, to ease tensor calculations.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.SyncChart

private theorem rel_prodTens {C D : Stage} [C.Tensor] [D.Tensor]
    {F : AddFun C D} [F.Monoidal] {X Y Z : C.Obj} {x y z : D.Obj}
    (l : F.Link X x) (m : F.Link Y y) (n : F.Link Z z) :
    ((l.prod m).tens n).relHom ((l.tens n).prod (m.tens n))
      (X.prodTens Y Z).hom (x.prodTens y z).hom :=
  ((l.rel_fst m).tens n.rel_id).prod ((l.rel_snd m).tens n.rel_id)

private theorem graph_tens_id {C : Stage} [C.Tensor] {x y : C.Obj} (f : x ⟶ₒ y) (z : C.Obj) :
    (x.prodTens y z).hom.map (z.tensRight.cut f.graph) = (f ⊗ₕ z.id).graph :=
  (z.tensRight.root_rel_map f).graph

variable {A : AC} [A.Tensor] {S : Stage} [S.Tensor]
  (Q : SyncChart A S) [Q.F.Monoidal]

class TGood : Prop where
  cyl (B D : A.Bundle) (U : B.Cut) :
    Q.spec' (B ⊗ᵦ D) ((Q.link B).tens (Q.link D)) (D.fiber.tensRight.cut U) =
      (Q.obj D).tensRight.cut (Q.spec B U)

variable (B D E : A.Bundle) {x y z : S.Obj} (l : Q.F.Link B.obj x)
  (m : Q.F.Link D.obj y) (n : Q.F.Link E.obj z)

theorem spec'_cyl [Q.TGood] (U : B.Cut) :
    Q.spec' (B ⊗ᵦ D) (l.tens m) (D.fiber.tensRight.cut U) =
      y.tensRight.cut (Q.spec' B l U) := by
  have ej := (((Q.link B).rel_change l).hom.tens ((Q.link D).rel_change m).hom)
  rw [Iso.refl_hom, Iso.refl_hom, id_tens_id] at ej
  rw [← Q.change_spec' _ ((Q.link B).tens (Q.link D)), TGood.cyl,
    ((((Q.link B).tens (Q.link D)).rel_change (l.tens m)).hom.unique ej),
    tensRight_cut, Hom.map_tens, Hom.map_top, Iso.range_hom, tensRight_cut]
  rfl

variable [Q.Good]

theorem sync_braid :
    Q.Sync (B ⊗ᵦ D) (D ⊗ᵦ B) (l.tens m) (m.tens l)
      (B.fiber.braid D.fiber).hom (x.braid y).hom :=
  Q.sync_hom ⟨_, _, (B.link.rel_braid D.link).hom⟩ _ _ (l.rel_braid m).hom

theorem sync_prodTens :
    Q.Sync ((B ×ᵦ D) ⊗ᵦ E) ((B ⊗ᵦ E) ×ᵦ (D ⊗ᵦ E))
      ((l.prod m).tens n) ((l.tens n).prod (m.tens n))
      (B.fiber.prodTens D.fiber E.fiber).hom (x.prodTens y z).hom :=
  Q.sync_hom ⟨_, _, rel_prodTens B.link D.link E.link⟩ _ _ (rel_prodTens l m n)

variable {Q B D l m} [Q.TGood] {f : B.fiber ⟶ₒ D.fiber} {f' : x ⟶ₒ y}

theorem Sync.tens_id (hf : Q.Sync B D l m f f') :
    Q.Sync (B ⊗ᵦ E) (D ⊗ᵦ E) (l.tens n) (m.tens n)
      (f ⊗ₕ E.fiber.id) (f' ⊗ₕ z.id) := by
  have h := (Q.sync_prodTens B D E l m n).spec'_map
    (Iso.injective _) (Iso.injective _) (E.fiber.tensRight.cut f.graph)
  rw [Q.spec'_cyl, hf.eq, graph_tens_id, graph_tens_id] at h
  exact h

theorem Sync.id_tens (hf : Q.Sync B D l m f f') :
    Q.Sync (E ⊗ᵦ B) (E ⊗ᵦ D) (n.tens l) (n.tens m)
      (E.fiber.id ⊗ₕ f) (z.id ⊗ₕ f') := by
  have h := ((Q.sync_braid D E m n).comp (hf.tens_id E n)).comp
    (Q.sync_braid E B n l)
  rw [braid_nat, braid_nat, Hom.assoc, Hom.assoc,
    braid_braid, braid_braid] at h
  exact h

variable {E n}

theorem Sync.tens (hf : Q.Sync B D l m f f')
    {K : A.Bundle} {w : S.Obj} {k : Q.F.Link K.obj w}
    {g : E.fiber ⟶ₒ K.fiber} {g' : z ⟶ₒ w} (hg : Q.Sync E K n k g g') :
    Q.Sync (B ⊗ᵦ E) (D ⊗ᵦ K) (l.tens n) (m.tens k)
      (f ⊗ₕ g) (f' ⊗ₕ g') := by
  have h := (hf.tens_id K k).comp (hg.id_tens B l)
  simpa only [Hom.tens_comp_tens, Hom.comp_id, Hom.id_comp] using h

end OAI.NumberTheory.BSD.AC.SyncChart
