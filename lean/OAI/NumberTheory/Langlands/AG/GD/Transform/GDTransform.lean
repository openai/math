module

public import OAI.NumberTheory.Langlands.AG.GD.SimplicialPair
public import OAI.NumberTheory.Langlands.AG.GD.Composition
public import OAI.NumberTheory.Langlands.AG.GD.Stable

/-! # Natural isomorphism is an equivalence -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.AG.GD
open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}

namespace Transform
variable {f g h : X ⟶ Y} {a : Map G H f} {b : Map G H g} {c : Map G H h}

def refl (a : Map G H f) : Transform a a := ofEq rfl rfl


private lemma move_right {A : CommAlgCat.{0} k} {x y z u v : H.arr A} {p q r}
    (e : H.comp x y p = H.comp u v q)
    {t} :
    H.comp x (H.comp y z r) t =
      H.comp (H.comp u v q) z (by rw [← e,H.tgt_comp]; exact r) :=
  (H.assoc x y z p (by rwa [tgt_comp])).symm.trans (H.comp_congr e rfl)

private lemma slide {A : CommAlgCat.{0} k} {x y z : H.arr A} {p} (e : y=z) :
    H.comp x y p = H.comp x z (e ▸ p) := H.comp_congr rfl e

def trans (r : Transform a b) (s : Transform b c) : Transform a c where
  obj := {
    app x := H.comp (r.obj.app x) (s.obj.app x) ((r.edge x).link (s.edge x))
    naturality _ _ := by simp
  }
  edge x := (r.edge x).comp (s.edge x)
  natural d := by
    change H.comp (H.comp (r.obj.app _) _ _) _ _ = _
    refine (H.assoc ..).trans ?_
    refine (slide (s.natural d)).trans ?_
    exact (move_right (r.natural d)).trans (H.assoc ..)


private lemma invert_square {A : CommAlgCat.{0} k} {x y u v : H.arr A}
    {p q} (e : H.comp x y p = H.comp u v q)
    {r t} :
    H.comp (H.inv.app x) u r = H.comp y (H.inv.app v) t := by
  refine H.cancel_right (c:=v) (h:=by rwa [tgt_comp]) (i:=by simp) ?_
  refine (H.assoc ..).trans ((slide e.symm).trans ?_)
  have g := H.inv_comp x (by simp)
  refine (H.assoc _ _ _ (by simp) (by rwa [tgt_comp])).symm.trans ?_
  have r1 := H.assoc y (H.inv.app v) v t (by simp)
  refine Eq.trans ?_ r1.symm
  refine Eq.trans ?_ (slide (H.inv_comp v (by simp))).symm
  exact (H.comp_congr g rfl).trans ((H.id_comp (H.tgt.app x) y (by rwa [tgt_id])).trans (H.comp_id ..).symm)


def symm (r : Transform a b) : Transform b a where
  obj := r.obj ≫ H.inv
  edge x := (r.edge x).inv
  natural d := by exact invert_square (r.natural d)


lemma preimage (r : Transform a b) {U} (d : H.Stable U) :
    ptMap f ⁻¹' U = ptMap g ⁻¹' U := by
  ext p
  have ef : r.obj ≫ H.src = f := hom_ext fun _ x => (r.edge x).src
  have eg : r.obj ≫ H.tgt = g := hom_ext fun _ x => (r.edge x).tgt
  generalize r.obj = u at ef eg
  rw [←ef, ←eg, Set.mem_preimage,Set.mem_preimage,ptMap_comp,ptMap_comp]
  exact d _

end Transform
end OAI.NumberTheory.Langlands.AG.GD
