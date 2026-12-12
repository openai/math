import OAI.Geometry.Skein.CouponArray.ArrayMaps
import OAI.Geometry.Skein.SpatialAlgebra.AlgebraAction

/-!
A bar algebra assigns enhanced operations to rectangular placements and respects the induced changes
of layout.
-/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory

variable {v : ArrayAction} {P Q : Topology.Prism} {a b c : ArrayIdx}
variable {f : BarFamily P a b} {x : Layout P a} {y : Layout P b}

abbrev cellTensor (T : EnhancedFamily (Rectangles .plain)) (x : Layout P a) :
    IndexedTensor (fun i => T.cat (x.edgeColor i)) :=
  .choose _

structure BarAlgebra (v : ArrayAction) extends EnhancedFamily (Rectangles .plain) where
  barAction {P a b : _} {f : BarFamily P a b} {x y : _} (e : v.Acts f x y)
    (j : Cell b) : SupportedMap (cellTensor toEnhancedFamily x).diagram (dg (y.edgeColor j)).indexed
  scope {P a b : _} {f : BarFamily P a b} {x y : _} (e : v.Acts f x y)
    (j : Cell b) : (barAction e j).support = {i | f.hit i j}
  obj {P a b : _} {f : BarFamily P a b} {x y : _} (e : v.Acts f x y)
    (j : Cell b) (s : x.Cast) : (barAction e j).evalLabels MarkedDG.objectLabels s = v.mapNames e s j
  inert {P a b : _} {f : BarFamily P a b} {x y : _} (e : v.Acts f x y)
    (i j : _) (h : f.Inert) (s : f.hit i j) (t : x.edgeColor i = y.edgeColor j) :
    barAction e j = ((cellTensor toEnhancedFamily x).var i).post
      (eqToHom (congrArg toEnhancedFamily.cat t))
  pull_barAction {P Q a b : _} {f : BarFamily P a b} {x y : _} (e : v.Acts f x y)
    (r : Q ⟶ P) (j : Cell b) :
    (barAction e j).CommSquare (barAction (e.pull r) j) (fun i => pull (x.edgeColor i) r) (pull (y.edgeColor j) r)
  seq {P a b c : _} {f : BarFamily P a b} {g : BarFamily P b c} {x y z : _}
    (e : v.Acts f x y) (e' : v.Acts g y z)
    (d : SupportedMap.DisjointSupports (barAction e)) (k : Cell c) :
    barAction (e.seq e') k = (cellTensor toEnhancedFamily y).substitute (barAction e) d (barAction e' k)

namespace BarAlgebra

lemma disjointUses (A : BarAlgebra v) (e : v.Acts f x y) :
    SupportedMap.DisjointSupports (A.barAction e) := by
  intro j j' hj
  rw [scope, scope, Set.disjoint_left]
  exact fun _ p q => hj (f.right p q)

variable {A B D : BarAlgebra v}

/-- `BarAlgebra` map. -/
structure Hom (A B : BarAlgebra
      v) extends EnhancedFamily.Hom A.toEnhancedFamily B.toEnhancedFamily where
  barAction_sq {P a b : _} {f : BarFamily P a b} {x y : _} (e : v.Acts f x y) (j) :
    (A.barAction e j).CommSquare (B.barAction e j) (fun i => app (x.edgeColor i)) (app (y.edgeColor j))

lemma Hom.ext {f g : Hom A B}
    (e : ∀ {P : Topology.Prism} (c : EdgeColor P), f.app c = g.app c) : f = g := by
  cases f; cases g
  congr
  exact EnhancedFamily.Hom.ext e

abbrev Hom.lower (f : Hom A B) : A.toEnhancedFamily ⟶ B.toEnhancedFamily := f.toHom

instance : Category (BarAlgebra v) where
  Hom := Hom
  id A := ⟨𝟙 A.toEnhancedFamily, fun e j => .id (A.barAction e j)⟩
  comp f g := ⟨f.lower ≫ g.lower, fun e j => (f.barAction_sq e j).comp (g.barAction_sq e j)⟩
  id_comp _ := Hom.ext (fun _ => id_comp _)
  comp_id _ := Hom.ext (fun _ => comp_id _)
  assoc _ _ _ := Hom.ext (fun _ => assoc ..)

def base (v : ArrayAction) : BarAlgebra v ⥤ EnhancedFamily (Rectangles .plain) where
  obj := toEnhancedFamily
  map f := f.toHom

instance (f : A ⟶ B) [IsIso f] (c : EdgeColor P) : IsIso (f.app c) :=
  inferInstanceAs (IsIso (((base v).map f).app c))

lemma Hom.isIso (f : A ⟶ B)
    (e : ∀ {P : Topology.Prism} (c : EdgeColor P), IsIso (f.app c)) : IsIso f := by
  let h : A.toEnhancedFamily ⟶ B.toEnhancedFamily := f.toHom
  let : IsIso h := h.isIso e
  have ih {P : Topology.Prism} (c : EdgeColor P) : (inv h).app c ≫ f.app c = 𝟙 _ :=
    congrArg (fun k => k.app c) (IsIso.inv_hom_id h)
  have hi {P : Topology.Prism} (c : EdgeColor P) : f.app c ≫ (inv h).app c = 𝟙 _ :=
    congrArg (fun k => k.app c) (IsIso.hom_inv_id h)
  exact ⟨⟨⟨inv h, fun e j => (f.barAction_sq e j).reverse (fun _ => ih _) (hi _)⟩,
    Hom.ext hi, Hom.ext ih⟩⟩

end BarAlgebra

lemma algebra_select (A : SpatialAlgebra.Algebra (Rectangles .plain)) (x : Layout P a) (i : Cell a)
    (c : EdgeColor P) (t : x.edgeColor i = c) :
    A.partialAction (selectOperation x.edgeColor i c t) =
      ((cellTensor A.toEnhancedFamily x).var i).post (eqToHom (congrArg A.cat t)) := by
  subst c
  change A.partialAction (.var x.edgeColor i) = _
  rw [Algebra.partialAction_var]
  apply SupportedMap.ext_eval; intros; simp

def barActionAlgebra (v : ArrayAction) :
    SpatialAlgebra.Algebra (Rectangles .plain) ⥤ BarAlgebra v where
  obj A := {
    toEnhancedFamily := A.toEnhancedFamily
    barAction e j := A.partialAction (v.induce e j)
    scope e j := (A.partialAction_scope _).trans (v.used e j)
    obj e j s := A.partialAction_evaluate _ s
    inert e i j h s t := by rw [(v.inert e i j h s).choose_spec, algebra_select]
    pull_barAction e r j := by rw [v.pull]; exact A.partialAction_pull ..
    seq e e' d k := by rw [v.seq e e' (v.disjointUses e)]; exact A.partialAction_sub ..
  }
  map f := ⟨f.lower, fun e j => f.partialAction_sq (v.induce e j)⟩

end

end OAI.Geometry.Skein.CouponArray
