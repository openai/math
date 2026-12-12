import OAI.CategoryTheory.DG.LabelReflection
import OAI.CategoryTheory.DG.SplitPrismAction

/-!
Pullback preserves reflection of split diagrams. Transport between equal indices respects
projection, splitting and involution.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat

variable {J K : Type*} [Category* J] [Category* K] [HasProjections J] [HasProjections K]
    {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

private lemma CategoryTheory.DG.SplitDiagram.map_inverse {X : SplitDiagram J C} {x y : J} {f : x ⟶ y}
    {g : y ⟶ x}
    (hf : Active f) (hg : Active g) (e : f ≫ g = 𝟙 _) :
    X.map hf ≫ X.map hg = 𝟙 _ := by
  rw [← X.map_comp]
  simpa only [e] using X.map_id x

def CategoryTheory.DG.PreservesCuts.pullIsoObj
    {F G : J ⥤ K} (s : PreservesCuts F) (t : PreservesCuts G)
    (e : F ≅ G) (X : SplitDiagram K C) : s.pullObj X ≅ t.pullObj X where
  hom := (s.pullNat C t e.hom (fun _ => Active.iso _)).app X
  inv := (t.pullNat C s e.inv (fun _ => Active.iso _)).app X
  hom_inv_id := SplitDiagram.Hom.ext (funext fun x =>
    CategoryTheory.DG.SplitDiagram.map_inverse _ _ (e.app x).hom_inv_id)
  inv_hom_id := SplitDiagram.Hom.ext (funext fun x =>
    CategoryTheory.DG.SplitDiagram.map_inverse _ _ (e.app x).inv_hom_id)

namespace CategoryTheory.DG.SplitDiagram
lemma mark_projects {J : Type*} [Category* J] [HasProjections J]
    (P : SplitDiagram J DG.DGCat) {x y : J} {f g : x ⟶ y}
    (hf : Active f) (hg : Active g) (pf : Projects f) (pg : Projects g) :
    P.map hf = P.map hg := by
  obtain ⟨_, h⟩ := HasProjections.proj_unique pf pg
    (Set.ext fun _ => iff_of_true (hf _) (hg _))
  rw [eqToHom_refl, comp_id] at h
  subst g; rfl

end CategoryTheory.DG.SplitDiagram

namespace CategoryTheory.DG.PreservesCuts

variable {I : Type*} [Category* I] [HasProjections I]
  {J : Type*} [Category* J] [HasProjections J]
  {U : I ⥤ J} {X : SplitDiagram J DG.DGCat}

def pullOppositeIso {R : I ⥤ I} {S : J ⥤ J}
    (u : PreservesCuts U) (r : PreservesCuts R) (s : PreservesCuts S)
    (e : R ⋙ U ≅ U ⋙ S) (m : s.oppositePull.obj X ≅ X) :
    r.oppositePull.obj (u.pullObj X) ≅ u.pullObj X :=
  (SplitDiagram.post _ opp).mapIso ((r.comp u).pullIsoObj (u.comp s) e X) ≪≫
    (u.pull DG.DGCat).mapIso m

variable {u : PreservesCuts U} {B : SplitDiagram I DG.DGCat}

theorem transportOpposite_back {Y : SplitDiagram J DG.DGCat} (m : Y ≅ X) (x)
    {W : DG.DGCat} (f : W ⟶ Y.obj x) :
    (f ≫ m.hom.app x) ≫ m.inv.app x = f := by
  have e : m.hom.app x ≫ m.inv.app x = 𝟙 _ :=
    congrArg (fun g => SplitDiagram.Hom.app g x) m.hom_inv_id
  rw [assoc, e, comp_id]

private theorem map_congr {x y : J} {f g : x ⟶ y} {hf : Active f} {hg : Active g}
    (e : f = g) :
    X.map hf = X.map hg := by cases e; rfl

theorem transportOpposite_square (t : B ⟶ u.pullObj X)
    {i j b : I} {x y z : J}
    {A : j ⟶ b} (a : Active A) {D : y ⟶ z} (d : Active D)
    {v : opp.obj (B.obj j) ⟶ B.obj i}
    {w : opp.obj (X.obj y) ⟶ X.obj x}
    {k : B.obj i ⟶ opp.obj (B.obj b)}
    {m : X.obj x ⟶ opp.obj (X.obj z)}
    {P : U.obj j ⟶ y} (p : Active P)
    {C : U.obj b ⟶ z} (c : Active C)
    {q : B.obj i ⟶ X.obj x}
    (hv : v ≫ k = opp.map (B.map a))
    (hw : w ≫ m = opp.map (X.map d)) (iso : IsIso m)
    (hr : q ≫ m = k ≫ opp.map (t.app b ≫ X.map c))
    (g : U.map A ≫ C = P ≫ D) :
    v ≫ q = opp.map (t.app j ≫ X.map p) ≫ w := by
  have n : B.map a ≫ t.app b = t.app j ≫ X.map (u.active a) := t.natural a
  rw [← cancel_mono m, assoc, assoc, hr, hw, ← assoc, hv,
    ← opp.map_comp, ← opp.map_comp, ← assoc, n, assoc, assoc,
    ← X.map_comp, ← X.map_comp]
  exact congrArg (fun f => opp.map (t.app j ≫ f)) (PreservesCuts.map_congr g)

theorem transportOpposite_natural {R : J ⥤ J} {r : PreservesCuts R}
    (l : X ⟶ r.oppositePull.obj X) {x y : J} {p : x ⟶ y} (h : Active p)
    {A B : DG.DGCat} {k : A ⟶ opp.obj B} {f : A ⟶ X.obj x} {g : B ⟶ X.obj (R.obj x)}
    (e : f ≫ l.app x = k ≫ opp.map g) :
    (f ≫ X.map h) ≫ l.app y =
      k ≫ opp.map (g ≫ X.map (r.active h)) := by
  rw [assoc, l.natural, ← assoc, e, assoc, opp.map_comp]; rfl

theorem transportOpposite_post
    {x y z : J} {p : x ⟶ y} (h : Active p)
    {A B : DG.DGCat} {k : A ⟶ opp.obj B} {m : X.obj z ⟶ opp.obj (X.obj y)}
    {f : A ⟶ X.obj z} {g : B ⟶ X.obj x}
    (e : f ≫ m = k ≫ opp.map (g ≫ X.map h))
    {s : J} {n : X.obj z ⟶ opp.obj (X.obj s)}
    {q : y ⟶ s} (a : Active q)
    (v : n = m ≫ opp.map (X.map a)) :
    f ≫ n = k ≫ opp.map (g ≫ X.map (h.comp a)) := by
  rw [v, ← assoc, e, assoc, ← opp.map_comp, assoc, ← X.map_comp]

end CategoryTheory.DG.PreservesCuts

namespace CategoryTheory.DG.SplitDiagram

variable {J : Type*} [Category* J] [HasProjections J] (X : SplitDiagram J DG.DGCat)
  {x x' y y' z z' : J}

def transport (e : x = y) : X.obj x ⟶ X.obj y :=
  eqToHom (congrArg X.obj e)

lemma transport_proj (e : x = y) {f : x ⟶ y} (a : Active f) (p : Projects f) :
    X.transport e = X.map a := by
  cases e
  exact ((X.map_id x).symm.trans (X.mark_projects _ _ (proj_id x) p))

lemma transport_map (d : x = x') (e : y = y') {f : x ⟶ y} {g : x' ⟶ y'}
    (p : Active f) (q : Active g) (h : HEq f g)
    {a : (X.obj x).Obj} {b : (X.obj y).Obj} (r : (X.map p).obj a = b) :
    (X.map q).obj ((X.transport d).obj a) = (X.transport e).obj b := by
  cases d; cases e; cases h; exact r

lemma transport_nullary (r : x = x') (e : y = y') {f : x ⟶ y} {g : x' ⟶ y'}
    (d : IsEmpty (Slot x)) (d' : IsEmpty (Slot x')) (h : HEq f g) :
    X.nullaryObject d' g = (X.transport e).obj (X.nullaryObject d f) := by
  cases r; cases e; cases h; rfl

lemma transport_splitAt (d : x = x') (e : y = y') (k : z = z')
    {f : x ⟶ y} {g : x ⟶ z} {f' : x' ⟶ y'} {g' : x' ⟶ z'}
    (p : Cuts f g) (q : Cuts g' f') (h : HEq f f') (l : HEq g g')
    {a : (X.obj x).Obj} {b : (X.obj y).Obj} {c : (X.obj z).Obj}
    (v : (X.split p).obj a = (b, c)) :
    (X.split q).obj ((X.transport d).obj a) = ((X.transport k).obj c, (X.transport e).obj b) := by
  cases d; cases e; cases k; cases h; cases l
  exact (DGCat.obj_congr (X.flip p) a).trans (congrArg Prod.swap v)

lemma transport_app {K : Type*} [Category* K] [HasProjections K]
    {F : J ⥤ K} {s : PreservesCuts F} {Y : SplitDiagram K DG.DGCat}
    (t : X ⟶ s.pullObj Y)
    (e : x = y) {w : K} {f : F.obj y ⟶ w} (a : Active f) (p : Projects f)
    (h : F.obj x = w) :
    X.transport e ≫ (t.app y ≫ Y.map a) = t.app x ≫ Y.transport h := by
  cases e
  rw [Y.transport_proj h a p]
  exact id_comp _

lemma transport_involution {r : CutInvolution J} (m : (opInvolution.diagramInvolution r).Equivariant
      X)
    (d : x = x') (e : y = y')
    {p : r.swap.obj y ⟶ z} (q : Active p) (proj : Projects p)
    {f : x ⟶ z} {g : x' ⟶ r.swap.obj y'}
    (v : Active f) (w : Active g) (he : HEq f g)
    {t : opp.obj (X.obj x') ⟶ X.obj y'}
    (h : t ≫ m.component y' = opp.map (X.map w))
    {a : (X.obj x).Obj} {b : (X.obj y).Obj}
    (u : (X.map v).obj a = (m.component y ≫ opp.map (X.map q)).obj b) :
    t.obj ((X.transport d).obj a) = (X.transport e).obj b := by
  cases d; cases e
  obtain ⟨rfl, r⟩ := HasProjections.proj_unique (proj_id _) proj
    (Set.ext fun i => iff_of_true (Active.id _ i) (q i))
  cases he
  rw [← X.transport_proj rfl q proj] at u
  exact (obj_bijective (m.component y)).1 ((obj_congr h a).trans u)

end CategoryTheory.DG.SplitDiagram

end

end OAI
