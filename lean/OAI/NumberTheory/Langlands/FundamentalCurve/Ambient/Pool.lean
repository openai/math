module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SitesView

/-!
Comparing two pools of realized tests within a common display.
Visits means members of one pool can locally map to members of the other.
If both ways, locally obtain composites i→j→i; further locally arrange
the composite cartesian by lifting from the first pool.
But then the first arrow was itself cartesian:
after factoring through a cartesian arrow in the second pool,
we may assume base iso, then get a retraction and use idempotent rigidity.
Thus each member of one locally identifies with a member of the other
(using cartesian restriction of these targets).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

variable {k l m : Type} [Field k] [Field l] [Field m]
variable {e : Retag k m} {d : Retag l m}
variable {D : Display k} {E : Display l} {B : Display m}

/-- Full faithfulness locally, separated target on source, all images cartesian. -/
class Pool (i : View e D B) : Prop where
  cart {X Y : D.Test} (f : X ⟶ Y) : Cartesian (i.map f)
  full {X Y} (f : i.obj X ⟶ i.obj Y) :
    Locally X (fun Z p => ∃ q : Z ⟶ Y, i.map q = i.map p ≫ f)
  faithful {X Y : D.Test} {f g : X ⟶ Y} : i.map f = i.map g →
    Locally X (fun _ p => p ≫ f = p ≫ g)
  sep {X Y} {f g : i.obj X ⟶ i.obj Y} :
    Locally X (fun _ p => i.map p ≫ f = i.map p ≫ g) → f = g

scoped instance poolSite (i : View e D B) [Pool i] : IsSiteView i where
  vflat h := ⟨Pool.cart _,by rw [i.base_map];exact h.flat⟩

namespace Pool

def Visits (i : View e D B) (j : View d E B) : Prop :=
  ∀ X, Locally X (fun Z _ => ∃ Y, Nonempty (i.obj Z ⟶ j.obj Y))

variable {i : View e D B} {j : View d E B} [Pool i] [Pool j]

lemma idem {X} {f : i.obj X ⟶ i.obj X} (h : f ≫ f = f) (g : baseMap f = 𝟙 _) :
    f = 𝟙 _ := by
  apply Pool.sep
  refine (Pool.full f).mono ?_
  rintro Y p ⟨q,e⟩
  have c : Cartesian (i.map p ≫ f) := e ▸ Pool.cart q
  obtain ⟨u,w,_⟩ := c.exists_lift (i.map p) (𝟙 _) (by rw [baseMap_comp,g,Category.comp_id,Category.id_comp])
  rw [← w]; simp [h]

lemma split {X} {Y Z : B.Test} (f : Y ⟶ i.obj X) (g : i.obj X ⟶ Z)
    (h : Cartesian (f ≫ g)) (hb : IsIso (baseMap f)) : Cartesian f := by
  obtain ⟨u,w,k⟩ := h.exists_lift g (inv (baseMap f)) (by simp)
  have hf : f ≫ u = 𝟙 _ := h.ext (by simp [k]) (by simp [w])
  have : IsIso f := ⟨u,hf,idem (by rw [Category.assoc, ← Category.assoc f,hf,Category.id_comp])
    (by simp [k])⟩
  exact .of_iso _

lemma cancel [IsPrest D] {X} {Y Z : B.Test} (f : Y ⟶ i.obj X) (g : i.obj X ⟶ Z)
    (h : Cartesian (f ≫ g)) : Cartesian f := by
  have lift : ∀ {P} (b : P ⟶ (i.obj X).base),
      ∃ W, ∃ p : W ⟶ X, ∃ v : P ≅ (i.obj W).base, v.hom ≫ baseMap (i.map p) = b := by
    intro P
    obtain ⟨Q,rfl⟩ := e.obj_bijective.2 P
    intro b
    obtain ⟨_,p,_,w⟩ := IsPrest.hasLift X (e.pull b)
    exact ⟨_,p,Iso.refl _, by rw [i.base_map,w,e.map_pull]; simp⟩
  obtain ⟨W,p,v,r⟩ := lift (baseMap f)
  obtain ⟨u,w,q⟩ := (Pool.cart (i := i) p).exists_lift f v.hom r.symm
  have hu : Cartesian u := split u (i.map p ≫ g)
    (by rw [← Category.assoc,w]; exact h) (by rw [q]; infer_instance)
  exact w ▸ hu.comp (Pool.cart _)

variable [IsPrest D] [IsPrest E] [IsSite B]

lemma visits_cart (h : Visits i j) (h' : Visits j i) (X) :
    Locally X (fun Z _ => ∃ Y, ∃ f : i.obj Z ⟶ j.obj Y, Cartesian f) := by
  refine (h X).bind ?_
  rintro X' p ⟨Y,⟨f⟩⟩
  have l : Locally (j.obj Y)
      (fun Z _ => ∃ Y', ∃ U, Nonempty (Z ⟶ j.obj Y') ∧ Nonempty (j.obj Y' ⟶ i.obj U)) := by
    refine j.mapLocally (h' Y) ?_
    rintro Y' q ⟨U,g⟩ W w
    exact ⟨Y',U,⟨w⟩,g⟩
  refine (i.comapLocally (l.pull f)).bind ?_
  rintro T q ⟨Y',U,⟨u⟩,⟨g⟩⟩
  refine (Pool.full (u ≫ g)).mono ?_
  rintro W p ⟨v,hv⟩
  exact ⟨_,i.map p ≫ u, cancel _ g (by rw [Category.assoc, ← hv]; exact Pool.cart _)⟩

end Pool
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
