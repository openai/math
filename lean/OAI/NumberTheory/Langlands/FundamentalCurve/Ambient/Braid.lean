module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Pool

/-!
Given two pools visiting each other in the dock, the site of all pairs matched by a
vertical isomorphism projects by dense views to both pools.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

variable {k l : Type} [Field k] [Field l]
variable {e : Retag k l}
variable {D : Display k} {E B : Display l}

variable (i : View e D B) (j : View (.refl l) E B)

/-- Pair of tests matched by a vertical iso. -/
structure Braid (P : Aff k) where
  x : D.Obj P
  y : E.Obj (e.obj P)
  v : i.obj ⟨_,x⟩ ≅ j.obj ⟨_,y⟩
  base : baseMap v.hom = 𝟙 _

namespace Braid

variable {i j} {P Q : Aff k}
abbrev a (s : Braid i j P) : D.Test := ⟨_,s.x⟩
abbrev b (s : Braid i j P) : E.Test := ⟨_,s.y⟩

/-- Compatible pair of arrows (automatically over a common arrow). -/
@[ext]
structure Hom (s : Braid i j P) (t : Braid i j Q) where
  f : s.a ⟶ t.a
  g : s.b ⟶ t.b
  nat : i.map f ≫ t.v.hom = s.v.hom ≫ j.map g

lemma base_g {s : Braid i j P} {t : Braid i j Q} (h : Hom s t) :
    baseMap h.g = e.map (baseMap h.f) := by
  have z := congrArg baseMap h.nat.symm
  rw [baseMap_comp,baseMap_comp,i.base_map,j.base_map,Retag.refl_map,s.base,t.base,
    Category.id_comp,Category.comp_id] at z
  exact z

variable (i j)

/-- The matched-pairs site. -/
def site : Display k where
  Obj := Braid i j
  Arr := Hom
  id _ := ⟨𝟙 _,𝟙 _,by simp⟩
  comp a b := ⟨a.f ≫ b.f,a.g ≫ b.g,by
    rw [i.map_comp,j.map_comp,Category.assoc,b.nat,← Category.assoc,a.nat,Category.assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..) (Category.assoc ..)
  proj f := baseMap f.f
  proj_id _ := baseMap_id _
  proj_comp _ _ := baseMap_comp ..

/-- Projection to the first site. -/
abbrev L : View (.refl k) (site i j) D where
  data X := X.data.x
  map' f := f.f
  id' _ := rfl
  comp' _ _ := rfl
  base' _ := rfl

/-- Projection to the second site. -/
abbrev R : View e (site i j) E where
  data X := X.data.y
  map' f := f.g
  id' _ := rfl
  comp' _ _ := rfl
  base' := base_g

variable {i j} {X Y Z : (site i j).Test}

/-- Comparison. -/
abbrev twin (X : (site i j).Test) :
    i.obj ((L i j).obj X) ≅ j.obj ((R i j).obj X) := X.data.v

lemma natural (f : X ⟶ Y) :
    i.map ((L i j).map f) ≫ (twin Y).hom = (twin X).hom ≫ j.map ((R i j).map f) :=
  f.nat

lemma base_twin (X : (site i j).Test) : baseMap (twin X).hom = 𝟙 _ :=
  X.data.base

lemma ext {f g : X ⟶ Y} (h : (L i j).map f = (L i j).map g)
    (h' : (R i j).map f = (R i j).map g) : f = g :=
  Hom.ext h h'

variable [IsPrest D] [IsPrest E]

lemma cart [Pool j] (f : X ⟶ Y) : Cartesian f := by
  intro Z g p h
  have c := IsPrest.cartesian ((L i j).map f)
  have d := IsPrest.cartesian ((R i j).map f)
  obtain ⟨a,ha,pa⟩ := c.exists_lift ((L i j).map g) p h
  obtain ⟨b,hb,pb⟩ := d.exists_lift ((R i j).map g) (e.map p) (by simp [h])
  have hw : i.map a ≫ (twin X).hom = (twin Z).hom ≫ j.map b := by
    apply (Pool.cart (i := j) ((R i j).map f)).ext
    · simp [base_twin,pa,pb,Retag.refl_map]
    · rw [Category.assoc, ← natural, ← Category.assoc, ← i.map_comp,ha,
        Category.assoc, ← j.map_comp,hb,natural]
  refine ⟨⟨a,b,hw⟩, ⟨ext ha hb,pa⟩, ?_⟩
  rintro k ⟨hk,pk⟩
  exact ext (c.ext (pk.trans pa.symm)
    ((congrArg (L i j).map hk).trans ha.symm))
    (d.ext (((R i j).base_map k).trans (pk ▸ pb.symm))
    ((congrArg (R i j).map hk).trans hb.symm))

variable [Pool i] [Pool j]

instance : IsPrest (site i j) where
  cartesian := cart
  hasLift X P f := by
    obtain ⟨x,p,_,hp⟩ := IsPrest.hasLift ((L i j).obj X) f
    obtain ⟨y,q,_,hq⟩ := IsPrest.hasLift ((R i j).obj X) (e.map f)
    have c : Cartesian (i.map p ≫ (twin X).hom) :=
      (Pool.cart p).comp (.of_iso _)
    have d := Pool.cart (i := j) q
    refine ⟨⟨x,y,c.iso d (Iso.refl _) ?_,c.base_iso ..⟩,⟨p,q,(c.iso_fac ..).symm⟩,cart _,hp⟩
    simp [base_twin,hp,hq,Retag.refl_map]

variable [IsSite B]

lemma dense_L (h : Pool.Visits i j) (h' : Pool.Visits j i) : IsDenseView (L i j) where
  cover X := by
    refine (Pool.visits_cart h h' X).mono ?_
    rintro Z p ⟨Y,u,c⟩
    obtain ⟨y,q,_,hq⟩ := IsPrest.hasLift Y (baseMap (Y := j.obj Y) u)
    have d := Pool.cart (i := j) q
    refine ⟨⟨_,⟨Z.data,y,c.iso d (Iso.refl _) ?_,c.base_iso ..⟩⟩,𝟙 _,p,Category.id_comp _⟩
    simp [hq,Retag.refl_map]

  full {X Y} f := by
    refine ((R i j).comapLocally (Pool.full ((twin X).inv ≫ i.map f ≫ (twin Y).hom))).mono ?_
    rintro Z p ⟨q,w⟩
    refine ⟨⟨(L i j).map p ≫ f,q,?_⟩,rfl⟩
    change i.map _ ≫ (twin Y).hom = (twin Z).hom ≫ j.map q
    rw [w, ← Category.assoc (twin Z).hom, ← natural,i.map_comp]
    simp
  faithful f g e := by
    have eq : j.map ((R i j).map f) = j.map ((R i j).map g) := by
      rw [← cancel_epi (twin _).hom, ← natural, ← natural,e]
    refine ((R i j).comapLocally (Pool.faithful eq)).mono ?_
    intro Z p eq
    exact ext (by simp [e]) eq

lemma dense_R (h : Pool.Visits i j) (h' : Pool.Visits j i) : IsDenseView (R i j) where
  cover X := by
    refine (Pool.visits_cart h' h X).mono ?_
    rintro ⟨P,y⟩
    obtain ⟨P,rfl⟩ := e.obj_bijective.2 P
    rintro p ⟨Y,u,c⟩
    obtain ⟨x,q,_,hq⟩ := IsPrest.hasLift Y (e.pull (baseMap u))
    have d := Pool.cart (i := i) q
    refine ⟨⟨_,⟨x,y,d.iso c (Iso.refl _) ?_,d.base_iso ..⟩⟩,𝟙 _,p,Category.id_comp _⟩
    simp [hq]
  full {X Y} f := by
    refine ((L i j).comapLocally (Pool.full ((twin X).hom ≫ j.map f ≫ (twin Y).inv))).mono ?_
    rintro Z p ⟨q,w⟩
    refine ⟨⟨q,(R i j).map p ≫ f,?_⟩,rfl⟩
    change i.map q ≫ (twin Y).hom = (twin Z).hom ≫ j.map _
    rw [w, ← Category.assoc _ (twin X).hom, natural,j.map_comp]
    simp
  faithful f g e := by
    have eq : i.map ((L i j).map f) = i.map ((L i j).map g) := by
      rw [← cancel_mono (twin _).hom, natural, natural,e]
    refine ((L i j).comapLocally (Pool.faithful eq)).mono ?_
    intro Z p eq
    exact ext eq (by simp [e])

end Braid
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
