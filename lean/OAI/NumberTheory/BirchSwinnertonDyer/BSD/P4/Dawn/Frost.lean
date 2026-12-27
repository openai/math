module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Salon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Lens.Stack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Scenic

/-!
# Alignment under a frozen product

An abstract lemma on products and the square calibration.
A glint aligned on the left, a degree-zero stamp on the right.
Verify stacking with an intended glint on the product
by a pin square and compatibility with class products
at the **top** seals.

We get:
* existence of an aligned stamp on that product, and
* compatibility with class products at **low** for any aligned stamp.

Here products use a socket, always positive-glint first.
Thus even with the positive list on the right, the connector
is in the first variable after the socket's reorder.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section

open _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex
open BSD.SharedCat BSD.P2 BSD.P4.Maneuver

attribute [local instance] Abelian.hasFiniteBiproducts

namespace BSD.P4.Dawn

universe u v k l r s
variable {Λ : Type*} [AddCommGroup Λ] [Preorder Λ] [IsOrderedAddMonoid Λ]

namespace Stamp
variable {A B D : Room.{u,v,k,l,r,s}}
  {X X' : A.View} {Y : B.View} {Z Z' : D.View}
  {x x' : A.P} {y : B.P}
  {m : Socket Λ A B D}
  {a : Stamp A x X 1} {a' : Stamp A x' X' 0} {b : Stamp B y Y 0}
  {c : Stamp D (m.μ.obj x y) Z 1} {c' : Stamp D (m.μ.obj x' y) Z' 0}
  {p : m.outer.obj X Y ⟶ Z} {p' : m.outer.obj X' Y ⟶ Z'}
  {f : Facet X X'} {g : Facet Z Z'}

lemma Cross.frozen
    (lo : Cross m a b c p) (hi : Cross m a' b c' p')
    (h : f.Tight) (k : g.Tight)
    (cmp : (f.map (m.outer.right Y)).Compare g p p')
    (xm : A.Mild X) (xm' : A.Mild X') (ym : B.Mild Y)
    {i : x' ⟶ x}
    (pin : A.rep.map i ≫ a.iso.hom = a'.iso.hom ≫ h.δ 0 1 rfl) :
    D.rep.map (m.μ.map i (𝟙 _)) ≫ c.iso.hom =
      c'.iso.hom ≫ k.δ 0 1 rfl := by
  have := A.lower xm
  have := A.lower xm'
  have := A.lower (A.mild_middle h.ses xm xm')
  have := B.lower ym
  have := a'.proj
  have := b.proj
  have w :
      m.F.map (h.δ 0 1 rfl) (𝟙 _) ≫ join m a b c =
        join m a' b c' ≫ k.δ 0 1 rfl :=
    hi.cup.δ₁ (p'' := (m.reorder f.M Y).hom ≫ cmp.along)
      lo.cup h.ses k.ses
      (by rw [m.naturality_assoc, assoc]; exact _ ≫= cmp.along_f)
      (by rw [m.naturality_assoc, assoc]; exact _ ≫= cmp.along_g)
  rw [← cancel_epi (m.cmp.app x' y).hom, ← m.cmp.naturality_assoc,
    ← join_hom m a b, BiAdd.comp_map_assoc, pin, B.rep.map_id, id_comp,
    ← comp_id b.iso.hom, BiAdd.map_comp, assoc, w, join_hom_assoc]

@[reassoc]
lemma along_hom {n} (a : Stamp A x X n) (i : x' ≅ x) :
    (a.along i).iso.hom = A.rep.map i.hom ≫ a.iso.hom := rfl

lemma along_symm {n} (a : Stamp A x X n) (i : x' ≅ x) :
    (a.along i).along i.symm = a := by
  ext
  simp only [along_hom,Iso.symm_hom,← A.rep.map_comp_assoc,
    Iso.inv_hom_id,A.rep.map_id,id_comp]

lemma along_refl {n} (a : Stamp A x X n) :
    a.along (Iso.refl _) = a := by
  ext
  simp [along_hom]

lemma along_move {n} (a : Stamp A x X n) (i : x' ≅ x) (f : X ≅ X') :
    (a.along i).move f = (a.move f).along i := by
  ext
  simp only [move_hom,along_hom,assoc]

end Stamp

variable {T V : Type*} [Preorder T] [Preorder V]

/-- A family of isomorphisms over a map of preorders. -/
structure Sheet {C : Type*} [Category* C] (X : T ⥤ C) (Z : V ⥤ C) (f : T → V) where
  page {t v} : f t = v → (X.obj t ≅ Z.obj v)
  nat {t v t' v'} (h : f t = v) (k : f t' = v') (i : t ⟶ t') (j : v ⟶ v') :
    X.map i ≫ (page k).hom = (page h).hom ≫ Z.map j

namespace Sheet
variable {C : Type*} [Category* C] {X : T ⥤ C} {Z : V ⥤ C} {f : T → V}
    (s : Sheet X Z f)
    {t v} {p : Pane t} {q : Pane v} (h : p.Projects q f)

def cmp : (p.facet X).Compare (q.facet Z) (s.page h.bottom).hom (s.page h.high).hom where
  a := (s.page (h.arm false)).hom
  b := (s.page (h.arm true)).hom
  pa := s.nat ..
  qb := s.nat ..
  ry := s.nat ..
  sy := s.nat ..

include s h in
lemma tight [Abelian C] (a : (p.facet X).Tight) : (q.facet Z).Tight :=
  a.ses.of_iso (s.page h.bottom)
    (biprod.mapIso (s.page (h.arm false)) (s.page (h.arm true)))
    (s.page h.high)
    (s.cmp h).fm.symm (s.cmp h).gy.symm

end Sheet

namespace Glint

variable {P Q R : Type u} [Category.{0} P] [Preadditive P]
    [Category.{0} Q] [Preadditive Q] [Category.{0} R] [Preadditive R]
    {A : Salon.{k,l} P} {B : Salon.{k,l} Q} {D : Salon.{k,l} R}
    (m : Socket Λ A.room B.room D.room)
    {I K : Type*} [Finite I] [LinearOrder I] [Finite K] [LinearOrder K]
    {X : Sh I T (Obj P)} {Z : Sh K V (Obj R)} {Y : B.room.View}
    {t : T} {v : V} {x : P} {y : Q} {z : R} {W : A.room.View}

/-- Conclusion of a glint product argument. -/
def Weighs (g : Glint Z v z)
    (a : Stamp A.room x W 1) (b : Stamp B.room y Y 0)
    (e : m.μ.obj x y ≅ z) (f : Mix m.outer W Y (film Z v)) : Prop :=
  ∃ c, g.Aligned c ∧ Stamp.Product m a b (c.along e) f

section
variable {m} {a : Stamp A.room x W 1} {b : Stamp B.room y Y 0}
    {f : Mix m.outer W Y (film Z v)}

lemma Weighs.cross {g : Glint Z v z} {e} (w : Weighs m g a b e f)
    {c} (h : g.Aligned c) : Stamp.Product m a b (c.along e) f := by
  obtain ⟨_,h',ok⟩ := w
  rwa [h.unique h']

lemma Weighs.direct {g : Glint Z v (m.μ.obj x y)}
    (w : Weighs m g a b (.refl _) f) :
    ∃ c, g.Aligned c ∧ Stamp.Product m a b c f := by
  obtain ⟨c,h,ok⟩ := w
  exact ⟨_,h,c.along_refl ▸ ok⟩

end

variable {p : Glint X t x} {a : Stamp A.room x (film X t) 1}
    (b : Stamp B.room y Y 0)
    (g : Glint Z v z)

set_option backward.isDefEq.respectTransparency false in
lemma weighs (h : p.Aligned a)
    (xm : ∀ i, A.room.Mild (film X i))
    (ym : B.room.Mild Y)
    {f : T → V}
    (s : Sheet (RΓ X ⋙ m.outer.right Y) (RΓ Z) f)
    (w : p.pane.Projects g.pane f)
    (e : m.μ.obj x y ≅ z) (d : m.μ.obj p.top y ≅ g.top)
    (top : Stamp.Product m (p.hat.stamp A) b ((g.hat.stamp D).along d)
      (s.page w.high))
    (pin : d.hom ≫ g.pin = m.μ.map p.pin (𝟙 _) ≫ e.hom) :
    Weighs m g a b e (s.page w.bottom) := by
  obtain ⟨_,_⟩ := m.right ym
  have tight : g.board.Tight := s.tight w (h.tight.map (m.outer.right Y))
  obtain ⟨c,lo⟩ := Stamp.exists_cross m a b (s.page w.bottom).hom (xm t) ym
    (show (1 : ℤ)+0=1 from rfl)
  have wt := lo.frozen top h.tight tight (s.cmp w) (xm _) (xm _) ym h.eq
  refine ⟨c.along e.symm, ⟨tight, ?_⟩, ?_⟩
  · rw [← cancel_epi ((reps R).map d.hom), Stamp.along_hom,
      ← (reps R).map_comp_assoc, pin]
    erw [Iso.symm_hom, ← (reps R).map_comp_assoc, assoc, Iso.hom_inv_id, comp_id]
    rw [Stamp.along_hom_assoc] at wt
    exact wt
  · erw [c.along_symm e.symm]
    exact lo

end Glint
end BSD.P4.Dawn
end
end

/-!
# Use the lens comparison as product

Instantiate rooms on salons. Product law for stamps:
at seals; at glints with one factor frozen.
-/
@[expose] public section
noncomputable section

open _root_.CategoryTheory CategoryTheory Category Limits Filter
open BSD.SharedCat BSD.P2 BSD.P4.Maneuver
open scoped Cut

attribute [local instance] Abelian.hasFiniteBiproducts

namespace BSD.P4.Dawn

universe u k l
variable {I J K : Type*} [LinearOrder I] [Finite I] [LinearOrder J] [Finite J]
    [LinearOrder K] [Finite K]
    {T U V Λ : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
    [AddCommGroup Λ] [Preorder Λ] [IsOrderedAddMonoid Λ]
    {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
    {r : RayData I W T} {s : RayData J W U} {t : RayData K W V}
    {P Q R : Type u} [Category.{0} P] [Preadditive P]
    [Category.{0} Q] [Preadditive Q] [Category.{0} R] [Preadditive R]
    {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}

local instance (x : T) : CochainLower (film X x) := by unfold film; infer_instance

namespace Lens

lemma flat_chart (p : IsPMat r X) (x i) : Obj.Flat ((X.obj x).obj i) := by
  obtain ⟨f,_,hf⟩ := r.path_final p.repr_high x i
  exact Obj.Flat.colim ((Functor.Final.isColimitWhiskerEquiv f _).symm
    (peek_conv p x i).witness) (fun w => Obj.Flat.of_rep (hf w))

lemma mild (p : IsPMat r X) (x) : Obj.Mild (film X x) where
  lower := inferInstance
  flat i := Obj.Flat.parts ((cech I).parts _ i) (fun j => flat_chart p x j)

end Lens

namespace Salon

variable (A : Salon.{k,l} P) (B : Salon.{k,l} Q) (D : Salon.{k,l} R)
    (μ : BiAdd P Q R)

abbrev chord : Chord A.room B.room D.room where
  μ := μ
  F := μ.day
  cmp := μ.dayReps
  exactLeft := Obj.Flat.left_day μ
  exactRight _ := Obj.right_day μ _

abbrev merge (f : Forker Λ) : Merge Λ A.room B.room D.room :=
  { chord A B D μ with toForker := f }

end Salon

namespace Lens.StackLit

variable {μ : BiAdd P Q R} {τ : TMap₂ T U V} {f : Frame r s t τ}
    (l : StackLit f μ X Y Z) {x : T} {y : U} {z : V}

@[instance_reducible] def wall (h : τ x y = z) :
    Mix μ.day.boxAll (film X x) (film Y y) (film Z z) :=
  l.product h

@[reassoc]
lemma wall_nat (h : τ x y = z)
    {x' y' z'} (h' : τ x' y' = z') (i : x ⟶ x') (j : y ⟶ y') (k : z ⟶ z') :
    μ.day.boxAll.map ((RΓ X).map i) ((RΓ Y).map j) ≫ (l.wall h').hom =
      (l.wall h).hom ≫ (RΓ Z).map k :=
  l.product_nat h h' i j k

set_option backward.isDefEq.respectTransparency false

abbrev moveFirst (y) :
    Sheet (RΓ X ⋙ μ.day.boxAll.right (film Y y)) (RΓ Z) (τ.right y) where
  page := l.wall
  nat h h' i k := by
    have w := l.wall_nat h h' i (𝟙 _) k
    rw [(RΓ Y).map_id] at w
    exact w

abbrev moveSecond (x) :
    Sheet (RΓ Y ⋙ μ.day.boxAll.left (film X x)) (RΓ Z) (τ.left x) where
  page := l.wall
  nat h h' j k := by
    have w := l.wall_nat h h' (𝟙 _) j k
    rw [(RΓ X).map_id] at w
    exact w

end Lens.StackLit

namespace Stamp
section
universe u' v' k' l' r' s'
variable {A B D : Room.{u',v',k',l',r',s'}} {m : Merge Λ A B D}
    {x : A.P} {y : B.P} {X : A.View} {Y : B.View} {Z : D.View}
    {a : Stamp A x X 0} {b : Stamp B y Y 0} {c : Stamp D (m.μ.obj x y) Z 0}
    {p : m.forward.outer.obj X Y ⟶ Z}

lemma Cross.rev₀ (h : Cross m.forward a b c p) :
    Cross m.rev b a c p := by
  refine ⟨rfl, ?_⟩
  intro _ _
  have u : BiAdd.Cup (F := m.F) (𝟙 _ ≫ p) 0 0 0 rfl (join m.forward a b c) := h.cup
  rw [id_comp] at u
  have w := u.flip
  rw [mul_zero,Int.negOnePow_zero,Units.val_one,one_smul] at w
  exact w

lemma Product.rev₀ {i : Mix m.forward.outer X Y Z} (h : Product m.forward a b c i) :
    Product m.rev b a c i.flip :=
  Cross.rev₀ h

end
end Stamp

namespace Lens.StackLit

set_option backward.isDefEq.respectTransparency false

variable {μ : BiAdd P Q R} {τ : TMap₂ T U V} {f : Frame r s t τ}
    (l : StackLit f μ X Y Z) {x : T} {y : U} {z : V}
    (A : Salon.{k,l} P) (B : Salon.{k,l} Q) (D : Salon.{k,l} R)
    (q : Forker Λ) {i j k}

/-- Stamp compatibility for seals. -/
lemma wax (h : τ x y = z)
    (a : Seal X x i) (b : Seal Y y j) (c : Seal Z z k) :
    Stamp.Product (Salon.merge A B D μ q).forward (a.stamp A) (b.stamp B)
      ((c.stamp D).along (l.S.repIsoTo h a.rep b.rep c.rep))
      (l.wall h) := by
  let e := l.S.repIsoTo h a.rep b.rep c.rep
  have w :
      (reps R).map e.hom ≫ c.rep.iso.inv =
        μ.day.map a.rep.iso.inv b.rep.iso.inv ≫ (beam l.S h).hom :=
    (l.S.rel_repIsoTo h a.rep b.rep c.rep).inv
  refine Stamp.of_class _ _ _ _ (a.class_stamp A) (b.class_stamp B) rfl ?_
  change IsClass (μ.day.map a.admitter b.admitter ≫
    μ.day.boxι _ _ 0 0 0 rfl ≫ (𝟙 _ ≫ (l.product h).hom).f 0)
    (𝟙 _ ≫ (reps R).map e.hom ≫ (c.stamp D).iso.hom)
  rw [id_comp,id_comp,Seal.admitter,Seal.admitter,BiAdd.map_comp,
    assoc]
  unfold film
  rw [l.product_entry, ← assoc, ← w,assoc]
  exact (c.class_stamp D).pre _

/-- Stamp compatibility for glints when freezing a single seal on the right. -/
lemma frost (h : τ x y = z)
    {a : Glint X x i} {b : Seal Y y j} {c : Glint Z z k}
    {e : μ.obj i j ≅ k} {a' : Stamp A.room i (film X x) 1}
    (w : Glint.OverRight l.S a b c e.hom)
    (r : a.Aligned a') :
    Glint.Weighs (Salon.merge A B D μ q).forward c a' (b.stamp B) e
      (l.wall h) :=
  Glint.weighs (Salon.merge A B D μ q).forward (b.stamp B) c r
    (mild l.p) (mild l.q _)
    (l.moveFirst y) w.projects e _
    (l.wax A B D q w.projects.high a.hat b c.hat)
    w.square

/-- Likewise when freezing a single seal on the left. -/
lemma frost' (h : τ x y = z)
    {a : Seal X x i} {b : Glint Y y j} {c : Glint Z z k}
    {e : μ.obj i j ≅ k} {b' : Stamp B.room j (film Y y) 1}
    (w : Glint.OverLeft l.S a b c e.hom)
    (r : b.Aligned b') :
    Glint.Weighs (Salon.merge A B D μ q).rev c b' (a.stamp A) e
      (l.wall h).flip :=
  Glint.weighs (Salon.merge A B D μ q).rev (a.stamp A) c r
    (mild l.q) (mild l.p _)
    (l.moveSecond x) w.projects e _
    (l.wax A B D q w.projects.high a b.hat c.hat).rev₀
    w.square

end Lens.StackLit
end BSD.P4.Dawn
end
end

/-!
# Product through the lens

Compatibility of the film products with incidence and exterior
arrows; the four-way coherence.
-/

@[expose] public section
noncomputable section
open _root_.CategoryTheory CategoryTheory Category Limits Filter BSD.P2 BSD.SharedCat

namespace BSD.P4.Dawn

set_option maxHeartbeats 20000

variable {I : Type*} [LinearOrder I] [Finite I]
    {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* C] [Abelian C] {X X' : Sh I T C}
    {t t' : T}

@[reducible] def castUp (X : Sh I T C) (f : t ⟶ t') :
    film X t ⟶ film X t' := (RΓ X).map f

@[reducible] def castMap (i : X ⟶ X') (t) :
    film X t ⟶ film X' t := (cech I).cochainMap (i.app t)

@[reducible] def castSat {d} (u : Sat X X' d) (h : t+d ≤ t') :
    film X t ⟶ film X' t' := (cech I).cochainMap (u.app t t' h)

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
lemma castMap_id (X : Sh I T C) (t) :
    castMap (𝟙 X) t = 𝟙 _ := (cech I).cochainFunctor.map_id _

lemma castSat_id (X : Sh I T C) (t) :
    castSat (Sat.id X) (add_zero t).le = 𝟙 _ := by
  simp only [castSat, Sat.id_app, homOfLE_refl, CategoryTheory.Functor.map_id]
  exact (cech I).cochainFunctor.map_id _

lemma castSat_ofNat (i : X ⟶ X') (t) :
    castSat (Sat.ofNat i) (add_zero t).le = castMap i t := by
  simp [castSat,Sat.ofNat_app,castMap]

end BSD.P4.Dawn

namespace BSD.P4.Dawn.Lens.StackLit
universe a

variable {I J K : Type*} [LinearOrder I] [Finite I] [LinearOrder J] [Finite J]
    [LinearOrder K] [Finite K]
    {T U V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
    {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
    {r : RayData I W T} {s : RayData J W U} {t : RayData K W V}
    {P Q R : Type a} [Category.{0} P] [Preadditive P]
    [Category.{0} Q] [Preadditive Q] [Category.{0} R] [Preadditive R]

    {μ : BiAdd P Q R} {τ : TMap₂ T U V} {m : Frame r s t τ}
    {X X' : Sh I T (Obj P)} {Y Y' : Sh J U (Obj Q)} {Z Z' : Sh K V (Obj R)}
    (l : StackLit m μ X Y Z) {x x' : T} {y y' : U} {z z' : V}
    (h : τ x y = z) {d : T} {e : U} {c : V}
    {f : Sat X X' d} {g : Sat Y Y' e} {k : Sat Z Z' c}
    {i : X ⟶ X'} {j : Y ⟶ Y'} {w : Z ⟶ Z'}

lemma natural_up (h' : τ x' y' = z') (i : x ⟶ x') (j : y ⟶ y') (k : z ⟶ z') :
    (l.wall h).Natural (l.wall h') (castUp X i) (castUp Y j) (castUp Z k) :=
  l.wall_nat h h' i j k

lemma natural_sat (l' : StackLit m μ X' Y' Z') (h' : τ x' y' = z')
    (r : l.S.Rel l'.S f g k)
    (a : x+d ≤ x') (b : y+e ≤ y') (t : z+c ≤ z') :
    (l.wall h).Natural (l'.wall h') (castSat f a) (castSat g b) (castSat k t) :=
  l.product_sat h l' r h' a b t

lemma natural_map (l' : StackLit m μ X' Y' Z') (r : l.S.NatRel l'.S i j w) :
    (l.wall h).Natural (l'.wall h) (castMap i x) (castMap j y) (castMap w z) := by
  rw [← castSat_ofNat, ← castSat_ofNat j, ← castSat_ofNat w]
  exact l.natural_sat h l' h r.ofNat ..

lemma natural_satL (l' : StackLit m μ X' Y Z') (h' : τ x' y = z')
    (r : l.S.Rel l'.S f (Sat.id _) k)
    (a : x+d ≤ x') (t : z+c ≤ z') :
    (l.wall h).Natural (l'.wall h') (castSat f a) (𝟙 _) (castSat k t) := by
  rw [← castSat_id]
  exact l.natural_sat h l' h' r ..

lemma natural_satR (l' : StackLit m μ X Y' Z') (h' : τ x y' = z')
    (r : l.S.Rel l'.S (Sat.id _) g k)
    (a : y+e ≤ y') (t : z+c ≤ z') :
    (l.wall h).Natural (l'.wall h') (𝟙 _) (castSat g a) (castSat k t) := by
  rw [← castSat_id]
  exact l.natural_sat h l' h' r ..

lemma natural_mapL (l' : StackLit m μ X' Y Z') (r : l.S.NatRel l'.S i (𝟙 _) w) :
    (l.wall h).Natural (l'.wall h) (castMap i x) (𝟙 _) (castMap w z) := by
  rw [← castMap_id]
  exact l.natural_map h l' r

lemma natural_mapR (l' : StackLit m μ X Y' Z') (r : l.S.NatRel l'.S (𝟙 _) j w) :
    (l.wall h).Natural (l'.wall h) (𝟙 _) (castMap j y) (castMap w z) := by
  rw [← castMap_id]
  exact l.natural_map h l' r

end BSD.P4.Dawn.Lens.StackLit

namespace BSD.P4.Dawn.Lens

attribute [local instance] Abelian.hasFiniteBiproducts
variable {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
  {I J K M N O : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
  [LinearOrder M] [LinearOrder N] [LinearOrder O]
  [Finite I] [Finite J] [Finite K] [Finite M] [Finite N] [Finite O]
  {T U V L R Λ : Type*}
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
  [AddCommGroup L] [Preorder L] [IsOrderedAddMonoid L]
  [AddCommGroup R] [Preorder R] [IsOrderedAddMonoid R]
  [AddCommGroup Λ] [Preorder Λ] [IsOrderedAddMonoid Λ]

universe g
variable
  {r : RayData I W T} {s : RayData J W U} {t : RayData K W V}
  {r' : RayData M W L} {s' : RayData N W R} {t' : RayData O W Λ}
  {τ : TMap₂ T U L} {υ : TMap₂ U V R} {δ : TMap₂ L V Λ} {ε : TMap₂ T R Λ}
  {f : Frame r s r' τ} {g : Frame s t s' υ} {h : Frame r' t t' δ} {k : Frame r s' t' ε}
  {A B C D E H : Type g}
  [Category.{0} A] [Preadditive A]
  [Category.{0} B] [Preadditive B]
  [Category.{0} C] [Preadditive C]
  [Category.{0} D] [Preadditive D]
  [Category.{0} E] [Preadditive E]
  [Category.{0} H] [Preadditive H]
  {μ : BiAdd A B D} {ν : BiAdd B C E} {ξ : BiAdd D C H} {ζ : BiAdd A E H}
  {X : Sh I T (Obj A)} {Y : Sh J U (Obj B)} {Z : Sh K V (Obj C)}
  {P : Sh M L (Obj D)} {Q : Sh N R (Obj E)} {S : Sh O Λ (Obj H)}

variable {A1 : StackLit f μ X Y P} {A2 : StackLit g ν Y Z Q}
  {A3 : StackLit h ξ P Z S} {A4 : StackLit k ζ X Q S}
  {σ : μ.day.Assoc ν.day ξ.day ζ.day}
  {x : T} {y : U} {z : V} {u : L} {v : R} {a : Λ}

@[reducible] def win
    {I : Type*} [LinearOrder I] [Finite I] {T : Type*} [Preorder T]
    {A : Type*} [Category* A] [Abelian A] (X : Sh I T A) (x d i) :=
  (cech I).π (X.obj x) d i

private lemma cell
    (has : ∀ᶠ p in r.high ×ˢ (s.high ×ˢ t.high), A1.S.AssocAt A2.S A3.S A4.S σ p.1 p.2.1 p.2.2)
    {i j l m n o i' j' l'}
    {w1 : μ.day.obj ((X.obj x).obj i) ((Y.obj y).obj j) ≅ (P.obj u).obj m}
    {w2 : ν.day.obj ((Y.obj y).obj j') ((Z.obj z).obj l') ≅ (Q.obj v).obj n}
    {w3 : ξ.day.obj ((P.obj u).obj m) ((Z.obj z).obj l) ≅ (S.obj a).obj o}
    {w4 : ζ.day.obj ((X.obj x).obj i') ((Q.obj v).obj n) ≅ (S.obj a).obj o}
    (s1 : A1.Focal w1) (s2 : A2.Focal w2) (s3 : A3.Focal w3) (s4 : A4.Focal w4)
    (ei : i=i') (ej : j=j') (el : l=l') (p q rr) :
    ξ.day.map (μ.day.map (win X x p i) (win Y y q j)) (win Z z rr l) ≫
      ξ.day.map w1.hom (𝟙 _) ≫ w3.hom =
      (σ.app _ _ _).hom ≫
        ζ.day.map (win X x p i') (ν.day.map (win Y y q j') (win Z z rr l')) ≫
        ζ.day.map (𝟙 _) w2.hom ≫ w4.hom := by
  subst i' j' l'
  rw [focal_assoc has s1 s2 s3 s4, σ.naturality_assoc]

variable (A1 A2 A3 A4 σ) in
lemma four
    (e1 : τ x y = u) (e2 : υ y z = v) (e3 : δ u z = a) (e4 : ε x v = a)
    (hi : ∀ o, f.L (h.L o) = k.L o)
    (hj : ∀ o, f.R (h.L o) = g.L (k.R o))
    (hl : ∀ o, h.R o = g.R (k.R o))
    (has : ∀ᶠ p in r.high ×ˢ (s.high ×ˢ t.high), A1.S.AssocAt A2.S A3.S A4.S σ p.1 p.2.1 p.2.2) :
    Four σ (A1.wall e1) (A2.wall e2) (A3.wall e3) (A4.wall e4) := by
  constructor
  intro _ _ _
  exact (without_expected_type SplitCell.Extern.roll_assoc σ
    (Partition.joined f.desc) (Partition.joined g.desc)
    (Partition.joined h.desc) (Partition.joined k.desc)
    (A1.extern e1) (A2.extern e2) (A3.extern e3) (A4.extern e4)
    (fun o => cell has (A1.focal e1 _) (A2.focal e2 _) (A3.focal e3 o) (A4.focal e4 o)
      (hi o) (hj o) (hl o)))

end BSD.P4.Dawn.Lens

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
