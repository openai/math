import OAI.CategoryTheory.DG.MarkedAdjunctions

/-!
A coherent section assigns values to all arrows from a context and specifies isomorphisms comparing
those values across cuts.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace CoherentSections

open MonoidalCategory BarGluing

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
  (F : SplitDiagram J C) (Φ : C ⥤ DG.DGCat) [Φ.LaxBraided]

structure TensorSegal : Prop where
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q) :
    DGCat.DKEquivalence (Φ.map (F.split d))
  split_right {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q) (X : C) :
    DGCat.DKEquivalence (Φ.map (F.split d ▷ X))

abbrev dgFiber (y : J) : DGCat := Φ.obj (F.obj y)

abbrev unitObj : (Φ.obj (𝟙_ C)).Obj :=
  (LaxMonoidal.ε Φ).obj ⟨⟩

abbrev tensorObj {X Y : C} (a : (Φ.obj X).Obj) (b : (Φ.obj Y).Obj) :
    (Φ.obj (X ⊗ Y)).Obj :=
  (LaxMonoidal.μ Φ X Y).obj (a, b)

def tensorArrow {X Y : C} (a : BundledGrassmannHom (Φ.obj X)) (b : BundledGrassmannHom (Φ.obj Y)) :
    BundledGrassmannHom (Φ.obj (X ⊗ Y)) :=
  (a.pair b).map (LaxMonoidal.μ Φ X Y)

structure InversePair {A : DG.DGCat} (u v : BundledGrassmannHom A) : Prop where
  homogeneous : u.Homogeneous 0
  homogeneous' : v.Homogeneous 0
  at_dst : u.dst = v.src
  at_src : v.dst = u.src
  left_inv : u.compTotal v = .one u.src
  right_inv : v.compTotal u = .one v.src

def Invertible {A : DG.DGCat} (u : BundledGrassmannHom A) : Prop := ∃ v, InversePair u v

@[ext]
structure Section (x : J) where
  val {y : J} (f : x ⟶ y) : (dgFiber F Φ y).Obj
  map_active {y z : J} {g : y ⟶ z} (f : x ⟶ y) (h : Active g) :
    val (f ≫ g) = (Φ.map (F.map h)).obj (val f)
  blank {y : J} (f : x ⟶ y) (e : IsEmpty (Slot y)) :
    (Φ.map (F.unit e).hom).obj (val f) = unitObj Φ
  splitIso {y a b : J} {p : y ⟶ a} {q : y ⟶ b} (f : x ⟶ y) (c : Cuts p q) :
    BundledGrassmannHom (Φ.obj (F.obj a ⊗ F.obj b))
  invertible {y a b : J} {p : y ⟶ a} {q : y ⟶ b} (f : x ⟶ y) (c : Cuts p q) :
    Invertible (splitIso f c)
  src {y a b : J} {p : y ⟶ a} {q : y ⟶ b} (f : x ⟶ y) (c : Cuts p q) :
    (splitIso f c).src = (Φ.map (F.split c)).obj (val f)
  dst {y a b : J} {p : y ⟶ a} {q : y ⟶ b} (f : x ⟶ y) (c : Cuts p q) :
    (splitIso f c).dst = tensorObj Φ (val (f ≫ p)) (val (f ≫ q))
  splitIso_active {y a b y' a' b' : J} {g : y ⟶ y'}
      {l : a ⟶ a'} {r : b ⟶ b'} {p : y ⟶ a} {q : y ⟶ b} {p' : y' ⟶ a'} {q' : y' ⟶ b'}
      (f : x ⟶ y) (c : Cuts p q) (c' : Cuts p' q')
      (hg : Active g) (hl : Active l) (hr : Active r)
      (el : g ≫ p' = p ≫ l) (er : g ≫ q' = q ≫ r) :
    splitIso (f ≫ g) c' = (splitIso f c).map (Φ.map (F.map hl ⊗ₘ F.map hr))
  trivialize {y a b : J} {p : y ⟶ a} {q : y ⟶ b} (f : x ⟶ y) (c : Cuts p q)
      (e : IsEmpty (Slot a)) :
    splitIso f c = BundledGrassmannHom.one ((Φ.map (F.split c)).obj (val f))
  flip {y a b : J} {p : y ⟶ a} {q : y ⟶ b} (f : x ⟶ y) (c : Cuts p q) :
    splitIso f c.flip = (splitIso f c).map (Φ.map (β_ _ _).hom)
  coassoc {y a b c ab bc : J} {i : y ⟶ ab} {j : y ⟶ bc}
      {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
      {l : y ⟶ a} {h : y ⟶ c} (g : x ⟶ y) (d : Cuts p q) (e : Cuts r s)
      (m : Cuts i h) (n : Cuts l j) (e₁ : i ≫ p = l)
      (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s = h) :
    (((splitIso g m).map (Φ.map (F.split d ▷ F.obj c))).compTotal
      (tensorArrow Φ (splitIso (g ≫ i) d) (.one (val (g ≫ h))))).map
        (Φ.map (α_ _ _ _).hom) =
      ((splitIso g n).map (Φ.map (F.obj a ◁ F.split e))).compTotal
        (tensorArrow Φ (.one (val (g ≫ l))) (splitIso (g ≫ j) e))

variable {F Φ}

@[ext]
structure Hom {x : J} (T U : Section F Φ x) where
  component {y : J} (f : x ⟶ y) : BundledGrassmannHom (dgFiber F Φ y)
  src {y : J} (f : x ⟶ y) : (component f).src = T.val f
  dst {y : J} (f : x ⟶ y) : (component f).dst = U.val f
  natural {y z : J} {g : y ⟶ z} (f : x ⟶ y) (h : Active g) :
    component (f ≫ g) = (component f).map (Φ.map (F.map h))
  blank {y : J} (f : x ⟶ y) (e : IsEmpty (Slot y)) :
    component f = .one (T.val f)
  square {y a b : J} {p : y ⟶ a} {q : y ⟶ b} (f : x ⟶ y) (c : Cuts p q) :
    ((component f).map (Φ.map (F.split c))).compTotal (U.splitIso f c) =
      (T.splitIso f c).compTotal (tensorArrow Φ (component (f ≫ p)) (component (f ≫ q)))

variable {x y : J}

abbrev Section.head (T : Section F Φ x) : (dgFiber F Φ x).Obj := T.val (𝟙 x)

abbrev Hom.head {T U : Section F Φ x} (s : CoherentSections.Hom T U) :
    BundledGrassmannHom (dgFiber F Φ x) :=
  s.component (𝟙 x)

@[simps] def Section.push (T : Section F Φ x) (k : x ⟶ y) : Section F Φ y where
  val f := T.val (k ≫ f)
  map_active f h := by rw [← assoc]; exact T.map_active _ h
  blank f e := T.blank _ e
  splitIso f c := T.splitIso (k ≫ f) c
  invertible f c := T.invertible _ c
  src f c := T.src _ c
  dst f c := by simp only [← assoc]; exact T.dst _ c
  splitIso_active f c c' hg hl hr el er := by
    rw [← assoc]
    exact T.splitIso_active _ c c' hg hl hr el er
  trivialize f c e := T.trivialize _ c e
  flip f c := T.flip _ c
  coassoc g d e m n e₁ e₂ e₃ := by
    simp only [← assoc]
    exact T.coassoc _ d e m n e₁ e₂ e₃

@[simps] def Hom.push {T U : Section F Φ x} (s : CoherentSections.Hom T U) (k : x ⟶ y) :
    CoherentSections.Hom (T.push k) (U.push k) where
  component f := s.component (k ≫ f)
  src f := s.src _
  dst f := s.dst _
  natural f h := by rw [← assoc]; exact s.natural _ h
  blank f e := s.blank _ e
  square f c := by simp only [Section.push_splitIso, ← assoc]; exact s.square _ c

lemma Section.push_id (T : Section F Φ x) : T.push (𝟙 _) = T := by
  apply Section.ext <;> funext <;> simp

lemma Section.push_comp {z : J} (T : Section F Φ x) (f : x ⟶ y) (g : y ⟶ z) :
    T.push (f ≫ g) = (T.push f).push g := by
  apply Section.ext <;> funext <;> simp

section Bolt
variable {A B D : DG.DGCat}

private theorem pair_braiding (a : BundledGrassmannHom A) (b : BundledGrassmannHom B) :
    (a.pair b).map (β_ _ _).hom = b.pair a :=
  congrArg BundledGrassmannHom.put (GrassmannH.arrow_braiding a.val b.val)

private theorem pair_associator (a : BundledGrassmannHom A) (b : BundledGrassmannHom B)
    (d : BundledGrassmannHom D) :
    ((a.pair b).pair d).map (α_ _ _ _).hom = a.pair (b.pair d) :=
  congrArg BundledGrassmannHom.put (GrassmannH.arrow_associator a.val b.val d.val)

private lemma ident_eq :
    GrassmannH.ident (𝟙_ DG.DGCat) ⟨⟩ = GrassmannH.unitVec :=
  (GrassmannH.represents_one _ _).unique GrassmannH.represents_unitVec

private theorem pair_leftUnitor (a : BundledGrassmannHom A) :
    ((BundledGrassmannHom.one (A := 𝟙_ DG.DGCat) ⟨⟩).pair a).map (λ_ A).hom = a := by
  apply congrArg BundledGrassmannHom.put
  change GrassmannH.arrow (λ_ _).hom (GrassmannH.pair (GrassmannH.ident (𝟙_ DG.DGCat) ⟨⟩) a.val) =
    a.val
  erw [ident_eq]
  exact GrassmannH.arrow_leftUnitor _

private theorem pair_whiskerRight (a : BundledGrassmannHom A) (b : BundledGrassmannHom B)
    (f : A ⟶ D) :
    (a.pair b).map (f ▷ _) = (a.map f).pair b := by
  rw [← tensorHom_id, BundledGrassmannHom.map_pair, BundledGrassmannHom.map_id]

private theorem pair_whiskerLeft (a : BundledGrassmannHom A) (b : BundledGrassmannHom B)
    (f : B ⟶ D) :
    (a.pair b).map (_ ◁ f) = a.pair (b.map f) := by
  rw [← id_tensorHom, BundledGrassmannHom.map_pair, BundledGrassmannHom.map_id]

end Bolt

section

variable (Φ) {X Y Z : C}

@[simp] lemma tensorArrow_src (a : BundledGrassmannHom (Φ.obj X))
    (b : BundledGrassmannHom (Φ.obj Y)) :
    (tensorArrow Φ a b).src = tensorObj Φ a.src b.src := rfl

@[simp] lemma tensorArrow_dst (a : BundledGrassmannHom (Φ.obj X))
    (b : BundledGrassmannHom (Φ.obj Y)) :
    (tensorArrow Φ a b).dst = tensorObj Φ a.dst b.dst := rfl

lemma tensorArrow_one (x : (Φ.obj X).Obj) (y : (Φ.obj Y).Obj) :
    tensorArrow Φ (.one x) (.one y) = .one (tensorObj Φ x y) := by
  rw [tensorArrow, BundledGrassmannHom.pair_one, BundledGrassmannHom.map_one]

lemma tensorArrow_compose {a b : BundledGrassmannHom (Φ.obj X)}
    {c d : BundledGrassmannHom (Φ.obj Y)}
    (p : a.dst = b.src) (q : c.dst = d.src) :
    tensorArrow Φ (a.compTotal b) (c.compTotal d) = (tensorArrow Φ a c).compTotal
      (tensorArrow Φ b d) := by
  rw [tensorArrow, ← BundledGrassmannHom.compTotal_pair p q, BundledGrassmannHom.map_compTotal]
  · rfl
  · simp [p, q]

lemma tensorArrow_tensor {X' Y' : C} (a : BundledGrassmannHom (Φ.obj X))
    (b : BundledGrassmannHom (Φ.obj Y))
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensorArrow Φ a b).map (Φ.map (f ⊗ₘ g)) =
      tensorArrow Φ (a.map (Φ.map f)) (b.map (Φ.map g)) := by
  rw [tensorArrow, ← BundledGrassmannHom.map_comp, ← LaxMonoidal.μ_natural, BundledGrassmannHom.map_comp, BundledGrassmannHom.map_pair]; rfl

lemma tensorArrow_right (a : BundledGrassmannHom (Φ.obj X)) (b : BundledGrassmannHom (Φ.obj Y))
    (f : X ⟶ Z) :
    (tensorArrow Φ a b).map (Φ.map (f ▷ Y)) = tensorArrow Φ (a.map (Φ.map f)) b := by
  rw [← tensorHom_id, tensorArrow_tensor, Φ.map_id, BundledGrassmannHom.map_id]

lemma tensorArrow_left (a : BundledGrassmannHom (Φ.obj X)) (b : BundledGrassmannHom (Φ.obj Y))
    (f : Y ⟶ Z) :
    (tensorArrow Φ a b).map (Φ.map (X ◁ f)) = tensorArrow Φ a (b.map (Φ.map f)) := by
  rw [← id_tensorHom, tensorArrow_tensor, Φ.map_id, BundledGrassmannHom.map_id]

lemma tensorArrow_flip (a : BundledGrassmannHom (Φ.obj X)) (b : BundledGrassmannHom (Φ.obj Y)) :
    (tensorArrow Φ a b).map (Φ.map (β_ _ _).hom) = tensorArrow Φ b a := by
  rw [tensorArrow, ← BundledGrassmannHom.map_comp, LaxBraided.braided, BundledGrassmannHom.map_comp, pair_braiding]; rfl

lemma tensorArrow_coassoc (a : BundledGrassmannHom (Φ.obj X)) (b : BundledGrassmannHom (Φ.obj Y))
    (c : BundledGrassmannHom (Φ.obj Z)) :
    (tensorArrow Φ (tensorArrow Φ a b) c).map (Φ.map (α_ _ _ _).hom) = tensorArrow Φ a
      (tensorArrow Φ b c) := by
  rw [tensorArrow, tensorArrow, ← pair_whiskerRight, ← BundledGrassmannHom.map_comp,
      ← BundledGrassmannHom.map_comp,
    LaxMonoidal.associativity, BundledGrassmannHom.map_comp, pair_associator, BundledGrassmannHom.map_comp,
    pair_whiskerLeft]; rfl

lemma tensorArrow_unit (a : BundledGrassmannHom (Φ.obj X)) :
    (tensorArrow Φ (.one (unitObj Φ)) a).map (Φ.map (λ_ X).hom) = a := by
  rw [tensorArrow, unitObj, ← BundledGrassmannHom.map_one, ← pair_whiskerRight,
    ← BundledGrassmannHom.map_comp, ← BundledGrassmannHom.map_comp, ← LaxMonoidal.left_unitality, pair_leftUnitor]

lemma tensorObj_tensor {X' Y' : C} (x : (Φ.obj X).Obj) (y : (Φ.obj Y).Obj)
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (Φ.map (f ⊗ₘ g)).obj (tensorObj Φ x y) =
      tensorObj Φ ((Φ.map f).obj x) ((Φ.map g).obj y) :=
  congrArg BundledGrassmannHom.src (tensorArrow_tensor Φ (.one x) (.one y) f g)

end

lemma id_compose {A : DG.DGCat} {x : A.Obj} (a : BundledGrassmannHom A) (e : x = a.src) :
    (BundledGrassmannHom.one x).compTotal a = a := by rw [e,BundledGrassmannHom.one_compTotal]

lemma compose_id {A : DG.DGCat} {x : A.Obj} (a : BundledGrassmannHom A) (e : a.dst = x) :
    a.compTotal (.one x) = a := by rw [← e,BundledGrassmannHom.compTotal_one]

section
variable {A B : DG.DGCat} {u v : BundledGrassmannHom A}

lemma InversePair.flip (p : InversePair u v) : InversePair v u :=
  ⟨p.homogeneous', p.homogeneous, p.at_src, p.at_dst, p.right_inv, p.left_inv⟩

lemma InversePair.invertible (p : InversePair u v) : Invertible u := ⟨v, p⟩

lemma inversePair_one (x : A.Obj) : InversePair (.one x) (.one x) :=
  ⟨BundledGrassmannHom.homogeneous_one _, BundledGrassmannHom.homogeneous_one _, rfl, rfl,
    BundledGrassmannHom.compTotal_one (.one x), BundledGrassmannHom.compTotal_one (.one x)⟩

lemma InversePair.pushforward (p : InversePair u v) (f : A ⟶ B) :
    InversePair (u.map f) (v.map f) := by
  refine ⟨p.homogeneous.map _, p.homogeneous'.map _, congrArg _ p.at_dst, congrArg _ p.at_src, ?_,
      ?_⟩
  · rw [← BundledGrassmannHom.map_compTotal f p.at_dst, p.left_inv, BundledGrassmannHom.map_one]; rfl
  · rw [← BundledGrassmannHom.map_compTotal f p.at_src, p.right_inv, BundledGrassmannHom.map_one]; rfl

lemma InversePair.cancel (p : InversePair u v) (x : BundledGrassmannHom A) (e : v.dst = x.src) :
    u.compTotal (v.compTotal x) = x := by
  rw [← BundledGrassmannHom.assoc p.at_dst e, p.left_inv]
  exact id_compose _ (p.at_src.symm.trans e)

lemma InversePair.cancel' (p : InversePair u v) (x : BundledGrassmannHom A) (e : x.dst = u.src) :
    (x.compTotal u).compTotal v = x := by rw [BundledGrassmannHom.assoc e p.at_dst,p.left_inv,compose_id _ e]

private lemma InversePair.compose_left_inv {u' v' : BundledGrassmannHom A}
    (p : InversePair u v) (q : InversePair u' v') (e : u.dst = u'.src) :
    (u.compTotal u').compTotal (v'.compTotal v) = .one u.src := by
  rw [BundledGrassmannHom.assoc e (by simpa using q.at_dst), q.cancel, p.left_inv]
  exact q.at_src.trans (e.symm.trans p.at_dst)

lemma InversePair.compose {u' v' : BundledGrassmannHom A}
    (p : InversePair u v) (q : InversePair u' v') (e : u.dst = u'.src) :
    InversePair (u.compTotal u') (v'.compTotal v) := by
  have d := q.at_src.trans (e.symm.trans p.at_dst)
  refine ⟨?_, ?_, q.at_dst, p.at_src, p.compose_left_inv q e, q.flip.compose_left_inv p.flip d⟩
  · simpa using p.homogeneous.compTotal q.homogeneous e
  · simpa using q.homogeneous'.compTotal p.homogeneous' d

lemma Invertible.pushforward (p : Invertible u) (f : A ⟶ B) : Invertible (u.map f) := by
  obtain ⟨_, p⟩ := p
  exact (p.pushforward f).invertible

lemma Invertible.compose (p : Invertible u) (q : Invertible v) (e : u.dst = v.src) :
    Invertible (u.compTotal v) := by
  obtain ⟨_, p⟩ := p
  obtain ⟨_, q⟩ := q
  exact (p.compose q e).invertible

lemma Invertible.solve_left (p : Invertible u) (a b : BundledGrassmannHom A)
    (e : u.dst = a.src) (e' : u.dst = b.src) (h : u.compTotal a = u.compTotal b) : a = b := by
  obtain ⟨_, p⟩ := p
  exact (p.flip.cancel _ e).symm.trans ((congrArg _ h).trans (p.flip.cancel _ e'))

lemma Invertible.solve_right (p : Invertible u) (a b : BundledGrassmannHom A)
    (e : a.dst = u.src) (e' : b.dst = u.src) (h : a.compTotal u = b.compTotal u) : a = b := by
  obtain ⟨v, p⟩ := p
  rw [← p.cancel' _ e, ← p.cancel' _ e', h]

lemma InversePair.pair {u' v' : BundledGrassmannHom B}
    (p : InversePair u v) (q : InversePair u' v') :
    InversePair (u.pair u') (v.pair v') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using p.homogeneous.pair q.homogeneous
  · simpa using p.homogeneous'.pair q.homogeneous'
  · simp [p.at_dst, q.at_dst]
  · simp [p.at_src, q.at_src]
  · rw [BundledGrassmannHom.compTotal_pair p.at_dst q.at_dst, p.left_inv, q.left_inv, BundledGrassmannHom.pair_one]; rfl
  · rw [BundledGrassmannHom.compTotal_pair p.at_src q.at_src, p.right_inv, q.right_inv, BundledGrassmannHom.pair_one]; rfl

lemma invertible_tensorArrow {X Y : C} {a : BundledGrassmannHom (Φ.obj X)}
    {b : BundledGrassmannHom (Φ.obj Y)}
    (p : Invertible a) (q : Invertible b) :
    Invertible (tensorArrow Φ a b) := by
  obtain ⟨_, p⟩ := p
  obtain ⟨_, q⟩ := q
  exact ((p.pair q).pushforward _).invertible

end

namespace Hom

variable {T U V : Section F Φ x}

@[simps] def refl (T : Section F Φ x) : CoherentSections.Hom T T where
  component f := .one (T.val f)
  src _ := rfl
  dst _ := rfl
  natural f h := by rw [T.map_active f h,BundledGrassmannHom.map_one]
  blank _ _ := rfl
  square f c := by
    rw [BundledGrassmannHom.map_one, tensorArrow_one, id_compose _ (T.src _ _).symm,
        compose_id _ (T.dst _ _)]

lemma meet (u : CoherentSections.Hom T U) (v : CoherentSections.Hom U V) (f : x ⟶ y) :
    (u.component f).dst = (v.component f).src := by rw [dst,src]

@[simps] def compose (u : CoherentSections.Hom T U) (v : CoherentSections.Hom U V) :
    CoherentSections.Hom T V where
  component f := (u.component f).compTotal (v.component f)
  src _ := u.src _
  dst _ := v.dst _
  natural f h := by rw [u.natural f h,v.natural f h,BundledGrassmannHom.map_compTotal _ (meet ..)]
  blank f e := by
    rw [v.blank f e, compose_id _ (u.dst f), u.blank f e]
  square f c := by
    rw [BundledGrassmannHom.map_compTotal _ (meet ..), tensorArrow_compose _ (meet ..) (meet ..),
        BundledGrassmannHom.assoc, v.square,
      ← BundledGrassmannHom.assoc, u.square, BundledGrassmannHom.assoc] <;>
      simp only [BundledGrassmannHom.map_src, BundledGrassmannHom.map_dst, src, dst, Section.src,
          Section.dst, tensorArrow_src, tensorArrow_dst]

end Hom

variable (Φ)

lemma tensorObj_right {X X' Y : C} (x : (Φ.obj X).Obj) (y : (Φ.obj Y).Obj)
    (f : X ⟶ X') :
    (Φ.map (f ▷ Y)).obj (tensorObj Φ x y) =
      tensorObj Φ ((Φ.map f).obj x) y :=
  congrArg BundledGrassmannHom.src (tensorArrow_right Φ (.one x) (.one y) f)

lemma tensorObj_left {X Y Y' : C} (x : (Φ.obj X).Obj) (y : (Φ.obj Y).Obj)
    (f : Y ⟶ Y') :
    (Φ.map (X ◁ f)).obj (tensorObj Φ x y) =
      tensorObj Φ x ((Φ.map f).obj y) :=
  congrArg BundledGrassmannHom.src (tensorArrow_left Φ (.one x) (.one y) f)

variable {A B D AB BD A' B' D' AB' BD' : C}

abbrev splitLeft (k : AB ⟶ A ⊗ B)
    (u : BundledGrassmannHom (Φ.obj (AB ⊗ D))) (v : BundledGrassmannHom (Φ.obj (A ⊗ B)))
      (d : (Φ.obj D).Obj) :=
  ((u.map (Φ.map (k ▷ D))).compTotal (tensorArrow Φ v (.one d))).map
    (Φ.map (α_ _ _ _).hom)

abbrev splitRight (k : BD ⟶ B ⊗ D)
    (u : BundledGrassmannHom (Φ.obj (A ⊗ BD))) (a : (Φ.obj A).Obj) (v : BundledGrassmannHom
        (Φ.obj (B ⊗ D))) :=
  (u.map (Φ.map (A ◁ k))).compTotal (tensorArrow Φ (.one a) v)

lemma splitLeft_natural
    (k : AB ⟶ A ⊗ B) (k' : AB' ⟶ A' ⊗ B')
    (a : A ⟶ A') (b : B ⟶ B') (d : D ⟶ D') (ab : AB ⟶ AB')
    (comm : ab ≫ k' = k ≫ (a ⊗ₘ b))
    (u : BundledGrassmannHom (Φ.obj (AB ⊗ D))) (v : BundledGrassmannHom (Φ.obj (A ⊗ B)))
    (x : (Φ.obj AB).Obj) (y : (Φ.obj D).Obj)
    (du : u.dst = tensorObj Φ x y) (sv : v.src = (Φ.map k).obj x) :
    (splitLeft Φ k u v y).map (Φ.map (a ⊗ₘ (b ⊗ₘ d))) =
      splitLeft Φ k' (u.map (Φ.map (ab ⊗ₘ d))) (v.map (Φ.map (a ⊗ₘ b))) ((Φ.map d).obj y) := by
  have e : (ab ⊗ₘ d) ≫ (k' ▷ D') = (k ▷ D) ≫ ((a ⊗ₘ b) ⊗ₘ d) := by
    rw [← tensorHom_id, ← tensorHom_id,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, id_comp, comp_id, comm]
  unfold splitLeft
  rw [← BundledGrassmannHom.map_comp, ← Φ.map_comp, ← associator_naturality,
    Φ.map_comp, BundledGrassmannHom.map_comp, BundledGrassmannHom.map_compTotal]
  · rw [tensorArrow_tensor, BundledGrassmannHom.map_one, ← BundledGrassmannHom.map_comp u,
        ← BundledGrassmannHom.map_comp u,
      ← Φ.map_comp, ← Φ.map_comp, e]
  · rw [BundledGrassmannHom.map_dst, du, tensorArrow_src, sv, tensorObj_right]; rfl

lemma splitRight_natural
    (k : BD ⟶ B ⊗ D) (k' : BD' ⟶ B' ⊗ D')
    (a : A ⟶ A') (b : B ⟶ B') (d : D ⟶ D') (bd : BD ⟶ BD')
    (comm : bd ≫ k' = k ≫ (b ⊗ₘ d))
    (u : BundledGrassmannHom (Φ.obj (A ⊗ BD))) (v : BundledGrassmannHom (Φ.obj (B ⊗ D)))
    (x : (Φ.obj A).Obj) (y : (Φ.obj BD).Obj)
    (du : u.dst = tensorObj Φ x y) (sv : v.src = (Φ.map k).obj y) :
    (splitRight Φ k u x v).map (Φ.map (a ⊗ₘ (b ⊗ₘ d))) =
      splitRight Φ k' (u.map (Φ.map (a ⊗ₘ bd))) ((Φ.map a).obj x) (v.map (Φ.map (b ⊗ₘ d))) := by
  have e : (a ⊗ₘ bd) ≫ (A' ◁ k') = (A ◁ k) ≫ (a ⊗ₘ (b ⊗ₘ d)) := by
    rw [← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, id_comp, comp_id, comm]
  unfold splitRight
  rw [BundledGrassmannHom.map_compTotal]
  · rw [tensorArrow_tensor, BundledGrassmannHom.map_one, ← BundledGrassmannHom.map_comp u,
        ← BundledGrassmannHom.map_comp u,
      ← Φ.map_comp, ← Φ.map_comp, e]
  · rw [BundledGrassmannHom.map_dst, du, tensorArrow_src, sv, tensorObj_left]; rfl

end CoherentSections

end

end OAI.CategoryTheory.DG
