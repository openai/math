module
public import OAI.NumberTheory.BSD.AG.Space.Limits

/-!
# Categorical API

Composition and maps on points are definitionally associative. Often one
can work pointwise and `rfl` definitional equalities. Here we give additional
tools, in particular for pullbacks and base change.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

variable {A : Type} [CommRing A]
variable {P Q T U V W X Y Z : Space} {R : LR}

namespace Hom

theorem congr_app {f g : Hom X Y} (e : f = g) (x : X R) :
    f x = g x := by rw [e]

theorem congr_right {f g : Hom X Y} (e : f = g) (k : Hom W X) :
    f.comp k = g.comp k := by rw [e]

theorem congr_left {f g : Hom X Y} (e : f = g) (k : Hom Y Z) :
    k.comp f = k.comp g := by rw [e]

/-- An embedding identifies points with a subset, and plot structure
is the induced one. -/
structure IsEmbedding (f : Hom X Y) : Prop where
  injective : ∀ {R : LR}, Function.Injective (f.app (R := R))
  reflects : ∀ {A : Type} [CommRing A] {p : Family X A},
    Plot Y (fun R i => f (p R i)) → Plot X p

namespace IsEmbedding

variable {f : Hom X Y} {g : Hom Y Z}

theorem comp (hg : g.IsEmbedding) (hf : f.IsEmbedding) : (g.comp f).IsEmbedding where
  injective e := hf.injective (hg.injective e)
  reflects h := hf.reflects (hg.reflects h)

theorem of_comp (h : (g.comp f).IsEmbedding) : f.IsEmbedding where
  injective e := h.injective (congrArg g.app e)
  reflects h' := h.reflects (g.plot h')


theorem cancel (hf : f.IsEmbedding) {a b : Hom W X} (h : f.comp a = f.comp b) :
    a = b :=
  Hom.ext _ _ fun w => hf.injective (congr_app h w)

def lift (hf : f.IsEmbedding) (a : Hom W Y) (h : ∀ {R : LR} (w : W R), ∃ x, f x = a w) :
    Hom W X where
  app w := (h w).choose
  plot {A} _ {p} hp := by
    apply hf.reflects
    have e : (fun R i => f ((h (p R i)).choose)) = fun R i => a (p R i) :=
      funext fun R => funext fun i => (h (p R i)).choose_spec
    rw [e]
    exact a.plot hp

@[simp] theorem comp_lift (hf : f.IsEmbedding) (a : Hom W Y) (h) :
    f.comp (hf.lift a h) = a :=
  Hom.ext _ _ fun w => (h w).choose_spec

theorem exists_lift (hf : f.IsEmbedding) (a : Hom W Y)
    (h : ∀ {R : LR} (w : W R), ∃ x, f x = a w) : ∃ b, f.comp b = a :=
  ⟨_,comp_lift hf a h⟩

theorem isIso (hf : f.IsEmbedding) (h : ∀ {R : LR} (y : Y R), ∃ x, f x = y) :
    f.IsIso := by
  obtain ⟨g,e⟩ := hf.exists_lift (Hom.id Y) h
  exact ⟨g,hf.cancel (congr_right e f),e⟩

end IsEmbedding

theorem isEmbedding_id (X : Space) : (Hom.id X).IsEmbedding where
  injective e := e
  reflects h := h


namespace IsIso

variable {f : Hom X Y} {g : Hom Y Z}

def inv (hf : f.IsIso) : Hom Y X := hf.choose

@[simp] theorem inv_comp (hf : f.IsIso) : hf.inv.comp f = Hom.id X := hf.choose_spec.1

@[simp] theorem comp_inv (hf : f.IsIso) : f.comp hf.inv = Hom.id Y := hf.choose_spec.2

@[simp] theorem inv_apply (hf : f.IsIso) (x : X R) :
    hf.inv (f x) = x := congr_app hf.inv_comp x

@[simp] theorem apply_inv (hf : f.IsIso) (y : Y R) :
    f (hf.inv y) = y := congr_app hf.comp_inv y

theorem isEmbedding (hf : f.IsIso) : f.IsEmbedding :=
  .of_comp (g := hf.inv) (by rw [hf.inv_comp]; exact isEmbedding_id _)

theorem injective (hf : f.IsIso) : Function.Injective (f.app (R := R)) :=
  hf.isEmbedding.injective

theorem surjective (hf : f.IsIso) : Function.Surjective (f.app (R := R)) :=
  fun y => ⟨hf.inv y,hf.apply_inv y⟩

theorem bijective (hf : f.IsIso) : Function.Bijective (f.app (R := R)) :=
  ⟨hf.injective,hf.surjective⟩

theorem isIso_inv (hf : f.IsIso) : hf.inv.IsIso :=
  ⟨f,hf.comp_inv,hf.inv_comp⟩

theorem comp (hg : g.IsIso) (hf : f.IsIso) : (g.comp f).IsIso :=
  ⟨hf.inv.comp hg.inv, Hom.ext _ _ (by simp), Hom.ext _ _ (by simp)⟩


theorem of_comp_left (hg : g.IsIso) (h : (g.comp f).IsIso) : f.IsIso := by
  have h := hg.isIso_inv.comp h
  rwa [← comp_assoc,hg.inv_comp,id_comp] at h

theorem of_comp_right (hf : f.IsIso) (h : (g.comp f).IsIso) : g.IsIso := by
  have h := h.comp hf.isIso_inv
  rwa [comp_assoc,hf.comp_inv,comp_id] at h

theorem affine (hf : f.IsIso) [hx : Affine X] : Affine Y := by
  obtain ⟨A,_,u,hu⟩ := hx.witness
  exact ⟨A,_,_,hf.comp hu⟩

theorem affine_iff (hf : f.IsIso) : Affine X ↔ Affine Y :=
  ⟨fun _ => hf.affine,fun _ => hf.isIso_inv.affine⟩

end IsIso

end Hom

theorem Piece.isEmbedding_incl (p : Piece X) : p.incl.IsEmbedding where
  injective h := Subtype.ext h
  reflects h := h

namespace Cart
variable {a : Hom P X} {b : Hom P Y} {f : Hom X Z} {g : Hom Y Z}

theorem comm_apply (c : Cart a b f g) (x : P R) :
    f (a x) = g (b x) := Hom.congr_app c.comm x

theorem exists_lift (c : Cart a b f g) (u : Hom T X) (v : Hom T Y)
    (e : f.comp u = g.comp v) : ∃ w, a.comp w = u ∧ b.comp w = v :=
  (c.lifts u v e).exists

def lift (c : Cart a b f g) (u : Hom T X) (v : Hom T Y)
    (e : f.comp u = g.comp v) : Hom T P :=
  (c.exists_lift u v e).choose


theorem fst_lift (c : Cart a b f g) (u : Hom T X) (v : Hom T Y)
    (e : f.comp u = g.comp v) : a.comp (c.lift u v e) = u :=
  (c.exists_lift u v e).choose_spec.1

theorem snd_lift (c : Cart a b f g) (u : Hom T X) (v : Hom T Y)
    (e : f.comp u = g.comp v) : b.comp (c.lift u v e) = v :=
  (c.exists_lift u v e).choose_spec.2

theorem hom_ext (c : Cart a b f g) {u v : Hom T P} (h : a.comp u = a.comp v)
    (k : b.comp u = b.comp v) : u = v :=
  (c.lifts (a.comp v) (b.comp v) (Hom.congr_right c.comm v)).unique ⟨h,k⟩ ⟨rfl,rfl⟩

theorem of_lift_ext (e : f.comp a = g.comp b)
    (h : ∀ {T} (u : Hom T X) (v : Hom T Y), f.comp u = g.comp v →
      ∃ w, a.comp w = u ∧ b.comp w = v)
    (k : ∀ {T} (u v : Hom T P), a.comp u = a.comp v → b.comp u = b.comp v → u = v) :
    Cart a b f g where
  comm := e
  lifts u v e := by
    obtain ⟨w,rfl,rfl⟩ := h u v e
    exact ⟨w,⟨rfl,rfl⟩,fun w' e => k _ _ e.1 e.2⟩

theorem flip (c : Cart a b f g) : Cart b a g f :=
  of_lift_ext c.comm.symm
    (fun v u e => by obtain ⟨w,h,k⟩ := c.exists_lift u v e.symm; exact ⟨w,k,h⟩)
    (fun _ _ k h => c.hom_ext h k)


/-- Horizontal paste:
```
P --a--> X --a'--> U
|        |         |
b        f         f'
|        |         |
v        v         v
Y --g--> Z --g'--> V
```
-/
theorem paste {a' : Hom X U} {f' : Hom U V} {g' : Hom Z V}
    (c : Cart a b f g) (c' : Cart a' f f' g') :
    Cart (a'.comp a) b f' (g'.comp g) := by
  refine of_lift_ext ?_ ?_ ?_
  · rw [← Hom.comp_assoc,c'.comm,Hom.comp_assoc,c.comm]
    rfl
  · intro T u v e
    obtain ⟨s,rfl,h⟩ := c'.exists_lift u (g.comp v) e
    obtain ⟨w,rfl,rfl⟩ := c.exists_lift s v h
    exact ⟨w,rfl,rfl⟩
  · intro T u v h k
    refine c.hom_ext (c'.hom_ext h ?_) k
    rw [← Hom.comp_assoc,c.comm,Hom.comp_assoc,k,← Hom.comp_assoc,← c.comm]
    rfl

theorem of_paste {a' : Hom X U} {f' : Hom U V} {g' : Hom Z V}
    (c : Cart (a'.comp a) b f' (g'.comp g)) (c' : Cart a' f f' g')
    (h : f.comp a = g.comp b) : Cart a b f g := by
  refine of_lift_ext h ?_ (fun _ _ i j => c.hom_ext (Hom.congr_left i a') j)
  intro T u v e
  obtain ⟨w,k,rfl⟩ := c.exists_lift (a'.comp u) v
    (by rw [← Hom.comp_assoc,c'.comm,Hom.comp_assoc,e]; rfl)

  exact ⟨w,c'.hom_ext k (by rw [e,← Hom.comp_assoc,h]; rfl),rfl⟩

theorem of_iso (e : f.comp a = g.comp b) (ha : a.IsIso) (hg : g.IsIso) :
    Cart a b f g :=
  of_lift_ext e (fun u v h => by
    let w := ha.inv.comp u
    have hw : a.comp w = u := Hom.congr_right ha.comp_inv u
    exact ⟨w,hw,hg.isEmbedding.cancel (by rw [← Hom.comp_assoc,← e,Hom.comp_assoc,hw,h])⟩)
    (fun _ _ h _ => ha.isEmbedding.cancel h)

theorem isIso (c : Cart a b f g) (hg : g.IsIso) : a.IsIso := by
  obtain ⟨v,h,_⟩ := c.exists_lift (Hom.id X) (hg.inv.comp f) (Hom.congr_right hg.comp_inv f).symm
  refine ⟨v,c.hom_ext (Hom.congr_right h a) (hg.isEmbedding.cancel ?_),h⟩
  rw [← Hom.comp_assoc,← c.comm,Hom.comp_assoc,← Hom.comp_assoc a,h]
  exact c.comm


theorem unique_iso (c : Cart a b f g) {a' : Hom Q X} {b' : Hom Q Y}
    (c' : Cart a' b' f g) :
    ∃ i : Hom P Q, i.IsIso ∧ a'.comp i = a ∧ b'.comp i = b := by
  obtain ⟨i,rfl,rfl⟩ := c'.exists_lift a b c.comm
  obtain ⟨j,h,k⟩ := c.exists_lift a' b' c'.comm
  exact ⟨i,⟨j,c.hom_ext (Hom.congr_right h i) (Hom.congr_right k i),c'.hom_ext h k⟩,rfl,rfl⟩

theorem point_lift (c : Cart a b f g) (x : X R) (y : Y R) (h : f x = g y) :
    ∃ p, a p = x ∧ b p = y := by
  obtain ⟨v,h,k⟩ := c.exists_lift (test x) (test y) (by rw [← test_comp,← test_comp,h])
  exact ⟨_,(Hom.congr_app h _).trans (test_id x),(Hom.congr_app k _).trans (test_id y)⟩

theorem point_ext (c : Cart a b f g) {p q : P R} (h : a p = a q) (k : b p = b q) :
    p = q := by
  have e : test p = test q := c.hom_ext (by rw [← test_comp,← test_comp,h])
    (by rw [← test_comp,← test_comp,k])
  rw [← test_id p,e,test_id]


theorem plot (c : Cart a b f g) {p : Family P A}
    (ha : Plot X (fun R i => a (p R i))) (hb : Plot Y (fun R i => b (p R i))) :
    Plot P p := by
  obtain ⟨v,h,k⟩ := c.exists_lift (ofPlot ha) (ofPlot hb)
    (Hom.ext _ _ fun i => c.comm_apply _)
  exact plot_iff.mpr ⟨v,funext fun R => funext fun i =>
    (c.point_ext (Hom.congr_app h i) (Hom.congr_app k i)).symm⟩

theorem isEmbedding (c : Cart a b f g) (hg : g.IsEmbedding) : a.IsEmbedding where
  injective e := c.point_ext e (hg.injective (by rw [← c.comm_apply,← c.comm_apply,e]))
  reflects h := c.plot h (hg.reflects (by simp_rw [← c.comm_apply]; exact f.plot h))

theorem of_point (h : f.comp a = g.comp b)
    (l : ∀ {R : LR} (x : X R) (y : Y R), f x = g y → ∃ p, a p = x ∧ b p = y)
    (e : ∀ {R : LR} (p q : P R), a p = a q → b p = b q → p = q)
    (k : ∀ {A : Type} [CommRing A] (p : Family P A),
      Plot X (fun R i => a (p R i)) → Plot Y (fun R i => b (p R i)) → Plot P p) :
    Cart a b f g := by
  refine of_lift_ext h ?_ (fun _ _ i j => Hom.ext _ _ fun x =>
    e _ _ (Hom.congr_app i x) (Hom.congr_app j x))
  intro T u v he

  choose p ha hb using fun {R} (t : T R) => l (u t) (v t) (Hom.congr_app he t)
  exact ⟨⟨p,fun hp => k _ (by simp_rw [ha]; exact u.plot hp)
    (by simp_rw [hb]; exact v.plot hp)⟩,Hom.ext _ _ ha,Hom.ext _ _ hb⟩

theorem of_spec (h : f.comp a = g.comp b)
    (l : ∀ {A : Type} [CommRing A] (x : Hom (Spec A) X) (y : Hom (Spec A) Y),
      f.comp x = g.comp y → ∃! p, a.comp p = x ∧ b.comp p = y) :
    Cart a b f g := by
  have ext {R : LR} (p q : P R) (ha : a p = a q) (hb : b p = b q) : p = q := by
    have e : test p = test q :=
      (l (a.comp (test q)) (b.comp (test q)) (Hom.congr_right h (test q))).unique
        ⟨by rw [← test_comp,← test_comp,ha], by rw [← test_comp,← test_comp,hb]⟩ ⟨rfl,rfl⟩
    rw [← test_id p,e,test_id]
  refine of_point h ?_ ext ?_
  · intro R x y e
    obtain ⟨v,h,k⟩ := (l (test x) (test y) (by rw [← test_comp,← test_comp,e])).exists
    exact ⟨_,(Hom.congr_app h _).trans (test_id x),(Hom.congr_app k _).trans (test_id y)⟩
  intro A _ p ha hb
  obtain ⟨v,h,k⟩ := (l (ofPlot ha) (ofPlot hb)
    (Hom.ext _ _ fun i => Hom.congr_app h _)).exists
  exact plot_iff.mpr ⟨v,funext fun R => funext fun i =>
    (ext _ _ (Hom.congr_app h i) (Hom.congr_app k i)).symm⟩


theorem precompose (c : Cart a b f g) {e : Hom Q P} (he : e.IsIso) :
    Cart (a.comp e) (b.comp e) f g :=
  (of_iso (show b.comp e = (Hom.id Y).comp (b.comp e) from rfl) he (Hom.isIso_id _)).paste c

theorem transport (c : Cart a b f g)
    {i : Hom X W} (hi : i.IsIso) {f' : Hom W Z} (h : f'.comp i = f) :
    Cart (i.comp a) b f' g :=
  c.paste (of_iso (show f'.comp i = (Hom.id Z).comp f from h) hi (Hom.isIso_id _))

theorem affine_spec {a : Hom P (Spec A)} {f : Hom (Spec A) Z}
    (c : Cart a b f g) (hg : g.IsAff) : Affine P := by
  obtain ⟨_,hi,_⟩ := c.unique_iso (FP.cart f g)
  exact hi.affine_iff.mpr (hg f)

theorem affine [hx : Affine X] (c : Cart a b f g) (hg : g.IsAff) : Affine P := by
  obtain ⟨B,_,i,hi⟩ := hx.witness
  exact (c.transport hi.isIso_inv (f' := f.comp i)
    (by rw [Hom.comp_assoc,hi.comp_inv]; rfl)).affine_spec hg

theorem isAff (c : Cart a b f g) (hg : g.IsAff) : a.IsAff :=
  fun u => ((FP.cart u a).flip.paste c.flip).flip.affine_spec hg

end Cart

namespace Hom

theorem IsIso.isAff {f : Hom X Y} (hf : f.IsIso) : f.IsAff :=
  fun u => ((FP.cart u f).isIso hf).affine_iff.mpr inferInstance


end Hom

/-- Cancel the right square when given a composite. -/
theorem Cart.factor {a : Hom P U} {a' : Hom W U} {b : Hom P Y}
    {f : Hom W Z} {f' : Hom U V} {g : Hom Y Z} {g' : Hom Z V}
    (c : Cart a b f' (g'.comp g)) (d : Cart a' f f' g') :
    ∃ k : Hom P W, a'.comp k = a ∧ Cart k b f g := by
  obtain ⟨k,rfl,h⟩ := d.exists_lift a (g.comp b) c.comm
  exact ⟨k,rfl,c.of_paste d h⟩

namespace Hom.IsAff

variable {f : Hom X Y} {g : Hom Y Z}

theorem affine [Affine Y] (hf : f.IsAff) : Affine X :=
  (Cart.of_iso (show f.comp (Hom.id X) = (Hom.id Y).comp f from rfl)
    (Hom.isIso_id X) (Hom.isIso_id Y)).flip.affine hf

theorem comp (hg : g.IsAff) (hf : f.IsAff) : (g.comp f).IsAff := by
  intro A _ u
  obtain ⟨_,_,c⟩ := (FP.cart u (g.comp f)).factor (FP.cart u g)
  have := hg u
  exact c.affine hf

end Hom.IsAff


namespace Hom

theorem isIso_of_spec {f : Hom X Y}
    (h : ∀ {A : Type} [CommRing A] (y : Hom (Spec A) Y), ∃! x, f.comp x = y) :
    f.IsIso := by
  have c : Cart f f (Hom.id Y) (Hom.id Y) := Cart.of_spec rfl (by
    intro A _ x y e
    change x = y at e
    subst y
    simpa only [and_self] using h x)
  exact c.isIso (isIso_id _)

theorem reg_id (X : Space) : (Hom.id X).reg = RingHom.id (O X) := rfl

theorem reg_comp (g : Hom Y Z) (f : Hom X Y) : (g.comp f).reg = f.reg.comp g.reg := rfl

def IsIso.regEquiv {f : Hom X Y} (hf : f.IsIso) : O Y ≃+* O X where
  __ := f.reg
  invFun := hf.inv.reg
  left_inv s := congrArg (fun k => k.reg s) hf.comp_inv
  right_inv s := congrArg (fun k => k.reg s) hf.inv_comp

theorem IsIso.bijective_reg {f : Hom X Y} (hf : f.IsIso) : Function.Bijective f.reg :=
  hf.regEquiv.bijective

end Hom

instance : Subsingleton (Hom X (Spec ℤ)) where
  allEq _ _ := Hom.ext _ _ fun _ => Subsingleton.elim _ _

@[implicit_reducible] def Hom.terminal (X : Space) : Hom X (Spec ℤ) :=
  toSpec (Int.castRingHom _)

theorem cart_prod (X Y : Space) :
    Cart (Hom.fst X Y) (Hom.snd X Y) (Hom.terminal X) (Hom.terminal Y) where
  comm := Subsingleton.elim _ _

  lifts u v _ := by
    refine ⟨u.pair v,⟨rfl,rfl⟩,?_⟩
    rintro w ⟨rfl,rfl⟩
    rfl

end OAI.NumberTheory.BSD.AG
