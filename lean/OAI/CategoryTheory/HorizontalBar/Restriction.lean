import OAI.CategoryTheory.HorizontalBar.Composition

/-!
Restriction of bimodule classes along algebra maps extends to morphisms in the homotopy category.
-/

/-! ## Restriction of roles -/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho

variable {A B C D A' B' C' D' : BarAlgebra}
variable {X Y Z W X' Y' Z' W' : BigradedDG.Morita.DGAlgebra}

structure RestrictionModel (M : Bimodule A B) (f : C ⟶ A) (g : D ⟶ B) where
  bimodule : Bimodule C D
  proj : bimodule.HomOver M f g
  vertex_weakEq : WeakEq (proj.app 0 0)
  lifts {X : Bimodule C D} (m : X.HomOver M f g) :
    ∃ u : X ⟶ bimodule, u.app 0 0 ≫ proj.app 0 0 = m.app 0 0

lemma restrictionModel [HasUniversalBars] (M : Bimodule A B) (f : C ⟶ A) (g : D ⟶ B) :
    Nonempty (RestrictionModel M f g) := by
  obtain ⟨s⟩ := HasUniversalBars.nonempty_rightRestriction M g
  obtain ⟨t⟩ := HasUniversalBars.nonempty_rightRestriction s.bimodule.swap f
  refine ⟨⟨t.bimodule.swap, t.proj.swap.thenAlong s.proj (comp_id _) (id_comp _),
    t.vertex_weakEq.comp s.vertex_weakEq, ?_⟩⟩
  intro X m
  obtain ⟨n, h⟩ := s.lifts X f (𝟙 _) (m.change rfl (id_comp _).symm)
  obtain ⟨p, k⟩ := t.lifts X.swap (𝟙 _) (𝟙 _) (n.swap.change rfl (id_comp _).symm)
  refine ⟨p.swap, ?_⟩
  change p.app 0 0 ≫ t.proj.app _ _ ≫ s.proj.app _ _ = _
  rw [←assoc, k]
  exact h _ _

namespace MarkedBimodule

def Restriction (a : MarkedBimodule A B X) (b : MarkedBimodule C D X) (f : C ⟶ A) (g : D ⟶ B) :
    Prop :=
  ∃ u : b.bimodule.HomOver a.bimodule f g, WeakEq (u.app 0 0) ∧ ho (u.app 0 0) ≫ a.marking.hom =
    b.marking.hom

variable {a : MarkedBimodule A B X} {b : MarkedBimodule C D X} {f : C ⟶ A} {g : D ⟶ B}

lemma Restriction.comp {c : MarkedBimodule A' B' X} {h : A' ⟶ C} {j : B' ⟶ D}
    (p : a.Restriction b f g) (q : b.Restriction c h j) :
    a.Restriction c (h ≫ f) (j ≫ g) := by
  obtain ⟨u, w, p⟩ := p
  obtain ⟨v, w', q⟩ := q
  exact ⟨v.thenAlong u rfl rfl, w'.comp w,
    show ho (v.app _ _ ≫ _) ≫ _ = _ from by rw [ho_comp,assoc,p,q]⟩

lemma Restriction.rename (p : a.Restriction b f g) (e : Marking X Y) :
    (a.rename e).Restriction (b.rename e) f g := by
  obtain ⟨u, w, p⟩ := p
  exact ⟨u, w, (assoc ..).symm.trans (congrArg (· ≫ e.hom) p)⟩

lemma Restriction.swap (p : a.Restriction b f g) : a.swap.Restriction b.swap g f := by
  obtain ⟨u, w, p⟩ := p
  exact ⟨u.swap, w, p⟩

lemma Restriction.extTensor {a' : MarkedBimodule A' B' Y} {b' : MarkedBimodule C' D' Y}
    {f' : C' ⟶ A'} {g' : D' ⟶ B'}
    (p : a.Restriction b f g) (p' : a'.Restriction b' f' g') :
    (a.extTensor a').Restriction (b.extTensor b') (f ⊗ₘ f') (g ⊗ₘ g') := by
  obtain ⟨u, w, p⟩ := p
  obtain ⟨v, w', q⟩ := p'
  refine ⟨u.extTensor v, w.tensor w', ?_⟩
  change ho (u.app _ _ ⊗ₘ v.app _ _) ≫ (a.marking.hom ⊗ₘ a'.marking.hom) =
    b.marking.hom ⊗ₘ b'.marking.hom
  rw [ho_tensor, tensorHom_comp_tensorHom, p, q]

def afterRestriction (a : MarkedBimodule A B X) (t : RestrictionModel a.bimodule f g) :
    MarkedBimodule C D X :=
  ⟨t.bimodule, t.vertex_weakEq.isoHo.trans a.marking⟩

lemma restriction_after (a : MarkedBimodule A B X) (t : RestrictionModel a.bimodule f g) :
    a.Restriction (a.afterRestriction t) f g :=
  ⟨_, t.vertex_weakEq, rfl⟩

lemma Restriction.weakEquiv (p : a.Restriction b f g) (t : RestrictionModel a.bimodule f g) :
    b.WeakEquiv (a.afterRestriction t) := by
  obtain ⟨u, w, p⟩ := p
  obtain ⟨v, r⟩ := t.lifts u
  refine ⟨v, t.vertex_weakEq.left.mp (r.symm ▸ w), ?_⟩
  exact (assoc ..).symm.trans (by erw [WeakEq.isoHo_hom, ←ho_comp, r, p])

lemma exists_restriction [HasUniversalBars] (a : MarkedBimodule A B X) (f : C ⟶ A) (g : D ⟶ B) :
    ∃ b, a.Restriction b f g :=
  ⟨_, a.restriction_after (restrictionModel a.bimodule f g).some⟩

end MarkedBimodule

variable [HasUniversalBars]

namespace BimoduleClass

def restrictStrict (f : C ⟶ A) (g : D ⟶ B) : BimoduleClass A B X → BimoduleClass C D X :=
  lift (fun a => (a.afterRestriction (restrictionModel a.bimodule f g).some).bimoduleClass) (by
    intro a b h
    have k :=
      (show b.Restriction a (𝟙 _) (𝟙 _) from h).comp (a.restriction_after
          (restrictionModel a.bimodule f g).some)
    rw [comp_id, comp_id] at k
    exact (k.weakEquiv _).bimoduleClass)

end BimoduleClass

lemma MarkedBimodule.Restriction.bimoduleClass {a : MarkedBimodule A B X} {b : MarkedBimodule C D X}
    {f : C ⟶ A} {g : D ⟶ B}
    (p : a.Restriction b f g) :
    a.bimoduleClass.restrictStrict f g = b.bimoduleClass :=
  (p.weakEquiv _).bimoduleClass.symm

namespace BimoduleClass

variable (r : BimoduleClass A B X) (f : C ⟶ A) (g : D ⟶ B)

lemma restrictStrict_id : r.restrictStrict (𝟙 _) (𝟙 _) = r := by
  obtain ⟨a, rfl⟩ := represented r
  exact MarkedBimodule.Restriction.bimoduleClass (show a.WeakEquiv a from .refl a)

lemma restrictStrict_restrictStrict (h : A' ⟶ C) (j : B' ⟶ D) :
    (r.restrictStrict f g).restrictStrict h j = r.restrictStrict (h ≫ f) (j ≫ g) := by
  obtain ⟨a, rfl⟩ := represented r
  obtain ⟨b, p⟩ := a.exists_restriction f g
  obtain ⟨c, q⟩ := b.exists_restriction h j
  rw [p.bimoduleClass, q.bimoduleClass, (p.comp q).bimoduleClass]

lemma restrictStrict_rename (e : Marking X Y) :
    (r.rename e).restrictStrict f g = (r.restrictStrict f g).rename e := by
  obtain ⟨a, rfl⟩ := represented r
  obtain ⟨b, p⟩ := a.exists_restriction f g
  rw [p.bimoduleClass]
  exact (p.rename e).bimoduleClass

lemma swap_restrictStrict : (r.restrictStrict f g).swap = r.swap.restrictStrict g f := by
  obtain ⟨a, rfl⟩ := represented r
  obtain ⟨b, p⟩ := a.exists_restriction f g
  rw [p.bimoduleClass]
  exact p.swap.bimoduleClass.symm

lemma right_restrictStrict : (r.restrictStrict f g).right = ho (g.app 1) ≫ r.right := by
  obtain ⟨a, rfl⟩ := represented r
  obtain ⟨b, p⟩ := a.exists_restriction f g
  rw [p.bimoduleClass]
  obtain ⟨u, _, p⟩ := p
  change b.bimodule.legR ≫ b.marking.hom = _ ≫ a.bimodule.legR ≫ a.marking.hom
  rw [←p, ←assoc, u.legR, assoc]

lemma left_restrictStrict : (r.restrictStrict f g).left = ho (f.app 1) ≫ r.left := by
  rw [left, swap_restrictStrict, right_restrictStrict]; rfl

lemma extTensor_restrictStrict (s : BimoduleClass A' B' Y) (h : C' ⟶ A') (j : D' ⟶ B') :
    (r.restrictStrict f g).extTensor (s.restrictStrict h j) = (r.extTensor s).restrictStrict
      (f ⊗ₘ h) (g ⊗ₘ j) := by
  obtain ⟨a, rfl⟩ := represented r
  obtain ⟨b, p⟩ := a.exists_restriction f g
  obtain ⟨a', rfl⟩ := represented s
  obtain ⟨b', q⟩ := a'.exists_restriction h j
  rw [p.bimoduleClass, q.bimoduleClass]
  exact (p.extTensor q).bimoduleClass.symm

variable {f g}

lemma restrictStrict_weakEq {M : Bimodule C D} {N : Bimodule A B} (u : M.HomOver N f g)
    (w : WeakEq (u.app 0 0)) :
    (ofBimodule N).restrictStrict f g = (ofBimodule M).rename w.isoHo :=
  MarkedBimodule.Restriction.bimoduleClass ⟨u, w, (comp_id _).trans (id_comp _).symm⟩

lemma restrictStrict_unit (w : WeakEq g) :
    (unit B).restrictStrict (BarAlgebra.reverse.map g) g = (unit D).rename
      ((g.weakEq_app w 1).isoHo) :=
  restrictStrict_weakEq (regular.along g) w

end BimoduleClass

open BimoduleClass

namespace IsClassMap

lemma «over» {f : C ⟶ A} {g : D ⟶ B} {M : Bimodule C D} {N : Bimodule A B} (u : M.HomOver N f g) :
    IsClassMap (ofBimodule M) ((ofBimodule N).restrictStrict f g) (ho (u.app 0 0)) := by
  obtain ⟨t⟩ := restrictionModel N f g
  obtain ⟨v, h⟩ := t.lifts u
  rw [restrictStrict_weakEq t.proj t.vertex_weakEq, ←h, ho_comp]
  exact (map v).comp (.rename ..)

lemma restrictStrict_unit (g : D ⟶ B) :
    IsClassMap (unit D) ((unit B).restrictStrict (BarAlgebra.reverse.map g) g) (ho (g.app 1)) :=
  «over» (regular.along g)

lemma restrictStrict {r : BimoduleClass A B X} {s : BimoduleClass A B Y} {k : DerivedHom X Y}
    (a : IsClassMap r s k)
    (f : C ⟶ A) (g : D ⟶ B) :
    IsClassMap (r.restrictStrict f g) (s.restrictStrict f g) k := by
  induction a with
  | @map M N u =>
    obtain ⟨t⟩ := restrictionModel M f g
    let v := t.proj.thenAlong u (comp_id _) (comp_id _)
    have p := (back (ofBimodule t.bimodule) t.vertex_weakEq.isoHo).comp («over» v)
    change IsClassMap _ _ (_ ≫ ho (t.proj.app _ _ ≫ u.app _ _)) at p
    rw [ho_comp, ←t.vertex_weakEq.isoHo_hom, Iso.inv_hom_id_assoc,
        ←restrictStrict_weakEq t.proj] at p
    exact p
  | rename => rw [restrictStrict_rename]; exact .rename ..
  | comp _ _ p q => exact p.comp q

end IsClassMap

namespace IsComposite

variable {r : BimoduleClass A B X} {s : BimoduleClass B.rev C Y} {t : BimoduleClass A C Z}
variable {i : DerivedHom X Z} {j : DerivedHom Y Z}

attribute [local irreducible] Realization.functor

lemma restrictStrict (k : IsComposite r s t i j)
    (f : A' ⟶ A) (g : B' ⟶ B) (h : C' ⟶ C) (w : WeakEq g) :
    IsComposite (r.restrictStrict f g) (s.restrictStrict (BarAlgebra.reverse.map g) h)
      (t.restrictStrict f h) i j := by
  obtain ⟨a, rfl⟩ := represented r
  obtain ⟨b, rfl⟩ := represented s
  obtain ⟨a', p⟩ := a.exists_restriction f g
  obtain ⟨b', q⟩ := b.exists_restriction (BarAlgebra.reverse.map g) h
  rw [p.bimoduleClass, q.bimoduleClass]
  obtain ⟨u, x, p⟩ := p
  obtain ⟨v, y, q⟩ := q
  obtain ⟨e, rfl, l, r⟩ := k a b rfl rfl
  have d := barTensor.map_weakEq u v w x y
  rw [restrictStrict_rename, restrictStrict_weakEq (barTensor.map u v) d, rename_rename]
  refine RepresentsComposite.isComposite ⟨_, rfl, ?_, ?_⟩
  · rw [Iso.trans_hom, WeakEq.isoHo_hom, ←assoc, ←ho_comp, barTensor.inLeft_map, ho_comp, assoc, l,
        ←p, assoc]
  · rw [Iso.trans_hom, WeakEq.isoHo_hom, ←assoc, ←ho_comp, barTensor.inRight_map, ho_comp, assoc, r,
        ←q, assoc]

lemma exterior (k : IsComposite r s t i j)
    (f : A' ⟶ A) (h : C' ⟶ C) :
    IsComposite (r.restrictStrict f (𝟙 B)) (s.restrictStrict (𝟙 _) h) (t.restrictStrict f h) i
      j := by
  exact k.restrictStrict f (𝟙 B) h (.id _)

lemma seam (k : IsComposite r s t i j) (g : B' ⟶ B) (w : WeakEq g) :
    IsComposite (r.restrictStrict (𝟙 _) g) (s.restrictStrict (BarAlgebra.reverse.map g) (𝟙 _)) t i
      j := by
  simpa only [restrictStrict_id] using k.restrictStrict (𝟙 _) g (𝟙 _) w

lemma narrow (k : IsComposite r s t i j) (g : B' ⟶ B)
    {t' : BimoduleClass A C Z'} {i' : DerivedHom X Z'} {j' : DerivedHom Y Z'}
    (k' : IsComposite (r.restrictStrict (𝟙 _) g) (s.restrictStrict (BarAlgebra.reverse.map g) (𝟙 _))
        t' i' j') :
    ∃ d : DerivedHom Z' Z, IsClassMap t' t d ∧ i' ≫ d = i ∧ j' ≫ d = j := by
  obtain ⟨a, rfl⟩ := represented r
  obtain ⟨b, rfl⟩ := represented s
  obtain ⟨a', p⟩ := a.exists_restriction (𝟙 _) g
  obtain ⟨b', q⟩ := b.exists_restriction (BarAlgebra.reverse.map g) (𝟙 _)
  rw [p.bimoduleClass, q.bimoduleClass] at k'
  obtain ⟨u, _, p⟩ := p
  obtain ⟨v, _, q⟩ := q
  obtain ⟨e, rfl, l, r⟩ := k a b rfl rfl
  obtain ⟨e', rfl, l', r'⟩ := k' a' b' rfl rfl
  refine ⟨_, (IsClassMap.back _ e').comp ((IsClassMap.map (barTensor.map u v)).comp (.rename ..)),
      ?_, ?_⟩
  · rw [←cancel_epi a'.marking.hom, ←assoc, ←l', assoc, Iso.hom_inv_id_assoc,
      ←assoc, ←ho_comp, barTensor.inLeft_map, ho_comp, assoc, l, ←p, assoc]
  · rw [←cancel_epi b'.marking.hom, ←assoc, ←r', assoc, Iso.hom_inv_id_assoc,
      ←assoc, ←ho_comp, barTensor.inRight_map, ho_comp, assoc, r, ←q, assoc]

end IsComposite

namespace BimoduleClass

lemma extends_restrictStrict (r : BimoduleClass A B X) {g : D ⟶ B} (w : WeakEq g) :
    IsComposite (r.restrictStrict (𝟙 _) g) ((unit B).restrictStrict (BarAlgebra.reverse.map g)
        (𝟙 _)) r (𝟙 _) r.right :=
  (IsComposite.unit_right r).seam g w

lemma bijective {g : D ⟶ B} (w : WeakEq g) :
    Function.Bijective (restrictStrict (X := X) (𝟙 A) g) := by
  constructor
  · intro r s h
    have k := extends_restrictStrict r w
    rw [h] at k
    obtain ⟨e, d, p, _⟩ := k.unique (extends_restrictStrict s w)
    rw [id_comp] at p
    have : e = Iso.refl _ := Iso.ext p
    rwa [this, rename_refl] at d
  · intro r
    obtain ⟨Z, t, i, j, k⟩ := IsComposite.exists_composite r
      ((unit B).restrictStrict (BarAlgebra.reverse.map g) (𝟙 _))
    have k' := k.exterior (𝟙 _) g
    rw [restrictStrict_id, restrictStrict_restrictStrict, id_comp, comp_id,
        restrictStrict_unit w] at k'
    obtain ⟨e, p, _⟩ := k'.unique ((IsComposite.unit_right r).pre_right _)
    exact ⟨t.rename e, by rw [restrictStrict_rename, p]⟩

end BimoduleClass

open DG.DerivedBimodule

lemma IsClassMap.of_restrictStrict [RealizationBaseChange] [HasCofModel BigradedDG.Morita.DGAlgebra]
    {r : BimoduleClass A B X} {s : BimoduleClass A B Y} {f : DerivedHom X Y}
    {g : D ⟶ B} (w : WeakEq g)
    (c : IsClassMap (r.restrictStrict (𝟙 _) g) (s.restrictStrict (𝟙 _) g) f) :
    IsClassMap r s f := by
  obtain ⟨k, d, h, _⟩ := (r.extends_restrictStrict w).move_left (s.extends_restrictStrict w) c
  have : f ≫ 𝟙 _ = 𝟙 _ ≫ k := h.comm
  rw [comp_id, id_comp] at this
  exact this.symm ▸ d

end

end OAI.CategoryTheory.HorizontalBar

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho

variable {A B C D A' B' C' D' : BarAlgebra}
variable {X Y Z W X' Y' Z' W' : BigradedDG.Morita.DGAlgebra}

variable [HasUniversalBars]
open BimoduleClass

namespace BimoduleClass

private def restrictionFunctor (A : BarAlgebra) (X : BigradedDG.Morita.DGAlgebra) :
    BarAlgebra ⥤ (Type _)ᵒᵖ where
  obj B := .op (BimoduleClass A B X)
  map g := (↾(restrictStrict (𝟙 A) g)).op
  map_id B := by
    apply Quiver.Hom.unop_inj
    ext r
    exact restrictStrict_id r
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    ext r
    exact (restrictStrict_restrictStrict r (𝟙 _) g (𝟙 _) f).trans
      (congrArg (fun a => restrictStrict a (f ≫ g) r) (id_comp _)) |>.symm

private lemma inverts_restrictionFunctor (A : BarAlgebra) (X : BigradedDG.Morita.DGAlgebra) :
    (equivs BarAlgebra).IsInvertedBy (restrictionFunctor A X) := by
  intro B C f w
  have := (isIso_iff_bijective (↾(restrictStrict (X := X) (𝟙 A) f))).mpr (bijective w)
  exact inferInstanceAs (IsIso (↾(restrictStrict (X := X) (𝟙 A) f)).op)

private def derivedRestriction (A : BarAlgebra) (X : BigradedDG.Morita.DGAlgebra) :=
  Ho.ext _ (inverts_restrictionFunctor A X)

def restrictRight (g : DerivedHom D B) : BimoduleClass A B X → BimoduleClass A D X :=
  ((derivedRestriction A X).map g).unop

variable (r : BimoduleClass A B X)

lemma restrictRight_id : r.restrictRight (𝟙 _) = r :=
  ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop ((derivedRestriction A X).map_id _)) r

lemma restrictRight_restrictRight (g : DerivedHom D B) (h : DerivedHom C D) :
    (r.restrictRight g).restrictRight h = r.restrictRight (h ≫ g) :=
  ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop ((derivedRestriction A X).map_comp h g).symm)
    r

lemma restrictRight_ho (g : D ⟶ B) : r.restrictRight (ho g) = r.restrictStrict (𝟙 _) g :=
  ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop (Ho.ext_map_ho _
        (inverts_restrictionFunctor A X) g)) r

lemma restrictRight_cancel (e : Ho.of D ≅ Ho.of B) :
    (r.restrictRight e.hom).restrictRight e.inv = r := by
  rw [restrictRight_restrictRight, Iso.inv_hom_id, restrictRight_id]

lemma restrictRight_cancel' (e : Ho.of B ≅ Ho.of D) :
    (r.restrictRight e.inv).restrictRight e.hom = r :=
  restrictRight_cancel r e.symm

lemma restrictRight_injective (g : DerivedHom D B) [IsIso g] :
    Function.Injective (restrictRight (A := A) (X := X) g) :=
  (show Function.LeftInverse (restrictRight (inv g)) _ from fun r => restrictRight_cancel r
      (asIso g)).injective

lemma restrictRight_rename (g : DerivedHom D B) (e : Marking X Y) :
    (r.rename e).restrictRight g = (r.restrictRight g).rename e := by
  induction g using DerivedHom.induct with
  | arr => rw [restrictRight_ho,restrictRight_ho,restrictStrict_rename]
  | rev w =>
    apply restrictRight_injective w.isoHo.hom
    rw [restrictRight_cancel', WeakEq.isoHo_hom, restrictRight_ho, restrictStrict_rename,
        ←restrictRight_ho, ←w.isoHo_hom, restrictRight_cancel']
  | comp _ _ p q => rw [←restrictRight_restrictRight,q,p,restrictRight_restrictRight]

lemma left_restrictRight (g : DerivedHom D B) : (r.restrictRight g).left = r.left := by
  induction g using DerivedHom.induct with
  | arr => rw [restrictRight_ho,left_restrictStrict,BarAlgebra.Map.id_app,ho_id,id_comp]
  | rev w =>
    conv => rhs; rw [←restrictRight_cancel' r w.isoHo, WeakEq.isoHo_hom, restrictRight_ho, left_restrictStrict,
      BarAlgebra.Map.id_app, ho_id, id_comp]
  | comp _ _ p q => rw [←restrictRight_restrictRight,p,q]

lemma right_restrictRight (g : DerivedHom D B) :
    (r.restrictRight g).right = evalOne g ≫ r.right := by
  induction g using DerivedHom.induct with
  | arr => rw [restrictRight_ho,right_restrictStrict,evalOne_ho]
  | rev w =>
    rw [←cancel_epi (evalOne w.isoHo.hom)]
    conv => rhs; rw [←assoc, ←evalOne_comp, Iso.hom_inv_id, evalOne_id, id_comp]
    rw [WeakEq.isoHo_hom, evalOne_ho, ←right_restrictStrict (f := 𝟙 _), ←restrictRight_ho,
        ←w.isoHo_hom, restrictRight_cancel']
  | comp _ _ p q => rw [←restrictRight_restrictRight,p,q,evalOne_comp,assoc]

lemma naturality_restrictRight
    {F : BarAlgebra → BarAlgebra} (G : ∀ {D B : BarAlgebra}, DerivedHom D B →
        DerivedHom (F D) (F B))
    (id : ∀ B, G (𝟙 (Ho.of B)) = 𝟙 _)
    (comp : ∀ {D B A : BarAlgebra} (f : DerivedHom D B) (g : DerivedHom B A), G (f ≫ g) = G f ≫ G g)

    (T : ∀ {B : BarAlgebra}, BimoduleClass A B X → BimoduleClass A' (F B) X')
    (strict : ∀ {D B : BarAlgebra} (g : D ⟶ B) (r : BimoduleClass A B X),
      T (r.restrictRight (ho g)) = (T r).restrictRight (G (ho g)))
    (g : DerivedHom D B) :
    T (r.restrictRight g) = (T r).restrictRight (G g) := by
  induction g using DerivedHom.induct with
  | arr => exact strict ..
  | rev w =>
    conv => rhs; rw [←restrictRight_cancel' r w.isoHo, WeakEq.isoHo_hom, strict, restrictRight_restrictRight,
      ←comp, ←w.isoHo_hom, Iso.inv_hom_id, id, restrictRight_id]
  | comp _ _ p q => rw [←restrictRight_restrictRight,p,q,restrictRight_restrictRight,comp]

lemma extTensor_restrictRight (s : BimoduleClass A' B' Y) (g : DerivedHom D B)
    (h : DerivedHom D' B') :
    (r.restrictRight g).extTensor (s.restrictRight h) = (r.extTensor s).restrictRight (g ⊗ₘ h) := by
  have p := naturality_restrictRight r (F := fun T => T ⊗ B')
    (fun f => f ⊗ₘ 𝟙 _) (fun _ => id_tensorHom_id ..)
    (fun _ _ => by rw [tensorHom_comp_tensorHom, id_comp])
    (fun r => r.extTensor s) (by
      intro _ _ g r
      have d := extTensor_restrictStrict r (𝟙 _) g s (𝟙 _) (𝟙 _)
      rw [restrictStrict_id, id_tensorHom_id, ←restrictRight_ho, ←restrictRight_ho, ho_tensor,
          ho_id] at d
      exact d) g
  have q := naturality_restrictRight s (F := fun T => D ⊗ T)
    (fun f => 𝟙 _ ⊗ₘ f) (fun _ => id_tensorHom_id ..)
    (fun _ _ => by rw [tensorHom_comp_tensorHom, id_comp])
    (fun s => (r.restrictRight g).extTensor s) (by
      intro _ _ h s
      have d := extTensor_restrictStrict (r.restrictRight g) (𝟙 _) (𝟙 _) s (𝟙 _) h
      rw [restrictStrict_id, id_tensorHom_id, ←restrictRight_ho, ←restrictRight_ho, ho_tensor,
          ho_id] at d
      exact d) h
  rw [q, p, restrictRight_restrictRight, tensorHom_comp_tensorHom, id_comp, comp_id]

def restrictLeft (f : DerivedHom C A) (r : BimoduleClass A B X) : BimoduleClass C B X :=
  (r.swap.restrictRight f).swap

lemma swap_restrictRight (g : DerivedHom D B) :
    (r.restrictRight g).swap = r.swap.restrictLeft g := by
  rw [restrictLeft, swap_swap]

lemma swap_restrictLeft (f : DerivedHom C A) : (r.restrictLeft f).swap = r.swap.restrictRight f :=
  swap_swap _

lemma restrictLeft_id : r.restrictLeft (𝟙 _) = r := by
  rw [restrictLeft, restrictRight_id, swap_swap]

lemma restrictLeft_restrictLeft (f : DerivedHom C A) (g : DerivedHom D C) :
    (r.restrictLeft f).restrictLeft g = r.restrictLeft (g ≫ f) := by
  rw [restrictLeft, swap_restrictLeft, restrictRight_restrictRight]; rfl

lemma restrictLeft_ho (f : C ⟶ A) : r.restrictLeft (ho f) = r.restrictStrict f (𝟙 _) := by
  rw [restrictLeft, restrictRight_ho, swap_restrictStrict, swap_swap]

lemma restrictLeft_rename (f : DerivedHom C A) (e : Marking X Y) :
    (r.rename e).restrictLeft f = (r.restrictLeft f).rename e := by
  rw [restrictLeft, swap_rename, restrictRight_rename, swap_rename]; rfl

lemma right_restrictLeft (f : DerivedHom C A) : (r.restrictLeft f).right = r.right := by
  rw [restrictLeft, ←left, left_restrictRight, left, swap_swap]

lemma left_restrictLeft (f : DerivedHom C A) : (r.restrictLeft f).left = evalOne f ≫ r.left := by
  rw [left, swap_restrictLeft, right_restrictRight]; rfl

lemma extTensor_restrictLeft (s : BimoduleClass A' B' Y) (f : DerivedHom C A)
    (h : DerivedHom C' A') :
    (r.restrictLeft f).extTensor (s.restrictLeft h) = (r.extTensor s).restrictLeft (f ⊗ₘ h) := by
  unfold restrictLeft
  rw [←swap_extTensor, extTensor_restrictRight, swap_extTensor r]

private lemma commute_restrictStrict (f : C ⟶ A) (g : DerivedHom D B) :
    (r.restrictRight g).restrictLeft (ho f) = (r.restrictLeft (ho f)).restrictRight g := by
  refine naturality_restrictRight r (F := id) (fun g => g) (fun _ => rfl) (fun _ _ => rfl)
    (fun r => r.restrictLeft (ho f)) ?_ g
  intro _ _ g r
  rw [restrictRight_ho, restrictLeft_ho, restrictRight_ho, restrictLeft_ho,
      restrictStrict_restrictStrict, restrictStrict_restrictStrict, id_comp, id_comp, comp_id,
      comp_id]

lemma commute (f : DerivedHom C A) (g : DerivedHom D B) :
    (r.restrictRight g).restrictLeft f = (r.restrictLeft f).restrictRight g := by
  refine naturality_restrictRight r (F := id) (fun g => g) (fun _ => rfl) (fun _ _ => rfl)
    (fun r => r.restrictLeft f) ?_ g
  intro _ _ g r
  have := congrArg swap (commute_restrictStrict r.swap g f).symm
  rw [swap_restrictRight, swap_restrictLeft, swap_restrictLeft, swap_restrictRight,
      swap_swap] at this
  exact this

def pull (f : DerivedHom C A) (g : DerivedHom D B) (r : BimoduleClass A B X) :
    BimoduleClass C D X :=
  (r.restrictLeft f).restrictRight g

variable (f : DerivedHom C A) (g : DerivedHom D B)

lemma pull_id : r.pull (𝟙 _) (𝟙 _) = r := by
  rw [pull, restrictLeft_id, restrictRight_id]

lemma pull_pull (h : DerivedHom A' C) (j : DerivedHom B' D) :
    (r.pull f g).pull h j = r.pull (h ≫ f) (j ≫ g) := by
  unfold pull
  rw [commute, restrictLeft_restrictLeft, restrictRight_restrictRight]

lemma pull_ho (f : C ⟶ A) (g : D ⟶ B) :
    r.pull (ho f) (ho g) = r.restrictStrict f g := by
  rw [pull, restrictLeft_ho, restrictRight_ho, restrictStrict_restrictStrict, id_comp, comp_id]

lemma pull_left : r.pull f (𝟙 _) = r.restrictLeft f := restrictRight_id _

lemma pull_right : r.pull (𝟙 _) g = r.restrictRight g := by
  rw [pull, restrictLeft_id]

lemma restrictRight_pull (j : DerivedHom B' D) :
    (r.pull f g).restrictRight j = r.pull f (j ≫ g) :=
  restrictRight_restrictRight ..

lemma restrictLeft_pull (h : DerivedHom A' C) :
    (r.pull f g).restrictLeft h = r.pull (h ≫ f) g := by
  rw [←pull_left, pull_pull, id_comp]

lemma pull_restrictRight (j : DerivedHom B' D) :
    (r.restrictRight g).pull f j = r.pull f (j ≫ g) := by
  rw [←pull_right, pull_pull, comp_id]

lemma pull_restrictLeft (h : DerivedHom A' C) :
    (r.restrictLeft f).pull h g = r.pull (h ≫ f) g := by
  rw [←pull_left, pull_pull, comp_id]

lemma pull_rename (e : Marking X Y) :
    (r.rename e).pull f g = (r.pull f g).rename e := by
  rw [pull, restrictLeft_rename, restrictRight_rename]; rfl

lemma swap_pull : (r.pull f g).swap = r.swap.pull g f := by
  rw [pull, swap_restrictRight, swap_restrictLeft, commute]; rfl

lemma left_pull : (r.pull f g).left = evalOne f ≫ r.left := by
  rw [pull, left_restrictRight, left_restrictLeft]

lemma right_pull : (r.pull f g).right = evalOne g ≫ r.right := by
  rw [pull, right_restrictRight, right_restrictLeft]

lemma pull_cancel (a : Ho.of C ≅ Ho.of A) (b : Ho.of D ≅ Ho.of B) :
    (r.pull a.hom b.hom).pull a.inv b.inv = r := by
  rw [pull_pull, Iso.inv_hom_id, Iso.inv_hom_id, pull_id]

lemma pull_weakEq {f : C ⟶ A} {g : D ⟶ B} {M : Bimodule C D} {N : Bimodule A B}
    (u : M.HomOver N f g) (w : WeakEq (u.app 0 0)) :
    (ofBimodule N).pull (ho f) (ho g) = (ofBimodule M).rename w.isoHo := by
  rw [pull_ho]
  exact restrictStrict_weakEq u w

end BimoduleClass

namespace IsClassMap

open DG.DerivedBimodule
variable [RealizationBaseChange] [HasCofModel BigradedDG.Morita.DGAlgebra]
variable {r : BimoduleClass A B X} {s : BimoduleClass A B Y} {i : DerivedHom X Y}

lemma restrictRight (c : IsClassMap r s i) (g : DerivedHom D B) :
    IsClassMap (r.restrictRight g) (s.restrictRight g) i := by
  induction g using DerivedHom.induct with
  | arr => rw [restrictRight_ho,restrictRight_ho]; exact c.restrictStrict ..
  | rev w =>
    apply of_restrictStrict w
    rw [←restrictRight_ho, ←restrictRight_ho, ←w.isoHo_hom, restrictRight_cancel',
        restrictRight_cancel']
    exact c
  | comp _ _ p q =>
    rw [←restrictRight_restrictRight, ←restrictRight_restrictRight]
    exact p (q c)

lemma restrictLeft (c : IsClassMap r s i) (f : DerivedHom C A) :
    IsClassMap (r.restrictLeft f) (s.restrictLeft f) i :=
  (c.swap.restrictRight f).swap

lemma pull (c : IsClassMap r s i) (f : DerivedHom C A) (g : DerivedHom D B) :
    IsClassMap (r.pull f g) (s.pull f g) i :=
  (c.restrictLeft f).restrictRight g

end IsClassMap

namespace IsComposite

variable {r : BimoduleClass A B X} {s : BimoduleClass B.rev C Y} {t : BimoduleClass A C Z}
variable {i : DerivedHom X Z} {j : DerivedHom Y Z}

private lemma restrictRight_strict (k : IsComposite r s t i j) (h : D ⟶ C) :
    IsComposite r (s.restrictRight (ho h)) (t.restrictRight (ho h)) i j := by
  rw [restrictRight_ho, restrictRight_ho]
  simpa only [restrictStrict_id] using k.exterior (𝟙 _) h

lemma restrictRight (k : IsComposite r s t i j) (h : DerivedHom D C) :
    IsComposite r (s.restrictRight h) (t.restrictRight h) i j := by
  induction h using DerivedHom.induct with
  | arr => exact restrictRight_strict k _
  | @rev C D h w =>
    obtain ⟨Z', t', i', j', k'⟩ := exists_composite r (s.restrictRight w.isoHo.inv)
    have d := restrictRight_strict k' h
    rw [←w.isoHo_hom, restrictRight_cancel'] at d
    obtain ⟨e, u, v, l⟩ := d.unique k
    rw [←u, restrictRight_rename, restrictRight_cancel, ←v, ←l]
    exact k'.post e
  | comp _ _ p q =>
    rw [←restrictRight_restrictRight, ←restrictRight_restrictRight]
    exact p (q k)

lemma restrictLeft (k : IsComposite r s t i j) (f : DerivedHom D A) :
    IsComposite (r.restrictLeft f) s (t.restrictLeft f) i j := by
  have := (k.flip.restrictRight f).flip
  rw [swap_swap] at this
  exact this

lemma outside (k : IsComposite r s t i j) (f : DerivedHom A' A) (h : DerivedHom C' C) :
    IsComposite (r.restrictLeft f) (s.restrictRight h) (t.pull f h) i j :=
  (k.restrictLeft f).restrictRight h

end IsComposite

end

end OAI.CategoryTheory.HorizontalBar
