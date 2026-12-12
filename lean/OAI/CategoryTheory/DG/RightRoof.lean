import OAI.CategoryTheory.DG.DerivedTensor

/-!
Cospans whose right leg is a weak equivalence represent localized morphisms when precomposition by
weak equivalences acts bijectively on refinement classes.
-/

/-! Roofs to a target Y are cospans with weak equivalence right leg out of Y. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category

universe v u
variable {C : Type u} [Category.{v} C] [Relative C]

structure RightRoof (X Y : C) where
  tip : C
  left : X ⟶ tip
  right : Y ⟶ tip
  weakEq : WeakEq right

namespace RightRoof

variable {X Y Z : C}

def Refines (r s : RightRoof X Y) : Prop :=
  ∃ f, r.left ≫ f = s.left ∧ r.right ≫ f = s.right

theorem Refines.trans {r s t : RightRoof X Y} (h : r.Refines s) (k : s.Refines t) :
    r.Refines t := by
  obtain ⟨f, hl, hr⟩ := h
  obtain ⟨g, kl, kr⟩ := k
  exact ⟨f ≫ g, by rw [← assoc, hl, kl], by rw [← assoc, hr, kr]⟩

abbrev Class (X Y : C) := Quot (Refines (X := X) (Y := Y))

def cls (r : RightRoof X Y) : Class X Y :=
  Quot.mk _ r

theorem Refines.cls {r s : RightRoof X Y} (h : r.Refines s) : r.cls = s.cls := Quot.sound h

def of (f : X ⟶ Y) : RightRoof X Y :=
  ⟨Y, f, 𝟙 Y, WeakEq.id Y⟩

def toHomotopy (r : RightRoof X Y) : DerivedHom X Y :=
  ho r.left ≫ r.weakEq.isoHo.inv

@[reassoc] theorem triangle (r : RightRoof X Y) :
    r.toHomotopy ≫ ho r.right = ho r.left := by
  rw [toHomotopy, assoc, ← r.weakEq.isoHo_hom, Iso.inv_hom_id, comp_id]

theorem toHomotopy_of (f : X ⟶ Y) : (of f).toHomotopy = ho f := by
  simpa only [of, ho_id, comp_id] using (of f).triangle

def Class.toHomotopy : Class X Y → DerivedHom X Y :=
  Quot.lift RightRoof.toHomotopy (by
    rintro r s ⟨g, hl, hr⟩
    have := s.weakEq.isIso
    rw [← cancel_mono (ho s.right), triangle, ← hr, ← hl, ho_comp, ho_comp, triangle_assoc])

def pre (f : X ⟶ Y) (s : RightRoof Y Z) : RightRoof X Z :=
  ⟨_, f ≫ s.left, s.right, s.weakEq⟩

theorem toHomotopy_pre (f : X ⟶ Y) (s : RightRoof Y Z) :
    (s.pre f).toHomotopy = ho f ≫ s.toHomotopy := by
  simp only [toHomotopy, pre, ho_comp, assoc]

def Class.pre (f : X ⟶ Y) : Class Y Z → Class X Z :=
  Quot.lift (fun r => (r.pre f).cls) (by
    rintro r s ⟨g, hl, hr⟩
    exact Refines.cls ⟨g, by simp only [RightRoof.pre, assoc, hl], hr⟩)

theorem Class.pre_cls (f : X ⟶ Y) (r : RightRoof Y Z) :
    Class.pre f r.cls = (r.pre f).cls := rfl

def AdmitsFractions (Z : C) : Prop :=
  ∀ ⦃X Y⦄ (f : X ⟶ Y), WeakEq f → Function.Bijective (Class.pre (Z := Z) f)

def roofs (Z : C) : C ⥤ (Type (max u v))ᵒᵖ where
  obj X := .op (Class X Z)
  map {X Y} f := Quiver.Hom.op (↾(Class.pre (Z := Z) f))
  map_id X := by
    apply Quiver.Hom.unop_inj
    ext r
    induction r using Quot.inductionOn with
    | _ r =>
      change (r.pre (𝟙 X)).cls = r.cls
      simp only [pre, id_comp]
  map_comp {X Y T} f g := by
    apply Quiver.Hom.unop_inj
    ext r
    induction r using Quot.inductionOn with
    | _ r =>
      change (r.pre (f ≫ g)).cls = ((r.pre g).pre f).cls
      simp only [pre, assoc]

namespace AdmitsFractions

theorem inverts (h : AdmitsFractions Z) : (equivs C).IsInvertedBy (roofs Z) := by
  intro X Y f hf
  have : IsIso ((roofs Z).map f).unop :=
    (isIso_iff_bijective _).mpr (h f hf)
  exact inferInstanceAs (IsIso ((roofs Z).map f).unop.op)

variable (h : AdmitsFractions Z)

def act (h : AdmitsFractions Z) (d : DerivedHom X Y) : Class Y Z → Class X Z :=
  ((Ho.ext _ h.inverts).map d).unop

@[simp] theorem act_ho (f : X ⟶ Y) : h.act (ho f) = Class.pre f := by
  unfold act
  rw [Ho.ext_map_ho]
  rfl

theorem act_id (r : Class X Z) : h.act (𝟙 (Ho.of X)) r = r := by
  unfold act
  rw [_root_.CategoryTheory.Functor.map_id]
  rfl

theorem act_comp {T : C} (f : DerivedHom X Y) (g : DerivedHom Y T) (r : Class T Z) :
    h.act (f ≫ g) r = h.act f (h.act g r) := by
  unfold act
  rw [Functor.map_comp]
  rfl

theorem toHomotopy_act (d : DerivedHom X Y) :
    ∀ r : Class Y Z, Class.toHomotopy (h.act d r) = d ≫ Class.toHomotopy r := by
  induction d using DerivedHom.induct with
  | arr f =>
    rw [act_ho]
    exact Quot.ind (fun r => toHomotopy_pre f r)
  | rev hf =>
    intro r
    rw [← cancel_epi hf.isoHo.hom, Iso.hom_inv_id_assoc]
    have step (s : Class _ Z) : Class.toHomotopy (h.act hf.isoHo.hom s) =
        hf.isoHo.hom ≫ Class.toHomotopy s := by
      rw [WeakEq.isoHo_hom, act_ho]
      induction s using Quot.inductionOn with
      | _ s => exact toHomotopy_pre _ s
    rw [← step, ← act_comp, Iso.hom_inv_id, act_id]
  | comp f g ih jh =>
    intro r
    rw [act_comp, ih, jh, assoc]

theorem reassemble (r : RightRoof X Z) :
    h.act r.toHomotopy (of (𝟙 Z)).cls = r.cls := by
  let mid : RightRoof r.tip Z := ⟨_, 𝟙 _, r.right, r.weakEq⟩
  have e : (of (𝟙 Z)).cls = h.act (ho r.right) mid.cls := by
    rw [act_ho, Class.pre_cls]
    exact Refines.cls ⟨r.right, by simp [of, pre, mid], id_comp _⟩
  rw [e, ← act_comp, triangle, act_ho, Class.pre_cls]
  simp [mid, pre]

def equiv (h : AdmitsFractions Z) (X : C) : Class X Z ≃ DerivedHom X Z where
  toFun := Class.toHomotopy
  invFun d := h.act d (of (𝟙 Z)).cls
  left_inv := Quot.ind h.reassemble
  right_inv d := by
    rw [toHomotopy_act]
    change d ≫ (of _).toHomotopy = d
    rw [toHomotopy_of, ho_id, comp_id]

include h

theorem cls_eq {r s : RightRoof X Z} (e : r.toHomotopy = s.toHomotopy) : r.cls = s.cls :=
  (h.equiv X).injective e

theorem roof (d : DerivedHom X Z) : ∃ r : RightRoof X Z, d = r.toHomotopy := by
  obtain ⟨a, rfl⟩ := (h.equiv X).surjective d
  induction a using Quot.inductionOn with
  | _ r => exact ⟨r, rfl⟩

theorem respects (P : RightRoof X Z → Prop)
    (hP : ∀ {r s}, Refines r s → (P r ↔ P s))
    {r s} (e : toHomotopy r = toHomotopy s) : P r → P s :=
  Eq.mp (congrArg (Quot.lift P (fun _ _ f => propext (hP f))) (h.cls_eq e))

end AdmitsFractions

end RightRoof

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits

universe v u
variable {C : Type u} [Category.{v} C] [Relative C]
variable {X Y Z : C}

namespace RightRoof

section Pushout

variable [HasPushouts C]

def push (f : X ⟶ Y) (r : RightRoof X Z) (h : WeakEq (pushout.inl r.left f)) : RightRoof Y Z where
  tip := pushout r.left f
  left := pushout.inr _ _
  right := r.right ≫ pushout.inl _ _
  weakEq := r.weakEq.comp h

theorem refines_pre_push (f : X ⟶ Y) (r : RightRoof X Z) (h) :
    r.Refines ((r.push f h).pre f) :=
  ⟨pushout.inl _ _, pushout.condition, rfl⟩

theorem push_refines {f : X ⟶ Y} {r : RightRoof X Z} {s : RightRoof Y Z} (h)
    (k : r.Refines (s.pre f)) : (r.push f h).Refines s := by
  rcases k with ⟨g, hl, hr⟩
  exact ⟨pushout.desc g s.left hl, pushout.inr_desc ..,
    (assoc ..).trans (by rw [pushout.inl_desc]; exact hr)⟩

end Pushout

variable [HasBinaryCoproducts C]

def joint (r : RightRoof X Y) : X ⨿ Y ⟶ r.tip := coprod.desc r.left r.right

variable [HasCofFactorization C] [CofCategory C]

open MorphismProperty

private abbrev factorData (r : RightRoof X Y) :=
  (functorialFactorizationData (cof C) (trivialFib C)).factorizationData r.joint

def resolve (r : RightRoof X Y) : RightRoof X Y where
  tip := r.factorData.Z
  left := coprod.inl ≫ r.factorData.i
  right := coprod.inr ≫ r.factorData.i
  weakEq := (trivialFib_weakEq r.factorData.hp).left.mp (by
    rw [assoc, r.factorData.fac, joint, coprod.inr_desc]
    exact r.weakEq)

theorem resolve_cof (r : RightRoof X Y) : cof C r.resolve.joint := by
  have h : r.resolve.joint = r.factorData.i :=
    coprod.hom_ext (coprod.inl_desc ..) (coprod.inr_desc ..)
  exact h.symm ▸ r.factorData.hi

theorem resolve_refines (r : RightRoof X Y) : r.resolve.Refines r := by
  refine ⟨r.factorData.p, ?_, ?_⟩ <;>
    simp only [resolve, assoc, r.factorData.fac, joint, coprod.inl_desc, coprod.inr_desc]

theorem Refines.resolve {r s : RightRoof X Y} (h : r.Refines s) :
    r.resolve.Refines s.resolve := by
  rcases h with ⟨f, hl, hr⟩
  let data := functorialFactorizationData (cof C) (trivialFib C)
  let sq : CategoryTheory.Arrow.mk r.joint ⟶ CategoryTheory.Arrow.mk s.joint :=
    CategoryTheory.Arrow.homMk (𝟙 _) f (by
      change 𝟙 _ ≫ s.joint = r.joint ≫ f
      ext <;> simp [joint, hl, hr])
  refine ⟨data.mapZ sq, ?_, ?_⟩

  all_goals
    dsimp only [RightRoof.resolve]
    rw [assoc, data.i_mapZ]
    simp [sq, factorData, data]

variable [HasPushouts C] [LeftProper C]

omit [CofCategory C] in
theorem can_push (r : RightRoof X Z) (hr : cof C r.joint)
    (f : X ⟶ Y) (hw : WeakEq (coprod.map f (𝟙 Z))) :
    WeakEq (pushout.inl r.left f) := by
  have sq : IsPushout (coprod.inl ≫ r.joint) f
      (pushout.inl r.left f) (pushout.inr r.left f) := by
    rw [joint, coprod.inl_desc]
    exact .of_hasPushout _ _
  exact LeftProper.cobase (sq.of_left' (.of_coprod_inl_with_id f Z)) hr hw

theorem pre_bijective (f : X ⟶ Y) (hw : WeakEq (coprod.map f (𝟙 Z))) :
    Function.Bijective (Class.pre (Z := Z) f) := by
  let good (r : RightRoof X Z) := can_push _ r.resolve_cof f hw
  let inv (r : RightRoof X Z) := r.resolve.push f (good r)
  let g : Class X Z → Class Y Z :=
    Quot.lift (fun r => (inv r).cls) (fun _ _ h =>
      (push_refines _ (h.resolve.trans (refines_pre_push _ _ _))).cls)
  have hg : Function.LeftInverse g (Class.pre f) :=
    Quot.ind (fun _ => (push_refines _ (resolve_refines _)).cls)
  refine ⟨hg.injective, Quot.ind (fun r =>
    ⟨g r.cls, ((refines_pre_push _ _ _).cls.symm.trans r.resolve_refines.cls)⟩)⟩

theorem admitsFractions_of_clean
    (hZ : ∀ {X Y : C} {f : X ⟶ Y}, WeakEq f → WeakEq (coprod.map f (𝟙 Z))) :
    AdmitsFractions Z :=
  fun _ _ f hf => pre_bijective f (hZ hf)

theorem admitsFractions_of_free [HasInitial C] (hZ : Cofibrant Z) :
    AdmitsFractions Z := by
  refine admitsFractions_of_clean (fun {X Y : C} {f} hf => ?_)
  have hm : cof C (coprod.inl : X ⟶ X ⨿ Z) :=
    MorphismProperty.of_isPushout (.of_hasBinaryCoproduct' X Z) hZ
  exact LeftProper.cobase (.of_coprod_inl_with_id f Z) hm hf

end RightRoof

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits

universe v u
variable {C : Type u} [Category.{v} C] [Relative C]
variable {X Y Z : C}

namespace RightRoof

theorem Refines.toHomotopy {r s : RightRoof X Y} (h : r.Refines s) :
    r.toHomotopy = s.toHomotopy :=
  congrArg Class.toHomotopy h.cls

variable [HasPushouts C]

theorem Refines.push_toHomotopy {r s : RightRoof X Z} (h : r.Refines s) (f : X ⟶ Y) (w w') :
    (r.push f w).toHomotopy = (s.push f w').toHomotopy :=
  (push_refines w (h.trans (refines_pre_push f s w'))).toHomotopy

theorem AdmitsFractions.extend (h : AdmitsFractions Z)
    (f : X ⟶ Y) (d : DerivedHom X Z)
    (w : ∀ r : RightRoof X Z, r.toHomotopy = d → WeakEq (pushout.inl r.left f)) :
    ∃! e : DerivedHom Y Z, ho f ≫ e = d := by
  obtain ⟨r, hr⟩ := h.roof d
  let t := r.push f (w r hr.symm)
  refine ⟨t.toHomotopy, (toHomotopy_pre f t).symm.trans ?_, ?_⟩
  · exact (refines_pre_push ..).toHomotopy.symm.trans hr.symm
  rintro g hg
  obtain ⟨s, rfl⟩ := h.roof g
  have hd : (s.pre f).toHomotopy = d := (toHomotopy_pre f s).trans hg
  let P (a : RightRoof X Z) :=
    ∀ ha : a.toHomotopy = d, (a.push f (w a ha)).toHomotopy = t.toHomotopy

  have hP {a b} (hab : Refines a b) : P a ↔ P b :=
    ⟨fun k hb => (hab.push_toHomotopy ..).symm.trans (k (hab.toHomotopy.trans hb)),
      fun k ha => (hab.push_toHomotopy ..).trans (k (hab.toHomotopy.symm.trans ha))⟩
  have hp : P (s.pre f) :=
    h.respects P hP (hr.symm.trans hd.symm) (fun _ => rfl)
  exact (push_refines _ (show (s.pre f).Refines (s.pre f) from
    ⟨𝟙 _, comp_id _, comp_id _⟩)).toHomotopy.symm.trans (hp hd)

end RightRoof

end

end OAI.CategoryTheory.DG
