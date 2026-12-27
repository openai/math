module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ray
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Sections and change of coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I T C : Type*} [Finite I] [Category* C] [Abelian C]
variable {D E : Type*} [Category* D] [Abelian D] [Category* E] [Abelian E]

section
variable [Category* T] {X Y Z : Sh I T C}

instance : PreservesFiniteLimits (sections I C) := by unfold sections; infer_instance
instance : (sections I C).Additive := Functor.additive_of_preserves_binary_products _

instance : PreservesFiniteLimits (sectionsFunctor I T C) := by
  unfold sectionsFunctor
  constructor; intro J _ _; infer_instance

instance : (sectionsFunctor I T C).Additive :=
  Functor.additive_of_preserves_binary_products _

@[simp] lemma Γmap_id : Γmap (𝟙 X) = 𝟙 (Γ X) :=
  (sectionsFunctor I T C).map_id _

@[simp] lemma Γmap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    Γmap (f ≫ g) = Γmap f ≫ Γmap g :=
  (sectionsFunctor I T C).map_comp f g

@[simp] lemma Γmap_zero : Γmap (0 : X ⟶ Y) = 0 :=
  (sectionsFunctor I T C).map_zero X Y

@[simp] lemma Γmap_add (f g : X ⟶ Y) : Γmap (f + g) = Γmap f + Γmap g :=
  (sectionsFunctor I T C).map_add

instance (f : X ⟶ Y) [Mono f] : Mono (Γmap f) := by change Mono ((sectionsFunctor I T C).map f); infer_instance
instance (f : X ⟶ Y) [IsIso f] : IsIso (Γmap f) := by change IsIso ((sectionsFunctor I T C).map f); infer_instance

def Γiso (f : X ≅ Y) : Γ X ≅ Γ Y := (sectionsFunctor I T C).mapIso f

@[simp] lemma Γiso_hom (f : X ≅ Y) : (Γiso f).hom = Γmap f.hom := rfl
@[simp] lemma Γiso_inv (f : X ≅ Y) : (Γiso f).inv = Γmap f.inv := rfl

def Γπ (X : Sh I T C) (t : T) (c : Chart I) :
    (Γ X).obj t ⟶ (X.obj t).obj c := limit.π _ _

@[reassoc (attr := simp)] theorem Γπ_map (t : T) {c d : Chart I} (f : c ⟶ d) :
    Γπ X t c ≫ (X.obj t).map f = Γπ X t d := limit.w _ f

@[reassoc (attr := simp)] theorem Γ_map_π {t u : T} (f : t ⟶ u) (c : Chart I) :
    (Γ X).map f ≫ Γπ X u c = Γπ X t c ≫ (X.map f).app c :=
  limMap_π _ _

@[reassoc (attr := simp)] theorem Γmap_app_π (f : X ⟶ Y) (t : T) (c : Chart I) :
    (Γmap f).app t ≫ Γπ Y t c = Γπ X t c ≫ (f.app t).app c :=
  limMap_π _ _

theorem Γ_hom_ext {t : T} {A : C} {f g : A ⟶ (Γ X).obj t}
    (h : ∀ c, f ≫ Γπ X t c = g ≫ Γπ X t c) : f = g :=
  limit.hom_ext h

namespace Sh

def push (F : C ⥤ D) : Sh I T C ⥤ Sh I T D :=
  (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringRight _ _ _).obj F)

variable (F : C ⥤ D)

instance [PreservesFiniteLimits F] :
    PreservesFiniteLimits (push (I := I) (T := T) F) := by
  constructor
  intro J _ _
  unfold push
  infer_instance


instance [PreservesFiniteColimits F] :
    PreservesFiniteColimits (push (I := I) (T := T) F) := by
  constructor
  intro J _ _
  unfold push
  infer_instance

instance [F.Additive] : (push (I := I) (T := T) F).Additive := by
  unfold push
  infer_instance

variable [PreservesFiniteLimits F]

def secPush (X : Chart I ⥤ C) : F.obj ((sections I C).obj X) ≅
    (sections I D).obj (X ⋙ F) := preservesLimitIso F X

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma secPush_naturality {X Y : Chart I ⥤ C} (a : X ⟶ Y) :
    F.map ((sections I C).map a) ≫ (secPush F Y).hom =
      (secPush F X).hom ≫ (sections I D).map (Functor.whiskerRight a F) := by
  change F.map (limMap a) ≫ (preservesLimitIso F Y).hom =
    (preservesLimitIso F X).hom ≫ limMap (Functor.whiskerRight a F)
  apply limit.hom_ext
  intro c
  rw [Category.assoc, Category.assoc, preservesLimitIso_hom_π, ← F.map_comp, limMap_π,
    limMap_π, preservesLimitIso_hom_π_assoc, F.map_comp]
  rfl

def Γpush (X : Sh I T C) : Γ X ⋙ F ≅ Γ ((push F).obj X) :=
  NatIso.ofComponents (fun d => secPush F (X.obj d))
    (fun f => secPush_naturality F (X.map f))

@[reassoc] lemma Γpush_naturality (a : X ⟶ Y) :
    Functor.whiskerRight (Γmap a) F ≫ (Γpush F Y).hom =
      (Γpush F X).hom ≫ Γmap ((push F).map a) :=
  NatTrans.ext (funext fun d => secPush_naturality F (a.app d))


@[reassoc (attr := simp)] lemma Γpush_hom_π (X : Sh I T C) (t : T) (c : Chart I) :
    (Γpush F X).hom.app t ≫ Γπ _ t c = F.map (Γπ X t c) :=
  preservesLimitIso_hom_π _ _ _

end Sh
end

section

namespace RayData

variable {W : Type} [AddCommGroup W] [PartialOrder W]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] {r : RayData I W T}
variable {X Y : Sh I T C}

set_option backward.isDefEq.respectTransparency false in
lemma IsWeak.push
    {I T C : Type*} [Finite I] [Category* C] [Abelian C]
    {D : Type*} [Category* D] [Abelian D]
    {W : Type} [AddCommGroup W] [PartialOrder W]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] {r : RayData I W T}
    {X : Sh I T C} (h : r.IsWeak X) (F : C ⥤ D) :
    r.IsWeak ((Sh.push F).obj X) where
  invert d c i b hb w := by
    have := h.invert d c i b hb w
    change IsIso (F.map ((X.map _).app c))
    infer_instance

lemma IsWeak.of_iso
    {I T C : Type*} [Finite I] [Category* C] [Abelian C]
    {W : Type} [AddCommGroup W] [PartialOrder W]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] {r : RayData I W T}
    {X Y : Sh I T C} (h : r.IsWeak X) (e : X ≅ Y) : r.IsWeak Y where
  invert d c i b hb w := by
    let t := d + (r.rayCut i b w).1
    let a : d ⟶ t := homOfLE (le_add_of_nonneg_right (r.rayCut i b w).2)
    change IsIso ((Y.map a).app c)
    rw [((e.symm.app t).eq_comp_inv).mpr (e.symm.hom.naturality a), NatTrans.comp_app,
      NatTrans.comp_app]
    have : IsIso ((X.map a).app c) := h.invert d c i b hb w
    infer_instance

section
variable [HasColimitsOfShape (Cut W) C] [HasColimitsOfShape (Cut W) D]


set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma colim_square
    {C : Type*} [Category* C] [Abelian C]
    {D : Type*} [Category* D] [Abelian D]
    {J : Type*} [Category* J] [HasColimitsOfShape J C]
    [HasColimitsOfShape J D]
    (F : C ⥤ D) [PreservesColimitsOfShape J F] {X Y : J ⥤ C} (a : X ⟶ Y) :
    colim.map (Functor.whiskerRight a F) ≫ (preservesColimitIso F Y).inv =
      (preservesColimitIso F X).inv ≫ F.map (colim.map a) := by
  apply colimit.hom_ext
  intro j
  rw [colimit.ι_map_assoc, ι_preservesColimitIso_inv_assoc, ι_preservesColimitIso_inv,
    ← F.map_comp, colimit.ι_map, F.map_comp]
  rfl

variable (r) in
def pushLocChart (X : Sh I T C) (F : C ⥤ D) [PreservesColimitsOfShape (Cut W) F]
    (d : T) (c : Chart I) :
    r.locChart d c ((Sh.push F).obj X) ≅ r.locChart d c X ⋙ F :=
  NatIso.ofComponents (fun e =>
    (preservesColimitIso F ((r.path d c ⋙ X).flip.obj e)).symm)
    (fun f => colim_square F ((r.path d c ⋙ X).flip.map f))

lemma inverts_iso
    {I C : Type*} [Finite I] [Category* C] [Abelian C]
    {X Y : Chart I ⥤ C} {c : Chart I} (e : X ≅ Y) (h : c.Inverts X) :
    c.Inverts Y := by
  intro x y f hf
  rw [((e.symm.app y).eq_comp_inv).mpr (e.symm.hom.naturality f)]
  have := h f hf
  infer_instance

lemma IsSheaf.push (h : r.IsSheaf X) (F : C ⥤ D)
    [PreservesColimitsOfShape (Cut W) F] :
    r.IsSheaf ((Sh.push F).obj X) where
  toIsWeak := h.toIsWeak.push F
  localizes d c := inverts_iso (r.pushLocChart X F d c).symm (by
    intro x y f hf
    have := h.localizes d c f hf
    change IsIso (F.map ((r.locChart d c X).map f))
    infer_instance)

variable (r C) in
def locChartFunctor (d : T) (c : Chart I) : Sh I T C ⥤ Chart I ⥤ C :=
  (Functor.whiskeringLeft _ _ _).obj (r.path d c) ⋙
    flipFunctor _ _ _ ⋙
    (Functor.whiskeringRight _ _ _).obj colim

lemma IsSheaf.of_iso (h : r.IsSheaf X) (e : X ≅ Y) : r.IsSheaf Y where
  toIsWeak := h.toIsWeak.of_iso e
  localizes d c := inverts_iso ((r.locChartFunctor C d c).mapIso e) (h.localizes d c)

end

variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {s : RayData I W U} {τ : TMap U T}

/-- Affine pullback strictly compatible with the rays. -/
def Along (s : RayData I W U) (r : RayData I W T) (τ : TMap U T) : Prop :=
  ∀ i b w, τ.lin (s.ray i b w) = r.ray i b w

namespace Along

variable (hτ : s.Along r τ)

lemma translate
    {I T : Type*} [Finite I]
    {W : Type} [AddCommGroup W] [PartialOrder W]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    (r : RayData I W T) (t : T) : r.Along r (TMap.translate t) :=
  fun _ _ _ => rfl

lemma rayCut
    {I T : Type*} [Finite I]
    {W : Type} [AddCommGroup W] [PartialOrder W]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] {r : RayData I W T}
    {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {s : RayData I W U} {τ : TMap U T} (hτ : s.Along r τ) (i b w) : τ.cut (s.rayCut i b w) = r.rayCut i b w :=
  Subtype.ext (hτ ..)

include hτ

lemma rays : τ.Rays s r := fun i x y => ⟨i,x,y,hτ.rayCut ..,hτ.rayCut ..⟩

lemma bump (c : Chart I) (w : W) : τ.lin (s.bump c w) = r.bump c w := by
  let := Fintype.ofFinite I
  rw [s.bump_eq, r.bump_eq]
  simp_rw [map_sum, hτ _ _ _]

lemma path (d : U) (c : Chart I) :
    s.path d c ⋙ τ.functor = r.path (τ d) c := by
  refine CategoryTheory.Functor.ext (fun w => ?_) (fun _ _ _ => Subsingleton.elim ..)
  change τ (d + _) = τ d + _
  rw [τ.add, hτ.bump]

lemma high : Tendsto τ s.high r.high := by
  intro P h
  apply s.eventually_high.mpr
  intro d c
  simp_rw [τ.add, hτ.bump]
  exact (r.eventually_high (p := fun d => d ∈ P)).mp h _ _

end Along

lemma IsWeak.precomp
    {I T C : Type*} [Finite I] [Category* C] [Abelian C]
    {W : Type} [AddCommGroup W] [PartialOrder W]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] {r : RayData I W T}
    {X : Sh I T C} {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {s : RayData I W U} {τ : TMap U T} (h : r.IsWeak X) (hτ : s.Along r τ) :
    s.IsWeak (τ.functor ⋙ X) where
  invert d c i b hb w := by
    have main (e : T) (he : e = τ d + (r.rayCut i b w).1) (a : τ d ⟶ e) :
        IsIso ((X.map a).app c) := by subst e; exact h.invert (τ d) c i b hb w
    apply main
    change τ (d + (s.rayCut i b w).1) = _
    rw [τ.add, ← hτ.rayCut]
    rfl

lemma IsSheaf.precomp [HasColimitsOfShape (Cut W) C] (h : r.IsSheaf X) (hτ : s.Along r τ) :
    s.IsSheaf (τ.functor ⋙ X) where
  toIsWeak := h.toIsWeak.precomp hτ
  localizes d c := by
    change c.Inverts (((s.path d c ⋙ τ.functor) ⋙ X).flip ⋙ colim)
    rw [hτ.path]
    exact h.localizes _ _

lemma IsWeak.translate (h : r.IsWeak X) (d : T) :
    r.IsWeak ((TMap.translate d).functor ⋙ X) :=
  h.precomp (.translate _ d)

lemma IsSheaf.translate [HasColimitsOfShape (Cut W) C] (h : r.IsSheaf X) (d : T) :
    r.IsSheaf ((TMap.translate d).functor ⋙ X) :=
  h.precomp (.translate _ d)

end RayData
end
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
