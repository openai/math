module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Env.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore
public import OAI.NumberTheory.BirchSwinnertonDyer.Presentation
import Mathlib.CategoryTheory.Abelian.Projective.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

import Mathlib.Algebra.Category.ModuleCat.Colimits


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat

universe u v u' v'

namespace BSD.P4.Env

variable {E : Type u} [Category.{v} E] [Preadditive E]

namespace Sepr

section Nodes

variable {A : Type u} [Category.{v} A] [Abelian A] {D : A}
    {I : Type u'} [Category.{v'} I] [IsCofiltered I] [EssentiallySmall.{v} I]
    {Y : I → Pro A}
    (f : (i : I) → (Pro.const.obj D ⟶ Y i))
set_option backward.isDefEq.respectTransparency false in
theorem extract (rel : ∀ ⦃i j⦄ (_ : i ⟶ j), ∃ g, f i ≫ g = f j)
    (mono : ∀ ⦃X⦄ (k : X ⟶ Pro.const.obj D), (∀ i, k ≫ f i = 0) → k = 0) :
    ∃ i, Mono (f i) := by
  let l {i j} (a : i ⟶ j) : kernel (f i) ⟶ kernel (f j) :=
    kernel.lift _ (kernel.ι _) (by rw [← (rel a).choose_spec, kernel.condition_assoc, zero_comp])
  let S : I ⥤ Pro A :=
    { obj := fun i ↦ kernel (f i)
      map := l
      map_id := by intro; rw [← cancel_mono (kernel.ι _), Category.id_comp, kernel.lift_ι]
      map_comp := by intros; rw [← cancel_mono (kernel.ι _)]; simp [l] }
  have h {i j} (a : i ⟶ j) :
      limit.π S i ≫ kernel.ι (f i) = limit.π S j ≫ kernel.ι (f j) := by
    rw [← limit.w S a, Category.assoc, show S.map a = l a from rfl, kernel.lift_ι]

  obtain ⟨i⟩ := (IsCofiltered.nonempty : Nonempty I)
  obtain ⟨j, a, ha⟩ := (Pro.stage_zero_iff (limit.isLimit S) (i := i) (kernel.ι (f i))).mp
    (mono _ fun j ↦ by
      erw [← h (IsCofiltered.minToLeft i j), h (IsCofiltered.minToRight i j)]
      simp)
  exact ⟨j, Preadditive.mono_of_kernel_zero (by
    rw [← show l a ≫ kernel.ι _ = _ from kernel.lift_ι _ _ _]
    exact ha)⟩
set_option backward.isDefEq.respectTransparency false in
lemma factor (Y : Pro A) (g : Pro.const.obj D ⟶ Y) [Mono g] :
    ∃ (C : A) (p : Y ⟶ Pro.const.obj C) (k : D ⟶ C), Mono k ∧ g ≫ p = Pro.const.map k := by
  obtain ⟨i, hi⟩ := extract (fun i ↦ g ≫ Y.presentationCone.π.app i)
    (fun {i j} a ↦ ⟨_, by rw [Category.assoc, Y.presentationCone.w a]⟩)
    (fun {_} k hk ↦ by
      rw [← cancel_mono g]
      apply Y.presentationIsLimit.hom_ext
      intro i
      erw [Category.assoc, hk, zero_comp, zero_comp])
  obtain ⟨k, hk⟩ := Pro.const.map_surjective (g ≫ Y.presentationCone.π.app i)
  refine ⟨_, _, k, ?_, hk.symm⟩
  have : Mono (Pro.const.map k) := hk.symm ▸ hi
  exact Pro.const.mono_of_mono_map this

end Nodes

end Sepr
set_option backward.isDefEq.respectTransparency false in
public theorem Effaces.pro {σ : ExactData E} {A : Type u'} [Category.{v'} A] [Abelian A]
    {U : E ⥤ A} (h : Effaces σ U) :
    Effaces σ (U ⋙ Pro.const) := by
  intro X Y f _ e k
  obtain ⟨C, p, g, _, hg⟩ := Sepr.factor _ (pushout.inr f k)
  obtain ⟨t, i, hi, a, ha⟩ := h g (𝟙 _)
  rw [Category.id_comp] at ha
  refine ⟨t, i, hi, pushout.inl f k ≫ p ≫ Pro.const.map a, ?_⟩
  rw [pushout.condition_assoc, ← Category.assoc (pushout.inr _ _), hg,
    ← Functor.map_comp, ← ha]
  rfl

namespace Sepr

section Proj

variable {A : Type u} [SmallCategory A] [Abelian A]

open Projective

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-- Any probe S gives a two-projective test. -/
lemma probe (S : Pro A) :
    ∃ (F G : A ⥤ AddCommGrpCat.{u}) (f : F ⟶ G),
      F.Additive ∧ PreservesFiniteLimits F ∧ PreservesFiniteColimits F ∧
      G.Additive ∧ PreservesFiniteLimits G ∧ PreservesFiniteColimits G ∧
      ∀ X, Mono (f.app X) ↔ ∀ k : S ⟶ Pro.const.obj X, k = 0 := by
  let d := π _ ≫ kernel.ι (π S)
  have (Y : Pro A) : PreservesFiniteColimits (preadditiveCoyoneda.obj (Opposite.op (over Y))) :=
    comp_preservesFiniteColimits (preadditiveCoyonedaObj (over Y)) (forget₂ _ AddCommGrpCat)
  refine ⟨_, _, Functor.whiskerLeft Pro.const (preadditiveCoyoneda.map d.op),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun X => ?_⟩
  rw [AddCommGrpCat.mono_iff_injective]
  change Function.Injective (fun k : over S ⟶ Pro.const.obj X => d ≫ k) ↔ _
  constructor
  · intro h k
    rw [← cancel_epi (π S)]
    apply h
    simp [d]
  · intro h x y e
    have h' : kernel.ι (π S) ≫ (x-y) = 0 := by
      rw [← cancel_epi (π _), ← Category.assoc, Preadditive.comp_sub]
      exact (sub_eq_zero.mpr e).trans (comp_zero ..).symm
    rw [← sub_eq_zero, ← Abelian.comp_epiDesc _ _ h', h (Abelian.epiDesc _ _ h'), comp_zero]

end Proj
variable {A : Type (max u v)} [SmallCategory A] [Abelian A]

structure ProbeIndex (U : E ⥤ A) (D : A) where
  e : E
  f : D ⟶ U.obj e

section

variable (U : E ⥤ A) (D : A)

instance : Preorder (ProbeIndex U D) where
  le i j := ∃ h, i.f ≫ h = j.f
  le_refl _ := ⟨_, Category.comp_id _⟩
  le_trans _ _ _ := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f ≫ g, by rw [← Category.assoc, hf, hg]⟩

variable [HasFiniteBiproducts E] [U.Additive]

open ZeroObject in
instance : Nonempty (ProbeIndex U D) := ⟨⟨0, 0⟩⟩

attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

instance : IsCodirectedOrder (ProbeIndex U D) := by
  constructor
  intro i j
  let k : ProbeIndex U D :=
    ⟨i.e ⊞ j.e, i.f ≫ U.map biprod.inl + j.f ≫ U.map biprod.inr⟩
  refine ⟨k, ⟨U.map biprod.fst, ?_⟩, ⟨U.map biprod.snd, ?_⟩⟩ <;>
    simp [k, ← U.map_comp]

end

end Sepr
open Sepr

set_option backward.isDefEq.respectTransparency false in
/-- A separation criterion. -/
public theorem separate [HasFiniteBiproducts E]
    {A : Type (max u v)} [SmallCategory A] [Abelian A]
    (σ : ExactData E) (U : E ⥤ A) [U.Additive] (he : Effaces σ U)
    (hex : σ.mapsSES U)
    (D : A)
    (h : ∀ (F G : A ⥤ AddCommGrpCat.{max u v}) [F.Additive] [G.Additive]
      [PreservesFiniteLimits F] [PreservesFiniteLimits G]
      [PreservesFiniteColimits F] [PreservesFiniteColimits G]
      (f : F ⟶ G), (∀ e, Mono (f.app (U.obj e))) → Mono (f.app D)) :
    ∃ (e : E) (k : D ⟶ U.obj e), Mono k := by
  suffices ∃ i : ProbeIndex U D, Mono (Pro.const.map i.f) by
    obtain ⟨i, hi⟩ := this
    exact ⟨_, _, Pro.const.mono_of_mono_map hi⟩
  refine extract _ (fun {i j} a ↦ ?_) (fun {X} k hk ↦ ?_)
  · obtain ⟨b, hb⟩ := leOfHom a
    exact ⟨Pro.const.map b, by rw [← Functor.map_comp, hb]⟩
  let S := image k
  let s := image.ι k
  have hs (i : ProbeIndex U D) : s ≫ Pro.const.map i.f = 0 := by
    rw [← cancel_epi (factorThruImage k)]
    simpa [s] using hk i
  obtain ⟨F, G, f, _, _, _, _, _, _, hf⟩ := probe S
  have hf' (e : E) : Mono (f.app (U.obj e)) := by
    rw [hf]
    intro l
    obtain ⟨e', i, hi, t, ht⟩ := he.pro s l
    obtain ⟨a, rfl⟩ := Pro.const.map_surjective t
    have := hex.mono hi
    change l ≫ Pro.const.map (U.map i) = _ at ht
    rw [← cancel_mono (Pro.const.map (U.map i)), ht, zero_comp]
    exact hs ⟨e', a⟩
  rw [← image.fac k, (hf D).mp (h F G f hf') (image.ι k), comp_zero]

/-! ## Completing a test -/

variable [HasFiniteBiproducts E] (σ : ExactData E)
    {D : Type u'} [Category.{v'} D] [Abelian D]

/-- A transformation monic on generators extends to a test triple. -/
public theorem completeTest
    {F G : Envelope σ ⥤ D}
    [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    [PreservesFiniteColimits F] [PreservesFiniteColimits G]
    (f : F ⟶ G)
    (h : ∀ e, Mono (f.app ((inc σ).obj e))) :
    ∃ (H : Envelope σ ⥤ D) (g : G ⟶ H),
      H.Additive ∧ PreservesFiniteLimits H ∧ PreservesFiniteColimits H ∧
      f ≫ g = 0 ∧ ∀ e, IsSES (f.app ((inc σ).obj e)) (g.app ((inc σ).obj e)) := by
  let U := inc σ
  let i := U.whiskerLeft f
  have : Mono i := (NatTrans.mono_iff_mono_app i).mpr h
  let p := cokernel.π i
  have col (X : E) : IsSES (i.app X) (p.app X) := (IsSES.cokernel i).app X
  have : (cokernel i).Additive := by
    constructor
    intro X Y a b
    rw [← cancel_epi (p.app X), Preadditive.comp_add, ← p.naturality,
      ← p.naturality, ← p.naturality, Functor.map_add, Preadditive.add_comp]
  have hc : σ.mapsSES (cokernel i) := by
    intro S hs
    have h' := (inc_mapsSES σ hs).ses
    exact (IsSES.nine_right (col _) (col _) (col _)
      (h'.map F) (h'.map G) (i.naturality S.f).symm (p.naturality S.f).symm
      (i.naturality S.g).symm (p.naturality S.g).symm).shortExact
  let H := lift σ _ hc
  let e : cokernel i ≅ U ⋙ H := (liftIso σ _ hc).symm
  let g : G ⟶ H := liftHom (p ≫ e.hom)
  have col' (X : E) : IsSES (f.app (U.obj X)) (g.app (U.obj X)) := by
    refine (col X).of_iso (Iso.refl _) (Iso.refl _) (e.app X) ?_ ?_
    · erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl
    · dsimp [g, U]
      rw [liftHom_app, NatTrans.comp_app]
      exact Category.id_comp (p.app X ≫ e.hom.app X)
  exact ⟨H, g, inferInstance, inferInstance, inferInstance, hom_ext fun X => (col' X).zero, col'⟩

end BSD.P4.Env

end OAI.NumberTheory.BirchSwinnertonDyer
