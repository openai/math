module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPairLimit
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact

/-!
# Nine lemma, limits and products for IsSES
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES
open _root_.CategoryTheory

open Limits BSD.SharedCat BSD.SharedCat.FM
variable {C : Type*} [Category* C] [Abelian C]

private lemma pre {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : IsSES f g) (y : El Y) (hy : ap g y = 0) : ∃ x, ap f x = y :=
  (exact_mk_iff ..).mp h.exact y hy

/-!
Diagram:
```
    a     p
 X ---> Y ---> Z
 f      g      h
 X'---> Y'---> Z'
 f'     g'     h'
 X''--> Y''--> Z''
```
Three short exact rows. If two columns short exact, so is the third
(provided the middle vertical composite is zero).
-/

section
variable {X Y Z X' Y' Z' X'' Y'' Z'' : C}
variable {a : X ⟶ Y} {p : Y ⟶ Z} {a' : X' ⟶ Y'} {p' : Y' ⟶ Z'}
  {a'' : X'' ⟶ Y''} {p'' : Y'' ⟶ Z''}
  {f : X ⟶ X'} {f' : X' ⟶ X''} {g : Y ⟶ Y'} {g' : Y' ⟶ Y''}
  {h : Z ⟶ Z'} {h' : Z' ⟶ Z''}

variable (s : IsSES a p) (s' : IsSES a' p') (s'' : IsSES a'' p'')
include s s' s''

lemma nine_left (ty : IsSES g g') (tz : IsSES h h')
    (wa : a ≫ g = f ≫ a') (wp : p ≫ h = g ≫ p')
    (wa' : a' ≫ g' = f' ≫ a'') (wp' : p' ≫ h' = g' ≫ p'') :
    IsSES f f' := by
  have := s.mono
  have := s'.mono
  have := s''.mono
  have := ty.mono
  have := tz.mono
  have := s.epi
  have := ty.epi
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← cancel_mono a'', zero_comp, Category.assoc, ← wa', ← Category.assoc,
      ← wa, Category.assoc, ty.zero, comp_zero]
  · rw [exact_mk_iff]
    intro x hx
    obtain ⟨y, hy⟩ := ty.pre (ap a' x) (by rw [← ap_comp, wa', ap_comp, hx, map_zero])
    have : ap p y = 0 := injective_ap h (by
      rw [← ap_comp, wp, ap_comp, hy, ← ap_comp, s'.zero, ap_zero, map_zero])
    obtain ⟨u, rfl⟩ := s.pre y this
    exact ⟨u, injective_ap a' (by rw [← ap_comp, ← wa, ap_comp, hy])⟩
  · have : Mono (f ≫ a') := by rw [← wa]; infer_instance
    exact mono_of_mono _ a'
  · rw [FM.epi_iff_surjective]
    intro x
    obtain ⟨y, hy⟩ := surjective_ap g' (ap a'' x)
    obtain ⟨z, hz⟩ := tz.pre (ap p' y) (by
      rw [← ap_comp, wp', ap_comp, hy, ← ap_comp, s''.zero, ap_zero])
    obtain ⟨u, rfl⟩ := surjective_ap p z
    obtain ⟨v, hv⟩ := s'.pre (y - ap g u) (by
      rw [map_sub, ← ap_comp, ← wp, ap_comp, hz, sub_self])
    exact ⟨v, injective_ap a'' (by
      rw [← ap_comp, ← wa', ap_comp, hv, map_sub, hy, ← ap_comp, ty.zero,
        ap_zero, sub_zero])⟩

lemma nine_right (tx : IsSES f f') (ty : IsSES g g')
    (wa : a ≫ g = f ≫ a') (wp : p ≫ h = g ≫ p')
    (wa' : a' ≫ g' = f' ≫ a'') (wp' : p' ≫ h' = g' ≫ p'') :
    IsSES h h' :=
  (nine_left s''.op s'.op s.op ty.op tx.op
    (f := h'.op) (f' := h.op)
    (by rw [← op_comp, ← op_comp, wp'])
    (by rw [← op_comp, ← op_comp, wa'])
    (by rw [← op_comp, ← op_comp, wp])
    (by rw [← op_comp, ← op_comp, wa])).unop

lemma nine_mid (tx : IsSES f f') (tz : IsSES h h') (zero : g ≫ g' = 0)
    (wa : a ≫ g = f ≫ a') (wp : p ≫ h = g ≫ p')
    (wa' : a' ≫ g' = f' ≫ a'') (wp' : p' ≫ h' = g' ≫ p'') :
    IsSES g g' := by
  have := s'.mono
  have := s''.mono
  have := tx.mono
  have := tz.mono
  have := s.epi
  have := s'.epi
  have := tx.epi
  have := tz.epi
  refine ⟨⟨zero, ?_⟩, ?_, ?_⟩
  · rw [exact_mk_iff]
    intro y hy
    obtain ⟨z, hz⟩ := tz.pre (ap p' y) (by
      rw [← ap_comp, wp', ap_comp, hy, map_zero])
    obtain ⟨u, rfl⟩ := surjective_ap p z
    obtain ⟨x, hx⟩ := s'.pre (y - ap g u) (by
      rw [map_sub, ← ap_comp, ← wp, ap_comp, hz, sub_self])
    have : ap f' x = 0 := injective_ap a'' (by
      rw [← ap_comp, ← wa', ap_comp, hx, map_sub, hy, ← ap_comp, zero,
        ap_zero, sub_zero, map_zero])
    obtain ⟨v, rfl⟩ := tx.pre x this
    exact ⟨ap a v + u, by rw [map_add, ← ap_comp, wa, ap_comp, hx, sub_add_cancel]⟩
  · rw [FM.mono_iff_injective]
    suffices ∀ y, ap g y = 0 → y = 0 from fun _ _ e =>
      sub_eq_zero.mp (this _ (by rw [map_sub, e, sub_self]))
    intro y hy
    obtain ⟨x, rfl⟩ := s.pre y (injective_ap h (by
      rw [← ap_comp, wp, ap_comp, hy, map_zero, map_zero]))
    have : x = 0 := injective_ap f (injective_ap a' (by
      rw [map_zero, map_zero, ← ap_comp, ← wa, ap_comp, hy]))
    rw [this, map_zero]
  · rw [FM.epi_iff_surjective]
    intro y
    obtain ⟨z, hz⟩ := surjective_ap h' (ap p'' y)
    obtain ⟨u, rfl⟩ := surjective_ap p' z
    obtain ⟨x, hx⟩ := s''.pre (y - ap g' u) (by
      rw [map_sub, ← ap_comp, ← wp', ap_comp, hz, sub_self])
    obtain ⟨v, rfl⟩ := surjective_ap f' x
    exact ⟨ap a' v + u, by rw [map_add, ← ap_comp, wa', ap_comp, hx, sub_add_cancel]⟩
end

section
variable {J : Type*} [Category* J] [HasLimitsOfShape J C] {X Y Z : J ⥤ C}
  {x : Cone X} {y : Cone Y} {z : Cone Z}
  (hx : IsLimit x) (hy : IsLimit y) (hz : IsLimit z)
  {f : x.pt ⟶ y.pt} {g : y.pt ⟶ z.pt}

omit [Abelian C] in
set_option backward.isDefEq.respectTransparency false in
private lemma lim_sq (a : X ⟶ Y)
    (h : ∀ j, f ≫ y.π.app j = x.π.app j ≫ a.app j) :
    ((limit.isLimit X).conePointUniqueUpToIso hx).hom ≫ f =
      limMap a ≫ ((limit.isLimit Y).conePointUniqueUpToIso hy).hom := by
  apply hy.hom_ext
  intro j
  rw [Category.assoc, h, IsLimit.conePointUniqueUpToIso_hom_comp_assoc, Category.assoc,
    IsLimit.conePointUniqueUpToIso_hom_comp]
  exact (limMap_π _ _).symm

include hx hy hz
lemma of_limMap (a : X ⟶ Y) (b : Y ⟶ Z) (h : IsSES (limMap a) (limMap b))
    (hf : ∀ j, f ≫ y.π.app j = x.π.app j ≫ a.app j)
    (hg : ∀ j, g ≫ z.π.app j = y.π.app j ≫ b.app j) : IsSES f g :=
  h.of_iso _ _ _ (lim_sq hx hy a hf) (lim_sq hy hz b hg)
end

section
variable {I : Type*} [HasLimitsOfShape (Discrete I) C] [HasExactLimitsOfShape (Discrete I) C]
  {X Y Z : I → C}

lemma of_pi {f : ∏ᶜ X ⟶ ∏ᶜ Y} {g : ∏ᶜ Y ⟶ ∏ᶜ Z}
    (a : ∀ i, X i ⟶ Y i) (b : ∀ i, Y i ⟶ Z i)
    (h : ∀ i, IsSES (a i) (b i))
    (hf : ∀ i, f ≫ Pi.π Y i = Pi.π X i ≫ a i)
    (hg : ∀ i, g ≫ Pi.π Z i = Pi.π Y i ≫ b i) : IsSES f g :=
  IsSES.of_isLimit (limit.isLimit (Discrete.functor X))
    (limit.isLimit (Discrete.functor Y)) (limit.isLimit (Discrete.functor Z))
    (Discrete.natTrans fun i => a i.as) (Discrete.natTrans fun i => b i.as)
    (fun i => h i.as) (fun i => hf i.as) (fun i => hg i.as)

lemma pi {a : ∀ i, X i ⟶ Y i} {b : ∀ i, Y i ⟶ Z i} (h : ∀ i, IsSES (a i) (b i)) :
    IsSES (Limits.Pi.map a) (Limits.Pi.map b) :=
  of_pi _ _ h (Pi.map_π _) (Pi.map_π _)
end

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES
