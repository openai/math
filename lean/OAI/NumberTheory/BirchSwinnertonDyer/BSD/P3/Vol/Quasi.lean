module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Preadditive.LeftExact


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Vol

section

variable {C : Type*} [Category* C] [HasZeroMorphisms C]
variable {X Y Z : C}

/-- A strict SES or kernel-cokernel pair. -/
def StrictSES (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∃ h : f ≫ g = 0, Nonempty (IsLimit (KernelFork.ofι f h)) ∧
    Nonempty (IsColimit (CokernelCofork.ofπ g h))

variable [HasKernels C] [HasCokernels C]

/-- Strict morphism: coimage to image comparison is an isomorphism. -/
def Strict (f : X ⟶ Y) : Prop :=
  IsIso (Abelian.coimageImageComparison f)

def StrictMono' (f : X ⟶ Y) : Prop :=
  Mono f ∧ Strict f

def StrictEpi' (f : X ⟶ Y) : Prop :=
  Epi f ∧ Strict f

end

structure QuasiAbelian (C : Type*) [Category* C] [Preadditive C]
    [HasFiniteLimits C] [HasFiniteColimits C] : Prop where
  pull {W X Y Z : C} {a : W ⟶ X} {b : W ⟶ Y} {c : X ⟶ Z} {d : Y ⟶ Z} :
    IsPullback a b c d → StrictEpi' d → StrictEpi' a
  push {W X Y Z : C} {a : W ⟶ X} {b : W ⟶ Y} {c : X ⟶ Z} {d : Y ⟶ Z} :
    IsPushout a b c d → StrictMono' a → StrictMono' d

variable {D : Type*} [Category* D] [Abelian D]

section
variable {X Y Z T : D}

private theorem shorten {f : X ⟶ Y} {g : Y ⟶ Z} {b : Z ⟶ T}
    (h : ExactPair f (g ≫ b)) (w : f ≫ g = 0) :
    ExactPair f g := by
  refine ⟨w,(ShortComplex.exact_iff_exact_up_to_refinements _).mpr
    (fun A (x : A ⟶ Y) (hx : x ≫ g = 0) => ?_)⟩
  have e : x ≫ g ≫ b = 0 := by rw [← Category.assoc,hx,zero_comp]
  exact h.exact.exact_up_to_refinements x e

private theorem mono_of_exact {f : X ⟶ Y} {g : Y ⟶ Z} [Epi g] {b : Z ⟶ T}
    (h : ExactPair f (g ≫ b)) (w : f ≫ g = 0) : Mono b := by
  refine Preadditive.mono_of_cancel_zero b (fun {A} x hx => ?_)
  obtain ⟨A',p,_,y,e⟩ := surjective_up_to_refinements_of_epi g x
  rw [← cancel_epi p,e, comp_zero]
  exact h.comp_eq_zero (by rw [← Category.assoc,← e,Category.assoc,hx,comp_zero]) w

private theorem epi_of_exact {f : X ⟶ Y} [Mono f] {g : Y ⟶ Z} {a : T ⟶ X}
    (h : ExactPair (a ≫ f) g) (w : f ≫ g = 0) : Epi a := by
  have : Mono a.op := mono_of_exact (g := f.op) h.op (by rw [← op_comp,w,op_zero])
  exact (op_mono_iff _).mp this

end

variable {C : Type*} [Category* C] [Preadditive C]
  [HasFiniteLimits C] [HasFiniteColimits C]

/-- Underlying functor to an abelian category. -/
class Underlying (F : C ⥤ D) : Prop where
  faithful : F.Faithful
  reflects : F.ReflectsIsomorphisms
  additive : F.Additive
  leftExact : PreservesFiniteLimits F
  epi_π {X Y : C} (f : X ⟶ Y) : Epi (F.map (cokernel.π f))

namespace Underlying

attribute [local instance] faithful reflects additive leftExact

variable (F : C ⥤ D) [Underlying F]
variable {W X Y Z : C}

variable {f : X ⟶ Y} {g : Y ⟶ Z}

theorem exact_kernel (f : X ⟶ Y) :
    ExactPair (F.map (kernel.ι f)) (F.map f) :=
  .of_isKernel (by rw [← F.map_comp,kernel.condition,F.map_zero])
    (isLimitForkMapOfIsLimit' F (kernel.condition f) (kernelIsKernel f))

omit [HasFiniteLimits C] in
private theorem map_zero (w : f ≫ g = 0) : F.map f ≫ F.map g = 0 := by
  rw [← F.map_comp, w, F.map_zero]

omit [HasFiniteLimits C] in
private theorem exact_shorten (h : ExactPair (F.map f) (F.map g)) :
    ExactPair (F.map f) (F.map (cokernel.π f)) := by
  have w : f ≫ g = 0 := F.map_injective (by rw [F.map_comp,F.map_zero,h.zero])
  refine shorten (b := F.map (cokernel.desc f g w)) ?_ (map_zero F (cokernel.condition f))
  rw [← F.map_comp,cokernel.π_desc]
  exact h

theorem comparison_mono (f : X ⟶ Y) :
    Mono (F.map (Abelian.coimageImageComparison f)) := by
  suffices Mono (F.map (Abelian.coimageImageComparison f) ≫ F.map (Abelian.image.ι f)) from
    mono_of_mono _ (F.map (Abelian.image.ι f))
  have := epi_π (F := F) (kernel.ι f)
  refine mono_of_exact ?_ (map_zero F (cokernel.condition (kernel.ι f)))
  rw [← F.map_comp,← F.map_comp, Abelian.coimage_image_factorisation]
  exact exact_kernel F f

theorem strict_iff (f : X ⟶ Y) :
    Strict f ↔ ExactPair (F.map f) (F.map (cokernel.π f)) := by
  let p := F.map (Abelian.coimage.π f)
  let b := F.map (Abelian.coimageImageComparison f)
  let i := F.map (Abelian.image.ι f)
  have e : F.map f = (p ≫ b) ≫ i := by
    unfold p b i
    rw [Category.assoc, ← F.map_comp, ← F.map_comp,Abelian.coimage_image_factorisation]
  have : Epi p := epi_π _
  have : Mono i := by unfold i; infer_instance
  have h : ExactPair i (F.map (cokernel.π f)) := exact_kernel F _
  rw [Strict, ← isIso_iff_of_reflects_iso _ F,e]
  change IsIso b ↔ _
  constructor
  · intro hb
    exact (exactPair_epi_comp_iff (p ≫ b)).mpr h
  · intro k
    have := epi_of_exact k h.zero
    have := epi_of_epi p b
    have : Mono b := comparison_mono F _
    exact isIso_of_mono_of_epi _

theorem strict_of_exact (h : ExactPair (F.map f) (F.map g)) : Strict f :=
  (strict_iff F _).mpr (exact_shorten F h)

omit [Underlying F] [HasFiniteLimits C] in
private theorem cokernel_iso (w : f ≫ g = 0) (h : IsColimit (CokernelCofork.ofπ g w)) :
    ∃ i : cokernel f ≅ Z, cokernel.π f ≫ i.hom = g :=
  ⟨_,(cokernelIsCokernel f).comp_coconePointUniqueUpToIso_hom h .one⟩

omit [Underlying F] [HasFiniteLimits C] [Abelian D] in
theorem epi_π_iff (w : f ≫ g = 0) (h : IsColimit (CokernelCofork.ofπ g w)) :
    Epi (F.map (cokernel.π f)) ↔ Epi (F.map g) := by
  obtain ⟨i,e⟩ := cokernel_iso w h
  rw [← e,F.map_comp]
  refine ⟨fun _ => inferInstance,fun h => ?_⟩
  convert (epi_comp (F.map (cokernel.π f) ≫ F.map i.hom) (inv (F.map i.hom))) using 1
  simp

theorem strict_iff_cokernel (w : f ≫ g = 0) (h : IsColimit (CokernelCofork.ofπ g w)) :
    Strict f ↔ ExactPair (F.map f) (F.map g) := by
  obtain ⟨i,e⟩ := cokernel_iso w h
  rw [strict_iff F, ← e,F.map_comp,exactPair_comp_mono_iff]

theorem ses_of_cokernel (hf : StrictMono' f) (w : f ≫ g = 0)
    (h : IsColimit (CokernelCofork.ofπ g w)) :
    IsSES (F.map f) (F.map g) := by
  have := hf.1
  exact ⟨(strict_iff_cokernel F w h).mp hf.2,inferInstance,
    (epi_π_iff F w h).mp (epi_π _)⟩

theorem strictSES_iff (f : X ⟶ Y) (g : Y ⟶ Z) :
    StrictSES f g ↔ IsSES (F.map f) (F.map g) := by
  constructor
  · rintro ⟨w,⟨k⟩,⟨c⟩⟩
    have h := isLimitForkMapOfIsLimit' F w k
    exact ses_of_cokernel F
      ⟨mono_of_isLimit_fork k, strict_of_exact F (.of_isKernel (map_zero F w) h)⟩ w c
  intro h
  have w : f ≫ g = 0 := F.map_injective (by rw [F.map_comp,F.map_zero,h.zero])
  have := reflectsLimit_of_reflectsIsomorphisms (parallelPair g 0) F
  refine ⟨w, ⟨isLimitOfReflects F ((isLimitMapConeForkEquiv' F w).symm h.isKernel)⟩, ?_⟩
  let a := cokernel.desc f g w
  have ea : F.map (cokernel.π f) ≫ F.map a = F.map g := by
    rw [← F.map_comp, cokernel.π_desc]
  have := epi_π (F := F) f
  have : Epi (F.map a) :=
    have : Epi (F.map (cokernel.π f) ≫ F.map a) := ea.symm ▸ h.epi
    epi_of_epi (F.map (cokernel.π f)) _
  have : Mono (F.map a) :=
    mono_of_exact (by rw [ea]; exact h.toExactPair) (map_zero F (cokernel.condition f))
  have := isIso_of_mono_of_epi (F.map a)
  have := isIso_of_reflects_iso a F
  let e := asIso a
  exact ⟨(cokernelIsCokernel f).ofIsoColimit (Cofork.ext e (cokernel.π_desc ..))⟩

theorem strictEpi_iff (f : X ⟶ Y) : StrictEpi' f ↔ Epi (F.map f) := by
  rw [StrictEpi',strict_iff F]
  constructor
  · rintro ⟨hf,h⟩
    have e : cokernel.π f = 0 := (cancel_epi f).mp (by simp)
    exact h.epi_iff.mpr (by rw [e,F.map_zero])
  · intro h
    refine ⟨F.epi_of_epi_map h,⟨map_zero F (cokernel.condition f),?_⟩⟩
    exact (ShortComplex.exact_iff_exact_up_to_refinements _).mpr
      (fun _ x _ => surjective_up_to_refinements_of_epi (F.map f) x)

/-! ## Stability -/

section
variable {A B G H T : D}
  {a : A ⟶ B} {b : A ⟶ G} {c : B ⟶ H} {d : G ⟶ H}

private theorem exact_pull (h : IsPullback a b c d) {q : H ⟶ T} (e : ExactPair d q) :
    ExactPair a (c ≫ q) := by
  refine ⟨by rw [← Category.assoc,h.w,Category.assoc,e.zero,comp_zero],
    (ShortComplex.exact_iff_exact_up_to_refinements _).mpr ?_⟩
  intro S x hx
  change S ⟶ B at x
  change x ≫ c ≫ q = 0 at hx
  rw [← Category.assoc] at hx
  obtain ⟨S',p,_,y,hy⟩ := e.exact.exact_up_to_refinements _ hx
  change p ≫ x ≫ c = y ≫ d at hy
  obtain ⟨z,hz,-⟩ := h.exists_lift (p ≫ x) y (by rw [Category.assoc,hy])
  exact ⟨S',p,inferInstance,z,hz.symm⟩

private theorem exact_push (h : IsPushout a b c d) (q : H ⟶ T)
    (w : d ≫ q = 0) (e : ExactPair a (c ≫ q)) :
    ExactPair d q := by
  refine ⟨w,(ShortComplex.exact_iff_exact_up_to_refinements _).mpr ?_⟩
  intro S x hx
  change S ⟶ H at x
  change x ≫ q = 0 at hx
  obtain ⟨S',p,_,y,z,e'⟩ := h.hom_eq_add_up_to_refinements x
  have hy : y ≫ c ≫ q = 0 := by
    have hh : (p ≫ x) ≫ q = 0 := by rw [Category.assoc,hx,comp_zero]
    rw [e',Preadditive.add_comp,Category.assoc,Category.assoc,w,comp_zero,add_zero] at hh
    exact hh
  obtain ⟨S'',r,_,t,ht⟩ := e.exact.exact_up_to_refinements y hy
  change r ≫ y = t ≫ a at ht
  refine ⟨S'',r ≫ p,inferInstance,t ≫ b + r ≫ z,?_⟩
  change (r ≫ p) ≫ x = _ ≫ d
  rw [Category.assoc,e', Preadditive.comp_add,Preadditive.add_comp,
    ← Category.assoc,ht,Category.assoc,h.w,Category.assoc, Category.assoc]

end

include F

theorem strictMono_split (r : Y ⟶ X) (h : f ≫ r = 𝟙 X) : StrictMono' f := by
  refine ⟨mono_of_mono_fac h, strict_of_exact F (g := 𝟙 _ - r ≫ f) ?_⟩
  have w : f ≫ (𝟙 _ - r ≫ f) = 0 := by
    rw [Preadditive.comp_sub,← Category.assoc,h]; simp
  refine ⟨map_zero F w,(ShortComplex.exact_iff_exact_up_to_refinements _).mpr ?_⟩
  intro S x hx
  change S ⟶ F.obj Y at x
  change x ≫ F.map _ = 0 at hx
  rw [F.map_sub,F.map_comp,F.map_id, Preadditive.comp_sub,Category.comp_id,
    sub_eq_zero, ← Category.assoc] at hx
  refine ⟨S,𝟙 S,inferInstance,x ≫ F.map r,?_⟩
  exact (Category.id_comp _).trans hx

variable {a : W ⟶ X} {b : W ⟶ Y} {c : X ⟶ Z} {d : Y ⟶ Z}

theorem strictMono_pull (h : IsPullback a b c d) (hd : StrictMono' d) : StrictMono' a := by
  refine ⟨h.mono_fst_of_mono hd.1,strict_of_exact F (g := c ≫ cokernel.π d) ?_⟩
  rw [F.map_comp]
  exact exact_pull (h.map F) ((strict_iff F _).mp hd.2)

theorem strictEpi_pull (h : IsPullback a b c d) (hd : StrictEpi' d) : StrictEpi' a := by
  rw [strictEpi_iff F] at hd ⊢
  exact Abelian.epi_fst_of_isLimit _ _ (h.map F).isLimit

variable (comp : ∀ ⦃A B G : C⦄ ⦃u : A ⟶ B⦄ ⦃v : B ⟶ G⦄,
  StrictMono' u → StrictMono' v → StrictMono' (u ≫ v))
include comp

/-- If strict monos compose, we have left-factor cancellation
(by factoring through a pullback). -/
theorem strictMono_left (h : StrictMono' (f ≫ g)) : StrictMono' f := by
  let s := IsPullback.of_hasPullback g (f ≫ g)
  obtain ⟨i,e,e'⟩ := s.exists_lift f (𝟙 X) (by simp)
  have hi := strictMono_split F _ e'
  exact e ▸ comp hi (strictMono_pull F s h)

/-- Pushout along a strict mono agrees with the ambient pushout.
Use that the signed graph is closed (= strict mono). -/
theorem pushout (h : IsPushout a b c d) (ha : StrictMono' a) :
    IsPushout (F.map a) (F.map b) (F.map c) (F.map d) := by
  have : HasBinaryBiproducts C := .of_hasBinaryProducts
  have := preservesBinaryBiproducts_of_preservesBinaryProducts F
  have hi : StrictMono' (biprod.lift a (-b)) :=
    strictMono_left F comp (g := biprod.fst) (by simpa)
  have hw : biprod.lift a (-b) ≫ biprod.desc c d = 0 := by simp [h.w]
  have s := ses_of_cokernel F hi hw h.isColimitCokernelCofork
  have se : IsSES (biprod.lift (F.map a) (-F.map b))
      (biprod.desc (F.map c) (F.map d)) :=
    s.of_iso (.refl _) (F.mapBiprod _ _) (.refl _)
      (by rw [biprod.map_lift_mapBiprod]; simp)
      (by rw [biprod.mapBiprod_hom_desc]; simp)
  have m := h.toCommSq.map F
  exact ⟨m,⟨m.isColimitEquivIsColimitCokernelCofork.symm se.isCokernel⟩⟩

theorem strictMono_push (h : IsPushout a b c d) (ha : StrictMono' a) : StrictMono' d := by
  have hp := pushout F comp h ha
  have := ha.1
  have md : Mono (F.map d) := Abelian.mono_inr_of_isColimit _ _ hp.isColimit
  obtain ⟨q,e,w⟩ := h.exists_desc (cokernel.π a) 0 (by simp)
  refine ⟨F.mono_of_mono_map md,strict_of_exact F (exact_push hp (F.map q)
    (map_zero F w) ?_)⟩
  rw [← F.map_comp,e]
  exact (strict_iff F _).mp ha.2

theorem quasiAbelian : QuasiAbelian C :=
  ⟨fun h => strictEpi_pull F h, fun h => strictMono_push F comp h⟩

end Underlying
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
