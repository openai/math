module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Form.FormAbelian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Product


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


variable [P.Saturated]

variable {X X' Y Y' : P.RAb}
variable {f : X ⟶ X'} {g : Y ⟶ Y'}

theorem IsForm.iso (hf : IsForm f) (s : X ≅ Y) (t : X' ≅ Y')
    (h : f ≫ t.hom = s.hom ≫ g) : IsForm g :=
  (formProp P).prop_of_iso (ComposableArrows.isoMk₁ (F := ComposableArrows.mk₁ f)
    (G := ComposableArrows.mk₁ g) s t h) hf

theorem IsLatticeMap.iso (hf : IsLatticeMap f) (s : X ≅ Y) (t : X' ≅ Y')
    (h : f ≫ t.hom = s.hom ≫ g) : IsLatticeMap g := by
  have := hf.mono
  refine ⟨hf.isForm.iso s t h, ?_⟩
  have hg : g = s.inv ≫ f ≫ t.hom := by rw [h, s.inv_hom_id_assoc]
  rw [hg]; infer_instance

theorem IsForm.comp_iso (hf : IsForm f) (i : X' ⟶ Y) [IsIso i] :
    IsForm (f ≫ i) := hf.iso (.refl _) (asIso i) (by simp)

theorem IsForm.iso_comp (hf : IsForm f) (i : Y ⟶ X) [IsIso i] :
    IsForm (i ≫ f) := hf.iso (asIso i).symm (.refl _) (by simp)

theorem IsLatticeMap.comp_iso (hf : IsLatticeMap f) (i : X' ⟶ Y) [IsIso i] :
    IsLatticeMap (f ≫ i) := hf.iso (.refl _) (asIso i) (by simp)

theorem IsLatticeMap.iso_comp (hf : IsLatticeMap f) (i : Y ⟶ X) [IsIso i] :
    IsLatticeMap (i ≫ f) := hf.iso (asIso i).symm (.refl _) (by simp)

section

variable {J : Type*} [SmallCategory J] [FinCategory J] {F G : J ⥤ P.RAb}

theorem IsForm.of_isLimit (a : F ⟶ G) (h : ∀ j, IsForm (a.app j))
    {s : Cone F} {t : Cone G} (hs : IsLimit s) (ht : IsLimit t)
    (b : s.pt ⟶ t.pt) (hb : ∀ j, b ≫ t.π.app j = s.π.app j ≫ a.app j) : IsForm b := by
  let cone := limit.cone (Form.lift a h)
  let s' : Cone F := (Form.srcFunctor P).mapCone cone
  let t' : Cone G := (Form.tgtFunctor P).mapCone cone
  let hs' : IsLimit s' := isLimitOfPreserves (Form.srcFunctor P) (limit.isLimit _)
  let ht' : IsLimit t' := isLimitOfPreserves (Form.tgtFunctor P) (limit.isLimit _)
  have h' : IsForm (cone.pt.hom : s'.pt ⟶ t'.pt) := cone.pt.isForm
  refine h'.iso (hs'.conePointUniqueUpToIso hs) (ht'.conePointUniqueUpToIso ht) ?_
  refine ht.hom_ext (fun j => ?_)
  erw [Category.assoc, Category.assoc, hb, IsLimit.conePointUniqueUpToIso_hom_comp_assoc,
      IsLimit.conePointUniqueUpToIso_hom_comp]
  exact Form.comm (cone.π.app j)

theorem IsLatticeMap.of_isLimit (a : F ⟶ G) (h : ∀ j, IsLatticeMap (a.app j))
    {s : Cone F} {t : Cone G} (hs : IsLimit s) (ht : IsLimit t)
    (b : s.pt ⟶ t.pt) (hb : ∀ j, b ≫ t.π.app j = s.π.app j ≫ a.app j) : IsLatticeMap b := by
  refine ⟨.of_isLimit a (fun j => (h j).isForm) hs ht b hb, ⟨fun f g e =>
    hs.hom_ext (fun j => ?_)⟩⟩
  have := (h j).mono
  erw [← cancel_mono (a.app j), Category.assoc, Category.assoc, ← hb, ← Category.assoc, e,
      Category.assoc]

theorem IsForm.of_isColimit (a : F ⟶ G) (h : ∀ j, IsForm (a.app j))
    {s : Cocone F} {t : Cocone G} (hs : IsColimit s) (ht : IsColimit t)
    (b : s.pt ⟶ t.pt) (hb : ∀ j, a.app j ≫ t.ι.app j = s.ι.app j ≫ b) : IsForm b := by
  let cocone := colimit.cocone (Form.lift a h)
  let s' : Cocone F := (Form.srcFunctor P).mapCocone cocone
  let t' : Cocone G := (Form.tgtFunctor P).mapCocone cocone
  let hs' : IsColimit s' := isColimitOfPreserves (Form.srcFunctor P) (colimit.isColimit _)
  let ht' : IsColimit t' := isColimitOfPreserves (Form.tgtFunctor P) (colimit.isColimit _)
  have h' : IsForm (cocone.pt.hom : s'.pt ⟶ t'.pt) := cocone.pt.isForm
  refine h'.iso (hs'.coconePointUniqueUpToIso hs) (ht'.coconePointUniqueUpToIso ht) ?_
  refine hs'.hom_ext (fun j => ?_)
  have e : a.app j ≫ t'.ι.app j = s'.ι.app j ≫ cocone.pt.hom := Form.comm (cocone.ι.app j)
  erw [IsColimit.comp_coconePointUniqueUpToIso_hom_assoc,
       ← Category.assoc, ← e, Category.assoc,
       IsColimit.comp_coconePointUniqueUpToIso_hom, hb]

end

private def pairNat (f : X ⟶ X') (g : Y ⟶ Y') :
    Limits.pair X Y ⟶ Limits.pair X' Y' :=
  Discrete.natTrans fun
    | ⟨.left⟩ => f
    | ⟨.right⟩ => g

theorem IsForm.prod (hf : IsForm f) (hg : IsForm g) : IsForm (prodMap f g) :=
  .of_isLimit (pairNat f g) (by rintro ⟨_ | _⟩; exact hf; exact hg)
    (RAb.prodIsLimit _ _) (RAb.prodIsLimit _ _) _ (by rintro ⟨_ | _⟩ <;> rfl)

theorem IsLatticeMap.prod (hf : IsLatticeMap f) (hg : IsLatticeMap g) : IsLatticeMap (prodMap f g) :=
  .of_isLimit (pairNat f g) (by rintro ⟨_ | _⟩; exact hf; exact hg)
    (RAb.prodIsLimit _ _) (RAb.prodIsLimit _ _) _ (by rintro ⟨_ | _⟩ <;> rfl)

universe v
variable {Q : Probe.{max u v}} [Q.Saturated] {ι : Type v} [Finite ι] {A B : ι → Q.RAb}

theorem IsForm.pi (f : ∀ i, A i ⟶ B i) (h : ∀ i, IsForm (f i)) :
    IsForm (piMap f) :=
  letI := Fintype.ofFinite ι
  IsForm.of_isLimit
    (show Discrete.functor A ⟶ Discrete.functor B from Discrete.natTrans fun i => f i.as)
    (fun i => h i.as) (RAb.piIsLimit _) (RAb.piIsLimit _) _ (fun _ => rfl)

theorem IsLatticeMap.pi (f : ∀ i, A i ⟶ B i) (h : ∀ i, IsLatticeMap (f i)) :
    IsLatticeMap (piMap f) :=
  letI := Fintype.ofFinite ι
  IsLatticeMap.of_isLimit
    (show Discrete.functor A ⟶ Discrete.functor B from Discrete.natTrans fun i => f i.as)
    (fun i => h i.as) (RAb.piIsLimit _) (RAb.piIsLimit _) _ (fun _ => rfl)

namespace IsForm

theorem of_kernel (hf : IsForm f) (hg : IsForm g) {a : X ⟶ Y} {b : X' ⟶ Y'}
    (h : a ≫ g = f ≫ b) {s : KernelFork a} {t : KernelFork b}
    (hs : IsLimit s) (ht : IsLimit t) {k : s.pt ⟶ t.pt} (hk : k ≫ t.ι = s.ι ≫ f) :
    IsForm k := by
  refine of_isLimit (parallelPairHom a 0 b 0 f g h (by simp))
    (by rintro (_|_); exact hf; exact hg) hs ht k ?_
  rintro (_|_)
  · exact hk
  · erw [s.app_one, t.app_one, comp_zero, zero_comp]

theorem of_cokernel (hf : IsForm f) (hg : IsForm g) {a : X ⟶ Y} {b : X' ⟶ Y'}
    (h : a ≫ g = f ≫ b) {s : CokernelCofork a} {t : CokernelCofork b}
    (hs : IsColimit s) (ht : IsColimit t) {k : s.pt ⟶ t.pt} (hk : s.π ≫ k = g ≫ t.π) :
    IsForm k := by
  refine of_isColimit (parallelPairHom a 0 b 0 f g h (by simp))
    (by rintro (_|_); exact hf; exact hg) hs ht k ?_
  rintro (_|_)
  · erw [s.π_eq_zero, t.π_eq_zero, comp_zero, zero_comp]
  · exact hk.symm

theorem kernel_map (hf : IsForm f) (hg : IsForm g) (a : X ⟶ Y) (b : X' ⟶ Y')
    (h : a ≫ g = f ≫ b) : IsForm (kernel.map a b f g h) :=
  hf.of_kernel hg h (kernelIsKernel _) (kernelIsKernel _) (kernel.lift_ι ..)

theorem cokernel_map (hf : IsForm f) (hg : IsForm g) (a : X ⟶ Y) (b : X' ⟶ Y')
    (h : a ≫ g = f ≫ b) : IsForm (cokernel.map a b f g h) :=
  hf.of_cokernel hg h (cokernelIsCokernel _) (cokernelIsCokernel _) (cokernel.π_desc ..)

variable {S T : ShortComplex P.RAb}

theorem left_of_exact (φ : S ⟶ T) (hs : S.Exact) (ht : T.Exact) [Mono S.f] [Mono T.f]
    (hm : IsForm φ.τ₂) (hr : IsForm φ.τ₃) : IsForm φ.τ₁ :=
  hm.of_kernel hr φ.comm₂₃.symm hs.fIsKernel ht.fIsKernel φ.comm₁₂

theorem right_of_exact (φ : S ⟶ T) (hs : S.Exact) (ht : T.Exact) [Epi S.g] [Epi T.g]
    (hl : IsForm φ.τ₁) (hm : IsForm φ.τ₂) : IsForm φ.τ₃ :=
  hl.of_cokernel hm φ.comm₁₂.symm hs.gIsCokernel ht.gIsCokernel φ.comm₂₃.symm

end IsForm

theorem IsLatticeMap.kernel_map (hf : IsLatticeMap f) (hg : IsForm g)
    (a : X ⟶ Y) (b : X' ⟶ Y') (h : a ≫ g = f ≫ b) :
    IsLatticeMap (kernel.map a b f g h) := by
  refine ⟨hf.isForm.kernel_map hg _ _ _, ?_⟩
  have := hf.mono
  have : Mono (kernel.map a b f g h ≫ kernel.ι b) := by
    rw [kernel.map, kernel.lift_ι]
    infer_instance
  exact mono_of_mono _ (kernel.ι _)

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
