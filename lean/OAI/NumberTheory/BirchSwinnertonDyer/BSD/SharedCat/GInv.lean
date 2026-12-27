module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

variable {C D : Type*} [Category* C] [Category* D] {X Y Z A B : C}

/-- Existence of a generalized inverse. -/
def HasGInv (f : X ⟶ Y) : Prop := ∃ g, f ≫ g ≫ f = f

/-- Reflection of existence of generalized inverses. -/
def ReflectsGInv (F : C ⥤ D) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), HasGInv (F.map f) → HasGInv f

namespace HasGInv

variable {f : X ⟶ Y}

lemma map (h : HasGInv f) (F : C ⥤ D) : HasGInv (F.map f) := by
  obtain ⟨g,h⟩ := h
  exact ⟨F.map g, by rw [← F.map_comp, ← F.map_comp, h]⟩

lemma zero [HasZeroMorphisms C] : HasGInv (0 : X ⟶ Y) := ⟨0, zero_comp⟩

lemma of_isSplitMono (f : X ⟶ Y) [IsSplitMono f] : HasGInv f :=
  ⟨retraction f, by rw [← Category.assoc]; simp⟩

lemma of_isSplitEpi (f : X ⟶ Y) [IsSplitEpi f] : HasGInv f := ⟨section_ f, by simp⟩

lemma isSplitMono (h : HasGInv f) [Mono f] : IsSplitMono f := by
  obtain ⟨g,h⟩ := h
  exact .mk' ⟨g, by rw [← cancel_mono f, Category.assoc, h, Category.id_comp]⟩

lemma isSplitEpi (h : HasGInv f) [Epi f] : IsSplitEpi f := by
  obtain ⟨g,h⟩ := h
  exact .mk' ⟨g, by rw [← cancel_epi f, h, Category.comp_id]⟩

lemma factor [IsIdempotentComplete C] (h : HasGInv f) :
    ∃ (Z : C) (p : X ⟶ Z) (i : Z ⟶ Y), p ≫ i = f ∧ IsSplitEpi p ∧ IsSplitMono i := by
  obtain ⟨g,h⟩ := h
  obtain ⟨Z,i,q,hi,hq⟩ := IsIdempotentComplete.idempotents_split Y (g ≫ f)
    (by rw [Category.assoc,h])
  refine ⟨Z,f ≫ q,i,by rw [Category.assoc,hq,h],.mk' ⟨i ≫ g,?_⟩,.mk' ⟨q,hi⟩⟩
  rw [Category.assoc, ← Category.assoc g, ← hq]
  simp [hi]

lemma comp_of_split (p : X ⟶ Z) (i : Z ⟶ Y) [IsSplitEpi p] [IsSplitMono i] :
    HasGInv (p ≫ i) := ⟨retraction i ≫ section_ p, by simp⟩

lemma factor_left (h : HasGInv f) (F : C ⥤ D) [F.Faithful] (a : Z ⟶ Y)
    (h' : ∃ b, b ≫ F.map f = F.map a) :
    ∃ b, b ≫ f = a := by
  obtain ⟨g,h⟩ := h
  obtain ⟨b,h'⟩ := h'
  refine ⟨a ≫ g, F.map_injective ?_⟩
  rw [Category.assoc, F.map_comp, ← h', Category.assoc, ← F.map_comp, h]

lemma factor_right (h : HasGInv f) (F : C ⥤ D) [F.Faithful] (a : X ⟶ Z)
    (h' : ∃ b, F.map f ≫ b = F.map a) :
    ∃ b, f ≫ b = a := by
  obtain ⟨g,h⟩ := h
  obtain ⟨b,h'⟩ := h'
  refine ⟨g ≫ a, F.map_injective ?_⟩
  rw [← Category.assoc, F.map_comp, ← h', ← Category.assoc, ← F.map_comp, Category.assoc, h]

end HasGInv

lemma reflectsGInv_of_fully_faithful (F : C ⥤ D) [F.Full] [F.Faithful] : ReflectsGInv F := by
  rintro X Y f ⟨g,h⟩
  exact ⟨F.preimage g, F.map_injective (by simpa)⟩

namespace ReflectsGInv

variable {F : C ⥤ D} [F.Faithful] (h : ReflectsGInv F)
include h

lemma isSplitMono {f : X ⟶ Y} (hf : IsSplitMono (F.map f)) : IsSplitMono f := by
  have : Mono f := F.mono_of_mono_map inferInstance
  exact (h f (.of_isSplitMono _)).isSplitMono

lemma isSplitEpi {f : X ⟶ Y} (hf : IsSplitEpi (F.map f)) : IsSplitEpi f := by
  have : Epi f := F.epi_of_epi_map inferInstance
  exact (h f (.of_isSplitEpi _)).isSplitEpi

lemma reflectsIsomorphisms : F.ReflectsIsomorphisms where
  reflects f _ := by
    have : Mono f := F.mono_of_mono_map inferInstance
    have : IsSplitEpi f := h.isSplitEpi inferInstance
    exact isIso_of_mono_of_isSplitEpi f

end ReflectsGInv

variable [Preadditive C] [Preadditive D]

open Preadditive

/-- Vanishing of `f` between the kernel of `d` and the cokernel of `e`, universally
(after applying any additive functor), as witnessed by a weak homotopy. -/
def WeakNull (f : X ⟶ Y) (d : X ⟶ A) (e : B ⟶ Y) : Prop :=
  ∃ a b, f = a ≫ e + d ≫ b

namespace WeakNull

variable {d : X ⟶ A} {e : B ⟶ Y} {f g : X ⟶ Y}

lemma map (h : WeakNull f d e) (F : C ⥤ D) [F.Additive] :
    WeakNull (F.map f) (F.map d) (F.map e) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨F.map a,F.map b, by simp⟩

lemma zero : WeakNull 0 d e := ⟨0,0,by simp⟩

lemma add (h : WeakNull f d e) (k : WeakNull g d e) : WeakNull (f+g) d e := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨a',b',rfl⟩ := k
  exact ⟨a+a',b+b',by rw [add_comp,comp_add,add_add_add_comm]⟩

lemma neg (h : WeakNull f d e) : WeakNull (-f) d e := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨-a,-b,by rw [neg_comp,comp_neg,neg_add]⟩

lemma pre (h : WeakNull f d e) {Z' : C} {d' : Z ⟶ Z'} (g : Z ⟶ X) (g' : Z' ⟶ A)
    (w : g ≫ d = d' ≫ g') :
    WeakNull (g ≫ f) d' e := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨g ≫ a, g' ≫ b, by rw [comp_add,← Category.assoc g d,w]; simp⟩

lemma post (h : WeakNull f d e) {Z' : C} {e' : Z' ⟶ Z} (g : Y ⟶ Z) (g' : B ⟶ Z')
    (w : e ≫ g = g' ≫ e') :
    WeakNull (f ≫ g) d e' := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨a ≫ g', b ≫ g, by simp [add_comp,w]⟩

lemma factor_left (h : WeakNull f d e) (g : Z ⟶ X) (hg : g ≫ d = 0) :
    ∃ b, b ≫ e = g ≫ f := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨g ≫ a, by rw [comp_add,← Category.assoc g d,hg]; simp⟩

lemma factor_right (h : WeakNull f d e) (g : Y ⟶ Z) (hg : e ≫ g = 0) :
    ∃ b, d ≫ b = f ≫ g := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨b ≫ g, by simp [add_comp,hg]⟩

@[reassoc]
lemma sandwich (h : WeakNull f d e) {Z' : C} (i : Z ⟶ X) (p : Y ⟶ Z')
    (hi : i ≫ d = 0) (hp : e ≫ p = 0) :
    i ≫ f ≫ p = 0 := by
  obtain ⟨b,hb⟩ := h.factor_right p hp
  rw [← hb,← Category.assoc,hi,zero_comp]

lemma of_sandwich (hd : HasGInv d) (he : HasGInv e)
    (h : ∀ (i : X ⟶ X) (p : Y ⟶ Y), i ≫ d = 0 → e ≫ p = 0 → i ≫ f ≫ p = 0) :
    WeakNull f d e := by
  obtain ⟨d',hd⟩ := hd
  obtain ⟨e',he⟩ := he
  let i := 𝟙 X - d ≫ d'
  specialize h i (𝟙 Y - e' ≫ e)
    (by simp [i,sub_comp,hd]) (by simp [comp_sub,he])
  rw [comp_sub,comp_sub,Category.comp_id,sub_eq_zero] at h
  refine ⟨i ≫ f ≫ e', d' ≫ f, ?_⟩
  rw [Category.assoc,Category.assoc,← h]
  simp [i,sub_comp]

lemma of_map (F : C ⥤ D) [F.Additive] [F.Faithful] (hd : HasGInv d) (he : HasGInv e)
    (h : WeakNull (F.map f) (F.map d) (F.map e)) :
    WeakNull f d e := by
  refine of_sandwich hd he (fun i p hi hp => F.map_injective ?_)
  rw [F.map_comp,F.map_comp,F.map_zero]
  exact h.sandwich _ _ (by rw [← F.map_comp,hi,F.map_zero]) (by rw [← F.map_comp,hp,F.map_zero])

end WeakNull

/-- Absolute exactness of `X ⟶ Y ⟶ Z`: the generalized-element criterion with witnesses.
Equivalently (in abelian categories), exactness after all additive functors. -/
structure AbsExact (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  zero : f ≫ g = 0
  weak : WeakNull (𝟙 Y) g f

namespace AbsExact

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma map (h : AbsExact f g) (F : C ⥤ D) [F.Additive] : AbsExact (F.map f) (F.map g) :=
  ⟨by rw [← F.map_comp,h.zero,F.map_zero], by simpa using h.weak.map F⟩

lemma lift (h : AbsExact f g) (k : A ⟶ Y) (hk : k ≫ g = 0) : ∃ l, l ≫ f = k := by
  simpa using h.weak.factor_left k hk

lemma desc (h : AbsExact f g) (k : Y ⟶ A) (hk : f ≫ k = 0) : ∃ l, g ≫ l = k := by
  simpa using h.weak.factor_right k hk

@[reassoc]
lemma orthogonal (h : AbsExact f g) (i : A ⟶ Y) (p : Y ⟶ B)
    (hi : i ≫ g = 0) (hp : f ≫ p = 0) : i ≫ p = 0 := by
  simpa using h.weak.sandwich i p hi hp

lemma hasGInv_left (h : AbsExact f g) : HasGInv f := by
  obtain ⟨a,b,w⟩ := h.weak
  have e := congrArg (fun x => f ≫ x) w
  rw [comp_add,← Category.assoc f g,h.zero] at e
  exact ⟨a, by simpa using e.symm⟩

lemma hasGInv_right (h : AbsExact f g) : HasGInv g := by
  obtain ⟨a,b,w⟩ := h.weak
  exact ⟨b, by simpa [add_comp,h.zero] using congrArg (· ≫ g) w.symm⟩

lemma of_map (F : C ⥤ D) [F.Additive] [F.Faithful] (hF : ReflectsGInv F)
    (h : AbsExact (F.map f) (F.map g)) :
    AbsExact f g :=
  ⟨F.map_injective (by rw [F.map_comp,h.zero,F.map_zero]),
    WeakNull.of_map F (hF _ h.hasGInv_right) (hF _ h.hasGInv_left)
      (by rw [F.map_id]; exact h.weak)⟩

lemma left_zero_iff : AbsExact (0 : X ⟶ Y) g ↔ IsSplitMono g := by
  constructor
  · intro h
    obtain ⟨l,hl⟩ := h.desc (𝟙 Y) (by simp)
    exact .mk' ⟨l,hl⟩
  · intro _
    exact ⟨zero_comp,0,retraction g,by simp⟩

lemma right_zero_iff : AbsExact f (0 : Y ⟶ Z) ↔ IsSplitEpi f := by
  constructor
  · intro h
    obtain ⟨l,hl⟩ := h.lift (𝟙 Y) (by simp)
    exact .mk' ⟨l,hl⟩
  · intro _
    exact ⟨comp_zero,section_ f,0,by simp⟩

end AbsExact

/-- Absolute (additive) kernel. -/
structure AbsKernel (i : X ⟶ Y) (f : Y ⟶ Z) : Prop extends AbsExact i f where
  mono : Mono i

/-- Absolute (additive) cokernel. -/
structure AbsCokernel (f : X ⟶ Y) (p : Y ⟶ Z) : Prop extends AbsExact f p where
  epi : Epi p

variable {i : X ⟶ Y} {p : Y ⟶ Z}

lemma AbsKernel.isSplitMono (h : AbsKernel i p) : IsSplitMono i :=
  letI := h.mono
  h.hasGInv_left.isSplitMono

lemma AbsCokernel.isSplitEpi (h : AbsCokernel i p) : IsSplitEpi p :=
  letI := h.epi
  h.hasGInv_right.isSplitEpi

lemma AbsKernel.map (h : AbsKernel i p) (F : C ⥤ D) [F.Additive] :
    AbsKernel (F.map i) (F.map p) :=
  letI := h.isSplitMono
  ⟨h.toAbsExact.map F, inferInstance⟩

lemma AbsCokernel.map (h : AbsCokernel i p) (F : C ⥤ D) [F.Additive] :
    AbsCokernel (F.map i) (F.map p) :=
  letI := h.isSplitEpi
  ⟨h.toAbsExact.map F, inferInstance⟩

def AbsKernel.isLimit (h : AbsKernel i p) : IsLimit (KernelFork.ofι i h.zero) :=
  letI := h.mono
  KernelFork.IsLimit.ofι' i _ (fun k hk => ⟨_,(h.lift k hk).choose_spec⟩)

def AbsCokernel.isColimit (h : AbsCokernel i p) : IsColimit (CokernelCofork.ofπ p h.zero) :=
  letI := h.epi
  CokernelCofork.IsColimit.ofπ' p _ (fun k hk => ⟨_,(h.desc k hk).choose_spec⟩)

lemma HasGInv.absKernel (h : HasGInv p) (w : i ≫ p = 0)
    (hi : IsLimit (KernelFork.ofι i w)) : AbsKernel i p := by
  obtain ⟨g,h⟩ := h
  obtain ⟨l,hl⟩ := KernelFork.IsLimit.lift' hi (𝟙 Y - p ≫ g) (by simp [sub_comp,h])
  exact ⟨⟨w,l,g,(eq_sub_iff_add_eq.mp hl).symm⟩, mono_of_isLimit_fork hi⟩

lemma HasGInv.absCokernel (h : HasGInv i) (w : i ≫ p = 0)
    (hp : IsColimit (CokernelCofork.ofπ p w)) : AbsCokernel i p := by
  obtain ⟨g,h⟩ := h
  obtain ⟨l,hl⟩ := CokernelCofork.IsColimit.desc' hp (𝟙 Y - g ≫ i) (by simp [comp_sub,h])
  exact ⟨⟨w,g,l,(eq_sub_iff_add_eq'.mp hl).symm⟩, epi_of_isColimit_cofork hp⟩

lemma HasGInv.kernel (h : HasGInv p) [HasKernel p] : AbsKernel (kernel.ι p) p :=
  h.absKernel (kernel.condition p) (kernelIsKernel p)

lemma HasGInv.cokernel (h : HasGInv i) [HasCokernel i] : AbsCokernel i (cokernel.π i) :=
  h.absCokernel (cokernel.condition i) (cokernelIsCokernel i)

lemma AbsKernel.hasKernel (h : AbsKernel i p) : HasKernel p := ⟨⟨⟨_,h.isLimit⟩⟩⟩

lemma AbsCokernel.hasCokernel (h : AbsCokernel i p) : HasCokernel i := ⟨⟨⟨_,h.isColimit⟩⟩⟩

variable [IsIdempotentComplete C]

lemma HasGInv.hasKernel (h : HasGInv p) : HasKernel p := by
  obtain ⟨g,h⟩ := h
  obtain ⟨X,i,r,e,w⟩ := IsIdempotentComplete.idempotents_split Y (𝟙 Y - p ≫ g)
    (Idempotents.idem_of_id_sub_idem _ (by rw [← Category.assoc _ p,Category.assoc p,h]))
  have : IsSplitMono i := .mk' ⟨r,e⟩
  refine AbsKernel.hasKernel (i := i)
    ⟨⟨?_,r,g,(eq_sub_iff_add_eq.mp w).symm⟩,inferInstance⟩
  calc
    i ≫ p = i ≫ (r ≫ i) ≫ p := by rw [Category.assoc,← Category.assoc i,e,Category.id_comp]
    _ = 0 := by rw [w]; simp [sub_comp,h]

lemma HasGInv.hasCokernel (h : HasGInv i) : HasCokernel i := by
  obtain ⟨g,h⟩ := h
  obtain ⟨Z,s,p,e,w⟩ := IsIdempotentComplete.idempotents_split Y (𝟙 Y - g ≫ i)
    (Idempotents.idem_of_id_sub_idem _ (by rw [Category.assoc,h]))
  have : IsSplitEpi p := .mk' ⟨s,e⟩
  refine AbsCokernel.hasCokernel (p := p)
    ⟨⟨?_,g,s,(eq_sub_iff_add_eq'.mp w).symm⟩,inferInstance⟩
  calc
    i ≫ p = (i ≫ p ≫ s) ≫ p := by simp [e]
    _ = 0 := by rw [w]; simp [comp_sub,h]

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
