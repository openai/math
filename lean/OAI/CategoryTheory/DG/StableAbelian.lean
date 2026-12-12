import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive
import Mathlib.CategoryTheory.Quotient.Preadditive
import OAI.CategoryTheory.DG.LocalizingSubcategories
import OAI.CategoryTheory.DG.RelativeCategory

/-!
This describes the stable quotient of a relative abelian category and its comparison with
localization.
-/

/-! ## Short exact pairs -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive

universe v v' u u'

open scoped ZeroObject

namespace StableAbelian

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {x y z x' y' z' : C}

/-- Short exact pair. -/
structure ShortExact (f : x ⟶ y) (g : y ⟶ z) : Prop where
  zero : f ≫ g = 0
  short : (ShortComplex.mk f g zero).ShortExact

namespace ShortExact

variable {f : x ⟶ y} {g : y ⟶ z}

theorem of_short {s : ShortComplex C} (h : s.ShortExact) :
    ShortExact s.f s.g := ⟨s.zero, h⟩

theorem mono (s : ShortExact f g) : Mono f := s.short.mono_f

theorem epi (s : ShortExact f g) : Epi g := s.short.epi_g

theorem lift (s : ShortExact f g) (k : x' ⟶ y) (h : k ≫ g = 0) :
    ∃ l, l ≫ f = k := by
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' s.short.fIsKernel k h
  exact ⟨l, hl⟩

theorem desc (s : ShortExact f g) (k : y ⟶ y') (h : f ≫ k = 0) :
    ∃ l, g ≫ l = k := by
  obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' s.short.gIsCokernel k h
  exact ⟨l, hl⟩

theorem iso (s : ShortExact f g)
    {f' : x' ⟶ y'} {g' : y' ⟶ z'}
    (a : x ≅ x') (b : y ≅ y') (c : z ≅ z')
    (hf : f ≫ b.hom = a.hom ≫ f') (hg : g ≫ c.hom = b.hom ≫ g') :
    ShortExact f' g' := by
  have h : f' ≫ g' = 0 := by
    rw [← cancel_epi a.hom, ← assoc, ← hf, assoc, ← hg, ← assoc, s.zero, zero_comp, comp_zero]
  exact ⟨h, ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk a b c hf.symm hg.symm) s.short⟩

theorem map (s : ShortExact f g) (F : C ⥤ D)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    ShortExact (F.map f) (F.map g) :=
  of_short (s.short.map_of_exact F)

theorem ker (g : y ⟶ z) [Epi g] : ShortExact (kernel.ι g) g :=
  ⟨_, { exact := ShortComplex.exact_kernel g }⟩

theorem coker (f : x ⟶ y) [Mono f] : ShortExact f (cokernel.π f) :=
  ⟨_, { exact := ShortComplex.exact_cokernel f }⟩

theorem idL (x : C) : ShortExact (𝟙 x) (0 : x ⟶ 0) :=
  ⟨comp_zero, {
    exact := (ShortComplex.exact_iff_epi _ rfl).mpr (inferInstanceAs (Epi (𝟙 x))) }⟩

theorem idR (x : C) : ShortExact (0 : 0 ⟶ x) (𝟙 x) :=
  ⟨zero_comp, {
    exact := (ShortComplex.exact_iff_mono _ rfl).mpr (inferInstanceAs (Mono (𝟙 x))) }⟩

theorem inl (x z : C) : ShortExact (biprod.inl : x ⟶ x ⊞ z) biprod.snd :=
  ⟨biprod.inl_snd, ShortComplex.Splitting.shortExact
    ⟨biprod.fst, biprod.inr, biprod.inl_fst, biprod.inr_snd, biprod.total⟩⟩

theorem inr (x z : C) : ShortExact (biprod.inr : z ⟶ x ⊞ z) biprod.fst :=
  ⟨biprod.inr_fst, ShortComplex.Splitting.shortExact
    ⟨biprod.snd, biprod.inl, biprod.inr_snd, biprod.inl_fst,
      (add_comm _ _).trans biprod.total⟩⟩

theorem of_desc (hf : Mono f) (hg : Epi g) (w : f ≫ g = 0)
    (d : ∀ ⦃z' : C⦄ (k : y ⟶ z'), f ≫ k = 0 → ∃ l, g ≫ l = k) :
    ShortExact f g :=
  ⟨w, { exact := ShortComplex.exact_of_g_is_cokernel _
          (CokernelCofork.IsColimit.ofπ' g w (fun k h => ⟨_, (d k h).choose_spec⟩)) }⟩

theorem pushMk (s : ShortExact f g) {a : x ⟶ x'} {b : y ⟶ y'} {j : x' ⟶ y'}
    (p : IsPushout f a b j) (q : y' ⟶ z) (hl : b ≫ q = g) (hr : j ≫ q = 0) :
    ShortExact j q := by
  have := s.mono
  have he : Epi (b ≫ q) := hl.symm ▸ s.epi
  refine of_desc (Abelian.mono_inr_of_isColimit _ _ p.isColimit) (epi_of_epi b q) hr ?_
  intro z' k h
  obtain ⟨l, hl'⟩ := s.desc (b ≫ k) (by rw [← assoc, p.w, assoc, h, comp_zero])
  exact ⟨l, p.hom_ext (by rw [← assoc, hl, hl']) (by rw [← assoc, hr, h, zero_comp])⟩

theorem push (s : ShortExact f g) {a : x ⟶ x'} {b : y ⟶ y'} {j : x' ⟶ y'}
    (p : IsPushout f a b j) : ∃ q, ShortExact j q ∧ b ≫ q = g := by
  have w : f ≫ g = a ≫ 0 := by rw [s.zero, comp_zero]
  exact ⟨_, s.pushMk p _ (p.inl_desc _ _ w) (p.inr_desc _ _ w), p.inl_desc _ _ w⟩

theorem of_lift (hf : Mono f) (hg : Epi g) (w : f ≫ g = 0)
    (d : ∀ ⦃x' : C⦄ (k : x' ⟶ y), k ≫ g = 0 → ∃ l, l ≫ f = k) :
    ShortExact f g :=
  ⟨w, { exact := ShortComplex.exact_of_f_is_kernel _
          (KernelFork.IsLimit.ofι' f w (fun k h => ⟨_, (d k h).choose_spec⟩)) }⟩

theorem pullMk (s : ShortExact f g) {a : z' ⟶ z} {b : y' ⟶ y} {j : y' ⟶ z'}
    (p : IsPullback b j g a) (q : x ⟶ y') (hl : q ≫ b = f) (hr : q ≫ j = 0) :
    ShortExact q j := by
  have := s.epi
  have hm : Mono (q ≫ b) := hl.symm ▸ s.mono
  refine of_lift (mono_of_mono q b) (Abelian.epi_snd_of_isLimit _ _ p.isLimit) hr ?_
  intro x' k h
  obtain ⟨l, hl'⟩ := s.lift (k ≫ b) (by rw [assoc, p.w, ← assoc, h, zero_comp])
  exact ⟨l, p.hom_ext (by rw [assoc, hl, hl']) (by rw [assoc, hr, h, comp_zero])⟩

theorem pull (s : ShortExact f g) {a : z' ⟶ z} {b : y' ⟶ y} {j : y' ⟶ z'}
    (p : IsPullback b j g a) : ∃ q, ShortExact q j ∧ q ≫ b = f := by
  have w : f ≫ g = 0 ≫ a := by rw [s.zero, zero_comp]
  exact ⟨_, s.pullMk p _ (p.lift_fst _ _ w) (p.lift_snd _ _ w), p.lift_fst _ _ w⟩

end ShortExact

/-- Exact functor as bare preservation of exact pairs. -/
def PreservesSES (F : C ⥤ D) : Prop :=
  ∀ ⦃x y z : C⦄ ⦃f : x ⟶ y⦄ ⦃g : y ⟶ z⦄, ShortExact f g → ShortExact (F.map f) (F.map g)

theorem preservesSES_of_preserves (F : C ⥤ D)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    PreservesSES F := fun _ _ _ _ _ s => s.map F

theorem PreservesSES.iso {F G : C ⥤ D} (h : PreservesSES F) (e : F ≅ G) : PreservesSES G :=
  fun _ _ _ _ _ s => (h s).iso (e.app _) (e.app _) (e.app _)
    (e.hom.naturality _) (e.hom.naturality _)

end StableAbelian

end

end OAI.CategoryTheory.DG

/-! ## Relative abelian categories with a suspension sequence -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive

open scoped ZeroObject

universe v v' u u'

namespace StableAbelian

def Acyclic {C : Type u} [Category.{v} C] [Abelian C] [Relative C] (x : C) : Prop :=
  WeakEq (0 : x ⟶ 0)

structure TwoOutOfThree (A B C : Prop) : Prop where
  left : B → C → A
  middle : A → C → B
  right : A → B → C

end StableAbelian

open StableAbelian CofiberCalculus

/-- A convenient hypothesis for categories carrying exact chain-complex models. `WeakEq` is
saturated and compatible with short exact rows and sums. Every object embeds into an
acyclic, with quotient its shift. In applications, made by right tensor with the elementary
contractible complex. -/
class StableAbelian (C : Type u) [Category.{v} C] [Abelian C] [Relative C]
    [HasCoproducts.{0} C] where
  saturated : ∀ ⦃x y : C⦄ ⦃f : x ⟶ y⦄, IsIso (ho f) → WeakEq f
  three : ∀ ⦃x y z x' y' z' : C⦄
    ⦃f : x ⟶ y⦄ ⦃g : y ⟶ z⦄ ⦃f' : x' ⟶ y'⦄ ⦃g' : y' ⟶ z'⦄,
    ShortExact f g → ShortExact f' g' →
    ∀ (a : x ⟶ x') (b : y ⟶ y') (c : z ⟶ z'),
    f ≫ b = a ≫ f' → g ≫ c = b ≫ g' → TwoOutOfThree (WeakEq a) (WeakEq b) (WeakEq c)
  sums : ∀ ⦃J : Type⦄ ⦃x y : J → C⦄ ⦃X Y : C⦄
    ⦃a : ∀ j, x j ⟶ X⦄ ⦃b : ∀ j, y j ⟶ Y⦄,
    IsSum a → IsSum b → ∀ (f : ∀ j, x j ⟶ y j) ⦃g : X ⟶ Y⦄,
      (∀ j, a j ≫ g = f j ≫ b j) → (∀ j, WeakEq (f j)) → WeakEq g
  suspension : C ⥤ C
  [equivalence : suspension.IsEquivalence]
  contractibleMiddle : C ⥤ C
  incl : 𝟭 C ⟶ contractibleMiddle
  proj : contractibleMiddle ⟶ suspension
  seq (x : C) : ShortExact (incl.app x) (proj.app x)
  acyclic (x : C) : Acyclic (contractibleMiddle.obj x)

attribute [instance] StableAbelian.equivalence

namespace StableAbelian

variable {C : Type u} [Category.{v} C] [Abelian C] [Relative C]
variable {x y z : C}

theorem acyclic_zero : Acyclic (0 : C) := by
  rw [Acyclic, show (0 : (0 : C) ⟶ 0) = 𝟙 _ from Subsingleton.elim _ _]
  exact WeakEq.id _

theorem acyclic_iff {f : x ⟶ y} (h : WeakEq f) : Acyclic x ↔ Acyclic y := by
  rw [Acyclic, Acyclic, ← h.right, comp_zero]

theorem Acyclic.iff (hy : Acyclic y) (f : x ⟶ y) : WeakEq f ↔ Acyclic x := by
  rw [← WeakEq.left hy, comp_zero]
  rfl

theorem Acyclic.weakEq (hx : Acyclic x) (hy : Acyclic y) (f : x ⟶ y) : WeakEq f :=
  (hy.iff f).mpr hx

variable [HasCoproducts.{0} C] [StableAbelian C]

theorem iso_iff (f : x ⟶ y) : IsIso (ho f) ↔ WeakEq f :=
  ⟨fun h => saturated h, WeakEq.isIso⟩

theorem ShortExact.weakEq_f {f : x ⟶ y} {g : y ⟶ z} (s : ShortExact f g) :
    WeakEq f ↔ Acyclic z := by
  have t := three (ShortExact.idL x) s (𝟙 _) f 0 rfl
    (by rw [comp_zero, s.zero])
  exact ⟨fun h => (acyclic_iff (t.right (WeakEq.id _) h)).mp acyclic_zero,
    fun hz => t.middle (WeakEq.id _) (acyclic_zero.weakEq hz _)⟩

theorem ShortExact.weakEq_g {f : x ⟶ y} {g : y ⟶ z} (s : ShortExact f g) :
    WeakEq g ↔ Acyclic x := by
  have t := three s (ShortExact.idR z) 0 g (𝟙 _) (by rw [comp_zero, s.zero]) rfl
  exact ⟨fun h => t.left h (WeakEq.id _), fun hx => t.middle hx (WeakEq.id _)⟩

theorem Acyclic.inl (hy : Acyclic y) : WeakEq (biprod.inl : x ⟶ x ⊞ y) :=
  (ShortExact.inl x y).weakEq_f.mpr hy

theorem Acyclic.fst (hy : Acyclic y) : WeakEq (biprod.fst : x ⊞ y ⟶ x) :=
  (ShortExact.inr x y).weakEq_g.mpr hy

theorem Acyclic.plus (hx : Acyclic x) (hy : Acyclic y) : Acyclic (x ⊞ y) :=
  (acyclic_iff hy.inl).mp hx

theorem Acyclic.sum {J : Type} {x : J → C} (hx : ∀ j, Acyclic (x j))
    {a : ∀ j, x j ⟶ y} (s : IsSum a) : Acyclic y := by
  have s' : IsSum (fun _ : J => (0 : (0 : C) ⟶ 0)) :=
    .mk (fun _ _ _ => Subsingleton.elim ..) (fun _ => ⟨0, fun _ => Subsingleton.elim ..⟩)
  exact sums s s' (fun _ => 0) (fun _ => Subsingleton.elim ..) hx

theorem suspension_weakEq (f : x ⟶ y) : WeakEq (suspension.map f) ↔ WeakEq f := by
  have t := three (seq x) (seq y) f (contractibleMiddle.map f) (suspension.map f)
    (incl.naturality f).symm (proj.naturality f).symm
  have h := (acyclic x).weakEq (acyclic y) (contractibleMiddle.map f)
  exact ⟨t.left h, fun hf => t.right hf h⟩

theorem suspension_homotopical : Homotopical (suspension (C := C)) :=
  fun _ _ f => (suspension_weakEq f).mpr

theorem hasEmbedding (x : C) : ∃ (u : C) (i : x ⟶ u), Mono i ∧ Acyclic u :=
  ⟨_, _, (seq x).mono, acyclic x⟩

theorem hasCover (x : C) : ∃ (u : C) (p : u ⟶ x), Epi p ∧ Acyclic u := by
  let e := suspension.objObjPreimageIso x
  have := (seq (suspension.objPreimage x)).epi
  exact ⟨_, proj.app _ ≫ e.hom, inferInstance, acyclic _⟩

theorem push_weakEq {x' y' : C} {f : x ⟶ y} [Mono f]
    {a : x ⟶ x'} {b : y ⟶ y'} {f' : x' ⟶ y'}
    (p : IsPushout f a b f') (h : WeakEq f) : WeakEq f' := by
  obtain ⟨_, s, _⟩ := (ShortExact.coker f).push p
  exact s.weakEq_f.mpr ((ShortExact.coker f).weakEq_f.mp h)

theorem pull_weakEq {x' y' : C} {f : x ⟶ y} [Epi f]
    {a : y' ⟶ y} {b : x' ⟶ x} {f' : x' ⟶ y'}
    (p : IsPullback b f' f a) (h : WeakEq f) : WeakEq f' := by
  obtain ⟨_, s, _⟩ := (ShortExact.ker f).pull p
  exact s.weakEq_g.mpr ((ShortExact.ker f).weakEq_g.mp h)

/-- Mapping cylinder factorization. -/
theorem cyl (f : x ⟶ y) :
    ∃ (t : C) (i : x ⟶ t) (r : t ⟶ y) (j : y ⟶ t),
      Mono i ∧ i ≫ r = f ∧ WeakEq r ∧ j ≫ r = 𝟙 y := by
  obtain ⟨u, k, m, h⟩ := hasEmbedding x
  have : Mono (biprod.lift f k ≫ biprod.snd) := by rwa [biprod.lift_snd]
  exact ⟨_, biprod.lift f k, biprod.fst, biprod.inl, mono_of_mono _ biprod.snd,
    biprod.lift_fst .., h.fst, biprod.inl_fst⟩

theorem path (f : x ⟶ y) :
    ∃ (t : C) (p : t ⟶ y) (i : x ⟶ t) (r : t ⟶ x),
      Epi p ∧ i ≫ p = f ∧ WeakEq i ∧ i ≫ r = 𝟙 x := by
  obtain ⟨u, k, m, h⟩ := hasCover y
  have : Epi (biprod.inr ≫ biprod.desc f k) := by rwa [biprod.inr_desc]
  exact ⟨_, biprod.desc f k, biprod.inl, biprod.fst, epi_of_epi biprod.inr _,
    biprod.inl_desc .., h.inl, biprod.inl_fst⟩

end StableAbelian

end

end OAI.CategoryTheory.DG

/-! ## Quotient by maps through acyclics -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

namespace StableAbelian

variable {C : Type u} [Category.{v} C] [Abelian C] [Relative C]
variable {x y z : C}

/-- Map through an acyclic object. -/
def Null (f : x ⟶ y) : Prop :=
  ∃ (t : C) (a : x ⟶ t) (b : t ⟶ y), Acyclic t ∧ a ≫ b = f

theorem Null.zero : Null (0 : x ⟶ y) :=
  ⟨0, 0, 0, acyclic_zero, comp_zero⟩

theorem Null.pre {g : y ⟶ z} (h : Null g) (f : x ⟶ y) : Null (f ≫ g) := by
  obtain ⟨_, a, b, ht, rfl⟩ := h
  exact ⟨_, f ≫ a, b, ht, assoc ..⟩

theorem Null.post {f : x ⟶ y} (h : Null f) (g : y ⟶ z) : Null (f ≫ g) := by
  obtain ⟨_, a, b, ht, rfl⟩ := h
  exact ⟨_, a, b ≫ g, ht, (assoc ..).symm⟩

theorem Null.neg {f : x ⟶ y} (h : Null f) : Null (-f) := by
  obtain ⟨_, a, b, ht, rfl⟩ := h
  exact ⟨_, a, -b, ht, by rw [comp_neg]⟩

variable (C) in
def stableRel : HomRel C := fun _ _ f g => Null (f - g)

variable [HasCoproducts.{0} C] [StableAbelian C]

theorem Null.add {f g : x ⟶ y} (hf : Null f) (hg : Null g) : Null (f + g) := by
  obtain ⟨_, a, b, ht, rfl⟩ := hf
  obtain ⟨_, c, d, hu, rfl⟩ := hg
  exact ⟨_, biprod.lift a c, biprod.desc b d, ht.plus hu, biprod.lift_desc⟩

instance : Congruence (stableRel C) where
  comp_left := by
    intro _ _ _ f g g' h
    simpa only [stableRel, comp_sub] using Null.pre h f
  comp_right := by
    intro _ _ _ f f' g h
    simpa only [stableRel, sub_comp] using Null.post h g
  equivalence := by
    intro X Y
    unfold stableRel
    constructor
    · intro f; simpa using (Null.zero (x := X) (y := Y))
    · intro f g h; simpa using h.neg
    · intro f g k h h'; simpa using h.add h'

variable (C) in
abbrev stable := Quotient.functor (stableRel C)

instance : Preadditive (CategoryTheory.Quotient (stableRel C)) :=
  Quotient.preadditive _ (by
    intro _ _ f f' g g' h h'
    rw [stableRel, add_sub_add_comm]
    exact Null.add h h')

instance : (Quotient.functor (stableRel C)).Additive := ⟨by intros; rfl⟩

theorem stable_eq (f g : x ⟶ y) :
    (stable C).map f = (stable C).map g ↔ Null (f - g) :=
  Quotient.functor_map_eq_iff (stableRel C) f g

/-- Projection away from an acyclic summand becomes invertible. -/
theorem Null.ho_eq {f g : x ⟶ y} (h : Null (f - g)) : ho f = ho g := by
  obtain ⟨t, a, b, ht, e⟩ := h
  have m : IsIso (ho (biprod.fst : x ⊞ t ⟶ x)) := ht.fst.isIso
  have w : ho (biprod.lift (𝟙 x) a) = ho biprod.inl := by
    rw [← cancel_mono (ho (biprod.fst : x ⊞ t ⟶ x)),
      ← ho_comp, ← ho_comp, biprod.lift_fst, biprod.inl_fst]
  have : biprod.lift (𝟙 x) a ≫ biprod.desc g b = f := by
    rw [biprod.lift_desc, id_comp, e, add_sub_cancel]
  rw [← this, ho_comp, w, ← ho_comp, biprod.inl_desc]

/-- Cancellation up to maps through acyclics. -/
theorem Null.of_pre {f : x ⟶ y} {g : y ⟶ z}
    (h : Null (f ≫ g)) (w : WeakEq f) : Null g := by
  obtain ⟨_, a, b, ht, e⟩ := h
  obtain ⟨_, i, r, j, m, rfl, wr, eq⟩ := cyl f
  have hw := push_weakEq (IsPushout.of_hasPushout i a) (wr.left.mp w)
  rw [assoc] at e
  refine ⟨_, j ≫ pushout.inl i a, pushout.desc (r ≫ g) b e.symm, (acyclic_iff hw).mp ht, ?_⟩
  rw [assoc, pushout.inl_desc, ← assoc, eq, id_comp]

theorem Null.of_post {f : x ⟶ y} {g : y ⟶ z}
    (h : Null (f ≫ g)) (w : WeakEq g) : Null f := by
  obtain ⟨_, a, b, ht, e⟩ := h
  obtain ⟨_, p, i, r, ep, rfl, wi, eq⟩ := path g
  have hw := pull_weakEq (IsPullback.of_hasPullback p b) (wi.right.mp w)
  rw [← assoc] at e
  refine ⟨_, pullback.lift (f ≫ i) a e.symm, pullback.fst p b ≫ r, (acyclic_iff hw).mpr ht, ?_⟩
  rw [← assoc, pullback.lift_fst, assoc, eq, comp_id]

variable (C)

abbrev Stable := CategoryTheory.Quotient (stableRel C)

def loc : Stable C ⥤ Ho C :=
  CategoryTheory.Quotient.lift _ (localizationFunctor C) (fun _ _ _ _ h => Null.ho_eq h)

abbrev stableWeakEq : MorphismProperty (Stable C) :=
  (MorphismProperty.isomorphisms _).inverseImage (loc C)

theorem loc_weakEq (f : x ⟶ y) : stableWeakEq C ((stable C).map f) ↔ WeakEq f :=
  iso_iff f

/-- `Ho` is also the localization of the additive quotient. -/
def locUniversal (D : Type u') [Category.{v'} D] :
    Localization.StrictUniversalPropertyFixedTarget (loc C) (stableWeakEq C) D where
  inverts _ _ _ h := h
  lift F hF := (Ho.strictUniversal C D).lift (stable C ⋙ F)
    (fun _ _ f hf => hF _ ((loc_weakEq C f).mpr hf))
  fac F hF := by
    apply Quotient.lift_unique'
    exact (Ho.strictUniversal C D).fac (stable C ⋙ F)
      (fun _ _ f hf => hF _ ((loc_weakEq C f).mpr hf))
  uniq F G h :=
    (Ho.strictUniversal C D).uniq F G (congrArg (fun F => stable C ⋙ F) h)

instance : (loc C).IsLocalization (stableWeakEq C) :=
  .mk' _ _ (locUniversal C _) (locUniversal C _)

variable {C}

theorem stable_mono {x y : Stable C} {f : x ⟶ y} (w : stableWeakEq C f) : Mono f := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨f, rfl⟩ := (stable C).map_surjective f
  have wf := (loc_weakEq C f).mp w
  constructor
  rintro ⟨z⟩ a b e
  obtain ⟨a, rfl⟩ := (stable C).map_surjective a
  obtain ⟨b, rfl⟩ := (stable C).map_surjective b
  rw [← Functor.map_comp, ← Functor.map_comp, stable_eq, ← sub_comp] at e
  exact (stable_eq a b).mpr (e.of_post wf)

theorem stable_epi {x y : Stable C} {f : x ⟶ y} (w : stableWeakEq C f) : Epi f := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨f, rfl⟩ := (stable C).map_surjective f
  have wf := (loc_weakEq C f).mp w
  constructor
  rintro ⟨z⟩ a b e
  obtain ⟨a, rfl⟩ := (stable C).map_surjective a
  obtain ⟨b, rfl⟩ := (stable C).map_surjective b
  rw [← Functor.map_comp, ← Functor.map_comp, stable_eq, ← comp_sub] at e
  exact (stable_eq a b).mpr (e.of_pre wf)

instance : (stableWeakEq C).HasLeftCalculusOfFractions := by
  constructor
  · rintro ⟨x⟩ ⟨y⟩ ⟨s, hs, f⟩
    rename_i u
    obtain ⟨u⟩ := u
    obtain ⟨s, rfl⟩ := (stable C).map_surjective s
    obtain ⟨f, rfl⟩ := (stable C).map_surjective f
    obtain ⟨_, i, r, j, m, eq, wr, hj⟩ := cyl s
    have wi : WeakEq i := wr.left.mp (eq.symm ▸ (loc_weakEq C s).mp hs)
    have := stable_mono ((loc_weakEq C r).mpr wr)
    have e : (stable C).map i = (stable C).map (s ≫ j) := by
      rw [← cancel_mono ((stable C).map r), ← Functor.map_comp, ← Functor.map_comp,
        assoc, hj, comp_id, eq]
    let p := IsPushout.of_hasPushout i f
    refine ⟨⟨(stable C).map (j ≫ pushout.inl i f), (stable C).map (pushout.inr i f),
      (loc_weakEq C _).mpr (push_weakEq p wi)⟩, ?_⟩
    dsimp only
    rw [← Functor.map_comp, ← p.w, Functor.map_comp, e]
    simp only [Functor.map_comp, assoc]
  · intro x' x y f g s hs e
    have := stable_epi hs
    rw [cancel_epi] at e
    exact ⟨y, 𝟙 y, (stableWeakEq C).id_mem _, by rw [e]⟩

end StableAbelian

end

end OAI.CategoryTheory.DG

/-! ## Additive localization and fractions -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

namespace StableAbelian

open CofiberCalculus

variable {C : Type u} [Category.{v} C] [Abelian C] [Relative C]
  [HasCoproducts.{0} C] [StableAbelian C]

variable {x y z : C}

instance : Preadditive (Ho C) := Localization.preadditive (loc C) (stableWeakEq C)

instance : (loc C).Additive := Localization.functor_additive _ (stableWeakEq C)

instance : (localizationFunctor C).Additive := inferInstanceAs ((stable C ⋙ loc C).Additive)

theorem ho_zero : ho (0 : x ⟶ y) = 0 := (localizationFunctor C).map_zero _ _

theorem ho_sub (f g : x ⟶ y) : ho (f - g) = ho f - ho g := (localizationFunctor C).map_sub

instance : (loc C).Faithful := by
  constructor
  intro x' y' f g eq
  rw [MorphismProperty.map_eq_iff_postcomp _ (stableWeakEq C)] at eq
  obtain ⟨_, _, w, e⟩ := eq
  have := stable_mono w
  exact (cancel_mono _).mp e

/-- Equality criterion via the faithful quotient. -/
theorem ho_eq_iff (f g : x ⟶ y) : ho f = ho g ↔ Null (f - g) := by
  rw [← stable_eq]
  change (loc C).map ((stable C).map f) = (loc C).map ((stable C).map g) ↔ _
  exact (loc C).map_injective.eq_iff

theorem null_iff (f : x ⟶ y) : Null f ↔ ho f = 0 := by
  simpa only [sub_zero, ho_zero] using (ho_eq_iff f 0).symm

/-- Represent by an ordinary arrow after postcomposition by a weak equivalence. -/
theorem post (g : DerivedHom x y) :
    ∃ (z : C) (s : y ⟶ z) (f : x ⟶ z), WeakEq s ∧ g ≫ ho s = ho f := by
  obtain ⟨φ, e⟩ := Localization.exists_leftFraction (loc C) (stableWeakEq C)
    (X := (stable C).obj x) (Y := (stable C).obj y) g
  have e' : g ≫ (loc C).map φ.s = (loc C).map φ.f := by
    rw [e, φ.map_comp_map_s]
  obtain ⟨f, s, hs⟩ := φ
  rename_i z
  obtain ⟨z⟩ := z
  obtain ⟨s, rfl⟩ := (stable C).map_surjective s
  obtain ⟨f, rfl⟩ := (stable C).map_surjective f
  exact ⟨z, s, f, (loc_weakEq C _).mp hs, e'⟩

theorem roof (g : DerivedHom x y) :
    ∃ (u : C) (l : u ⟶ x) (k : u ⟶ y), WeakEq l ∧ Epi l ∧ ho l ≫ g = ho k := by
  obtain ⟨_, s, f, ws, h⟩ := post g
  obtain ⟨_, p, i, r, ep, rfl, wi, e⟩ := path s
  have wp := wi.right.mp ws
  have := wp.isIso
  let sq := IsPullback.of_hasPullback p f
  let l := pullback.snd p f
  let a := pullback.fst p f
  refine ⟨_, l, a ≫ r, pull_weakEq sq wp, ?_, ?_⟩
  · exact Abelian.epi_snd_of_isLimit _ _ (limit.isLimit _)
  · have eq : ho l ≫ g ≫ ho i = ho a := by
      rw [← cancel_mono (ho p), assoc, assoc, ← ho_comp, h,
        ← ho_comp, ← ho_comp, sq.w]
    rw [ho_comp, ← eq, assoc, assoc, ← ho_comp, e, ho_id, comp_id]

section Sums

variable {J : Type} {x : J → C} {a : ∀ j, x j ⟶ y}

private theorem null_sum (s : IsSum a) (f : y ⟶ z)
    (h : ∀ j, Null (a j ≫ f)) : Null f := by
  choose u l r hu e using h
  have t := IsSum.sigma u
  obtain ⟨g, hg⟩ := s.exists_desc fun j => l j ≫ Sigma.ι u j
  obtain ⟨k, hk⟩ := t.exists_desc r
  refine ⟨_, g, k, Acyclic.sum hu t, s.hom_ext fun j => ?_⟩
  rw [← assoc, hg, assoc, hk, e]

private theorem zero_sum (s : IsSum a) (f : DerivedHom y z)
    (h : ∀ j, ho (a j) ≫ f = 0) : f = 0 := by
  obtain ⟨_, r, g, wr, e⟩ := post f
  have := wr.isIso
  rw [← cancel_mono (ho r), zero_comp, e, ← null_iff]
  exact null_sum s g (fun j => by rw [null_iff, ho_comp, ← e, ← assoc, h, zero_comp])

/-- Strict sums represent sums in the localization. -/
theorem ho_sum (s : IsSum a) : IsSum (fun j => ho (a j)) := by
  apply IsSum.mk
  · rintro ⟨z⟩ f g e
    rw [← sub_eq_zero]
    exact zero_sum s _ (fun j => by rw [comp_sub, e, sub_self])
  · rintro ⟨z⟩ f
    choose u l k w _ e using fun j => roof (f j)
    have t := IsSum.sigma u
    obtain ⟨r, hr⟩ := t.exists_desc fun j => l j ≫ a j
    have wr := sums t s l hr w
    obtain ⟨g, hg⟩ := t.exists_desc k
    refine ⟨wr.isoHo.inv ≫ ho g, fun j => ?_⟩
    have := (w j).isIso
    rw [← cancel_epi (ho (l j)), e, ← assoc, ← ho_comp, ← hr, ho_comp, assoc,
      ← WeakEq.isoHo_hom wr, Iso.hom_inv_id_assoc, ← ho_comp, hg]

end Sums

instance : HasCoproducts.{0} (Ho C) := hasCoproducts fun x =>
  ⟨_, _, ho_sum (IsSum.sigma (fun i => (x i).obj))⟩

/-- For a functor from the homotopy category, check preservation of sums on sums of strict
objects. -/
theorem sums_of_down
    {D : Type u'} [Category.{v'} D] {G : Ho C ⥤ D}
    (h : Sums (localizationFunctor C ⋙ G)) : Sums G := by
  apply Sums.mk
  intro J x
  have s := IsSum.sigma (fun j => (x j).obj)
  exact ⟨_, _, ho_sum s, h s⟩

variable {D : Type u'} [Category.{v'} D] [Abelian D] [Relative D]
  [HasCoproducts.{0} D] [StableAbelian D]

theorem sums_lift {F : C ⥤ D} (d : Homotopical F) (h : Sums F) :
    Sums d.lift := by
  apply sums_of_down
  intro J x y a s
  change IsSum (fun j => d.map (ho (a j)))
  simp only [Homotopical.map_ho]
  exact ho_sum (h s)

theorem detect {J : Type*} {F : J → C ⥤ D} (d : ∀ j, Homotopical (F j))
    (P : C → Prop)
    (stable : ∀ {x y : C} (s : x ⟶ y), WeakEq s → P x → P y)
    (conservative : ∀ {x y : C} (k : x ⟶ y), P x → P y →
      (∀ j, WeakEq ((F j).map k)) → WeakEq k)
    (f : DerivedHom x y) (hx : P x) (hy : P y)
    (iso : ∀ j, IsIso ((d j).lift.map f)) : IsIso f := by
  obtain ⟨_, s, k, ws, e⟩ := post f
  have := ws.isIso
  have : IsIso (f ≫ ho s) := by
    rw [e, iso_iff]
    refine conservative _ hx (stable s ws hy) ?_
    intro j
    rw [← iso_iff, ← (d j).map_ho]
    change IsIso ((d j).lift.map (ho k))
    rw [← e, Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right f (ho s)

end StableAbelian

end

end OAI.CategoryTheory.DG
