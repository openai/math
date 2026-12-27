module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Regular.Defs
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# Descent along epi covers

Part 1. A regular preservation condition `Good` on functors:
send epis to epis and preserve weak kernel pairs. This is closed
under composition and pairing; contrast separate additivity for
functors of many variables. For abelian categories we also use the equivalent
formulation that descent holds along epis.

Part 2. Over bases (`Basis J`), an isomorphism between operations
lifts to their regular extensions (`Op`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.SharedCat.Regular

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

open scoped CategoryTheory.Prod

lemma epi_prod {X Y : C × D} (f : X ⟶ Y) :
    Epi f ↔ Epi f.1 ∧ Epi f.2 := by
  constructor
  · intro hf
    constructor
    · refine ⟨fun u v h ↦ ?_⟩
      have : u ×ₘ 𝟙 Y.2 = v ×ₘ 𝟙 Y.2 :=
        (cancel_epi f).mp (Prod.hom_ext h rfl)
      exact congrArg Prod.fst this
    · refine ⟨fun u v h ↦ ?_⟩
      have : 𝟙 Y.1 ×ₘ u = 𝟙 Y.1 ×ₘ v :=
        (cancel_epi f).mp (Prod.hom_ext rfl h)
      exact congrArg Prod.snd this
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun u v h ↦ Prod.hom_ext
      ((cancel_epi f.1).mp (congrArg Prod.fst h))
      ((cancel_epi f.2).mp (congrArg Prod.snd h))⟩

/-- Weak kernel pair, up to epi covers. -/
structure WPair {X Y P : C} (f : X ⟶ Y) (a b : P ⟶ X) : Prop where
  w : a ≫ f = b ≫ f
  lift : ∀ ⦃T⦄ (u v : T ⟶ X), u ≫ f = v ≫ f →
    ∃ (S : C) (p : S ⟶ T), Epi p ∧ ∃ l : S ⟶ P, p ≫ u = l ≫ a ∧ p ≫ v = l ≫ b

lemma wPair_prod {X Y P : C × D} {f : X ⟶ Y} {a b : P ⟶ X} :
    WPair f a b ↔ WPair f.1 a.1 b.1 ∧ WPair f.2 a.2 b.2 := by
  constructor
  · intro h
    refine ⟨⟨congrArg Prod.fst h.w, ?_⟩, ⟨congrArg Prod.snd h.w, ?_⟩⟩
    · intro _ u v e
      obtain ⟨_, p, hp, l, h₁, h₂⟩ :=
        h.lift (u ×ₘ 𝟙 _) (v ×ₘ 𝟙 _) (Prod.hom_ext e rfl)
      exact ⟨_, p.1, ((epi_prod p).mp hp).1, l.1, congrArg Prod.fst h₁, congrArg Prod.fst h₂⟩
    · intro _ u v e
      obtain ⟨_, p, hp, l, h₁, h₂⟩ :=
        h.lift (𝟙 _ ×ₘ u) (𝟙 _ ×ₘ v) (Prod.hom_ext rfl e)
      exact ⟨_, p.2, ((epi_prod p).mp hp).2, l.2, congrArg Prod.snd h₁, congrArg Prod.snd h₂⟩
  · rintro ⟨h, k⟩
    refine ⟨Prod.hom_ext h.w k.w, ?_⟩
    intro _ u v e
    obtain ⟨_, p, hp, l, h₁, h₂⟩ := h.lift _ _ (congrArg Prod.fst e)
    obtain ⟨_, q, hq, m, k₁, k₂⟩ := k.lift _ _ (congrArg Prod.snd e)
    exact ⟨_, p ×ₘ q, (epi_prod _).mpr ⟨hp,hq⟩, l ×ₘ m,
      Prod.hom_ext h₁ k₁, Prod.hom_ext h₂ k₂⟩

class LocalEpi (C : Type*) [Category* C] : Prop where
  refine : ∀ {X Y : C} (f : X ⟶ Y) [Epi f] {T} (u : T ⟶ Y),
    ∃ (S : C) (p : S ⟶ T), Epi p ∧ ∃ v, p ≫ u = v ≫ f
  pair : ∀ {X Y : C} (f : X ⟶ Y), ∃ (P : C) (a b : P ⟶ X), WPair f a b

instance [Abelian C] : LocalEpi C where
  refine f _ _ u := by
    obtain ⟨S,p,h,k⟩ := surjective_up_to_refinements_of_epi f u
    exact ⟨S,p,h,k⟩
  pair f := by
    exact ⟨_, pullback.fst f f, pullback.snd f f, pullback.condition,
      fun _ u v e => ⟨_, 𝟙 _, inferInstance, pullback.lift u v e,
        by simp⟩⟩

instance [LocalEpi C] [LocalEpi D] : LocalEpi (C × D) where
  refine f hf _ u := by
    obtain ⟨h,k⟩ := (epi_prod _).mp hf
    obtain ⟨_,p,hp,l,h₁⟩ := LocalEpi.refine f.1 u.1
    obtain ⟨_,q,hq,m,h₂⟩ := LocalEpi.refine f.2 u.2
    exact ⟨_, p ×ₘ q, (epi_prod _).mpr ⟨hp,hq⟩, l ×ₘ m, Prod.hom_ext h₁ h₂⟩
  pair f := by
    obtain ⟨_,a,b,h⟩ := LocalEpi.pair f.1
    obtain ⟨_,c,d,k⟩ := LocalEpi.pair f.2
    exact ⟨_, a ×ₘ c, b ×ₘ d, wPair_prod.mpr ⟨h,k⟩⟩

lemma WPair.pre [LocalEpi C] {X Y P T : C} {f : X ⟶ Y} {a b : P ⟶ X}
    (h : WPair f a b) (g : T ⟶ P) [Epi g] : WPair f (g ≫ a) (g ≫ b) where
  w := by rw [Category.assoc, Category.assoc, h.w]
  lift _ u v e := by
    obtain ⟨_,p,hp,l,h₁,h₂⟩ := h.lift u v e
    obtain ⟨_,q,hq,m,k⟩ := LocalEpi.refine g l
    exact ⟨_, q ≫ p, inferInstance, m,
      by rw [Category.assoc, h₁, ← Category.assoc, k, Category.assoc],
      by rw [Category.assoc, h₂, ← Category.assoc, k, Category.assoc]⟩

/-- Regularity: preserves epi covers and weak kernel pairs along them. -/
structure Good (F : C ⥤ D) : Prop where
  epi : ∀ {X Y} (f : X ⟶ Y), Epi f → Epi (F.map f)
  pair : ∀ {X Y P} {f : X ⟶ Y} {a b : P ⟶ X}, Epi f →
    WPair f a b → WPair (F.map f) (F.map a) (F.map b)

namespace Good

variable {F : C ⥤ D}

theorem id : Good (𝟭 C) := ⟨fun _ h => h, fun _ h => h⟩

theorem comp {G : D ⥤ E} (h : Good F) (k : Good G) : Good (F ⋙ G) :=
  ⟨fun _ h' => k.epi _ (h.epi _ h'),
   fun h' w => k.pair (h.epi _ h') (h.pair h' w)⟩

theorem prod' {G : C ⥤ E} (h : Good F) (k : Good G) : Good (F.prod' G) :=
  ⟨fun _ e => (epi_prod _).mpr ⟨h.epi _ e,k.epi _ e⟩,
   fun e w => wPair_prod.mpr ⟨h.pair e w,k.pair e w⟩⟩

theorem fst : Good (CategoryTheory.Prod.fst C D) :=
  ⟨fun _ e => ((epi_prod _).mp e).1, fun _ w => (wPair_prod.mp w).1⟩
theorem snd : Good (CategoryTheory.Prod.snd C D) :=
  ⟨fun _ e => ((epi_prod _).mp e).2, fun _ w => (wPair_prod.mp w).2⟩

theorem const (X : D) : Good ((Functor.const C).obj X) := by
  refine ⟨fun _ _ => inferInstanceAs (Epi (𝟙 X)), fun _ _ => ?_⟩
  change WPair (𝟙 X) (𝟙 X) (𝟙 X)
  exact ⟨rfl, fun T u v h => ⟨T, 𝟙 T, inferInstance, u, by simpa using h.symm⟩⟩

end Good

/-- Descent along `f`: `F.map f` exhibits the colimit over the sieve it generates. -/
structure At (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) : Prop where
  epi : Epi (F.map f)
  desc : ∀ {T} (k : F.obj X ⟶ T),
    (∀ ⦃Z⦄ (a b : Z ⟶ X), a ≫ f = b ≫ f → F.map a ≫ k = F.map b ≫ k) →
    ∃ l, F.map f ≫ l = k

variable {F : C ⥤ D}

theorem Good.toAt [LocalEpi C] [Abelian D] (hF : Good F) {X Y} (f : X ⟶ Y)
    (hf : Epi f) : At F f := by
  have := hF.epi _ hf
  refine ⟨this, fun k hk => ?_⟩
  obtain ⟨_,a,b,h⟩ := LocalEpi.pair f
  obtain ⟨_,p,hp,l,ha,hb⟩ := (hF.pair hf h).lift (kernel.ι (F.map f)) 0 (by simp)
  have wk : kernel.ι (F.map f) ≫ k = 0 := by
    rw [← cancel_epi p, ← Category.assoc, ha, Category.assoc, hk _ _ h.w,
      ← Category.assoc, ← hb, comp_zero, zero_comp, comp_zero]
  obtain ⟨g,eg⟩ := CokernelCofork.IsColimit.desc'
    (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel (F.map f))) k wk
  exact ⟨g,eg⟩

open Preadditive in
theorem Good.ofAt [Abelian D] (hF : ∀ ⦃X Y⦄ (f : X ⟶ Y), Epi f → At F f) : Good F := by
  refine ⟨fun f hf => (hF f hf).epi, ?_⟩
  intro X Y P f a b hf h
  refine ⟨by rw [← F.map_comp, ← F.map_comp, h.w], ?_⟩
  intro T u v huv
  let g := F.map a - F.map b
  have ge : F.map a ≫ cokernel.π g = F.map b ≫ cokernel.π g :=
    sub_eq_zero.mp (by rw [← sub_comp]; exact cokernel.condition g)
  have zero : (u - v) ≫ cokernel.π g = 0 := by
    obtain ⟨l,el⟩ := (hF _ hf).desc (cokernel.π g) (by
      intro _ i j w
      obtain ⟨_,p,hp,t,ei,ej⟩ := h.lift i j w
      have := (hF _ hp).epi
      rw [← cancel_epi (F.map p), ← F.map_comp_assoc, ei, F.map_comp_assoc, ge,
        ← F.map_comp_assoc, ← ej, F.map_comp_assoc])
    rw [← el, ← Category.assoc, sub_comp, huv, sub_self, zero_comp]
  obtain ⟨_,p,hp,l,el⟩ :=
    (CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements
      (cokernelIsCokernel g) _).mp zero
  obtain ⟨_,q,hq,d,da,db⟩ := h.lift (𝟙 _) (𝟙 _) rfl
  simp only [Category.comp_id] at da db
  have := (hF _ hq).epi
  obtain ⟨_,r,hr,m,e⟩ := LocalEpi.refine (F.map q) (p ≫ u - l ≫ F.map a)
  have uv' : p ≫ u - l ≫ F.map a = p ≫ v - l ≫ F.map b :=
    sub_eq_sub_iff_sub_eq_sub.mp (by rw [← comp_sub, el, ← comp_sub])
  refine ⟨_, r ≫ p, inferInstance, m ≫ F.map d + r ≫ l, ?_, ?_⟩
  · rw [add_comp, Category.assoc, Category.assoc, ← F.map_comp, ← da, ← e,
      Category.assoc, comp_sub, sub_add_cancel]
  · rw [add_comp, Category.assoc, Category.assoc, ← F.map_comp, ← db, ← e, uv',
      Category.assoc, comp_sub, sub_add_cancel]

/-- Descent criterion via a cokernel preserved over one relation. -/
theorem At.of_cokernel [HasZeroMorphisms C] [HasZeroMorphisms D]
    [F.PreservesZeroMorphisms] {X Y Z : C} {r : Z ⟶ X} {f : X ⟶ Y} (w : r ≫ f = 0)
    (w' : F.map r ≫ F.map f = 0)
    (h : IsColimit (CokernelCofork.ofπ (F.map f) w')) : At F f where
  epi := Cofork.IsColimit.epi h
  desc k hk := by
    obtain ⟨l,e⟩ := CokernelCofork.IsColimit.desc' h k (by
      rw [hk _ 0 (by rw [w, zero_comp]), F.map_zero, zero_comp])
    exact ⟨l,e⟩

section

variable [Abelian C] [Abelian D] [F.Additive]

theorem Good.of_finite [PreservesFiniteColimits F] : Good F :=
  Good.ofAt fun _ _ f _ => At.of_cokernel (kernel.condition f) _
    (isColimitCoforkMapOfIsColimit' F (kernel.condition f)
      (Abelian.epiIsCokernelOfKernel _ (limit.isLimit _)))

open Preadditive in
theorem Good.finite (hF : Good F) : PreservesFiniteColimits F := by
  have : ∀ {X Y} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F := by
    intro X Y f
    apply preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
    refine (isColimitMapCoconeCoforkEquiv' F (cokernel.condition f)).symm ?_
    have h := hF.toAt (cokernel.π f) inferInstance
    have := h.epi
    refine CokernelCofork.IsColimit.ofπ' _ _ (fun k hk => ?_)
    suffices ∃ l, F.map (cokernel.π f) ≫ l = k from ⟨this.choose, this.choose_spec⟩
    refine h.desc k (fun _ a b w => ?_)
    have e : (a - b) ≫ cokernel.π f = 0 := by rw [sub_comp,w,sub_self]
    obtain ⟨_,p,hp,v,hv⟩ :=
      (CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements
        (cokernelIsCokernel f) _).mp e
    have := hF.epi _ hp
    rw [← sub_eq_zero, ← sub_comp, ← F.map_sub, ← cancel_epi (F.map p),
      ← F.map_comp_assoc, hv, F.map_comp_assoc, hk, comp_zero, comp_zero]
  exact F.preservesFiniteColimits_of_preservesCokernels

end

/-! ## Extending operations over bases -/

variable {E' : Type*} [Category* E']

/-- A faithful epi-generating subcategory, not necessarily full,
containing all pairs of arrows into the subcategory after refinement. -/
class Basis (J : E ⥤ C) : Prop where
  inj : ∀ ⦃A B⦄ ⦃f g : A ⟶ B⦄, J.map f = J.map g → f = g
  cover : ∀ X : C, ∃ (A : E) (p : J.obj A ⟶ X), Epi p
  span : ∀ ⦃X A B⦄ (f : X ⟶ J.obj A) (g : X ⟶ J.obj B),
    ∃ (S : E) (p : J.obj S ⟶ X), Epi p ∧
      ∃ (a : S ⟶ A) (b : S ⟶ B), p ≫ f = J.map a ∧ p ≫ g = J.map b

variable {J : E ⥤ C} {K : E' ⥤ D}

theorem Spans.basis [Abelian C] [HasFiniteLimits E]
    [J.Faithful] [PreservesFiniteLimits J] (h : Spans J) : Basis J where
  inj _ _ _ _ e := J.map_injective e
  cover X := by
    obtain ⟨S,p,_,hp,_⟩ := h (0 : X ⟶ J.obj (⊤_ E))
    exact ⟨S,p,hp⟩
  span X A B f g := by
    obtain ⟨S,p,c,hp,hc⟩ := h (prod.lift f g ≫ inv (prodComparison J A B))
    exact ⟨S,p,hp,c ≫ prod.fst, c ≫ prod.snd,
      by rw [J.map_comp, ← hc, ← prodComparison_fst, Category.assoc,
        Category.assoc, IsIso.inv_hom_id_assoc, prod.lift_fst],
      by rw [J.map_comp, ← hc, ← prodComparison_snd, Category.assoc,
        Category.assoc, IsIso.inv_hom_id_assoc, prod.lift_snd]⟩

theorem present (J : E ⥤ C) [Basis J] (X : C) : ∃ (A : E) (p : J.obj A ⟶ X), Epi p :=
  Basis.cover X

instance [Basis J] [Basis K] : Basis (J.prod K) where
  inj _ _ _ _ h := Prod.hom_ext
    (Basis.inj (J := J) (congrArg Prod.fst h))
    (Basis.inj (J := K) (congrArg Prod.snd h))
  cover X := by
    obtain ⟨A,p,hp⟩ := present J X.1
    obtain ⟨B,q,hq⟩ := present K X.2
    exact ⟨(A,B), p ×ₘ q, (epi_prod _).mpr ⟨hp,hq⟩⟩
  span _ _ _ f g := by
    obtain ⟨S,p,hp,a,b,e₁,e₂⟩ := Basis.span (J := J) f.1 g.1
    obtain ⟨T,q,hq,c,d,e₃,e₄⟩ := Basis.span (J := K) f.2 g.2
    exact ⟨(S,T), p ×ₘ q, (epi_prod _).mpr ⟨hp,hq⟩, a ×ₘ c, b ×ₘ d,
      Prod.hom_ext e₁ e₃, Prod.hom_ext e₂ e₄⟩

theorem square [LocalEpi C] [Basis J] {X A B} (p : J.obj A ⟶ X) [Epi p]
    (q : J.obj B ⟶ X) :
    ∃ (S : E) (a : S ⟶ A) (b : S ⟶ B),
      Epi (J.map b) ∧ J.map a ≫ p = J.map b ≫ q := by
  obtain ⟨_,r,hr,v,e⟩ := LocalEpi.refine p q
  obtain ⟨S,t,ht,a,b,ea,eb⟩ := Basis.span v r
  exact ⟨S,a,b,by rw [← eb]; infer_instance,
    by rw [← ea, ← eb, Category.assoc, ← e, Category.assoc]⟩

/-- Square comparing arrows upstairs and downstairs on a pair of probes. -/
structure Sq (J : E ⥤ C) {A B X Y} (p : J.obj A ⟶ X) (q : J.obj B ⟶ Y)
    (a : A ⟶ B) (f : X ⟶ Y) : Prop where
  w : J.map a ≫ q = p ≫ f

theorem Sq.id {A X} (p : J.obj A ⟶ X) : Sq J p p (𝟙 _) (𝟙 _) :=
  ⟨by rw [J.map_id, Category.id_comp, Category.comp_id]⟩

theorem Sq.comp {A B T X Y Z} {p : J.obj A ⟶ X} {q : J.obj B ⟶ Y} {r : J.obj T ⟶ Z}
    {a b f g} (h : Sq J p q a f) (k : Sq J q r b g) :
    Sq J p r (a ≫ b) (f ≫ g) :=
  ⟨by rw [J.map_comp_assoc, k.w, ← Category.assoc, h.w, Category.assoc]⟩

theorem Sq.eq {A B X Y} {p : J.obj A ⟶ X} {q : J.obj B ⟶ Y} {a b f g}
    (h : Sq J p q a f) (k : Sq J p q b g) (e : a = b) (hp : Epi p) :
    f = g := (cancel_epi p).mp (by rw [← h.w, ← k.w, e])

/-- Operation extended regularly. The data of agreement on the base are
packaged as a compatible action on all probes. -/
structure Op (J : E ⥤ C) (K : E' ⥤ D) (e : E ⥤ E') (f : C ⥤ D) where
  good : Good f
  p : ∀ ⦃A X⦄, (J.obj A ⟶ X) → (K.obj (e.obj A) ⟶ f.obj X)
  unit : ∀ A, IsIso (p (𝟙 (J.obj A)))
  sq : ∀ ⦃A B X Y⦄ ⦃u : J.obj A ⟶ X⦄ ⦃v : J.obj B ⟶ Y⦄ ⦃a g⦄,
    Sq J u v a g → Sq K (p u) (p v) (e.map a) (f.map g)

namespace Op

variable {f : E ⥤ E'} (O : Op J K f F)

attribute [instance] unit

lemma pre {A B X} (a : A ⟶ B) (p : J.obj B ⟶ X) :
    O.p (J.map a ≫ p) = K.map (f.map a) ≫ O.p p := by
  have h : Sq J (J.map a ≫ p) p a (𝟙 _) := ⟨(Category.comp_id _).symm⟩
  rw [(O.sq h).w, F.map_id, Category.comp_id]

lemma post {A X Y} (p : J.obj A ⟶ X) (g : X ⟶ Y) :
    O.p (p ≫ g) = O.p p ≫ F.map g := by
  have h : Sq J p (p ≫ g) (𝟙 _) g := ⟨by rw [J.map_id, Category.id_comp]⟩
  rw [← (O.sq h).w, f.map_id, K.map_id, Category.id_comp]

lemma factor {A X} (p : J.obj A ⟶ X) :
    O.p p = O.p (𝟙 _) ≫ F.map p := by
  rw [← O.post, Category.id_comp]

lemma epi {A X} (p : J.obj A ⟶ X) (hp : Epi p) : Epi (O.p p) := by
  have := O.good.epi _ hp
  rw [O.factor]; infer_instance

lemma iso {A X} (p : J.obj A ⟶ X) (hp : IsIso p) : IsIso (O.p p) := by
  rw [O.factor]; infer_instance

variable {D' T : Type*} [Category* D'] [Category* T] {L : T ⥤ D'}

def comp {g : E' ⥤ T} {G : D ⥤ D'} (P : Op K L g G) :
    Op J L (f ⋙ g) (F ⋙ G) where
  good := O.good.comp P.good
  p _ _ p := P.p (O.p p)
  unit A := P.iso _ (O.unit A)
  sq _ _ _ _ _ _ _ _ h := P.sq (O.sq h)

def prod' {g : E ⥤ T} {G : C ⥤ D'} (P : Op J L g G) :
    Op J (K.prod L) (f.prod' g) (F.prod' G) where
  good := O.good.prod' P.good
  p _ _ p := O.p p ×ₘ P.p p
  unit A := (isIso_prod_iff _ _).mpr ⟨O.unit A,P.unit A⟩
  sq _ _ _ _ _ _ _ _ h := ⟨Prod.hom_ext (O.sq h).w (P.sq h).w⟩

variable (J K)

def id : Op J J (𝟭 _) (𝟭 _) where
  good := Good.id
  p _ _ p := p
  unit _ := by change IsIso (𝟙 _); infer_instance
  sq _ _ _ _ _ _ _ _ h := h

def fst : Op (J.prod K) J (CategoryTheory.Prod.fst _ _) (CategoryTheory.Prod.fst _ _) where
  good := Good.fst
  p _ _ p := p.1
  unit _ := by change IsIso (𝟙 _); infer_instance
  sq _ _ _ _ _ _ _ _ h := ⟨congrArg Prod.fst h.w⟩
def snd : Op (J.prod K) K (CategoryTheory.Prod.snd _ _) (CategoryTheory.Prod.snd _ _) where
  good := Good.snd
  p _ _ p := p.2
  unit _ := by change IsIso (𝟙 _); infer_instance
  sq _ _ _ _ _ _ _ _ h := ⟨congrArg Prod.snd h.w⟩

def const (A : E') : Op J K ((Functor.const E).obj A) ((Functor.const C).obj (K.obj A)) where
  good := Good.const _
  p _ _ _ := 𝟙 _
  unit _ := inferInstanceAs (IsIso (𝟙 (K.obj A)))
  sq _ _ _ _ _ _ _ _ _ := Sq.id _

variable {J K}

variable [Basis J] [LocalEpi C] [Abelian D] {g : E ⥤ E'} {G : C ⥤ D} (P : Op J K g G)

/-- Factor a compatible leg through the extended probe. -/
theorem desc {X A T} (p : J.obj A ⟶ X) [Epi p] (k : K.obj (f.obj A) ⟶ T)
    (hk : ∀ ⦃B⦄ (a b : B ⟶ A), J.map a ≫ p = J.map b ≫ p →
      K.map (f.map a) ≫ k = K.map (f.map b) ≫ k) :
    ∃ l, O.p p ≫ l = k := by
  let i := O.p (𝟙 (J.obj A))
  let t := inv i ≫ k
  have it : O.p (𝟙 _) ≫ t = k := IsIso.hom_inv_id_assoc _ _
  obtain ⟨l,w⟩ := (O.good.toAt p inferInstance).desc t (by
    intro _ u v e
    obtain ⟨_,q,hq,a,b,ea,eb⟩ := Basis.span u v
    have := O.epi _ hq
    have w' : J.map a ≫ p = J.map b ≫ p := by
      rw [← ea, ← eb, Category.assoc, e, Category.assoc]
    have e' {B} (c : B ⟶ A) : O.p (J.map c) ≫ t = K.map (f.map c) ≫ k := by
      symm; rw [← it, ← Category.assoc, ← O.pre, Category.comp_id]
    rw [← cancel_epi (O.p q), ← Category.assoc, ← O.post, ea, e',
      hk _ _ w', ← e', ← eb, O.post, Category.assoc])
  exact ⟨l,by rw [O.factor, Category.assoc, w, it]⟩

theorem lift_app (η : f ⟶ g) (X : C) :
    ∃ h : F.obj X ⟶ G.obj X, ∀ ⦃A⦄ (p : J.obj A ⟶ X),
      Sq K (O.p p) (P.p p) (η.app A) h := by
  let k {A} (p : J.obj A ⟶ X) := K.map (η.app A) ≫ P.p p
  have pre {A B} (a : A ⟶ B) (p : J.obj B ⟶ X) :
      K.map (f.map a) ≫ k p = k (J.map a ≫ p) := by
    unfold k; rw [P.pre, ← K.map_comp_assoc, η.naturality, K.map_comp_assoc]
  obtain ⟨A,p,hp⟩ := present J X
  obtain ⟨h,w⟩ := O.desc p (k p) (fun _ _ _ e => by rw [pre, e, pre])
  refine ⟨h,fun B q => ⟨?_⟩⟩
  change k q = _
  obtain ⟨_,a,b,hb,e⟩ := square p q
  have : Epi (K.map (f.map b)) := by
    have := O.epi _ hb
    have eb : K.map (f.map b) = O.p (J.map b) ≫ inv (O.p (𝟙 _)) := by
      rw [← cancel_mono (O.p (𝟙 (J.obj B))), ← O.pre, Category.comp_id,
        Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [eb]; infer_instance
  rw [← cancel_epi (K.map (f.map b)), ← Category.assoc _ (O.p q), ← O.pre, pre, ← e,
    ← pre, ← w, O.pre, Category.assoc]

def lift (η : f ⟶ g) : F ⟶ G where
  app X := (O.lift_app P η X).choose
  naturality X Y a := by
    obtain ⟨A,p,hp⟩ := present J X
    have := O.epi _ hp
    rw [← cancel_epi (O.p p), ← Category.assoc, ← O.post,
      ← ((O.lift_app P η Y).choose_spec (p ≫ a)).w, P.post, ← Category.assoc,
      ((O.lift_app P η X).choose_spec p).w, Category.assoc]

lemma lift_sq (η : f ⟶ g) {A X} (p : J.obj A ⟶ X) :
    Sq K (O.p p) (P.p p) (η.app A) ((O.lift P η).app X) :=
  (O.lift_app P η X).choose_spec p

lemma lift_inv (η : f ≅ g) : O.lift P η.hom ≫ P.lift O η.inv = 𝟙 _ := by
  ext X
  obtain ⟨_,p,hp⟩ := present J X
  exact ((O.lift_sq _ _ p).comp (P.lift_sq _ _ p)).eq (Sq.id _)
    (Iso.hom_inv_id_app η _) (O.epi _ hp)

def liftIso (η : f ≅ g) : F ≅ G where
  hom := O.lift P η.hom
  inv := P.lift O η.inv
  hom_inv_id := O.lift_inv P η
  inv_hom_id := P.lift_inv O η.symm

end Op

end BSD.SharedCat.Regular

end OAI.NumberTheory.BirchSwinnertonDyer
