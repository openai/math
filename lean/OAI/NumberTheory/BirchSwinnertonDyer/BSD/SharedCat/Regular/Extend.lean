module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Regular.Descent

/-!
# Extension over a basis

A functor on the base, valued in an abelian category, satisfying
descent for single covers extends regularly. Construct the extension
as a pointwise left Kan extension. For smallness, construct the required
colimits as single coequalizers, using weak kernel pairs.

As an application, construct the extension of a tensor bifunctor
(compatibility with monoidal structure will be developed separately).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.SharedCat.Regular

variable {E C D : Type*} [Category* E] [Category* C] [Category* D]

def Continuous (J : E ⥤ C) (F : E ⥤ D) : Prop :=
  ∀ ⦃A B⦄ (a : A ⟶ B), Epi (J.map a) → At F a

namespace Extend

variable {J : E ⥤ C} {F : E ⥤ D} {X : C} {Z : D}

def Compat (F : E ⥤ D) {A} (p : J.obj A ⟶ X) (k : F.obj A ⟶ Z) : Prop :=
  ∀ ⦃S⦄ (a b : S ⟶ A), J.map a ≫ p = J.map b ≫ p → F.map a ≫ k = F.map b ≫ k

structure Coc (J : E ⥤ C) (F : E ⥤ D) (X : C) (Z : D) where
  leg : ∀ ⦃A⦄, (J.obj A ⟶ X) → (F.obj A ⟶ Z)
  w : ∀ ⦃A B⦄ (a : A ⟶ B) (p : J.obj B ⟶ X),
    F.map a ≫ leg p = leg (J.map a ≫ p)

lemma Coc.compat (u : Coc J F X Z) {A} (p : J.obj A ⟶ X) :
    Compat F p (u.leg p) := fun _ _ _ e => by rw [u.w,u.w,e]

variable [LocalEpi C] [Basis J]

private theorem leg_aux (hF : Continuous J F)
    {A} {p : J.obj A ⟶ X} [Epi p] {k : F.obj A ⟶ Z} (hk : Compat F p k)
    {B} (q : J.obj B ⟶ X) :
    ∃ l : F.obj B ⟶ Z, ∀ ⦃T⦄ (a : T ⟶ A) (b : T ⟶ B),
      J.map a ≫ p = J.map b ≫ q → F.map a ≫ k = F.map b ≫ l := by
  obtain ⟨_,a,b,hb,e⟩ := square p q
  obtain ⟨l,el⟩ := (hF b hb).desc (F.map a ≫ k) (by
    intro _ i j w
    rw [← F.map_comp_assoc, ← F.map_comp_assoc]
    apply hk
    rw [J.map_comp_assoc,J.map_comp_assoc,e, ← J.map_comp_assoc, w, J.map_comp_assoc])
  refine ⟨l,fun _ c d w => ?_⟩
  obtain ⟨_,i,j,hj,e'⟩ := square (J.map b) (J.map d)
  have eq : i ≫ b = j ≫ d := Basis.inj (J := J) (by rw [J.map_comp,e',J.map_comp])
  have := (hF _ hj).epi
  rw [← cancel_epi (F.map j), ← F.map_comp_assoc, ← F.map_comp_assoc, ← eq,
    F.map_comp_assoc _ b, el, ← F.map_comp_assoc]
  apply hk
  rw [J.map_comp_assoc,J.map_comp_assoc,e,w, ← Category.assoc, ← e', Category.assoc]

private theorem leg (hF : Continuous J F)
    {A} {p : J.obj A ⟶ X} [Epi p] {k : F.obj A ⟶ Z} (hk : Compat F p k) :
    ∃ u : Coc J F X Z, u.leg p = k := by
  choose l w using fun (B : E) (q : J.obj B ⟶ X) => leg_aux hF hk q
  have nat {B T} (c : T ⟶ B) (q : J.obj B ⟶ X) :
      F.map c ≫ l _ q = l _ (J.map c ≫ q) := by
    obtain ⟨_,a,b,hb,e⟩ := square p (J.map c ≫ q)
    have := (hF _ hb).epi
    rw [← cancel_epi (F.map b), ← w _ _ a b e, ← F.map_comp_assoc,
      w _ q a (b ≫ c) (by rw [J.map_comp_assoc,e])]
  refine ⟨⟨l,fun _ _ => nat⟩,?_⟩
  change l _ p = k
  simpa using (w _ p (𝟙 _) (𝟙 _) rfl).symm

/-- An epi leg stays epi after changing cover. -/
private theorem epi_leg (hF : Continuous J F) {A} (p : J.obj A ⟶ X)
    (u : Coc J F X Z) (h : Epi (u.leg p))
    {B} (q : J.obj B ⟶ X) (hq : Epi q) : Epi (u.leg q) := by
  obtain ⟨_,b,a,ha,e⟩ := square q p
  have := (hF _ ha).epi
  exact epi_of_epi_fac (show F.map b ≫ u.leg q = F.map a ≫ u.leg p from by rw [u.w,e,u.w])

structure Col (J : E ⥤ C) (F : E ⥤ D) (X : C) where
  obj : D
  u : Coc J F X obj
  epi : ∀ ⦃A⦄ (p : J.obj A ⟶ X), Epi p → Epi (u.leg p)
  desc : ∀ ⦃Z⦄ (v : Coc J F X Z),
    ∃ l, ∀ ⦃A⦄ (p : J.obj A ⟶ X), u.leg p ≫ l = v.leg p

omit [LocalEpi C] in
/-- To test compatibility, suffice one weak kernel pair from the basis. -/
private theorem compat (hF : Continuous J F) {A S} {p : J.obj A ⟶ X} (a b : S ⟶ A)
    (h : WPair p (J.map a) (J.map b)) (k : F.obj A ⟶ Z)
    (hk : F.map a ≫ k = F.map b ≫ k) : Compat F p k := by
  intro _ i j w
  obtain ⟨_,r,hr,l,e₁,e₂⟩ := h.lift _ _ w
  obtain ⟨_,s,hs,c,d,e₃,e₄⟩ := Basis.span r l
  have := (hF c (by rw [← e₃]; infer_instance)).epi
  have ci : c ≫ i = d ≫ a := Basis.inj (J := J) (by
    rw [J.map_comp, J.map_comp, ← e₃, ← e₄, Category.assoc, e₁, Category.assoc])
  have cj : c ≫ j = d ≫ b := Basis.inj (J := J) (by
    rw [J.map_comp, J.map_comp, ← e₃, ← e₄, Category.assoc, e₂, Category.assoc])
  rw [← cancel_epi (F.map c), ← F.map_comp_assoc, ← F.map_comp_assoc,
    ci,cj,F.map_comp_assoc,F.map_comp_assoc,hk]

theorem exists_col [Abelian D] (hF : Continuous J F) (X : C) : Nonempty (Col J F X) := by
  obtain ⟨_,p,hp⟩ := present J X
  obtain ⟨_,a,b,h⟩ := LocalEpi.pair p
  obtain ⟨_,r,hr,i,j,ei,ej⟩ := Basis.span a b
  have wh := h.pre r
  rw [ei,ej] at wh
  -- coequalizer of this one pair suffices
  obtain ⟨u,e⟩ := leg hF (compat hF i j wh _ (coequalizer.condition _ _))
  refine ⟨⟨_,u,fun _ => epi_leg hF p u (by rw [e]; infer_instance),?_⟩⟩
  intro Z v
  let t := coequalizer.desc (v.leg p) (v.compat p i j wh.w)
  have et : u.leg p ≫ t = v.leg p := by rw [e]; exact coequalizer.π_desc _ _
  refine ⟨t,fun _ q => ?_⟩
  obtain ⟨_,a,b,hb,w⟩ := square p q
  have := (hF _ hb).epi
  rw [← cancel_epi (F.map b), ← Category.assoc, u.w, v.w, ← w,
    ← u.w, ← v.w, Category.assoc, et]

lemma Col.leg_desc (c : Col J F X) (hF : Continuous J F)
    {A} {p : J.obj A ⟶ X} [Epi p] {k : F.obj A ⟶ Z} (hk : Compat F p k) :
    ∃ t, c.u.leg p ≫ t = k := by
  obtain ⟨v,e⟩ := leg hF hk
  obtain ⟨t,w⟩ := c.desc v
  exact ⟨t,(w p).trans e⟩

end Extend

open Extend

/-- Extension theorem. -/
theorem extend {E' : Type*} [Category* E'] [LocalEpi C] [Abelian D]
    (J : E ⥤ C) [Basis J] (K : E' ⥤ D) (f : E ⥤ E') (hf : Continuous J (f ⋙ K)) :
    ∃ F, Nonempty (Op J K f F) := by
  let c (X : C) := (exists_col hf X).some
  have map_aux (X Y : C) (g : X ⟶ Y) :
      ∃ t, ∀ ⦃A⦄ (p : J.obj A ⟶ X), (c X).u.leg p ≫ t = (c Y).u.leg (p ≫ g) :=
    (c X).desc ⟨fun _ p => (c Y).u.leg (p ≫ g),
      fun _ _ a p => by rw [(c Y).u.w, Category.assoc]⟩
  choose map w using map_aux
  let F : C ⥤ D := {
    obj X := (c X).obj
    map g := map _ _ g
    map_id X := by
      obtain ⟨_,p,hp⟩ := present J X
      have := (c X).epi p hp
      rw [← cancel_epi ((c X).u.leg p), w, Category.comp_id, Category.comp_id]
    map_comp {X} _ _ g h := by
      obtain ⟨_,p,hp⟩ := present J X
      have := (c X).epi p hp
      symm; rw [← cancel_epi ((c X).u.leg p), ← Category.assoc, w, w, w, Category.assoc]
  }
  refine ⟨F, ⟨⟨Good.ofAt ?_, fun _ X p => (c X).u.leg p, ?_, ?_⟩⟩⟩
  · intro X Y g hg
    obtain ⟨_,p,hp⟩ := present J X
    have := (c X).epi p hp
    have := (c Y).epi (p ≫ g) inferInstance
    refine ⟨epi_of_epi_fac (w _ _ g p),?_⟩
    intro T k hk
    change (c X).obj ⟶ T at k
    have fl {B} (r : J.obj B ⟶ X) :
        (c X).u.leg r = (c _).u.leg (𝟙 _) ≫ map _ _ r := by rw [w, Category.id_comp]
    have comp : Compat (f ⋙ K) (p ≫ g) ((c X).u.leg p ≫ k) := by
      intro _ a b e
      have eq : map _ _ (J.map a ≫ p) ≫ k = map _ _ (J.map b ≫ p) ≫ k :=
        hk _ _ (by rw [Category.assoc, e, Category.assoc])
      rw [← Category.assoc, ← Category.assoc, (c X).u.w, (c X).u.w,
        fl, Category.assoc, eq, ← Category.assoc, ← fl]
    obtain ⟨t,e⟩ := (c Y).leg_desc hf comp
    refine ⟨t,show map _ _ g ≫ t = k from ?_⟩
    rw [← cancel_epi ((c X).u.leg p), ← Category.assoc, w, e]
  · intro A
    have hk : Compat (f ⋙ K) (𝟙 (J.obj A)) (𝟙 _) := by
      intro _ a b e
      rw [Basis.inj ((cancel_mono _).mp e)]
    obtain ⟨t,et⟩ := (c _).leg_desc hf hk
    have := (c _).epi (𝟙 (J.obj A)) inferInstance
    change IsIso ((c _).u.leg (𝟙 (J.obj A)))
    exact ⟨⟨t,et,(cancel_epi _).mp (by rw [← Category.assoc, et,
      Category.id_comp, Category.comp_id])⟩⟩
  · intro _ _ X Y u v a g h
    constructor
    change (f ⋙ K).map a ≫ (c Y).u.leg v = (c X).u.leg u ≫ map _ _ g
    rw [(c Y).u.w,h.w,w]

/-! ## Joint descent -/

open scoped CategoryTheory.Prod

theorem At.of_iso {F G : E ⥤ D} (e : F ≅ G) {A B} {a : A ⟶ B} (h : At F a) : At G a := by
  have := h.epi
  refine ⟨epi_of_epi_fac (e.hom.naturality a).symm,?_⟩
  intro T k hk
  obtain ⟨l,w⟩ := h.desc (e.hom.app _ ≫ k) (fun _ i j eq => by
    rw [e.hom.naturality_assoc,e.hom.naturality_assoc,hk _ _ eq])
  exact ⟨e.inv.app _ ≫ l,by rw [e.inv.naturality_assoc,w,Iso.inv_hom_id_app_assoc]⟩

open CategoryTheory.Prod in
theorem joint {J : E ⥤ C} {F : E × E ⥤ D}
    (h₁ : ∀ B, Continuous J (sectL E B ⋙ F))
    (h₂ : ∀ A, Continuous J (sectR A E ⋙ F)) :
    Continuous (J.prod J) F := by
  rintro ⟨A,B⟩ ⟨A',B'⟩ ⟨a,b⟩ he
  obtain ⟨ha,hb⟩ := (epi_prod _).mp he
  have ea (Z : E) : Epi (F.map (a ×ₘ 𝟙 Z)) := (h₁ Z a ha).epi
  have eb : Epi (F.map (𝟙 A' ×ₘ b)) := (h₂ A' b hb).epi
  have eq : F.map (a ×ₘ b) = F.map (a ×ₘ 𝟙 B) ≫ F.map (𝟙 A' ×ₘ b) := by
    rw [← F.map_comp]; congr 1; simp
  change At F (a ×ₘ b)
  refine ⟨by rw [eq]; infer_instance,?_⟩
  intro T k hk
  obtain ⟨l,w⟩ := (h₁ B a ha).desc k (fun _ i j e =>
    hk (i ×ₘ 𝟙 _) (j ×ₘ 𝟙 _) (Prod.hom_ext e rfl))
  change F.obj (A',B) ⟶ T at l
  change F.map (a ×ₘ 𝟙 B) ≫ l = k at w
  have nat {Z} (i : Z ⟶ B) :
      F.map (a ×ₘ 𝟙 Z) ≫ F.map (𝟙 A' ×ₘ i) ≫ l = F.map (𝟙 A ×ₘ i) ≫ k := by
    rw [← w, ← F.map_comp_assoc, ← F.map_comp_assoc]; simp
  obtain ⟨t,et⟩ := (h₂ A' b hb).desc l (by
    intro Z i j e
    change F.map (𝟙 A' ×ₘ i) ≫ l = F.map (𝟙 A' ×ₘ j) ≫ l
    rw [← cancel_epi (F.map (a ×ₘ 𝟙 Z)),nat,nat]
    exact hk _ _ (Prod.hom_ext rfl e))
  change F.obj (A',B') ⟶ T at t
  change F.map (𝟙 A' ×ₘ b) ≫ t = l at et
  exact ⟨t,by rw [eq,Category.assoc,et,w]⟩

open CategoryTheory.Prod BraidedCategory Functor in
theorem joint_tensor [MonoidalCategory E] [BraidedCategory E]
    {J : E ⥤ C} {K : E ⥤ D}
    (h : ∀ A, Continuous J (tensorRight A ⋙ K)) :
    Continuous (J.prod J) (tensor E ⋙ K) := by
  apply joint
  · intro B _ _ a ha
    have e : tensorRight B ≅ sectL E B ⋙ tensor E :=
      NatIso.ofComponents (fun X => Iso.refl (X ⊗ B)) (by
        intro X Y g; change g ▷ B ≫ 𝟙 (Y ⊗ B) = 𝟙 (X ⊗ B) ≫ (g ⊗ₘ 𝟙 B); simp [tensorHom_def])
    exact At.of_iso (isoWhiskerRight e K) (h B a ha)
  · intro A _ _ b hb
    have e : tensorLeft A ≅ sectR A E ⋙ tensor E :=
      NatIso.ofComponents (fun X => Iso.refl (A ⊗ X)) (by
        intro X Y g; change A ◁ g ≫ 𝟙 (A ⊗ Y) = 𝟙 (A ⊗ X) ≫ (𝟙 A ⊗ₘ g); simp [tensorHom_def])
    exact At.of_iso (isoWhiskerRight ((tensorLeftIsoTensorRight A).symm ≪≫ e) K) (h A b hb)

theorem good_tensor [MonoidalCategory C] [BraidedCategory C]
    [Abelian C] [TensorRightExact C] : Good (tensor C) := by
  apply Good.ofAt
  intro _ _ f hf
  exact joint_tensor (J := 𝟭 C) (K := 𝟭 C)
    (fun A _ _ a ha => (Good.of_finite (F := tensorRight A)).toAt a ha) f hf

theorem extend_tensor [Preadditive E] [HasFiniteLimits E]
    [MonoidalCategory E] [BraidedCategory E] [MonoidalPreadditive E]
    [Abelian C] (J : E ⥤ C) [Basis J] [J.Additive] [PreservesFiniteLimits J]
    (h : TensorCondition J) :
    ∃ F, Nonempty (Op (J.prod J) J (tensor E) F) := by
  apply extend
  apply joint_tensor
  intro B _ _ a ha
  let s : ShortComplex E := .mk _ _ (kernel.condition a)
  have hs : (s.map J).ShortExact := {
    exact := ShortComplex.exact_of_f_is_kernel _
      (isLimitForkMapOfIsLimit' J (kernel.condition a) (kernelIsKernel a))
    mono_f := inferInstanceAs (Mono (J.map (kernel.ι a)))
    epi_g := ha
  }
  exact At.of_cokernel (kernel.condition a) _ (h B s hs).gIsCokernel

variable [MonoidalCategory E]

structure Pairing (J : E ⥤ C) where
  F : C × C ⥤ C
  o : Op (J.prod J) J (tensor E) F

namespace Pairing

variable {J : E ⥤ C} (T : Pairing J) {A B : E} {X Y : C}

def pair (p : J.obj A ⟶ X) (q : J.obj B ⟶ Y) :
    J.obj (A ⊗ B) ⟶ T.F.obj (X,Y) :=
  T.o.p (A := (A,B)) (p ×ₘ q)

lemma epi (p : J.obj A ⟶ X) (q : J.obj B ⟶ Y)
    (hp : Epi p) (hq : Epi q) : Epi (T.pair p q) :=
  T.o.epi (A := (A,B)) (p ×ₘ q) ((epi_prod _).mpr ⟨hp,hq⟩)

lemma sq {p : J.obj A ⟶ X} {q : J.obj B ⟶ Y}
    {A' B' X' Y'} {p' : J.obj A' ⟶ X'} {q' : J.obj B' ⟶ Y'}
    {a b f g} (h : Sq J p p' a f) (k : Sq J q q' b g) :
    Sq J (T.pair p q) (T.pair p' q') (a ⊗ₘ b) (T.F.map (f ×ₘ g)) :=
  T.o.sq (A := (A,B)) (B := (A',B')) (u := p ×ₘ q) (v := p' ×ₘ q')
    (a := a ×ₘ b) (g := f ×ₘ g) ⟨Prod.hom_ext h.w k.w⟩

lemma pre_left {A'} (a : A' ⟶ A) (p : J.obj A ⟶ X) (q : J.obj B ⟶ Y) :
    T.pair (J.map a ≫ p) q = J.map (a ▷ B) ≫ T.pair p q := by
  have h : Sq J (J.map a ≫ p) p a (𝟙 _) := ⟨(Category.comp_id _).symm⟩
  have w := (T.sq h (Sq.id q)).w
  rw [tensorHom_id, ← prod_id, T.F.map_id, Category.comp_id] at w
  exact w.symm

lemma post {X' Y'} (p : J.obj A ⟶ X) (q : J.obj B ⟶ Y) (f : X ⟶ X') (g : Y ⟶ Y') :
    T.pair (p ≫ f) (q ≫ g) = T.pair p q ≫ T.F.map (f ×ₘ g) :=
  T.o.post (A := (A,B)) (p ×ₘ q) (f ×ₘ g)

variable [Preadditive E] [MonoidalPreadditive E] [HasFiniteLimits E]
  [Abelian C] [J.Additive]

open Preadditive in
lemma add_left (p p' : J.obj A ⟶ X) (q : J.obj B ⟶ Y) :
    T.pair (p + p') q = T.pair p q + T.pair p' q := by
  let r : J.obj (A ⨯ A) ⟶ X := J.map prod.fst ≫ p + J.map prod.snd ≫ p'
  let i : A ⟶ A ⨯ A := prod.lift (𝟙 _) 0
  let j : A ⟶ A ⨯ A := prod.lift 0 (𝟙 _)
  have hi : J.map i ≫ r = p := by
    unfold r i
    rw [comp_add, ← J.map_comp_assoc, ← J.map_comp_assoc, prod.lift_fst, prod.lift_snd]
    simp
  have hj : J.map j ≫ r = p' := by
    unfold r j
    rw [comp_add, ← J.map_comp_assoc, ← J.map_comp_assoc, prod.lift_fst, prod.lift_snd]
    simp
  rw [← hi, ← hj, ← add_comp, ← J.map_add, T.pre_left,
    MonoidalPreadditive.add_whiskerRight, J.map_add, add_comp, T.pre_left, T.pre_left]

open CategoryTheory.Prod Preadditive in
lemma right_exact [Basis J] (Y : C) : PreservesFiniteColimits (sectL C Y ⋙ T.F) := by
  have inst : (sectL C Y ⋙ T.F).Additive := by
    constructor
    intro X _ f g
    change T.F.map ((f + g) ×ₘ 𝟙 Y) = T.F.map (f ×ₘ 𝟙 Y) + T.F.map (g ×ₘ 𝟙 Y)
    obtain ⟨_,p,hp⟩ := present J X
    obtain ⟨_,q,hq⟩ := present J Y
    have := T.epi p q hp hq
    rw [← cancel_epi (T.pair p q), comp_add, ← T.post, ← T.post, ← T.post, comp_add, T.add_left]
  exact Good.finite (show Good (sectL C Y ⋙ T.F) from
    (Good.id.prod' (Good.const Y)).comp T.o.good)

end Pairing

end BSD.SharedCat.Regular

end OAI.NumberTheory.BirchSwinnertonDyer
