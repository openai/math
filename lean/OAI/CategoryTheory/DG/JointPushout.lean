import Mathlib.CategoryTheory.Adjunction.Evaluation
import OAI.CategoryTheory.DG.CellularClasses

/-!
A joint pushout realizes a family of prescribed extensions under right adjoints. In a functor
category the extensions can be computed pointwise.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

variable {I : Type} {C : Type u} {D : I → Type u'}
  [Category.{v} C] [∀ i, Category.{v'} (D i)]
  {X : C} {W Y : (i : I) → D i} {Z : C}

structure JointPushout (R : (i : I) → C ⥤ D i)
    (t : (i : I) → W i ⟶ (R i).obj X) (f : (i : I) → W i ⟶ Y i)
    (a : X ⟶ Z) (b : (i : I) → Y i ⟶ (R i).obj Z) : Prop where
  w (i : I) : t i ≫ (R i).map a = f i ≫ b i
  exists_desc : ∀ {T : C} (c : X ⟶ T) (d : (i : I) → Y i ⟶ (R i).obj T),
    (∀ i, t i ≫ (R i).map c = f i ≫ d i) →
    ∃ (g : Z ⟶ T), a ≫ g = c ∧ ∀ i, b i ≫ (R i).map g = d i
  ext : ∀ {T : C} {g h : Z ⟶ T}, a ≫ g = a ≫ h →
    (∀ i, b i ≫ (R i).map g = b i ≫ (R i).map h) → g = h

namespace JointPushout

variable {R : (i : I) → C ⥤ D i}
    {t : (i : I) → W i ⟶ (R i).obj X} {f : (i : I) → W i ⟶ Y i}
    {a : X ⟶ Z} {b : (i : I) → Y i ⟶ (R i).obj Z}

section

variable (h : JointPushout R t f a b) {T : C} (c : X ⟶ T)
    (d : (i : I) → Y i ⟶ (R i).obj T)
    (w : ∀ i, t i ≫ (R i).map c = f i ≫ d i)

include h w

def desc : Z ⟶ T := (h.exists_desc c d w).choose

@[reassoc]
theorem fac : a ≫ h.desc c d w = c :=
  (h.exists_desc c d w).choose_spec.1

@[reassoc]
theorem fac_leg (i : I) : b i ≫ (R i).map (h.desc c d w) = d i :=
  (h.exists_desc c d w).choose_spec.2 i

end

theorem adjoint_iff {E : I → Type*} [∀ i, Category* (E i)]
    {L : (i : I) → D i ⥤ E i} {U : (i : I) → E i ⥤ D i}
    (adj : ∀ i, L i ⊣ U i) {P : (i : I) → C ⥤ E i}
    {t : (i : I) → W i ⟶ (U i).obj ((P i).obj X)}
    {b : (i : I) → Y i ⟶ (U i).obj ((P i).obj Z)} :
    JointPushout (fun i => P i ⋙ U i) t f a b ↔
    JointPushout P (fun i => ((adj i).homEquiv _ _).symm (t i))
      (fun i => (L i).map (f i)) a
      (fun i => ((adj i).homEquiv _ _).symm (b i)) := by
  constructor
  · intro h
    constructor
    · intro i
      rw [← Adjunction.homEquiv_naturality_right_symm,
        ← Adjunction.homEquiv_naturality_left_symm]
      exact congrArg _ (h.w i)
    · intro T c d w
      obtain ⟨g, h1, h2⟩ := h.exists_desc c (fun i => (adj i).homEquiv _ _ (d i)) (by
        intro i
        rw [Functor.comp_map]
        apply ((adj i).homEquiv _ _).symm.injective
        rw [Adjunction.homEquiv_naturality_right_symm,
          Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
        exact w i)
      refine ⟨g, h1, ?_⟩

      intro i
      rw [← Adjunction.homEquiv_naturality_right_symm]
      simp only [Functor.comp_map] at h2
      rw [h2 i, Equiv.symm_apply_apply]
    · intro T g k h1 h2
      refine h.ext h1 (fun i => ?_)
      apply ((adj i).homEquiv _ _).symm.injective
      simpa only [Functor.comp_map, Adjunction.homEquiv_naturality_right_symm] using h2 i
  · intro h
    constructor
    · intro i
      apply ((adj i).homEquiv _ _).symm.injective
      rw [Functor.comp_map, Adjunction.homEquiv_naturality_right_symm,
        Adjunction.homEquiv_naturality_left_symm]
      exact h.w i
    · intro T c d w
      obtain ⟨g, h1, h2⟩ := h.exists_desc c (fun i => ((adj i).homEquiv _ _).symm (d i)) (by
        intro i
        rw [← Adjunction.homEquiv_naturality_right_symm,
          ← Adjunction.homEquiv_naturality_left_symm]
        exact congrArg _ (w i))
      refine ⟨g, h1, fun i => ?_⟩
      apply ((adj i).homEquiv _ _).symm.injective
      rw [Functor.comp_map, Adjunction.homEquiv_naturality_right_symm]
      exact h2 i
    · intro T g k h1 h2
      refine h.ext h1 (fun i => ?_)
      simp only [← Adjunction.homEquiv_naturality_right_symm]
      exact congrArg _ (h2 i)

theorem id_iff {W Y : I → C} [HasCoproduct W] [HasCoproduct Y]
    {t : (i : I) → W i ⟶ X} {f : (i : I) → W i ⟶ Y i} {b : (i : I) → Y i ⟶ Z} :
    JointPushout (fun _ => 𝟭 C) t f a b ↔
    IsPushout (Limits.Sigma.map f) (Sigma.desc t) (Sigma.desc b) a := by
  constructor
  · intro h
    refine IsPushout.mk' ?_ ?_ ?_
    · apply Sigma.hom_ext
      intro i
      rw [Sigma.ι_map_assoc, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
      exact (h.w i).symm
    · intro T g k h1 h2
      refine h.ext h2 (fun i => ?_)
      simpa only [Sigma.ι_comp_desc_assoc, Functor.id_map] using Sigma.ι Y i ≫= h1
    · intro T d c w
      obtain ⟨g, h1, h2⟩ := h.exists_desc c (fun i => Sigma.ι _ i ≫ d) (by
        intro i
        simpa only [Sigma.ι_comp_desc_assoc, Functor.id_map, Sigma.ι_map_assoc] using
          Sigma.ι W i ≫= w.symm)
      refine ⟨g, ?_, h1⟩
      apply Sigma.hom_ext
      intro i
      rw [Sigma.ι_comp_desc_assoc]
      exact h2 i
  · intro h
    constructor
    · intro i
      simpa only [Sigma.ι_comp_desc_assoc, Sigma.ι_map_assoc, Sigma.ι_comp_desc,
          Functor.id_map] using
        Sigma.ι W i ≫= h.w.symm
    · intro T c d w
      obtain ⟨g, h1, h2⟩ := h.exists_desc (Sigma.desc d) c (by
        apply Sigma.hom_ext
        intro i
        rw [Sigma.ι_map_assoc, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
        exact (w i).symm)
      refine ⟨g, h2, fun i => ?_⟩
      simpa only [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Functor.id_map] using Sigma.ι Y i ≫=
        h1
    · intro T g k h1 h2
      refine h.hom_ext ?_ h1
      apply Sigma.hom_ext
      intro i
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc]
      exact h2 i

variable {L : (i : I) → D i ⥤ C}

/-- Characterization as simultaneous pushout. -/
theorem iff_pushout [HasCoproducts.{0} C] (adj : ∀ i, L i ⊣ R i) :
    JointPushout R t f a b ↔
    IsPushout (Limits.Sigma.map fun i => (L i).map (f i))
      (Sigma.desc fun i => ((adj i).homEquiv _ _).symm (t i))
      (Sigma.desc fun i => ((adj i).homEquiv _ _).symm (b i)) a :=
  (adjoint_iff (P := fun _ => 𝟭 C) adj).trans id_iff

theorem exists_jointPushout [HasColimitsOfSize.{0, 0} C] (adj : ∀ i, L i ⊣ R i)
    (t : (i : I) → W i ⟶ (R i).obj X) (f : (i : I) → W i ⟶ Y i) :
    ∃ (Z : C) (a : X ⟶ Z) (b : (i : I) → Y i ⟶ (R i).obj Z), JointPushout R t f a b := by
  let v := Limits.Sigma.map fun i => (L i).map (f i)
  let w := Sigma.desc fun i => ((adj i).homEquiv _ _).symm (t i)
  refine ⟨pushout v w, pushout.inr v w, fun i =>
    (adj i).homEquiv _ _ (Sigma.ι (fun i => (L i).obj (Y i)) i ≫ pushout.inl _ _), (iff_pushout adj).mpr ?_⟩
  have e :
      Sigma.desc (fun i => Sigma.ι (fun i => (L i).obj (Y i)) i ≫ pushout.inl v w) =
        pushout.inl v w := by
    apply Sigma.hom_ext
    simp
  simp only [Equiv.symm_apply_apply, e]
  exact IsPushout.of_hasPushout v w

end JointPushout

end

end OAI.CategoryTheory.DG

/-! Two common computations with cell attachments. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

namespace JointPushout

variable {I : Type} {C : Type u} [Category.{v} C]

section
variable {D : I → Type u'} [∀ i, Category.{v'} (D i)]
  {X : C} {W Y : (i : I) → D i} {Z : C}
  {R : (i : I) → C ⥤ D i}
  {t : (i : I) → W i ⟶ (R i).obj X} {f : (i : I) → W i ⟶ Y i}
  {a : X ⟶ Z} {b : (i : I) → Y i ⟶ (R i).obj Z}

/-- Allowing isomorphic reparametrizations of the cells. -/
theorem relabel (s : JointPushout R t f a b)
    {W' Y' : (i : I) → D i}
    {t' : (i : I) → W' i ⟶ (R i).obj X}
    {f' : (i : I) → W' i ⟶ Y' i}
    {b' : (i : I) → Y' i ⟶ (R i).obj Z}
    (e : (i : I) → W i ≅ W' i)
    (k : (i : I) → Y i ≅ Y' i)
    (ht : ∀ i, (e i).hom ≫ t' i = t i)
    (hf : ∀ i, (e i).hom ≫ f' i = f i ≫ (k i).hom)
    (hb : ∀ i, (k i).hom ≫ b' i = b i) :
    JointPushout R t' f' a b' where
  w i := by
    rw [← cancel_epi (e i).hom, ← assoc, ht, ← assoc, hf, s.w, assoc, hb]
  exists_desc {T} c d w := by
    obtain ⟨g, h1, h2⟩ := s.exists_desc c (fun i => (k i).hom ≫ d i) (by
      intro i
      rw [← ht, assoc, w, ← assoc, hf, assoc])
    exact ⟨g, h1, fun i => by rw [← cancel_epi (k i).hom, ← assoc, hb, h2]⟩
  ext h1 h2 := s.ext h1 (by intro i; rw [← hb, assoc, assoc, h2 i])

end

section
variable {D : Type u'} [Category.{v'} D]
  {J : I → Type} [∀ i, SmallCategory (J i)] [∀ i, IsDiscrete (J i)]
  {X Z : C} {W Y : (i : I) → J i ⥤ D}
  {R : (i : I) → C ⥤ J i ⥤ D}
  {t : (i : I) → W i ⟶ (R i).obj X} {f : (i : I) → W i ⟶ Y i}
  {a : X ⟶ Z} {b : (i : I) → Y i ⟶ (R i).obj Z}

private theorem complete
    {K : Type} [SmallCategory K] [IsDiscrete K]
    (j : K) {U V T : K ⥤ D} (m : U ⟶ V)
    (h : ∀ k : K, k ≠ j → IsIso (m.app k))
    (c : U ⟶ T) (d : V.obj j ⟶ T.obj j)
    (w : c.app j = m.app j ≫ d) :
    ∃ (b : V ⟶ T), c = m ≫ b ∧ b.app j = d := by
  classical
  have H (k : K) : ∃ (g : V.obj k ⟶ T.obj k),
      c.app k = m.app k ≫ g ∧ (k = j → HEq g d) := by
    by_cases e : k = j
    · subst k; exact ⟨_, w, fun _ => HEq.rfl⟩
    have := h k e
    exact ⟨inv (m.app k) ≫ c.app k, by simp, fun hh => (e hh).elim⟩
  choose g hg gd using H
  let b : V ⟶ T := ⟨g, by
    intro x y f
    obtain rfl := IsDiscrete.eq_of_hom f
    rw [Subsingleton.elim f (𝟙 _)]
    simp⟩
  exact ⟨b, by ext; exact hg _, eq_of_heq (gd _ rfl)⟩

theorem restrictIndex (s : JointPushout R t f a b)
    (j : (i : I) → J i)
    (h : ∀ i (k : J i), k ≠ j i → IsIso ((f i).app k)) :
    JointPushout (fun i => R i ⋙ (evaluation _ _).obj (j i))
      (fun i => (t i).app (j i)) (fun i => (f i).app (j i)) a
      (fun i => (b i).app (j i)) where
  w i := NatTrans.congr_app (s.w i) (j i)
  exists_desc c d w := by
    choose e we ed using fun i =>
      complete (j i) (f i) (h i) (t i ≫ (R i).map c) (d i) (w i)
    obtain ⟨g, h1, h2⟩ := s.exists_desc c e we
    exact ⟨g, h1, fun i => (NatTrans.congr_app (h2 i) _).trans (ed i)⟩
  ext {T g k} h1 h2 := by
    apply s.ext h1
    intro i
    have he : f i ≫ b i ≫ (R i).map g = f i ≫ b i ≫ (R i).map k := by
      simp only [← assoc, ← s.w i]
      rw [assoc, assoc, ← (R i).map_comp, ← (R i).map_comp, h1]
    ext l
    by_cases e : l = j i
    · subst l; exact h2 i
    have := h i l e
    exact (cancel_epi ((f i).app l)).mp (NatTrans.congr_app he l)

end

variable {J : Type} [SmallCategory J] [HasProducts.{0} C]
    {X Z : J ⥤ C} {W Y : I → C} {j : I → J}
    {t : (i : I) → W i ⟶ X.obj (j i)} {f : (i : I) → W i ⟶ Y i}
    {a : X ⟶ Z} {b : (i : I) → Y i ⟶ Z.obj (j i)}

private theorem column
    {T : C} {x : J} (g : X.obj x ⟶ T) {k : J} (u : k ⟶ x) :
    (((evaluationAdjunctionLeft C x).homEquiv X T) g).app k ≫
      Pi.π (fun _ : k ⟶ x => T) u = X.map u ≫ g := by
  rw [evaluationAdjunctionLeft, Adjunction.mkOfHomEquiv_homEquiv]
  exact Pi.lift_comp_π _ _

theorem atObject
    (s : JointPushout (fun i => (evaluation _ _).obj (j i)) t f a b)
    (x : J) :
    JointPushout (fun _ : (i : I) × (j i ⟶ x) => 𝟭 C)
      (fun r => t r.1 ≫ X.map r.2) (fun r => f r.1)
      (a.app x) (fun r => b r.1 ≫ Z.map r.2) := by
  have nat {T : C} (g : Z.obj x ⟶ T) :
      (evaluationAdjunctionLeft C x).homEquiv X T (a.app x ≫ g) =
      a ≫ (evaluationAdjunctionLeft C x).homEquiv Z T g :=
    Adjunction.homEquiv_naturality_left _ _ _
  constructor
  · rintro ⟨i, u⟩
    have eq : t i ≫ a.app (j i) = f i ≫ b i := s.w i
    change (t i ≫ X.map u) ≫ a.app x = f i ≫ b i ≫ Z.map u
    rw [assoc, a.naturality, ← assoc, eq, assoc]
  · intro T c d w
    let e (i : I) : Y i ⟶ ∏ᶜ fun _ : j i ⟶ x => T :=
      Pi.lift (fun u => d ⟨i, u⟩)
    obtain ⟨g, h1, h2⟩ := s.exists_desc
      ((evaluationAdjunctionLeft C x).homEquiv X T c) e (by
        intro i
        apply Pi.hom_ext
        intro u
        rw [assoc, evaluation_obj_map, column, ← assoc, assoc (f i)]
        dsimp only [e]
        erw [Pi.lift_comp_π]
        exact w ⟨i, u⟩)
    obtain ⟨g, rfl⟩ := ((evaluationAdjunctionLeft C x).homEquiv Z T).surjective g
    refine ⟨g, ?_, ?_⟩
    · apply ((evaluationAdjunctionLeft C x).homEquiv X T).injective
      rw [nat]
      exact h1
    · rintro ⟨i, u⟩
      change (b i ≫ Z.map u) ≫ g = d ⟨i, u⟩
      specialize h2 i
      rw [evaluation_obj_map] at h2
      rw [assoc, ← column, ← assoc, h2]
      exact Pi.lift_comp_π _ _
  · intro T g k h1 h2
    apply ((evaluationAdjunctionLeft C x).homEquiv Z T).injective
    refine s.ext ?_ ?_
    · rw [← nat, ← nat, h1]
    · intro i
      apply Pi.hom_ext
      intro u
      simp only [assoc, evaluation_obj_map, column]
      simp only [← assoc]
      exact h2 ⟨i, u⟩

end JointPushout

end

end OAI.CategoryTheory.DG

/-! For a simultaneous attachment, test membership in a cellular class individually after
attaching at the target. Also after base change. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory

open Limits MorphismProperty
set_option backward.isDefEq.respectTransparency false

namespace JointPushout

universe v
variable {C : Type*} [Category.{v} C] {I : Type} {W Y : I → C} {X Z : C}
    {t : ∀ i, W i ⟶ X} {f : ∀ i, W i ⟶ Y i} {a : X ⟶ Z} {b : ∀ i, Y i ⟶ Z}
    (s : JointPushout (fun _ => 𝟭 C) t f a b)

include s

theorem cobased {B D : C} {k : X ⟶ B} {l : Z ⟶ D} {a' : B ⟶ D}
    (sq : IsPushout a k l a') :
    JointPushout (fun _ => 𝟭 C) (fun i => t i ≫ k) f a' (fun i => b i ≫ l) where
  w i := by
    simp only [Functor.id_map, assoc]
    rw [← assoc (f i), ← s.w, ← sq.w, Functor.id_map, assoc]
  exists_desc c d e := by
    obtain ⟨g, hg, bg⟩ := s.exists_desc (k ≫ c) d
      (fun i => (assoc ..).symm.trans (e i))
    exact ⟨sq.desc g c hg, sq.inr_desc ..,
      fun i => by rw [Functor.id_map,assoc,sq.inl_desc]; exact bg i⟩
  ext h e :=
    sq.hom_ext (s.ext (by rw [← assoc, sq.w, assoc, h, ← assoc, ← sq.w, assoc])
      (fun i => by simpa only [Functor.id_map, assoc] using e i)) h

variable {D : I → C} {k : ∀ i, Y i ⟶ D i} {u : ∀ i, X ⟶ D i}
    (sq : ∀ i, IsPushout (f i) (t i) (k i) (u i))

theorem convertToPushouts :
    JointPushout (fun _ => 𝟭 C) (fun _ => 𝟙 X) u a
      (fun i => (sq i).desc (b i) a (s.w i).symm) where
  w i := by rw [id_comp, (sq i).inr_desc]; rfl
  exists_desc c d e := by
    simp only [Functor.id_map, id_comp] at e
    obtain ⟨g, hg, bg⟩ := s.exists_desc c (fun i => k i ≫ d i) (by
      intro i
      rw [Functor.id_map, e i, ← assoc, ← (sq i).w, assoc])
    exact ⟨g, hg, fun i => (sq i).hom_ext
      (by rw [(sq i).inl_desc_assoc]; exact bg i)
      (by rw [(sq i).inr_desc_assoc,Functor.id_map,hg,e i])⟩
  ext h e := by
    refine s.ext h (fun i => ?_)
    have := congrArg (k i ≫ ·) (e i)
    simpa only [IsPushout.inl_desc_assoc] using this

variable [HasColimitsOfSize.{0, 0} C] {M : MorphismProperty C}

theorem cellular (mc : Cellular M) (hf : ∀ i, M (f i)) : M a := by
  have := mc.coprod
  have := mc.push
  exact of_isPushout (id_iff.mp s).flip
    (MorphismProperty.colimMap _ (fun i => hf i.as))

theorem cellular_of_pushouts (mc : Cellular M)
    (hu : ∀ i, M (pushout.inr (f i) (t i))) : M a :=
  (s.convertToPushouts (fun _ => IsPushout.of_hasPushout ..)).cellular mc hu

end JointPushout

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG.DGLocalization

noncomputable section

open _root_.CategoryTheory Category Limits

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category C]
    {J : Type} [SmallCategory J] {X : J ⥤ C} {Y : J → C}

set_option genInjectivity false in
structure JointPushoutAt (f : ∀ j, X.obj j ⟶ Y j) (j : J) where
  Z : C
  a : X.obj j ⟶ Z
  b {i : J} : (i ⟶ j) → (Y i ⟶ Z)
  jointPushout : JointPushout (fun _ : (i : J) × (i ⟶ j) => 𝟭 C)
    (fun p => X.map p.2) (fun p => f p.1) a (fun p => b p.2)

namespace JointPushoutAt

theorem make [HasColimitsOfSize.{0, 0} C]
    (f : ∀ j, X.obj j ⟶ Y j) (j : J) :
    Nonempty (JointPushoutAt f j) := by
  obtain ⟨_, a, b, s⟩ := JointPushout.exists_jointPushout
    (fun _ : (i : J) × (i ⟶ j) => Adjunction.id (C := C))
    (fun p => X.map p.2) (fun p => f p.1)
  exact ⟨⟨_, a, (fun w => b ⟨_, w⟩), s⟩⟩

variable {f : ∀ j, X.obj j ⟶ Y j}
    {j k : J}

theorem comm (r : JointPushoutAt f j) {i} (u : i ⟶ j) :
    X.map u ≫ r.a = f i ≫ r.b u :=
  r.jointPushout.w ⟨_, u⟩

theorem ext (r : JointPushoutAt f j) {T : C} {g h : r.Z ⟶ T}
    (a : r.a ≫ g = r.a ≫ h) (b : ∀ {i} (u : i ⟶ j), r.b u ≫ g = r.b u ≫ h) :
    g = h :=
  r.jointPushout.ext a (fun _ => b _)

variable (r : ∀ j, JointPushoutAt f j)

def map (u : j ⟶ k) : (r j).Z ⟶ (r k).Z :=
  (r j).jointPushout.desc (X.map u ≫ (r k).a)
    (fun p => (r k).b (p.2 ≫ u)) (fun p => by
      rw [Functor.id_map, ← X.map_comp_assoc, comm])

@[reassoc] theorem a_map (u : j ⟶ k) :
    (r j).a ≫ map r u = X.map u ≫ (r k).a :=
  (r j).jointPushout.fac ..

@[reassoc] theorem b_map {i} (v : i ⟶ j) (u : j ⟶ k) :
    (r j).b v ≫ map r u = (r k).b (v ≫ u) := by
  unfold map
  refine (r j).jointPushout.fac_leg _ _ ?_ ⟨_, v⟩

  intro p
  rw [Functor.id_map, ← X.map_comp_assoc, comm]

def out : J ⥤ C where
  obj j := (r j).Z
  map := map r
  map_id j := (r j).ext
    (by rw [a_map, X.map_id, id_comp, comp_id])
    (fun v => by rw [b_map, comp_id, comp_id])
  map_comp u v := (r _).ext
    (by rw [a_map, X.map_comp_assoc, a_map_assoc, a_map])
    (fun w => by rw [b_map, b_map_assoc, b_map, assoc])

def inclusion : X ⟶ out r where
  app j := (r j).a
  naturality _ _ u := (a_map r u).symm

end JointPushoutAt

end

end OAI.CategoryTheory.DG.DGLocalization
