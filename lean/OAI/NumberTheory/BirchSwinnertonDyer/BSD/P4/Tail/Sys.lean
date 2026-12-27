module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Systems

The category of real-indexed inverse systems, with morphisms given by
eventually natural families modulo eventual equality.

We show this is the Serre localization of the category of real-indexed
inverse systems at the class of eventually zero systems.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail

open CategoryTheory Limits Opposite Filter

universe v u

variable (C : Type u) [Category.{v} C]

/-- Real-indexed tower. -/
abbrev Tower := ℝᵒᵖ ⥤ C

/-- System; morphisms will be defined eventually. -/
structure Sys where
  tw : Tower C

namespace Sys

variable {C}
variable {X Y Z : Sys C}

abbrev level (X : Sys C) (h : ℝ) : C := X.tw.obj (op h)

abbrev trans (X : Sys C) {h k : ℝ} (p : h ≤ k) : X.level k ⟶ X.level h :=
  X.tw.map (homOfLE p).op

@[reassoc]
lemma trans_trans (X : Sys C) {h k l : ℝ} (p : h ≤ k) (q : k ≤ l) :
    X.trans q ≫ X.trans p = X.trans (p.trans q) :=
  (X.tw.map_comp _ _).symm

@[simp]
lemma trans_refl (X : Sys C) (h : ℝ) : X.trans (le_refl h) = 𝟙 _ :=
  X.tw.map_id _

/-- A family is natural sufficiently far up the tower. -/
def EventuallyNatural (f : ∀ h, X.level h ⟶ Y.level h) : Prop :=
  ∀ᶠ h in atTop, ∀ k (p : h ≤ k), X.trans p ≫ f h = f k ≫ Y.trans p

/-- A representative of a morphism. -/
abbrev Representative (X Y : Sys C) :=
  { f : ∀ h, X.level h ⟶ Y.level h // EventuallyNatural f }

def setoid (X Y : Sys C) : Setoid (Representative X Y) where
  r f g := ∀ᶠ h in atTop, f.val h = g.val h
  iseqv := ⟨fun _ => .of_forall fun _ => rfl,
    fun p => p.mono fun _ h => h.symm,
    fun p q => (p.and q).mono fun _ h => h.1.trans h.2⟩

instance : Quiver (Sys C) where
  Hom X Y := Quotient (setoid X Y)

/-- A chosen representative. -/
def rep (f : X ⟶ Y) : ∀ h, X.level h ⟶ Y.level h :=
  (Quotient.out f).val

lemma natural (f : X ⟶ Y) : EventuallyNatural (rep f) :=
  (Quotient.out f).property

lemma ext {f g : X ⟶ Y} (p : ∀ᶠ h in atTop, rep f h = rep g h) : f = g :=
  (Quotient.out_eq f).symm.trans ((Quotient.sound p).trans (Quotient.out_eq g))

/-- Morphism defined by an eventually natural family. -/
def hom (f : ∀ h, X.level h ⟶ Y.level h) (hf : EventuallyNatural f) : X ⟶ Y :=
  Quotient.mk _ ⟨f, hf⟩

lemma rep_hom (f : ∀ h, X.level h ⟶ Y.level h) (hf : EventuallyNatural f) :
    ∀ᶠ h in atTop, rep (hom f hf) h = f h :=
  Quotient.exact (Quotient.out_eq (hom f hf))

instance : CategoryStruct (Sys C) where
  id _ := hom (fun _ => 𝟙 _) (by simp [EventuallyNatural])
  comp f g := hom (fun h => rep f h ≫ rep g h) (by
    filter_upwards [natural f, natural g] with h hf hg k p
    rw [reassoc_of% hf k p, hg k p, Category.assoc])

lemma rep_id (X : Sys C) :
    ∀ᶠ h in atTop, rep (𝟙 X) h = 𝟙 _ :=
  rep_hom ..

lemma rep_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∀ᶠ h in atTop, rep (f ≫ g) h = rep f h ≫ rep g h :=
  rep_hom ..

instance : Category (Sys C) where
  id_comp {X _} f := ext (by
    filter_upwards [rep_comp (𝟙 _) f, rep_id X] with i hi h
    rw [hi, h, Category.id_comp])
  comp_id {_ X} f := ext (by
    filter_upwards [rep_comp f (𝟙 _), rep_id X] with i hi h
    rw [hi, h, Category.comp_id])
  assoc f g h := ext (by
    filter_upwards [rep_comp (f ≫ g) h, rep_comp f g, rep_comp f (g ≫ h),
      rep_comp g h] with i a b c d
    rw [a, b, c, d, Category.assoc])

/-- Morphism of systems from a map of towers. -/
def ofTw (f : X.tw ⟶ Y.tw) : X ⟶ Y :=
  hom (fun h => f.app (op h)) (.of_forall fun _ _ _ => f.naturality _)

lemma rep_ofTw (f : X.tw ⟶ Y.tw) :
    ∀ᶠ h in atTop, rep (ofTw f) h = f.app (op h) :=
  rep_hom ..

/-- Pass to systems. -/
@[instance_reducible]
def q : Tower C ⥤ Sys C where
  obj X := ⟨X⟩
  map f := ofTw f
  map_id _ := rfl
  map_comp {X Y Z} f g := by
    apply ext
    filter_upwards [rep_ofTw (X := mk X) (Y := mk Z) (f ≫ g),
      rep_comp (ofTw (X := mk X) (Y := mk Y) f) (ofTw (Y := mk Z) g),
      rep_ofTw (X := mk X) (Y := mk Y) f, rep_ofTw (X := mk Y) (Y := mk Z) g]
      with i a b c d
    rw [a, b, c, d]
    rfl

lemma rep_q {X Y : Tower C} (f : X ⟶ Y) :
    ∀ᶠ h in atTop, rep (q.map f) h = f.app (op h) :=
  rep_ofTw f

lemma q_map_eq_iff {X Y : Tower C} (f g : X ⟶ Y) :
    q.map f = q.map g ↔ ∀ᶠ h in atTop, f.app (op h) = g.app (op h) := by
  constructor
  · intro t
    filter_upwards [rep_q f, rep_q g] with i hf hg
    rw [← hf, t, hg]
  · intro t
    apply ext
    filter_upwards [rep_q f, rep_q g, t] with i hf hg ht
    rw [hf, hg, ht]

section Rebase

def maxFunctor (a : ℝ) : ℝ ⥤ ℝ where
  obj h := max a h
  map f := homOfLE (max_le_max le_rfl f.le)

/-- Freeze a tower below a cutoff. -/
def rebase (X : Tower C) (a : ℝ) : Tower C :=
  (maxFunctor a).op ⋙ X

/-- Transition from a frozen tower. -/
def rebaseπ (X : Tower C) (a : ℝ) : rebase X a ⟶ X where
  app i := X.map (homOfLE (le_max_right a i.unop)).op
  naturality i _ f := (X.map_comp _ _).symm.trans
    (X.map_comp (homOfLE (le_max_right a i.unop)).op f)

lemma rebaseπ_eventually (X : Tower C) (a : ℝ) :
    ∀ᶠ h in atTop, IsIso ((rebaseπ X a).app (op h)) := by
  filter_upwards [eventually_ge_atTop a] with h hh
  change IsIso (X.map (homOfLE (le_max_right a h)).op)
  have : IsIso (homOfLE (le_max_right a h)) :=
    ⟨homOfLE (max_le hh le_rfl), Subsingleton.elim .., Subsingleton.elim ..⟩
  infer_instance

lemma exists_rebase (f : X ⟶ Y) :
    ∃ (a : ℝ) (g : rebase X.tw a ⟶ Y.tw),
      q.map (rebaseπ X.tw a) ≫ f = q.map g := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (natural f)
  let g : rebase X.tw a ⟶ rebase Y.tw a := {
    app := fun i => rep f (max a i.unop)
    naturality := fun i j p =>
      ha (max a j.unop) (le_max_left _ _) _ (max_le_max le_rfl p.unop.le) }
  refine ⟨a, g ≫ rebaseπ Y.tw a, ext ?_⟩
  filter_upwards [rep_comp (q.map (rebaseπ X.tw a)) f, rep_q (rebaseπ X.tw a),
    rep_q (g ≫ rebaseπ Y.tw a), natural f] with h hc hx hy hf
  rw [hc, hx, hy]
  exact hf _ (le_max_right a h)

lemma exists_rebase_eq {X Y : Tower C} {f g : X ⟶ Y} (p : q.map f = q.map g) :
    ∃ a, rebaseπ X a ≫ f = rebaseπ X a ≫ g := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((q_map_eq_iff f g).mp p)
  refine ⟨a, ?_⟩
  ext i
  change X.map (homOfLE (le_max_right a i.unop)).op ≫ f.app i =
    X.map (homOfLE (le_max_right a i.unop)).op ≫ g.app i
  rw [f.naturality, g.naturality, ha _ (le_max_left _ _)]

end Rebase

lemma iso_of_eventually [HasZeroMorphisms C] (f : X ⟶ Y)
    (hf : ∀ᶠ h in atTop, IsIso (rep f h)) : IsIso f := by
  classical
  let g (h : ℝ) : Y.level h ⟶ X.level h := if _ : IsIso (rep f h) then inv (rep f h) else 0
  have hg : EventuallyNatural g := by
    obtain ⟨a, ha⟩ := eventually_atTop.mp hf
    filter_upwards [natural f, eventually_ge_atTop a] with h hn hh k p
    have := ha h hh
    have := ha k (hh.trans p)
    rw [show g h = inv _ from _root_.dite_eq_left (ha h hh), show g k = inv _ from _root_.dite_eq_left this,
      IsIso.eq_inv_comp, ← reassoc_of% hn k p, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨hom g hg, ext ?_, ext ?_⟩
  · filter_upwards [rep_comp f (hom g hg), rep_hom g hg, hf, rep_id X] with h a b c d
    rw [a, b, d, show g h = inv _ from _root_.dite_eq_left c, IsIso.hom_inv_id]
  · filter_upwards [rep_comp (hom g hg) f, rep_hom g hg, hf, rep_id Y] with h a b c d
    rw [a, b, d, show g h = inv _ from _root_.dite_eq_left c, IsIso.inv_hom_id]

variable [Abelian C]

variable (C) in
/-- The Serre class of eventually-zero towers. -/
def null : ObjectProperty (Tower C) :=
  fun X => ∀ᶠ h in atTop, IsZero (X.obj (op h))

instance : (null C).IsSerreClass where
  exists_zero := ⟨_, isZero_zero _, Eventually.of_forall fun h =>
    ((evaluation _ C).obj (op h)).map_isZero (isZero_zero _)⟩
  prop_of_mono f _ hf := hf.mono fun h =>
    let p := IsZero.of_mono (((evaluation _ C).obj (op h)).map f)
    p
  prop_of_epi f _ hf := hf.mono fun h =>
    let p := IsZero.of_epi (((evaluation _ C).obj (op h)).map f)
    p
  prop_X₂_of_shortExact h h₁ h₃ := (h₁.and h₃).mono fun i hi =>
    (h.map_of_exact ((evaluation _ C).obj (op i))).exact.isZero_X₂
      (hi.1.eq_of_src _ _) (hi.2.eq_of_tgt _ _)

lemma monoMod_iff {X Y : Tower C} (f : X ⟶ Y) :
    (null C).monoModSerre f ↔ ∀ᶠ h in atTop, Mono (f.app (op h)) := by
  apply eventually_congr
  refine .of_forall fun h =>
    (PreservesKernel.iso ((evaluation _ C).obj (op h)) f).isZero_iff.trans
      (Preadditive.mono_iff_isZero_kernel _).symm

lemma epiMod_iff {X Y : Tower C} (f : X ⟶ Y) :
    (null C).epiModSerre f ↔ ∀ᶠ h in atTop, Epi (f.app (op h)) := by
  apply eventually_congr
  refine .of_forall fun h =>
    (PreservesCokernel.iso ((evaluation _ C).obj (op h)) f).isZero_iff.trans
      (Preadditive.epi_iff_isZero_cokernel _).symm

lemma isoMod_iff {X Y : Tower C} (f : X ⟶ Y) :
    (null C).isoModSerre f ↔ ∀ᶠ h in atTop, IsIso (f.app (op h)) := by
  simp only [ObjectProperty.isoModSerre_iff, monoMod_iff, epiMod_iff,
    isIso_iff_mono_and_epi, eventually_and]

open Localization

private lemma localizationCriterion
    {A B : Type*} [Category* A] [Category* B] (W : MorphismProperty A)
    [W.HasLeftCalculusOfFractions]
    (F : A ⥤ B) [F.EssSurj] (hF : W.IsInvertedBy F)
    (eq : ∀ {X Y : A} (f g : X ⟶ Y), F.map f = F.map g →
      ∃ (Z : A) (s : Z ⟶ X), W s ∧ s ≫ f = s ≫ g)
    (surj : ∀ {X Y : A} (f : F.obj X ⟶ F.obj Y),
      ∃ (Z : A) (s : Z ⟶ X) (g : Z ⟶ Y), W s ∧ F.map s ≫ f = F.map g) :
    F.IsLocalization W := by
  refine ⟨hF, ?_⟩
  suffices ∀ G : W.Localization ⥤ B, W.Q ⋙ G = F → G.IsEquivalence from
    this _ (Construction.fac F hF)
  rintro G rfl
  have : G.Faithful := by
    apply Functor.faithful_of_comp_of_hasLeftCalculusOfFractions W.Q W
    intro X Y f g h
    obtain ⟨_, s, hs, he⟩ := eq f g h
    have := inverts W.Q W s hs
    rw [← cancel_epi (W.Q.map s), ← W.Q.map_comp, ← W.Q.map_comp, he]
  have : G.Full := by
    apply G.full_of_comp_essSurj W.Q
    intro X Y f
    obtain ⟨_, s, g, hs, h⟩ := surj f
    have := inverts W.Q W s hs
    refine ⟨inv (W.Q.map s) ≫ W.Q.map g, ?_⟩
    rw [← cancel_epi (G.map (W.Q.map s)), ← G.map_comp, IsIso.hom_inv_id_assoc]
    exact h.symm
  have : G.EssSurj := ⟨fun Y =>
    ⟨W.Q.obj ((W.Q ⋙ G).objPreimage Y), ⟨(W.Q ⋙ G).objObjPreimageIso Y⟩⟩⟩
  exact {}

instance : q.IsLocalization (null C).isoModSerre := by
  let : (q (C := C)).EssSurj := ⟨fun X => ⟨X.tw, ⟨Iso.refl _⟩⟩⟩
  apply localizationCriterion
  · intro _ _ f p
    apply iso_of_eventually
    filter_upwards [rep_q f, (isoMod_iff f).mp p] with i a b
    rw [a]
    exact b
  · intro X Y f g p
    obtain ⟨a, e⟩ := exists_rebase_eq p
    exact ⟨_, _, (isoMod_iff _).mpr (rebaseπ_eventually X a), e⟩
  · intro X Y f
    obtain ⟨a, g, e⟩ := exists_rebase f
    exact ⟨_, _, g, (isoMod_iff _).mpr (rebaseπ_eventually X a), e⟩

open ObjectProperty.SerreClassLocalization

instance : Preadditive (Sys C) := Localization.preadditive q (null C).isoModSerre
instance : (q (C := C)).Additive := Localization.functor_additive q (null C).isoModSerre
instance : Abelian (Sys C) := abelian q (null C)
instance : PreservesFiniteLimits (q (C := C)) := preservesFiniteLimits q (null C)
instance : PreservesFiniteColimits (q (C := C)) := preservesFiniteColimits q (null C)

lemma isZero_iff (X : Sys C) :
    IsZero X ↔ ∀ᶠ h in atTop, IsZero (X.level h) :=
  isZero_obj_iff q (null C) X.tw

lemma rep_zero (X Y : Sys C) :
    ∀ᶠ h in atTop, rep (0 : X ⟶ Y) h = 0 := by
  have p := rep_q (0 : X.tw ⟶ Y.tw)
  rw [q.map_zero] at p
  exact p

instance (X : Tower C) (a : ℝ) : IsIso (q.map (rebaseπ X a)) :=
  inverts q (null C).isoModSerre _ ((isoMod_iff _).mpr (rebaseπ_eventually X a))

omit [Abelian C] in
lemma rep_rebase (f : X ⟶ Y) {a : ℝ} {g : rebase X.tw a ⟶ Y.tw}
    (e : q.map (rebaseπ X.tw a) ≫ f = q.map g) :
    ∀ᶠ h in atTop, g.app (op h) = (rebaseπ X.tw a).app (op h) ≫ rep f h := by
  filter_upwards [rep_comp (q.map (rebaseπ X.tw a)) f, rep_q (rebaseπ X.tw a), rep_q g]
    with i hc hr hg
  rw [e, hg, hr] at hc
  exact hc

lemma mono_iff (f : X ⟶ Y) :
    Mono f ↔ ∀ᶠ h in atTop, Mono (rep f h) := by
  obtain ⟨a, g, e⟩ := exists_rebase f
  rw [← mono_comp_iff_of_isIso (q.map (rebaseπ X.tw a)), e,
    mono_map_iff q (null C), monoMod_iff]
  apply eventually_congr
  filter_upwards [rep_rebase f e, rebaseπ_eventually X.tw a] with i he hi
  rw [he, mono_comp_iff_of_isIso]

lemma epi_iff (f : X ⟶ Y) :
    Epi f ↔ ∀ᶠ h in atTop, Epi (rep f h) := by
  obtain ⟨a, g, e⟩ := exists_rebase f
  rw [← epi_comp_iff_of_epi (q.map (rebaseπ X.tw a)), e,
    epi_map_iff q (null C), epiMod_iff]
  apply eventually_congr
  filter_upwards [rep_rebase f e, rebaseπ_eventually X.tw a] with i he hi
  rw [he, epi_comp_iff_of_epi]

lemma isIso_iff (f : X ⟶ Y) :
    IsIso f ↔ ∀ᶠ h in atTop, IsIso (rep f h) := by
  simp only [isIso_iff_mono_and_epi, mono_iff, epi_iff, eventually_and]

variable {D : Type*} [Category* D] [Abelian D]

lemma leftExact (F : Sys C ⥤ D) (G : Tower C ⥤ D)
    [PreservesFiniteLimits G] (e : q ⋙ F ≅ G) :
    PreservesFiniteLimits F :=
  (preservesFiniteLimits_comp_iff q (null C) F).mp
    (preservesFiniteLimits_of_natIso e.symm)

lemma rightExact (F : Sys C ⥤ D) (G : Tower C ⥤ D)
    [PreservesFiniteColimits G] (e : q ⋙ F ≅ G) :
    PreservesFiniteColimits F :=
  (preservesFiniteColimits_comp_iff q (null C) F).mp
    (preservesFiniteColimits_of_natIso e.symm)

end Sys
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail
