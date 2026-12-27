module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Ink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Env.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.StrongTests

/-!
# Canvas: input layer for the marked packets

* `Paint p M s C` consists of Ink data in the abelian category C, meeting
  the readiness tests (`Ready`) on axes s.
* `Canvas p M s σ` is Ink data in the additive category with conflations σ;
  required to pass readiness in the envelope.
* After any exact additive realization (`Wash`) we have Paint data again.

The quiver is on all axes; we retain axes s for stability. In arithmetic
we will often have zero extension off the block.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4

open Rect SharedCat Env

variable {p : Cfg} {M : Type} {s t : Set ℝ}

namespace Canvas

/-- Availability of finite simplexes stabilizing degree n and degree 1. -/
def Large (s : Set ℝ) (n : ℤ) : Prop :=
  ∃ i : Finset ℝ, (i : Set ℝ) ⊆ s ∧ max 1 n + 3 ≤ i.card

variable {n : ℤ}

lemma Large.subset (h : Large s n) (g : s ⊆ t) : Large t n := by
  obtain ⟨i, hi, lo⟩ := h
  exact ⟨i, hi.trans g, lo⟩

lemma Large.mono (h : Large s n) {m} (g : m ≤ max 1 n) : Large s m := by
  obtain ⟨i, hi, lo⟩ := h
  exact ⟨i, hi, by omega⟩

lemma Large.first (h : Large s n) : Large s (max 1 n) := h.mono le_rfl

lemma large_finset (i : Finset ℝ) (lo : max 1 n + 3 ≤ i.card) : Large i n :=
  ⟨i, Set.Subset.refl _, lo⟩

lemma large_all (hs : s.Infinite) (n : ℤ) : Large s n := by
  obtain ⟨i, hi, lo⟩ := hs.exists_subset_card_eq (max 1 n + 3).toNat
  exact ⟨i, hi, by omega⟩

section Clear

variable {C D : Type*} [Category* C] [Category* D]
  {X Y Z : Inks p M C}

/-- Isomorphism on a block. -/
def Clear (s : Set ℝ) (f : X ⟶ Y) : Prop :=
  ∀ i, (i.face : Set ℝ) ⊆ s → IsIso (f.app i)

lemma Clear.of_isIso (s : Set ℝ) (f : X ⟶ Y) [IsIso f] : Clear s f :=
  fun _ _ => inferInstance

lemma Clear.comp {f : X ⟶ Y} {g : Y ⟶ Z} (h : Clear s f) (k : Clear s g) :
    Clear s (f ≫ g) := by
  intro i hi
  rw [View.comp_app]
  have := h i hi
  have := k i hi
  infer_instance

lemma Clear.restrict {f : X ⟶ Y} (h : Clear s f) (e : t ⊆ s) :
    Clear t f :=
  fun i hi => h i (hi.trans e)

lemma Clear.post {f : X ⟶ Y} (h : Clear s f) (F : C ⥤ D) :
    Clear s (f.post F) := by
  intro i hi
  rw [View.Hom.post_app]
  have := h i hi
  infer_instance

lemma Clear.paper {f : X ⟶ Y} (h : Clear s f) :
    IsIso (f.app .base) :=
  h _ (by simp [Ink.face])

end Clear


variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

structure Ready (X : Inks p M C) (r : Rate p) (s : Set ℝ) : Prop where
  rule : InkRule X r
  stable (c) : StableOn (X.pigment c) r s

namespace Ready

variable {r : Rate p} {X Y : Inks p M C}

lemma mono (h : Ready X r s) (e : t ⊆ s) : Ready X r t where
  rule := h.rule
  stable c := (h.stable c).mono e

lemma post (h : Ready X r s) (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Ready (X.post F) r s where
  rule := h.rule.post F
  stable c := (h.stable c).post F

lemma iso (h : Ready X r s) (e : X ≅ Y) : Ready Y r s where
  rule := h.rule.iso e
  stable c := (h.stable c).iso ((View.preFunctor _).mapIso e)

lemma reflect {ι : Type*} {P : ObjectProperty C} {T : ι → C ⥤ D}
    [∀ i, (T i).Additive] [∀ i, PreservesFiniteLimits (T i)]
    [∀ i, PreservesFiniteColimits (T i)]
    (g : Tests P T) (hx : ∀ j, P (X.obj j))
    (h : ∀ i, Ready (X.post (T i)) r s) : Ready X r s where
  rule := InkRule.reflect g hx fun i => (h i).rule
  stable c := StableOn.reflect g (fun _ => hx _) fun i => (h i).stable c

end Ready

structure Paint (p : Cfg) (M : Type) (s : Set ℝ) (C : Type*) [Category* C] [Abelian C] where
  ink : Inks p M C
  sound : ∃ r, Ready ink r s


abbrev Paint.restrict (X : Paint p M s C) (e : t ⊆ s) : Paint p M t C where
  ink := X.ink
  sound := X.sound.imp fun _ h => h.mono e

abbrev Paint.post (X : Paint p M s C) (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : Paint p M s D where
  ink := X.ink.post F
  sound := X.sound.imp fun _ h => h.post F

end Canvas

instance Rect.View.isIso_whisker {Q : Type} [Quiver.{0} Q]
    {C D : Type*} [Category* C] [Category* D]
    (X : View Q C) {F G : C ⥤ D} (α : F ⟶ G) [IsIso α] : IsIso (X.whisker α) :=
  View.isIso _ fun _ => by rw [View.whisker_app]; infer_instance

variable {E : Type*} [Category* E] [Preadditive E] [HasFiniteBiproducts E]
  {σ : ExactData E}
  {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

open Canvas in
structure Canvas (p : Cfg) (M : Type) (s : Set ℝ) (σ : ExactData E) where
  ink : Inks p M E
  sound : ∃ r, Ready (ink.post (inc σ)) r s

namespace Canvas

/-- Exact realization. -/
structure Wash (σ : ExactData E) (C : Type*) [Category* C] [Abelian C] where
  functor : E ⥤ C
  [add : functor.Additive]
  ses : σ.mapsSES functor

attribute [instance] Wash.add

abbrev Wash.free (F : E ⥤ C) [F.Additive] : Wash (empty E) C where
  functor := F
  ses := empty_mapsSES F


abbrev Wash.inc (σ : ExactData E) : Wash σ (Envelope σ) where
  functor := Env.inc σ
  ses := inc_mapsSES σ

abbrev Wash.post (W : Wash σ C) (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : Wash σ D where
  functor := W.functor ⋙ F
  ses _ h := (W.ses h).map_of_exact F

lemma Ready.wash {X : Inks p M E} {r : Rate p}
    (h : Ready (X.post (inc σ)) r s) (W : Wash σ C) :
    Ready (X.post W.functor) r s :=
  let e := asIso (X.whisker (Env.liftIso σ _ W.ses).hom)
  (h.post (Env.lift σ _ W.ses)).iso e

variable (X : Canvas p M s σ)

abbrev paint (W : Wash σ C) : Paint p M s C where
  ink := X.ink.post W.functor
  sound := X.sound.imp fun _ h => h.wash W

abbrev native : Paint p M s (Envelope σ) :=
  X.paint (Wash.inc σ)

abbrev restrict (e : t ⊆ s) : Canvas p M t σ where
  ink := X.ink
  sound := X.sound.imp fun _ h => h.mono e

abbrev apply (X : Canvas p M s (empty E)) (F : E ⥤ C) [F.Additive] : Paint p M s C :=
  X.paint (Wash.free F)

end Canvas

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
