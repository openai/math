module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Cubes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Thick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DelayBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Removals

/-!
# Conditions for equivariant transfers

A `Shiny` marking relation by Eqv requires marked restrictions;
marked insertion removals; and marked flash cutoffs on each leaf,
with localization under trimming.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Stars BSD.SharedCat

namespace BSD.P6.Gear

variable {I G : Type} [Group G] {u : Aster I G → Prop}
  {C : Type*} [Category* C] [Preadditive C]

abbrev Ink (X : Subtype u ⥤ C) :=
  ∀ A B, (X.obj A ⟶ X.obj B) → Prop

structure Shiny [FDel C] (X : Subtype u ⥤ C) (R : Ink X)
    (ℓ : ℝ) (bw : I → ℝ) : Prop where
  map {A B} (f : A ⟶ B) : R A B (X.map f)
  flash (A) (i) (hi : A.val.Leaf i) (a b ε : ℝ) (hab : a < b) (he : 0 < ε) :
    ∃ f, R A A f ∧ Del 0 f ∧
    ∀ B (t : Trim A.val B.val), ∃ g, let r : X.obj A ⟶ X.obj B := X.map (homOfLE t.le)
      f ≫ r = r ≫ g ∧
      ((∀ c x, 0 < B.val.wind i c x → x ∈ Set.Icc a b) → g = 𝟙 _) ∧
      ((∀ c x, 0 < B.val.wind i c x → x ∉ Set.Ioo (a-ε) (b+ε)) → g = 0)

  undo {J} (e : Insertion u J) (big : e.Large ℓ bw) :
    ∃ r : Removals (e.diagram X), ∀ ⦃i s t⦄ (h : AddsFr i s t),
      R (e.stars.obj t) (e.stars.obj s) (r.r h) ∧ Del 0 (r.r h)

/-- Closure and cancellation rules. We ask cancellation against
any two jointly split-monic equivariant maps (only needed on
binary subdivisions). -/
structure Gleam (X : Subtype u ⥤ C) (R : Ink X) : Prop where
  zero {A B} : R A B 0
  add {A B f g} : R A B f → R A B g → R A B (f + g)
  neg {A B f} : R A B f → R A B (-f)
  comp {A B D f g} : R A B f → R B D g → R A D (f ≫ g)
  detect {A B D E g h} (f : X.obj A ⟶ X.obj B) :
    R B D g → R B E h →
    (∃ p q, g ≫ p + h ≫ q = 𝟙 _) →
    R A D (f ≫ g) → R A E (f ≫ h) → R A B f

namespace Gleam

variable {X : Subtype u ⥤ C}
  {R : Ink X} (h : Gleam X R)

lemma iAll {T : Sort*} (R : T → Ink X) (h : ∀ t, Gleam X (R t)) :
    Gleam X (fun A B f => ∀ t, R t A B f) where
  zero t := (h t).zero
  add hf hg t := (h t).add (hf t) (hg t)
  neg hf t := (h t).neg (hf t)
  comp hf hg t := (h t).comp (hf t) (hg t)
  detect f hg hh e h₁ h₂ t := (h t).detect f (hg t) (hh t) e (h₁ t) (h₂ t)

lemma iff {R' : Ink X} (h : ∀ A B f, R A B f ↔ R' A B f) :
    Gleam X R ↔ Gleam X R' :=
  (show R = R' from by funext A B f; exact propext (h ..)) ▸ Iff.rfl

def mark (h : Gleam X R) (A B) : AddSubgroup (X.obj A ⟶ X.obj B) where
  carrier := {f | R A B f}
  zero_mem' := h.zero
  add_mem' := h.add
  neg_mem' := h.neg

lemma sum (h : Gleam X R) {T : Type*} [Fintype T] {A B}
    (f : T → (X.obj A ⟶ X.obj B)) (hf : ∀ i, R A B (f i)) :
    R A B (∑ i, f i) :=
  (h.mark A B).sum_mem (fun i _ => hf i)

variable {D : Type*} [Category* D] [Preadditive D]

open CategoryTheory.Preadditive

/-- Equivariance after any additive realization(s). -/
theorem of_triangle (F F' : C ⥤ D) [F.Additive] [F'.Additive]
    (θ : ∀ A, F.obj (X.obj A) ⟶ F'.obj (X.obj A)) :
    Gleam X (fun A B f => F.map f ≫ θ B = θ A ≫ F'.map f) where
  zero := by simp
  add hf hg := by simp [hf,hg]
  neg hf := by simp [hf]
  comp hf hg := by
    rw [Functor.map_comp,Functor.map_comp,Category.assoc,hg,← Category.assoc,hf,Category.assoc]
  detect {A B _ _ g h} f hg hh e h₁ h₂ := by
    obtain ⟨p,q,e⟩ := e
    rw [Functor.map_comp,Functor.map_comp,Category.assoc,hg] at h₁
    rw [Functor.map_comp,Functor.map_comp,Category.assoc,hh] at h₂
    rw [← Category.comp_id (F.map f ≫ θ B), ← Category.comp_id (θ A ≫ F'.map f),
      ← F'.map_id, ← e, Functor.map_add, Functor.map_comp, Functor.map_comp]
    simpa only [comp_add,Category.assoc] using
      congr(($h₁ ≫ F'.map p) + ($h₂ ≫ F'.map q))

end Gleam


namespace Ink

variable {D : Type*} [Category* D] [Preadditive D]
  (F : C ⥤ D) {X : Subtype u ⥤ C} {R : Ink X}

def push (R : Ink X) : Ink (X ⋙ F) :=
  fun A B f => ∃ g, R A B g ∧ F.map g = f

omit [Preadditive C] [Preadditive D] in
lemma push_map [F.Faithful] (A B f) :
    push F R A B (F.map f) ↔ R A B f :=
  ⟨fun ⟨_,h,e⟩ => F.map_injective e ▸ h, fun h => ⟨_,h,rfl⟩⟩

variable [F.Additive]

lemma push_shiny [FDel C] [FDel D] [PreservesDel F] {ℓ : ℝ} {bw : I → ℝ}
    (h : Shiny X R ℓ bw) :
    Shiny (X ⋙ F) (push F R) ℓ bw where
  map f := ⟨_,h.map f,rfl⟩
  flash A i hi a b ε hab he := by
    obtain ⟨f,r,d,e⟩ := h.flash A i hi a b ε hab he
    refine ⟨_,⟨_,r,rfl⟩,d.map F,fun B t => ?_⟩
    obtain ⟨g,E,I,M⟩ := e B t
    exact ⟨F.map g, by simpa using! congrArg F.map E,
      fun k => by rw [I k]; exact F.map_id _,
      fun k => by rw [M k]; exact F.map_zero _ _⟩
  undo e big := by
    obtain ⟨r,k⟩ := h.undo e big
    exact ⟨r.map F, fun _ _ _ j => ⟨⟨_,(k j).1,rfl⟩,(k j).2.map F⟩⟩

lemma push_gleam [F.Full] [F.Faithful] (r : Gleam X R) :
    Gleam (X ⋙ F) (push F R) where
  zero := ⟨_,r.zero,F.map_zero _ _⟩
  add := by rintro _ _ _ _ ⟨_,f,rfl⟩ ⟨_,g,rfl⟩; exact ⟨_,r.add f g,F.map_add ..⟩
  neg := by rintro _ _ _ ⟨_,f,rfl⟩; exact ⟨_,r.neg f,F.map_neg ..⟩
  comp := by rintro _ _ _ _ _ ⟨_,f,rfl⟩ ⟨_,g,rfl⟩; exact ⟨_,r.comp f g,F.map_comp ..⟩
  detect := by
    rintro A B _ _ _ _ f ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩ ⟨p,q,e⟩
    obtain ⟨f,rfl⟩ := F.map_surjective f
    erw [← Functor.map_comp,← Functor.map_comp,push_map,push_map,push_map]
    refine r.detect f hg hh ⟨F.preimage p,F.preimage q,F.map_injective ?_⟩
    simpa using! e

end Ink
end BSD.P6.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
