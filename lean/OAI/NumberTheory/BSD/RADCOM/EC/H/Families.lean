module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Atlas
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Cech
public import Mathlib.Basic.Finite.Sum

/-!
# Families for Čech complexes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG.Cech
open CategoryTheory Function Space
variable {A B : Type} [CommRing A] [CommRing B]
variable {X Y : Space A} {Y' : Space B} {φ : A →+* B}
variable {ι κ ρ : Type} {T : ι → X.Sub} {S : κ → X.Sub}

def pre (T : ι → X.Sub) (f : Y' ⟶ X.base φ) : ι → Y'.Sub :=
  fun i => ((T i).base φ).pull f

def pull (T : ι → X.Sub) (f : Y ⟶ X) : ι → Y.Sub :=
  fun i => (T i).pull f

def base (T : ι → X.Sub) (φ : A →+* B) : ι → (X.base φ).Sub :=
  fun i => (T i).base φ

lemma basic_pre (h : BasicCover T) (f : Y' ⟶ X.base φ) : BasicCover (pre T f) :=
  (h.base φ).pull f

lemma basic_pull (h : BasicCover T) (f : Y ⟶ X) : BasicCover (pull T f) :=
  h.pull f

lemma basic_base (h : BasicCover T) (φ : A →+* B) : BasicCover (base T φ) :=
  h.base φ

lemma atlas_pre (h : Atlas T) {f : Y' ⟶ X.base φ} (hf : ChartAffine f) :
    Atlas (pre T f) := h.pre hf

lemma atlas_pull (h : Atlas T) {f : Y ⟶ X} (hf : ChartAffine' f) :
    Atlas (pull T f) := h.pull hf

def Refines (S : κ → X.Sub) (T : ι → X.Sub) (g : κ → ι) : Prop :=
  ∀ j, S j ≤ T (g j)

namespace Refines

lemma refl (T : ι → X.Sub) : Refines T T id := fun _ => le_rfl

lemma comp {R : ρ → X.Sub} {g : κ → ι} {f : ρ → κ}
    (h : Refines S T g) (k : Refines R S f) : Refines R T (g ∘ f) :=
  fun i => (k i).trans (h (f i))

lemma pre {g : κ → ι} (h : Refines S T g) (f : Y' ⟶ X.base φ) :
    Refines (pre S f) (pre T f) g :=
  fun j {R} x => @h j (R.restrict φ) (f x)

lemma pull {g : κ → ι} (h : Refines S T g) (f : Y ⟶ X) :
    Refines (pull S f) (pull T f) g :=
  fun j _ x => h j (f x)

lemma base {g : κ → ι} (h : Refines S T g) (φ : A →+* B) :
    Refines (base S φ) (base T φ) g :=
  fun j {R} => @h j (R.restrict φ)

lemma covers {g : κ → ι} (h : Refines S T g) (hS : Covers S) : Covers T :=
  hS.mono g h

lemma sub (T : ι → X.Sub) (g : κ → ι) : Refines (T ∘ g) T g := fun _ => le_rfl

lemma inl (T : ι → X.Sub) (S : κ → X.Sub) : Refines T (Sum.elim T S) .inl :=
  fun _ => le_rfl
lemma inr (T : ι → X.Sub) (S : κ → X.Sub) : Refines S (Sum.elim T S) .inr :=
  fun _ => le_rfl

lemma elim {R : ρ → X.Sub} {g : κ → ι} {f : ρ → ι}
    (h : Refines S T g) (k : Refines R T f) :
    Refines (Sum.elim S R) T (Sum.elim g f)
  | .inl i => h i
  | .inr j => k j

end Refines

lemma basic_sum (h : BasicCover T) (k : BasicCover S) :
    BasicCover (Sum.elim T S) := by
  have := h.finite; have := k.finite
  refine ⟨inferInstance, ?_, (Refines.inl T S).covers h.covers⟩
  rintro (i|j); exact h.basic i; exact k.basic j

lemma atlas_sum (h : Atlas T) (k : Atlas S) :
    Atlas (Sum.elim T S) := by
  refine ⟨basic_sum h.toBasicCover k.toBasicCover, ?_⟩
  rintro (i|j); exact h.affine i; exact k.affine j

variable {n m : ℕ}

def meet (T : ι → X.Sub) (w : Word ι n) : X.Sub where
  mem x := ∀ j, T (w j) x
  map_mem g _ h j := (T _).map_mem g (fun i => h i j)

@[simp] lemma meet_apply (w : Word ι n) {R} (x : X R) :
    meet T w x ↔ ∀ j, T (w j) x := .rfl

lemma meet_le (T : ι → X.Sub) (w : Word ι n) (j) : meet T w ≤ T (w j) :=
  fun _ _ h => h j

lemma le_meet {U : X.Sub} {w : Word ι n} (h : ∀ j, U ≤ T (w j)) : U ≤ meet T w :=
  fun _ x hx j => h j x hx

lemma meet_anti (T : ι → X.Sub) {v : Word ι m} {w : Word ι n}
    (h : Set.range v ⊆ Set.range w) : meet T w ≤ meet T v := by
  refine le_meet fun j => ?_
  obtain ⟨k,hk⟩ := h ⟨j,rfl⟩
  rw [←hk]; exact meet_le ..

lemma Refines.meet_le {g : κ → ι} (h : Refines S T g) (w : Word κ n) :
    meet S w ≤ meet T (g ∘ w) :=
  le_meet fun j => (Cech.meet_le S w j).trans (h _)

lemma meet_comp (T : ι → X.Sub) (g : κ → ι) (w : Word κ n) :
    meet T (g ∘ w) = meet (T ∘ g) w := rfl

lemma meet_pre (f : Y' ⟶ X.base φ) (w : Word ι n) :
    meet (pre T f) w = ((meet T w).base φ).pull f := rfl
lemma meet_pull (f : Y ⟶ X) (w : Word ι n) :
    meet (pull T f) w = (meet T w).pull f := rfl
lemma meet_base (φ : A →+* B) (w : Word ι n) :
    meet (base T φ) w = (meet T w).base φ := rfl

lemma meet_nil (w : Word ι 0) : meet T w = ⊤ := eq_top_iff.mpr (le_meet (fun j => j.elim0))

lemma meet_succ (w : Word ι (n+1)) : meet T w = T (w 0) ⊓ meet T (Fin.tail w) :=
  le_antisymm (le_inf (meet_le ..) (meet_anti T (range_tail w)))
    (le_meet (Fin.cases inf_le_left (fun j => inf_le_right.trans (meet_le _ _ j))))

lemma meet_cons (i : ι) (v : Word ι n) : meet T (cons i v) = T i ⊓ meet T v := by
  rw [meet_succ,cons,Fin.cons_zero,Fin.tail_cons]

lemma meet_one (w : Word ι 1) : meet T w = T (w 0) := by rw [meet_succ,meet_nil,inf_top_eq]

lemma basic_meet (h : ∀ i, (T i).Basic) (w : Word ι n) : (meet T w).Basic := by
  induction n with
  | zero => rw [meet_nil]; exact .top
  | succ n ih => rw [meet_succ]; exact (h _).inf (ih _)

end OAI.NumberTheory.BSD.RADCOM.AG.Cech
end
end

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG.Cech
open Space
variable {A : Type} [CommRing A]

/-! Canonical choice of family for defining the invariant cohomology.
Fallback on nonadmissible spaces: arbitrary finite family. -/

private lemma exists_family (X : Space A) :
    ∃ (ι : Type) (T : ι → X.Sub), Finite ι ∧ (X.Admissible → Atlas T) := by
  by_cases h : X.Admissible
  · obtain ⟨ι,T,hT⟩ := h.exists_atlas
    exact ⟨ι,T,hT.finite,fun _ => hT⟩
  · exact ⟨Empty, Empty.elim, inferInstance, fun hh => False.elim (h hh)⟩

def Idx (X : Space A) : Type := (exists_family X).choose

def fam (X : Space A) : Idx X → X.Sub := (exists_family X).choose_spec.choose

instance (X : Space A) : Finite (Idx X) := (exists_family X).choose_spec.choose_spec.1

lemma atlas_fam (X : Space A) [h : X.Admissible] : Atlas (fam X) :=
  (exists_family X).choose_spec.choose_spec.2 h

lemma basic_fam (X : Space A) [X.Admissible] : BasicCover (fam X) := (atlas_fam X).toBasicCover

end OAI.NumberTheory.BSD.RADCOM.AG.Cech
