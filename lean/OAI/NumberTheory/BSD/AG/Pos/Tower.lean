module
public import OAI.NumberTheory.BSD.AG.Space.Basic
public import Mathlib.Data.PNat.Basic

/-!
# Division towers and continuity of invariants

We isolate inverse systems over the positive integers ordered by divisibility.
This will let us work geometrically on an actual limiting space of compatible
divisions, rather than on a syntactic colimit of categories.

This file also collects basic manipulations used to pass statements about
invariants from the levels to this space.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG

/-- Division-shaped inverse system and limit.
The fields `lower_self`, `lower_comp_lower`, `lower_comp_proj` are written in
the direction that collapses paths. -/
structure Tower (X : ℕ+ → Space) (Y : Space) where
  lower (i j : ℕ+) (h : i ∣ j) : Hom (X j) (X i)
  proj (i : ℕ+) : Hom Y (X i)
  lower_self (i : ℕ+) : lower i i (dvd_refl i) = Hom.id (X i)
  lower_comp_lower {i j k : ℕ+} (h : i ∣ j) (h' : j ∣ k) :
    (lower i j h).comp (lower j k h') = lower i k (dvd_trans h h')
  lower_comp_proj {i j : ℕ+} (h : i ∣ j) :
    (lower i j h).comp (proj j) = proj i
  universal {Z : Space} (f : ∀ i, Hom Z (X i))
    (compat : ∀ i j h, (lower i j h).comp (f j) = f i) :
    ∃! g : Hom Z Y, ∀ i, (proj i).comp g = f i

namespace Tower

variable {X : ℕ+ → Space} {Y Z : Space}

def lift (T : Tower X Y) (f : ∀ i, Hom Z (X i))
    (h : ∀ i j e, (T.lower i j e).comp (f j) = f i) :
    Hom Z Y :=
  (T.universal f h).exists.choose

theorem proj_comp_lift (T : Tower X Y) (f : ∀ i, Hom Z (X i))
    (h : ∀ i j e, (T.lower i j e).comp (f j) = f i) (i) :
    (T.proj i).comp (T.lift f h) = f i :=
  (T.universal f h).exists.choose_spec i

theorem hom_ext (T : Tower X Y) {g g' : Hom Z Y}
    (h : ∀ i, (T.proj i).comp g = (T.proj i).comp g') :
    g = g' :=
  (T.universal (fun i ↦ (T.proj i).comp g') fun i j e ↦ by
    rw [←Hom.comp_assoc, T.lower_comp_proj]).unique h fun _ ↦ rfl

/-- Cofinal restriction. -/
def restrict (T : Tower X Y) (r : ℕ+ → ℕ+)
    (hr : ∀ ⦃i j⦄, i ∣ j → r i ∣ r j)
    (co : ∀ i, ∃ j, i ∣ r j) : Tower (fun i ↦ X (r i)) Y where
  lower _ _ h := T.lower _ _ (hr h)
  proj i := T.proj (r i)
  lower_self _ := T.lower_self _
  lower_comp_lower _ _ := T.lower_comp_lower ..
  lower_comp_proj _ := T.lower_comp_proj ..
  universal {Z} f comp := by
    choose s ds using co
    let F : ∀ i, Hom Z (X i) :=
      fun i ↦ (T.lower _ _ (ds i)).comp (f (s i))
    have eqn (i j : ℕ+) (h : i ∣ r j) :
        F i = (T.lower _ _ h).comp (f j) := by
      let k := s i * j
      have h₀ : s i ∣ k := dvd_mul_right ..
      have h₁ : j ∣ k := dvd_mul_left ..
      change (T.lower _ _ (ds i)).comp (f (s i)) = _
      rw [←comp _ _ h₀, ←comp _ _ h₁, ←Hom.comp_assoc, ←Hom.comp_assoc,
        T.lower_comp_lower, T.lower_comp_lower]
    obtain ⟨g, hg, u⟩ := T.universal F (fun i j h ↦ by
      rw [eqn i (s j) (dvd_trans h (ds j)), eqn j _ (ds j),
        ←Hom.comp_assoc, T.lower_comp_lower])
    refine ⟨g, fun i ↦ ?_, fun y hy ↦ u y (fun i ↦ ?_)⟩
    · rw [hg (r i), eqn (r i) i (dvd_refl _), T.lower_self, Hom.id_comp]
    · rw [eqn i _ (ds i), ←hy, ←Hom.comp_assoc, T.lower_comp_proj]

def tail (T : Tower X Y) (n : ℕ+) : Tower (fun i ↦ X (n * i)) Y :=
  T.restrict _ (fun _ _ h ↦ mul_dvd_mul_left n h) fun i ↦ ⟨i,dvd_mul_left ..⟩

end Tower

end OAI.NumberTheory.BSD.AG
