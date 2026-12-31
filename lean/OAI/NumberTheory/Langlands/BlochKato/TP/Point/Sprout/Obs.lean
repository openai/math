module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Flow
public import Mathlib.Data.Set.Finite.Basic

/-!
# Finitary predicates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open scoped ENNReal
open Filter Set

/-- An input with a countably incomplete ultrafilter. -/
structure Field where
  I : Type
  S : I → Seed
  u : Ultrafilter I
  s : I → ℝ≥0∞
  pos : ∀ i, s i ≠ 0
  rich : ∃ n : I → ℕ, ∀ k, ∀ᶠ i in u, k ≤ n i

abbrev Field.D (W : Field) (i) := (W.S i).D

variable {W : Field} {α β γ : Type}

def On (A : ∀ i, Set (α → W.D i)) (s : Set α) : Prop :=
  ∀ ⦃i x y⦄, EqOn x y s → x ∈ A i → y ∈ A i

theorem On.mono {A : ∀ i, Set (α → W.D i)} {s t}
    (h : On A s) (le : s ⊆ t) : On A t :=
  fun _ _ _ e => h (e.mono le)

@[ext] structure Obs (W : Field) (α : Type) where
  test : ∀ i, Set (α → W.D i)
  stable : ∀ i, Pre.stable (W.S i).M (test i)
  small : ∃ s : Set α, s.Finite ∧ On test s

instance : PartialOrder (Obs W α) := .lift Obs.test (by intro _ _ e; exact Obs.ext e)

instance : SemilatticeInf (Obs W α) where
  inf A B := {
    test := fun i => A.test i ∩ B.test i
    stable := fun i m _ h => ⟨A.stable i m h.1,B.stable i m h.2⟩
    small := by
      obtain ⟨s,f,a⟩ := A.small
      obtain ⟨t,g,b⟩ := B.small
      exact ⟨s∪t,f.union g,fun _ _ _ e h =>
        ⟨a (e.mono subset_union_left) h.1,b (e.mono subset_union_right) h.2⟩⟩
  }
  inf_le_left := fun _ _ _ _ h => h.1
  inf_le_right := fun _ _ _ _ h => h.2
  le_inf := fun _ _ _ a b i _ h => ⟨a i h,b i h⟩

instance : BoundedOrder (Obs W α) where
  top := ⟨fun _ => univ,fun _ _ _ _ => trivial,∅,finite_empty,fun _ _ _ _ _ => trivial⟩
  bot := ⟨fun _ => ∅,fun _ _ _ h => h,∅,finite_empty,fun _ _ _ _ h => h⟩
  le_top := fun _ _ _ _ => trivial
  bot_le := fun _ _ _ h => False.elim h

/-- Reindex. -/
def Obs.sub (A : Obs W α) (f : α → β) : Obs W β where
  test i := {x | x ∘ f ∈ A.test i}
  stable i := fun m _ h => A.stable i m h
  small := by
    obtain ⟨s,fin,h⟩ := A.small
    exact ⟨f '' s,fin.image f,fun _ _ _ e => h (fun _ hx => e ⟨_,hx,rfl⟩)⟩

def Obs.Possible (A : Obs W α) := ∀ᶠ i in W.u, (A.test i).Nonempty

/-- Predicates coming just from the index. -/
def constant (P : W.I → Prop) : Obs W α :=
  ⟨fun i => {_x | P i}, fun _ _ _ h => h, ∅, finite_empty, fun _ _ _ _ h => h⟩

def same (a b : α) : Obs W α where
  test _ := {x | x a = x b}
  stable i m x h := congrArg (m • ·) h
  small := ⟨{a,b}, by simp, fun _ _ _ e h =>
    (e (mem_insert a _)).symm.trans ((show _ = _ from h).trans (e (by simp)))⟩

def Obs.mkFinite [Finite α] (test : ∀ i, Set (α → W.D i))
    (h : ∀ i, Pre.stable (W.S i).M (test i)) : Obs W α :=
  ⟨test,h,univ,toFinite _,fun _ x y e => by rw [show x = y from funext fun _ => e trivial]; exact id⟩

/-- Existential projection onto a subset of variables, via injection. -/
def Obs.project (A : Obs W β) (f : α → β) (hf : Function.Injective f) : Obs W α where
  test i := (fun x => x ∘ f) '' A.test i
  stable i := by
    rintro m _ ⟨x,h,rfl⟩
    exact ⟨m • x,A.stable i m h,rfl⟩
  small := by
    obtain ⟨s,fin,h⟩ := A.small
    refine ⟨f ⁻¹' s,fin.preimage hf.injOn,?_⟩
    rintro i _ y e ⟨x,hx,rfl⟩
    refine ⟨Function.extend f y x,h ?_ hx,funext fun a => hf.extend_apply y x a⟩
    intro b hb
    by_cases r : ∃ a, f a = b
    · obtain ⟨a,rfl⟩ := r
      exact (e hb).trans (hf.extend_apply y x a).symm
    · simp [Function.extend,r]

abbrev Obs.left (A : Obs W (α ⊕ β)) : Obs W α :=
  A.project _ Sum.inl_injective

abbrev Obs.right (A : Obs W (α ⊕ β)) : Obs W β :=
  A.project _ Sum.inr_injective

theorem Obs.le_left (A : Obs W (α ⊕ β)) : A ≤ A.left.sub Sum.inl :=
  fun _ _ h => ⟨_,h,rfl⟩

theorem Obs.mem_left {A : Obs W (α ⊕ β)} {i x} :
    x ∈ A.left.test i ↔ ∃ y, Sum.elim x y ∈ A.test i := by
  constructor
  · rintro ⟨z,h,rfl⟩
    refine ⟨z ∘ Sum.inr, ?_⟩
    rwa [show Sum.elim (z ∘ _) (z ∘ _) = z from funext (by rintro (_|_) <;> rfl)]
  · rintro ⟨y,h⟩
    exact ⟨_,h,rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
