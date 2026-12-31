module

public import Mathlib.Order.Filter.Basic

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens.Dot
public import Mathlib.Order.Basic
public import Mathlib.Algebra.Group.Basic

/-!
# Lens schedule

Part of TP Frame.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

/-- Schedule for assigning costs to Lens channels. -/
structure Score (D : Type) where
  l : ℕ → D
  r : ℕ → D

namespace Score

open Lens

variable {D : Type} (s : Score D)

/-- A label pair recurs arbitrarily late. -/
def Recurs : Prop :=
  ∀ i n, ∃ m ≥ n, s.l i = s.l m ∧ s.r i = s.r m

variable [AddCommMonoid D]

inductive Can : D → Prop
  | zero : Can 0
  | l (i) : Can (s.l i)
  | r (i) : Can (s.r i)
  | add {d e} (hd : Can d) (he : Can e) : Can (d + e)

/-- Cost accumulated along a channel (`.b` takes both). -/
def bill : ∀ {n}, Dot n → D
  | _, .root => 0
  | n+1, .l i => bill i + s.l n
  | n+1, .r i => bill i + s.r n
  | n+1, .b i => bill i + (s.l n + s.r n)

lemma can_bill {n} (i : Dot n) : s.Can (s.bill i) := by
  induction i with
  | root => rw [bill]; exact .zero
  | l _ ih => rw [bill]; exact .add ih (.l _)
  | r _ ih => rw [bill]; exact .add ih (.r _)
  | b _ ih => rw [bill]; exact .add ih (.add (.l _) (.r _))

/-- Filter testing sufficiently high channels. -/
def late : Filter D where
  sets := {X | ∃ n, ∀ m ≥ n, ∀ i : Dot m, s.bill i ∈ X}
  univ_sets := ⟨0, by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨n,g⟩ h
    exact ⟨n,fun m hm i => h (g m hm i)⟩
  inter_sets := by
    rintro _ _ ⟨n,g⟩ ⟨n',g'⟩
    refine ⟨n ⊔ n', fun m hm i => ⟨g m ?_ i, g' m ?_ i⟩⟩
    · exact le_sup_left.trans hm
    · exact le_sup_right.trans hm

lemma late_iff {p : D → Prop} : (∀ᶠ d in s.late, p d) ↔
    ∃ n, ∀ m ≥ n, ∀ i : Dot m, p (s.bill i) :=
  Iff.rfl

lemma late_can : ∀ᶠ d in s.late, s.Can d :=
  s.late_iff.mpr ⟨0, fun _ _ i => s.can_bill i⟩

/-- Monotonicity under reachable increments. -/
def Ramp {α : Type} [Preorder α] (p : D → α) : Prop :=
  ∀ ⦃d e⦄, s.Can d → s.Can e → p d ≤ p (d+e)

section Ramp

variable {α β : Type} [Preorder α] [Preorder β]

lemma ramp_const (a : α) : s.Ramp (fun _ => a) := fun _ _ _ _ => le_rfl

lemma ramp_of {p : D → α}
    (hl : ∀ d i, s.Can d → p d ≤ p (d + s.l i))
    (hr : ∀ d i, s.Can d → p d ≤ p (d + s.r i)) : s.Ramp p := by
  intro d e hd he
  induction he generalizing d with
  | zero => simp
  | l i => exact hl _ _ hd
  | r i => exact hr _ _ hd
  | add h₁ _ ih₁ ih₂ =>
    rw [← add_assoc]; exact (ih₁ hd).trans (ih₂ (.add hd h₁))

variable {s}

lemma Ramp.comp {p : D → α} (hp : s.Ramp p) {g : α → β} (hg : Monotone g) :
    s.Ramp (fun d => g (p d)) := fun _ _ hd he => hg (hp hd he)

lemma Ramp.shift {p : D → α} (hp : s.Ramp p) {o : D} (ho : s.Can o) :
    s.Ramp (fun d => p (o + d)) := by
  intro d e hd he
  dsimp only
  rw [← add_assoc]
  exact hp (.add ho hd) he

end Ramp

end Score

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
