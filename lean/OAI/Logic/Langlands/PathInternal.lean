module

import Mathlib.Tactic.TypeStar

/-!
# Internal families

An internal family in a limit space has representatives depending only on
the current marker, not on the whole path (sequence of markers). Here we
abstract away the kind of limit and even the notion of being a representative,
for convenient use across several constructions in Papers 7 and 8.
-/

@[expose] public section

namespace OAI.Logic.Langlands

variable {I : Type*} {M X : I → Type*} {Z : Type*}

/-- `PathInternal Rep x` means the family `x`, parametrized by paths
`s : ∀ i, M i`, has a representative depending on the path only through
the marker at the current index `i`. -/
def PathInternal (Rep : (∀ i, X i) → Z → Prop) (x : (∀ i, M i) → Z) : Prop :=
  ∃ y : ∀ i, M i → X i, ∀ s, Rep (fun i => y i (s i)) (x s)

namespace PathInternal

variable {Rep : (∀ i, X i) → Z → Prop}
variable {x : (∀ i, M i) → Z}

theorem const {z : Z} {y} (h : Rep y z) :
    PathInternal Rep (fun _ : ∀ i, M i => z) :=
  ⟨fun i _ => y i, fun _ => h⟩

theorem reindex {M' : I → Type*} (h : PathInternal Rep x) (f : ∀ i, M' i → M i) :
    PathInternal Rep (fun s => x (fun i => f i (s i))) := by
  obtain ⟨y, hy⟩ := h
  exact ⟨fun i m => y i (f i m), fun _ => hy _⟩

variable {T : I → Type*} {W : Type*} {Rep' : (∀ i, T i) → W → Prop}

theorem map (h : PathInternal Rep x) {f : Z → W} (g : ∀ i, X i → T i)
    (hf : ∀ {a z}, Rep a z → Rep' (fun i => g i (a i)) (f z)) :
    PathInternal Rep' (fun s => f (x s)) := by
  obtain ⟨y, hy⟩ := h
  exact ⟨fun i m => g i (y i m), fun s => hf (hy s)⟩

theorem map₂ {X₂ : I → Type*} {Z₂ : Type*} {Rep₂ : (∀ i, X₂ i) → Z₂ → Prop}
    {x₂} (h : PathInternal Rep x) (h₂ : PathInternal Rep₂ x₂)
    {f : Z → Z₂ → W} (g : ∀ i, X i → X₂ i → T i)
    (hf : ∀ {a z b z₂}, Rep a z → Rep₂ b z₂ → Rep' (fun i => g i (a i) (b i)) (f z z₂)) :
    PathInternal Rep' (fun s => f (x s) (x₂ s)) := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨y₂, hy₂⟩ := h₂
  exact ⟨fun i m => g i (y i m) (y₂ i m), fun s => hf (hy s) (hy₂ s)⟩

end PathInternal
end OAI.Logic.Langlands
