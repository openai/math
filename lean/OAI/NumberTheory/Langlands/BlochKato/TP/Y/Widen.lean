module

public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Widening directed union
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

variable {U L : Type} [CompleteLattice L]

/-- Join over a widening family. -/
def widen (D : Set U) (F : U → L) : L := ⨆ d ∈ D, F d

namespace widen

variable {D : Set U} {F G : U → L} {d : U}

lemma reach (F : U → L) (hd : d ∈ D) : F d ≤ widen D F :=
  le_iSup₂_of_le d hd le_rfl

lemma le {a : L} (h : ∀ d ∈ D, F d ≤ a) : widen D F ≤ a :=
  iSup₂_le h

lemma mono (h : ∀ d, F d ≤ G d) : widen D F ≤ widen D G :=
  iSup₂_mono fun _ _ => h _

lemma singleton (d : U) (F : U → L) : widen {d} F = F d := by
  simp [widen]

lemma sup (D : Set U) (F G : U → L) :
    widen D (fun d => F d ⊔ G d) = widen D F ⊔ widen D G := by
  exact le_antisymm (le fun _ hd => sup_le_sup (reach F hd) (reach G hd))
    (sup_le (mono fun _ => le_sup_left) (mono fun _ => le_sup_right))

variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V] [Preorder U]

lemma exists_of_mem (hD : D.Nonempty) (dir : DirectedOn (· ≤ ·) D)
    {F : U → Submodule R V} (h : Monotone F) {x} (hx : x ∈ widen D F) :
    ∃ d ∈ D, x ∈ F d := by
  have := hD.coe_sort
  have d : Directed (· ≤ ·) (fun i : D => F i) := by
    intro i j
    obtain ⟨k, hk, hi, hj⟩ := dir _ i.property _ j.property
    exact ⟨⟨k,hk⟩, h hi, h hj⟩
  have e : (⨆ i : D, F i) = widen D F := iSup_subtype
  rw [← e, Submodule.mem_iSup_of_directed _ d] at hx
  obtain ⟨i, hi⟩ := hx
  exact ⟨_, i.property, hi⟩

lemma meet (hD : D.Nonempty) (dir : DirectedOn (· ≤ ·) D)
    {F G : U → Submodule R V} (hf : Monotone F) (hg : Monotone G) :
    widen D F ⊓ widen D G ≤ widen D (fun d => F d ⊓ G d) := by
  rintro x ⟨xf, xg⟩
  obtain ⟨d, hd, xd⟩ := exists_of_mem hD dir hf xf
  obtain ⟨e, he, xe⟩ := exists_of_mem hD dir hg xg
  obtain ⟨u, hu, hi, hj⟩ := dir d hd e he
  exact reach (fun u => F u ⊓ G u) hu ⟨hf hi xd, hg hj xe⟩

end widen

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
