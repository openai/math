module

public import OAI.GroupTheory.Langlands.GC.GMod.Cochains

/-!
# Torsion of cohomology
-/

public section

namespace OAI.GroupTheory.Langlands.GC

/-- n kills A. -/
@[expose] def Kills (n : ℕ) (A : Type) [AddCommGroup A] : Prop :=
  ∀ x : A, n • x = 0

namespace Kills

variable {n : ℕ} {A B : Type} [AddCommGroup A] [AddCommGroup B]

theorem inj (h : Kills n B) {f : A →+ B} (hf : Function.Injective f) : Kills n A :=
  fun _ ↦ hf (by rw [map_nsmul,h,map_zero])

theorem surj (h : Kills n A) {f : A →+ B} (hf : Function.Surjective f) : Kills n B := by
  intro y
  obtain ⟨x,rfl⟩ := hf y
  rw [← map_nsmul,h,map_zero]

theorem subsingleton (h : Kills 1 A) : Subsingleton A :=
  ⟨fun x y ↦ by rw [← one_smul ℕ x,← one_smul ℕ y,h,h]⟩

theorem of_subsingleton [Subsingleton A] : Kills n A :=
  fun _ ↦ Subsingleton.elim _ _

end Kills

variable {n : ℕ}

theorem Cx.kills {C : Cx} {i} (h : Kills n (C.X i)) :
    Kills n (C.H i) := by
  have h' : Kills n (C.cycles i) := fun x ↦ Subtype.ext (h x)
  exact h'.surj (C.π_surjective _)

variable {G : Type} [Group G] [TopologicalSpace G] {A : GMod G}

theorem Kills.C (h : Kills n A) (i) : Kills n (A.C i) :=
  fun _ ↦ Subtype.ext (funext fun _ ↦ h _)

theorem Kills.H (h : Kills n A) (i) : Kills n (A.H i) :=
  Cx.kills (h.C i)

end OAI.GroupTheory.Langlands.GC
