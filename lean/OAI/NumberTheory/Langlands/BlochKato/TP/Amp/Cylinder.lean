module

public import Mathlib.Data.Fintype.Card
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force

/-!
# Cylinder cost product formula
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp

open Set
open scoped NNReal ENNReal

variable {E : Point} {I X : Type} [MulAction E.M X]
variable {A : Set X}

/-- A rectangular batch predicate on active indices. -/
def cylinder (s : Set I) (A : Set X) : Set (I → X) := {x | ∀ i ∈ s, x i ∈ A}

lemma stable_cylinder (s : Set I) (a : E.Stable A) :
    E.Stable (cylinder s A) :=
  fun m _ hx i hi => a m (hx i hi)

lemma h_cylinder (a : E.Stable A) (B : Set X) (s : Finset I) :
    E.h (cylinder (s : Set I) A) (cylinder (s : Set I) B) = s.card * E.h A B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cylinder]
  | @insert i s hi ih =>
    rcases Set.eq_empty_or_nonempty A with rfl | ⟨x, hx⟩
    · have : cylinder ((insert i s : Finset I) : Set I) (∅ : Set X) = ∅ := by
        exact Set.eq_empty_of_forall_notMem fun y hy => hy i (by simp)
      rw [this]; simp
    let f (p : X × (I → X)) (j : I) := if j = i then p.1 else p.2 j
    have hf : E.Equivar f := by
      intro m p
      ext j
      simp [f, smul_ite]
    have surj : Function.Surjective f := fun y =>
      ⟨(y i, y), by ext j; simp [f]; grind⟩
    have pre (C : Set X) :
        f ⁻¹' cylinder ((insert i s : Finset I) : Set I) C = C ×ˢ cylinder (s : Set I) C := by
      ext p
      simp [f, cylinder]
      grind
    rw [← Set.image_preimage_eq (cylinder ((insert i s : Finset I) : Set I) A) surj,
        ← hf.h_preimage, pre, pre,
        a.h_prod (stable_cylinder _ a) ⟨x,hx⟩ ⟨fun _ => x, fun _ _ => hx⟩,
        ih, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_comm ..

lemma h_power [Fintype I] (a : E.Stable A) (B : Set X) :
    E.h {x : I → X | ∀ i, x i ∈ A} {x | ∀ i, x i ∈ B} = Fintype.card I * E.h A B := by
  simpa [cylinder] using h_cylinder a B (Finset.univ : Finset I)

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp
