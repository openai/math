module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Cover
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Alit
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tone

/-!
# Widening a denominator test

Push two-cut denominator tests to wide twists, where membership on sections
is measured by *sections* of the denominators rather than the subcomplexes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Fabric

variable {R : Type} [Ring R]

section General

variable {D0 : Type} [AddCommGroup D0] [PartialOrder D0] [IsOrderedAddMonoid D0]
  {F : Fabric R D0} {a b d : D0} {K : Set D0}

private lemma crt_den (h : F.CRT a b) (hk : K.Finite) (reg : F.Reg K) {x : F.A}
    (hx : x ∈ (F.w d).space)
    (hl : x ∈ (F.den K (d+a)).space) (hr : x ∈ (F.den K (d+b)).space) :
    x ∈ (F.den K d).space := by
  rw [← F.rf_zero K d ⟨x,hx⟩]
  apply (h.square hk reg d).ext <;> rw [map_zero, F.up_rf, F.rf_zero]
  · exact hl
  · exact hr

lemma cycle_den (ha : 0 ≤ a) (hb : 0 ≤ b) (reg : F.Reg {a,b})
    (h : (F.w (d-a-b)).cx.AtMost 0) :
    (F.den {a,b} d).space ⊓ F.A.cycles 0 ≤ F.W (d-a) ⊔ F.W (d-b) := by
  rw [F.den_insert ha, F.den_singleton hb]
  by_cases he : b = a
  · subst b; rw [sup_idem, sup_idem]; exact le_rfl
  rw [DC.Sub.sup_space]
  apply cycle_decomp
  have m := (monic_meet ha hb).mp
    (reg (by simp : b ∈ _) (Set.singleton_subset_iff.mpr (Set.mem_insert a _)) he)
  have e := (m.symm.eq F.mono hb ha (d-a-b)).symm
  rw [sub_add_cancel, show d-a-b+a=d-b by rw [sub_right_comm,sub_add_cancel]] at e
  rw [e]
  exact h _ (by decide)

end General

variable {P S : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
variable {B : Type} [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]

local notation "D" => Twist P S
variable {F : Fabric R (Twist P S)} {t : Bed P S B} {d : Twist P S} {K : Set (Twist P S)}

/-- To test denominator membership, suffice it on all large twists making
the target minus any fixed bill wide. -/
lemma den_dawn (f : F.Alit t) (hk : K.Finite) (reg : F.Reg K) {x : F.A}
    (hx : x ∈ (F.w d).space) (c : D)
    (wide : ∀ e, d ≤ e → t.Wide (e-c) → x ∈ (F.den K e).space) :
    x ∈ (F.den K d).space := by
  suffices ∀ e, d ≤ e+c → x ∈ (F.den K (e+c)).space by
    simpa using this (d-c) (by simp)
  refine f.ok.wider_induction _ ?_ ?_
  · intro e he hde; exact wide _ hde (by rwa [add_sub_cancel_right])
  · intro e i a b ha hb hab h₁ h₂ _ hde
    have h := f.covered i hab
    refine crt_den h hk reg (F.mono hde hx) ?_ ?_
    · rw [add_right_comm]
      exact h₁ (hde.trans <| add_le_add (le_add_of_nonneg_right h.left) le_rfl)
    · rw [add_right_comm]
      exact h₂ (hde.trans <| add_le_add (le_add_of_nonneg_right h.right) le_rfl)

end Fabric

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
