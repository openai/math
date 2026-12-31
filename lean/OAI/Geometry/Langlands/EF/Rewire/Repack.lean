module

public import OAI.Geometry.Langlands.EF.DSLCore
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Repacking bits
-/

public section

namespace OAI.Geometry.Langlands.EF.Rewire

variable {α β : Type} [Bits α] [Bits β]

lemma exists_equiv (hw : width α = width β) :
    ∃ e : α ≃ β, Rewire e ∧ Rewire e.symm := by
  obtain ⟨e⟩ := Finite.card_eq.mp hw
  refine ⟨(bits.trans (Equiv.arrowCongr e (Equiv.refl _))).trans bits.symm, ?_, ?_⟩
  · exact ofBits.comp (.pi fun i => (eval (e.symm i)).comp bitFunc)
  · exact ofBits.comp (.pi fun i => (eval (e i)).comp bitFunc)

lemma exists_split (hw : width α ≤ width β) :
    ∃ (f : α → β) (g : β → α), Rewire f ∧ Rewire g ∧ Function.LeftInverse g f := by
  have h : width (α × (Fin (width β - width α) → Bool)) = width β := by
    simp [Nat.add_sub_cancel' hw]
  obtain ⟨e, re, se⟩ := exists_equiv h
  refine ⟨fun x => e (x, fun _ => false), fun y => (e.symm y).1, re.comp (.pair .id (.const _)),
    fst.comp se, fun x => ?_⟩
  simp

lemma exists_injective (hw : width α ≤ width β) :
    ∃ f : α → β, Rewire f ∧ Function.Injective f := by
  obtain ⟨f, _, rf, _, h⟩ := exists_split hw
  exact ⟨f, rf, h.injective⟩

/-- Zero-volume functional substitutions are rewires.
Useful to access tactic automation for some proofs:
`apply Rewire.of_zero; tvolume; simp`. -/
lemma of_zero {f : α → β} (h : TC 0 f) : Rewire f := by
  classical
  obtain ⟨H, _, r, T, n, cost, rr, _, eq⟩ := h
  have hc : Nat.card H = 1 := by
    rw [Bits.card, show width H = 0 by omega, pow_zero]
  obtain ⟨_, ⟨u⟩⟩ := Nat.card_eq_one_iff_unique.mp hc
  have he (x : α) : f x = r (x, u) := by
    by_contra hn
    have z (v : H) : r (x, v) ≠ f x := by
      rw [Subsingleton.elim v u]
      exact Ne.symm hn
    simpa [z] using eq () x (fun b => if b = f x then 1 else 0)
  rw [funext he]
  exact rr.comp (.pair .id (.const u))

end OAI.Geometry.Langlands.EF.Rewire
